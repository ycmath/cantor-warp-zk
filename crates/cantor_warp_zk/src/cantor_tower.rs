//! Constant-time Pure Cantor Artin-Schreier Binary Tower Arithmetic (`F_0 .. F_9 = GF(2^512)`).
//!
//! Tower equations (bit-exact with `lean4/TrackBGate/CantorTower.lean` and Phase 0 `warp_budget_proto.py`):
//!   F_0 = F_2
//!   F_k = F_{k-1}[w_k] / (w_k^2 + w_k + beta_k),  beta_k = 2^{2^{k-1} - 1} = w_1 * ... * w_{k-1}
//!
//! Zero lookup tables, zero secret-dependent branches, zero `div`/`idiv`, zero `unsafe`.
//! Zero-safe inversion: `inv(0) == 0` at every tower level `F_0 .. F_9`.

// ============================================================================
// 1. Branchless SWAR GF(2^4)..GF(2^32) Parallel Lane Multipliers
//    Pure Safe-Rust `[u64; 4]` (256-bit AVX2 auto-vectorized under target-cpu=native)
//    + scalar `u64` helpers. ZERO LUTs, ZERO secret branches, ZERO `unsafe`.
// ============================================================================

const M01_64: u64 = 0x5555_5555_5555_5555;
const M_LO2_64: u64 = 0x3333_3333_3333_3333;
const M_B0_64: u64 = 0x1111_1111_1111_1111;
const M_LO4_64: u64 = 0x0F0F_0F0F_0F0F_0F0F;
const M_LO8_64: u64 = 0x00FF_00FF_00FF_00FF;
const M_LO16_64: u64 = 0x0000_FFFF_0000_FFFF;

pub type U64x4 = [u64; 4];

#[inline(always)]
const fn vxor(a: U64x4, b: U64x4) -> U64x4 {
    [a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2], a[3] ^ b[3]]
}

#[inline(always)]
const fn vand(a: U64x4, b: U64x4) -> U64x4 {
    [a[0] & b[0], a[1] & b[1], a[2] & b[2], a[3] & b[3]]
}

#[inline(always)]
const fn vor(a: U64x4, b: U64x4) -> U64x4 {
    [a[0] | b[0], a[1] | b[1], a[2] | b[2], a[3] | b[3]]
}

#[inline(always)]
const fn vand_c(a: U64x4, m: u64) -> U64x4 {
    [a[0] & m, a[1] & m, a[2] & m, a[3] & m]
}

#[inline(always)]
const fn vshr(a: U64x4, s: u32) -> U64x4 {
    [a[0] >> s, a[1] >> s, a[2] >> s, a[3] >> s]
}

#[inline(always)]
const fn vshl(a: U64x4, s: u32) -> U64x4 {
    [a[0] << s, a[1] << s, a[2] << s, a[3] << s]
}

#[inline(always)]
const fn swar_b2_x4(v: U64x4) -> U64x4 {
    let a = vand_c(v, M01_64);
    let b = vand_c(vshr(v, 1), M01_64);
    vor(b, vshl(vxor(a, b), 1))
}

#[inline(always)]
const fn swar_b2_sq_x4(v: U64x4) -> U64x4 {
    let a = vand_c(v, M01_64);
    let b = vand_c(vshr(v, 1), M01_64);
    vor(vxor(a, b), vshl(a, 1))
}

#[inline(always)]
const fn swar_b3_x4(v: U64x4) -> U64x4 {
    let x0 = vand_c(v, M_LO2_64);
    let x1 = vand_c(vshr(v, 2), M_LO2_64);
    vor(swar_b2_sq_x4(x1), vshl(swar_b2_x4(vxor(x0, x1)), 2))
}

#[inline(always)]
const fn swar_b4_x4(v: U64x4) -> U64x4 {
    let x0 = vand_c(v, M_LO4_64);
    let x1 = vand_c(vshr(v, 4), M_LO4_64);
    let t = swar_b3_x4(vor(x1, vshl(vxor(x0, x1), 4)));
    vor(swar_b3_x4(vand_c(t, M_LO4_64)), vand_c(t, !M_LO4_64))
}

#[inline(always)]
const fn swar_b5_x4(v: U64x4) -> U64x4 {
    let x0 = vand_c(v, M_LO8_64);
    let x1 = vand_c(vshr(v, 8), M_LO8_64);
    let t = swar_b4_x4(vor(x1, vshl(vxor(x0, x1), 8)));
    vor(swar_b4_x4(vand_c(t, M_LO8_64)), vand_c(t, !M_LO8_64))
}

/// 128 parallel 2-bit `GF(4)` multiplications in `[u64; 4]` (compiles to ~11 AVX2 `ymm` ops).
#[inline(always)]
fn gf4_mul_128x(u: U64x4, v: U64x4) -> U64x4 {
    let u0 = vand_c(u, M01_64);
    let u1 = vand_c(vshr(u, 1), M01_64);
    let v0 = vand_c(v, M01_64);
    let v1 = vand_c(vshr(v, 1), M01_64);
    let m0 = vand(u0, v0);
    let m1 = vand(u1, v1);
    let m2 = vand(vxor(u0, u1), vxor(v0, v1));
    vor(vxor(m0, m1), vshl(vxor(m0, m2), 1))
}

/// 128 parallel 4-bit `GF(16)` multiplications across TWO `[u64; 4]` pairs in ONLY 3 `gf4_mul_128x` calls!
#[inline(always)]
fn gf16_mul_64x_pair(a0: U64x4, b0: U64x4, a1: U64x4, b1: U64x4) -> (U64x4, U64x4) {
    let m01_0 = gf4_mul_128x(a0, b0);
    let m01_1 = gf4_mul_128x(a1, b1);
    let sa0 = vxor(vand_c(a0, M_LO2_64), vand_c(vshr(a0, 2), M_LO2_64));
    let sb0 = vxor(vand_c(b0, M_LO2_64), vand_c(vshr(b0, 2), M_LO2_64));
    let sa1 = vxor(vand_c(a1, M_LO2_64), vand_c(vshr(a1, 2), M_LO2_64));
    let sb1 = vxor(vand_c(b1, M_LO2_64), vand_c(vshr(b1, 2), M_LO2_64));
    let m2_01 = gf4_mul_128x(vor(sa0, vshl(sa1, 2)), vor(sb0, vshl(sb1, 2)));

    let c0_lo = vand_c(m01_0, M_LO2_64);
    let c0_hi = vand_c(vshr(m01_0, 2), M_LO2_64);
    let b2_0 = swar_b2_x4(c0_hi);
    let m2_0 = vand_c(m2_01, M_LO2_64);
    let r0 = vor(vxor(c0_lo, b2_0), vshl(vxor(c0_lo, m2_0), 2));

    let c1_lo = vand_c(m01_1, M_LO2_64);
    let c1_hi = vand_c(vshr(m01_1, 2), M_LO2_64);
    let b2_1 = swar_b2_x4(c1_hi);
    let m2_1 = vand_c(vshr(m2_01, 2), M_LO2_64);
    let r1 = vor(vxor(c1_lo, b2_1), vshl(vxor(c1_lo, m2_1), 2));
    (r0, r1)
}

/// 32 parallel 8-bit `GF(256)` multiplications in `[u64; 4]` (3 `gf4_mul_128x` calls!).
/// Out-of-line so LLVM keeps all lanes in AVX2 `ymm` registers with zero stack spills.
#[inline(never)]
pub fn gf256_mul_32x(a: U64x4, b: U64x4) -> U64x4 {
    let sa = vxor(vand_c(a, M_LO4_64), vand_c(vshr(a, 4), M_LO4_64));
    let sb = vxor(vand_c(b, M_LO4_64), vand_c(vshr(b, 4), M_LO4_64));
    let (m01, m2) = gf16_mul_64x_pair(a, b, sa, sb);
    let m0 = vand_c(m01, M_LO4_64);
    let m1 = vand_c(vshr(m01, 4), M_LO4_64);
    vor(vxor(m0, swar_b3_x4(m1)), vshl(vxor(m0, m2), 4))
}

/// 16 parallel 16-bit `GF(2^{16})` multiplications in `[u64; 4]` (2 `gf256_mul_32x` calls).
#[inline(never)]
pub fn gf2p16_mul_16x(a: U64x4, b: U64x4) -> U64x4 {
    let sa = vxor(vand_c(a, M_LO8_64), vand_c(vshr(a, 8), M_LO8_64));
    let sb = vxor(vand_c(b, M_LO8_64), vand_c(vshr(b, 8), M_LO8_64));
    let m01 = gf256_mul_32x(a, b);
    let m2 = gf256_mul_32x(sa, sb);
    let m0 = vand_c(m01, M_LO8_64);
    let m1 = vand_c(vshr(m01, 8), M_LO8_64);
    vor(vxor(m0, swar_b4_x4(m1)), vshl(vxor(m0, m2), 8))
}

/// 32 parallel 16-bit `GF(2^{16})` multiplications across TWO `[u64; 4]` pairs (ONLY 3 `gf256_mul_32x` calls!).
#[inline(never)]
pub fn gf2p16_mul_16x_pair(a0: U64x4, b0: U64x4, a1: U64x4, b1: U64x4) -> (U64x4, U64x4) {
    let m01_0 = gf256_mul_32x(a0, b0);
    let m01_1 = gf256_mul_32x(a1, b1);
    let sa0 = vxor(vand_c(a0, M_LO8_64), vand_c(vshr(a0, 8), M_LO8_64));
    let sb0 = vxor(vand_c(b0, M_LO8_64), vand_c(vshr(b0, 8), M_LO8_64));
    let sa1 = vxor(vand_c(a1, M_LO8_64), vand_c(vshr(a1, 8), M_LO8_64));
    let sb1 = vxor(vand_c(b1, M_LO8_64), vand_c(vshr(b1, 8), M_LO8_64));
    let m2_01 = gf256_mul_32x(vor(sa0, vshl(sa1, 8)), vor(sb0, vshl(sb1, 8)));

    let c0_lo = vand_c(m01_0, M_LO8_64);
    let c0_hi = vand_c(vshr(m01_0, 8), M_LO8_64);
    let r0 = vor(vxor(c0_lo, swar_b4_x4(c0_hi)), vshl(vxor(c0_lo, vand_c(m2_01, M_LO8_64)), 8));

    let c1_lo = vand_c(m01_1, M_LO8_64);
    let c1_hi = vand_c(vshr(m01_1, 8), M_LO8_64);
    let r1 = vor(vxor(c1_lo, swar_b4_x4(c1_hi)), vshl(vxor(c1_lo, vand_c(vshr(m2_01, 8), M_LO8_64)), 8));
    (r0, r1)
}

/// 8 parallel 32-bit `GF(2^{32})` multiplications in `[u64; 4]` (3 `gf256_mul_32x` calls, 100% CT!).
#[inline(never)]
pub fn gf2p32_mul_8x(a: U64x4, b: U64x4) -> U64x4 {
    let sa = vxor(vand_c(a, M_LO16_64), vand_c(vshr(a, 16), M_LO16_64));
    let sb = vxor(vand_c(b, M_LO16_64), vand_c(vshr(b, 16), M_LO16_64));
    let (m01, m2) = gf2p16_mul_16x_pair(a, b, sa, sb);
    let m0 = vand_c(m01, M_LO16_64);
    let m1 = vand_c(vshr(m01, 16), M_LO16_64);
    vor(vxor(m0, swar_b5_x4(m1)), vshl(vxor(m0, m2), 16))
}

/// 16 parallel 32-bit `GF(2^{32})` multiplications across TWO `[u64; 4]` pairs (5 `gf256_mul_32x` calls, 100% CT!).
#[inline(never)]
pub fn gf2p32_mul_16x_pair(a0: U64x4, b0: U64x4, a1: U64x4, b1: U64x4) -> (U64x4, U64x4) {
    let (m01_0, m01_1) = gf2p16_mul_16x_pair(a0, b0, a1, b1);
    let sa0 = vxor(vand_c(a0, M_LO16_64), vand_c(vshr(a0, 16), M_LO16_64));
    let sb0 = vxor(vand_c(b0, M_LO16_64), vand_c(vshr(b0, 16), M_LO16_64));
    let sa1 = vxor(vand_c(a1, M_LO16_64), vand_c(vshr(a1, 16), M_LO16_64));
    let sb1 = vxor(vand_c(b1, M_LO16_64), vand_c(vshr(b1, 16), M_LO16_64));
    let m2_01 = gf2p16_mul_16x(vor(sa0, vshl(sa1, 16)), vor(sb0, vshl(sb1, 16)));

    let c0_lo = vand_c(m01_0, M_LO16_64);
    let c0_hi = vand_c(vshr(m01_0, 16), M_LO16_64);
    let r0 = vor(vxor(c0_lo, swar_b5_x4(c0_hi)), vshl(vxor(c0_lo, vand_c(m2_01, M_LO16_64)), 16));

    let c1_lo = vand_c(m01_1, M_LO16_64);
    let c1_hi = vand_c(vshr(m01_1, 16), M_LO16_64);
    let r1 = vor(vxor(c1_lo, swar_b5_x4(c1_hi)), vshl(vxor(c1_lo, vand_c(vshr(m2_01, 16), M_LO16_64)), 16));
    (r0, r1)
}

/// Fast branchless SWAR `mul_b2` on 32 parallel 2-bit GF(4) lanes in a `u64` (5 ops!).
#[inline(always)]
const fn swar_b2_64(v: u64) -> u64 {
    let a = v & M01_64;
    let b = (v >> 1) & M01_64;
    b | ((a ^ b) << 1)
}

/// Fast branchless SWAR `mul_b2^2` on 32 parallel 2-bit GF(4) lanes in a `u64` (5 ops!).
#[inline(always)]
const fn swar_b2_sq_64(v: u64) -> u64 {
    let a = v & M01_64;
    let b = (v >> 1) & M01_64;
    (a ^ b) | (a << 1)
}

/// Fast branchless SWAR `mul_b3` on 16 parallel 4-bit GF(16) lanes in a `u64` (13 ops!).
#[inline(always)]
const fn swar_b3_64(v: u64) -> u64 {
    let x0 = v & M_LO2_64;
    let x1 = (v >> 2) & M_LO2_64;
    swar_b2_sq_64(x1) | (swar_b2_64(x0 ^ x1) << 2)
}

/// Fast branchless SWAR `mul_b4` on 8 parallel 8-bit GF(256) lanes in a `u64` (2 calls to `swar_b3_64`!).
#[inline(always)]
const fn swar_b4_64(v: u64) -> u64 {
    let x0 = v & M_LO4_64;
    let x1 = (v >> 4) & M_LO4_64;
    let t = swar_b3_64(x1 | ((x0 ^ x1) << 4));
    swar_b3_64(t & M_LO4_64) | (t & !M_LO4_64)
}

/// Fast branchless SWAR `mul_b5` on 4 parallel 16-bit GF(2^{16}) lanes in a `u64` (2 calls to `swar_b4_64`!).
#[inline]
const fn swar_b5_64(v: u64) -> u64 {
    let x0 = v & M_LO8_64;
    let x1 = (v >> 8) & M_LO8_64;
    let t = swar_b4_64(x1 | ((x0 ^ x1) << 8));
    swar_b4_64(t & M_LO8_64) | (t & !M_LO8_64)
}

/// Fast branchless SWAR `mul_b6` on 2 parallel 32-bit GF(2^{32}) lanes in a `u64` (2 calls to `swar_b5_64`!).
#[inline(always)]
const fn swar_b6_64(v: u64) -> u64 {
    let x0 = v & M_LO16_64;
    let x1 = (v >> 16) & M_LO16_64;
    let t = swar_b5_64(x1 | ((x0 ^ x1) << 16));
    swar_b5_64(t & M_LO16_64) | (t & !M_LO16_64)
}

#[inline(always)]
fn gf4_mul_lanes_u64(u: u64, v: u64) -> u64 {
    let u0 = u & M01_64;
    let u1 = (u >> 1) & M01_64;
    let v0 = v & M01_64;
    let v1 = (v >> 1) & M01_64;
    let m0 = u0 & v0;
    let m1 = u1 & v1;
    let m2 = (u0 ^ u1) & (v0 ^ v1);
    (m0 ^ m1) | ((m0 ^ m2) << 1)
}

#[inline(always)]
fn gf16_mul_lanes_u64(a: u64, b: u64) -> u64 {
    let a0 = a & M_LO2_64;
    let a1 = (a >> 2) & M_LO2_64;
    let b0 = b & M_LO2_64;
    let b1 = (b >> 2) & M_LO2_64;
    let m0 = gf4_mul_lanes_u64(a0, b0);
    let m1 = gf4_mul_lanes_u64(a1, b1);
    let m2 = gf4_mul_lanes_u64(a0 ^ a1, b0 ^ b1);
    let c0 = m1 & M_B0_64;
    let c1 = (m1 >> 1) & M_B0_64;
    let b2_m1 = c1 | ((c0 ^ c1) << 1);
    (m0 ^ b2_m1) | ((m0 ^ m2) << 2)
}

// ============================================================================
// 2. Pure Cantor Tower Field Operations: F_1 .. F_7 = GF(2^128)
// ============================================================================

#[inline(always)]
pub const fn gf4_mul(a: u8, b: u8) -> u8 {
    let a0 = a & 1;
    let a1 = (a >> 1) & 1;
    let b0 = b & 1;
    let b1 = (b >> 1) & 1;
    let m0 = a0 & b0;
    let m1 = a1 & b1;
    let m2 = (a0 ^ a1) & (b0 ^ b1);
    (m0 ^ m1) | ((m0 ^ m2) << 1)
}

#[inline(always)]
pub const fn gf4_sq(x: u8) -> u8 {
    let a = x & 1;
    let b = (x >> 1) & 1;
    (a ^ b) | (b << 1)
}

#[inline(always)]
const fn gf4_mul_b2(x: u8) -> u8 {
    let a = x & 1;
    let b = (x >> 1) & 1;
    b | ((a ^ b) << 1)
}

#[inline(always)]
pub const fn gf4_inv(x: u8) -> u8 {
    gf4_sq(x) // x^{-1} = x^2 in GF(4), inv(0) = 0
}

#[inline(always)]
pub const fn gf16_mul(a: u8, b: u8) -> u8 {
    let a0 = a & 3;
    let a1 = (a >> 2) & 3;
    let b0 = b & 3;
    let b1 = (b >> 2) & 3;
    let m0 = gf4_mul(a0, b0);
    let m1 = gf4_mul(a1, b1);
    let m2 = gf4_mul(a0 ^ a1, b0 ^ b1);
    (m0 ^ gf4_mul_b2(m1)) | ((m0 ^ m2) << 2)
}

#[inline(always)]
pub const fn gf16_sq(x: u8) -> u8 {
    let a = x & 3;
    let b = (x >> 2) & 3;
    let a2 = gf4_sq(a);
    let b2 = gf4_sq(b);
    (a2 ^ gf4_mul_b2(b2)) | (b2 << 2)
}

#[inline(always)]
pub const fn gf16_mul_b3(x: u8) -> u8 {
    let x0 = x & 3;
    let x1 = (x >> 2) & 3;
    let lo = gf4_mul_b2(gf4_mul_b2(x1));
    let hi = gf4_mul_b2(x0 ^ x1);
    lo | (hi << 2)
}

#[inline(always)]
pub const fn gf16_inv(x: u8) -> u8 {
    let a = x & 3;
    let b = (x >> 2) & 3;
    let ab = a ^ b;
    let norm = gf4_mul(a, ab) ^ gf4_mul_b2(gf4_sq(b));
    let n_inv = gf4_sq(norm);
    gf4_mul(n_inv, ab) | (gf4_mul(n_inv, b) << 2)
}

#[inline(always)]
pub const fn gf256_mul(a: u8, b: u8) -> u8 {
    let a0 = a & 0xF;
    let a1 = a >> 4;
    let b0 = b & 0xF;
    let b1 = b >> 4;
    let m0 = gf16_mul(a0, b0);
    let m1 = gf16_mul(a1, b1);
    let m2 = gf16_mul(a0 ^ a1, b0 ^ b1);
    (m0 ^ gf16_mul_b3(m1)) | ((m0 ^ m2) << 4)
}

#[inline(always)]
pub const fn gf256_sq(x: u8) -> u8 {
    let a = x & 0xF;
    let b = x >> 4;
    let a2 = gf16_sq(a);
    let b2 = gf16_sq(b);
    (a2 ^ gf16_mul_b3(b2)) | (b2 << 4)
}

#[inline(always)]
pub const fn gf256_mul_b4(x: u8) -> u8 {
    swar_b4_64(x as u64) as u8
}

#[inline(always)]
pub const fn gf256_inv(x: u8) -> u8 {
    let a = x & 0xF;
    let b = x >> 4;
    let ab = a ^ b;
    let norm = gf16_mul(a, ab) ^ gf16_mul_b3(gf16_sq(b));
    let n_inv = gf16_inv(norm);
    gf16_mul(n_inv, ab) | (gf16_mul(n_inv, b) << 4)
}

/// Constant-time 8-lane parallel `GF(256)` multiplication inside a single `u64` (~120 ops, 0 LUTs, 0 branches).
#[inline(never)]
pub fn gf256_mul_8x_u64(a: u64, b: u64) -> u64 {
    let a0 = a & M_LO4_64;
    let a1 = (a >> 4) & M_LO4_64;
    let b0 = b & M_LO4_64;
    let b1 = (b >> 4) & M_LO4_64;
    let m01 = gf16_mul_lanes_u64(a, b);
    let m2 = gf16_mul_lanes_u64(a0 ^ a1, b0 ^ b1);
    let m0 = m01 & M_LO4_64;
    let m1 = (m01 >> 4) & M_LO4_64;
    (m0 ^ swar_b3_64(m1)) | ((m0 ^ m2) << 4)
}

/// Constant-time 4-lane parallel `GF(2^{16})` multiplication inside a single `u64` (2 calls to `gf256_mul_8x_u64`).
#[inline(never)]
pub fn gf2p16_mul_4x_u64(a: u64, b: u64) -> u64 {
    let a0 = a & M_LO8_64;
    let a1 = (a >> 8) & M_LO8_64;
    let b0 = b & M_LO8_64;
    let b1 = (b >> 8) & M_LO8_64;
    let m01 = gf256_mul_8x_u64(a, b);
    let m2 = gf256_mul_8x_u64(a0 ^ a1, b0 ^ b1);
    let m0 = m01 & M_LO8_64;
    let m1 = (m01 >> 8) & M_LO8_64;
    (m0 ^ swar_b4_64(m1)) | ((m0 ^ m2) << 8)
}

/// Constant-time 2-lane parallel `GF(2^{32})` multiplication inside a single `u64` (2 calls to `gf2p16_mul_4x_u64`).
#[inline(never)]
pub fn gf2p32_mul_2x_u64(a: u64, b: u64) -> u64 {
    let a0 = a & M_LO16_64;
    let a1 = (a >> 16) & M_LO16_64;
    let b0 = b & M_LO16_64;
    let b1 = (b >> 16) & M_LO16_64;
    let m01 = gf2p16_mul_4x_u64(a, b);
    let m2 = gf2p16_mul_4x_u64(a0 ^ a1, b0 ^ b1);
    let m0 = m01 & M_LO16_64;
    let m1 = (m01 >> 16) & M_LO16_64;
    (m0 ^ swar_b5_64(m1)) | ((m0 ^ m2) << 16)
}

/// Pre-packed `GF(2^{32})` scalar: stores `(a as u64) | ((a as u64) << 32)` for 2-lane `gf2p32_mul_2x_u64`!
#[inline(always)]
pub fn pack_u32_to_27x4(a: u32) -> u128 {
    let a64 = a as u64;
    (a64 | (a64 << 32)) as u128
}

#[inline(always)]
pub fn gf2p16_mul(a: u16, b: u16) -> u16 {
    gf2p16_mul_4x_u64(a as u64, b as u64) as u16
}

#[inline(always)]
pub const fn gf2p16_sq(x: u16) -> u16 {
    let a = (x & 0xFF) as u8;
    let b = (x >> 8) as u8;
    let a2 = gf256_sq(a);
    let b2 = gf256_sq(b);
    ((a2 ^ gf256_mul_b4(b2)) as u16) | ((b2 as u16) << 8)
}

#[inline(always)]
pub const fn gf2p16_mul_b5(x: u16) -> u16 {
    swar_b5_64(x as u64) as u16
}

#[inline(always)]
pub fn gf2p16_inv(x: u16) -> u16 {
    let a = (x & 0xFF) as u8;
    let b = (x >> 8) as u8;
    let ab = a ^ b;
    let norm = gf256_mul(a, ab) ^ gf256_mul_b4(gf256_sq(b));
    let n_inv = gf256_inv(norm);
    (gf256_mul(n_inv, ab) as u16) | ((gf256_mul(n_inv, b) as u16) << 8)
}

/// Fast native-`u64` `GF(2^{32})` multiplication via 2-lane SWAR (`gf2p32_mul_2x_u64`).
#[inline(always)]
pub fn gf2p32_mul_prepacked(pa: u128, b: u32) -> u32 {
    gf2p32_mul_2x_u64((pa as u32) as u64, b as u64) as u32
}

#[inline(always)]
pub fn gf2p32_mul(a: u32, b: u32) -> u32 {
    gf2p32_mul_2x_u64(a as u64, b as u64) as u32
}

#[inline]
pub const fn gf2p32_sq(x: u32) -> u32 {
    let a = (x & 0xFFFF) as u16;
    let b = (x >> 16) as u16;
    let a2 = gf2p16_sq(a);
    let b2 = gf2p16_sq(b);
    ((a2 ^ gf2p16_mul_b5(b2)) as u32) | ((b2 as u32) << 16)
}

#[inline]
pub const fn gf2p32_mul_b6(x: u32) -> u32 {
    swar_b6_64(x as u64) as u32
}

#[inline]
pub fn gf2p32_inv(x: u32) -> u32 {
    let a = (x & 0xFFFF) as u16;
    let b = (x >> 16) as u16;
    let ab = a ^ b;
    let norm = gf2p16_mul(a, ab) ^ gf2p16_mul_b5(gf2p16_sq(b));
    let n_inv = gf2p16_inv(norm);
    (gf2p16_mul(n_inv, ab) as u32) | ((gf2p16_mul(n_inv, b) as u32) << 16)
}

#[inline]
pub fn gf2p64_mul(a: u64, b: u64) -> u64 {
    let m01 = gf2p32_mul_2x_u64(a, b);
    let m0 = m01 as u32;
    let m1 = (m01 >> 32) as u32;
    let a01 = ((a as u32) ^ ((a >> 32) as u32)) as u64;
    let b01 = ((b as u32) ^ ((b >> 32) as u32)) as u64;
    let m2 = gf2p32_mul_2x_u64(a01, b01) as u32;
    ((m0 ^ gf2p32_mul_b6(m1)) as u64) | (((m0 ^ m2) as u64) << 32)
}

#[inline]
pub const fn gf2p64_sq(x: u64) -> u64 {
    let a = x as u32;
    let b = (x >> 32) as u32;
    let a2 = gf2p32_sq(a);
    let b2 = gf2p32_sq(b);
    ((a2 ^ gf2p32_mul_b6(b2)) as u64) | ((b2 as u64) << 32)
}

/// Pure native-`u64` SWAR `mul_b7` in `GF(2^{64})` (2 parallel `swar_b6_64` calls, zero `u128`!).
#[inline(never)]
pub const fn gf2p64_mul_b7(x: u64) -> u64 {
    let x0 = x as u32 as u64;
    let x1 = x >> 32;
    let t = swar_b6_64(x1 | ((x0 ^ x1) << 32));
    let lo = swar_b6_64(t & 0xFFFF_FFFF);
    lo | (t & 0xFFFF_FFFF_0000_0000)
}

#[inline]
pub fn gf2p64_inv(x: u64) -> u64 {
    let a = x as u32;
    let b = (x >> 32) as u32;
    let ab = a ^ b;
    let norm = gf2p32_mul(a, ab) ^ gf2p32_mul_b6(gf2p32_sq(b));
    let n_inv = gf2p32_inv(norm);
    (gf2p32_mul(n_inv, ab) as u64) | ((gf2p32_mul(n_inv, b) as u64) << 32)
}

/// Constant-time Pure Cantor `F_7 = GF(2^{128})` multiplication via 256-bit AVX2 SWAR!
/// Packs all 27 `GF(2^{16})` Karatsuba sub-products into ONE `gf2p16_mul_16x_pair` call
/// (8 `gf4_mul_128x` calls total — ZERO LUTs, ZERO branches, ZERO `unsafe`, ~15x faster!).
#[inline(never)]
pub fn gf2p128_mul(a: u128, b: u128) -> u128 {
    let a0 = a as u64;
    let a1 = (a >> 64) as u64;
    let a2 = a0 ^ a1;
    let b0 = b as u64;
    let b1 = (b >> 64) as u64;
    let b2 = b0 ^ b1;

    let a0_mid = ((a0 as u32) ^ ((a0 >> 32) as u32)) as u64;
    let a1_mid = ((a1 as u32) ^ ((a1 >> 32) as u32)) as u64;
    let a2_mid = a0_mid ^ a1_mid;
    let b0_mid = ((b0 as u32) ^ ((b0 >> 32) as u32)) as u64;
    let b1_mid = ((b1 as u32) ^ ((b1 >> 32) as u32)) as u64;
    let b2_mid = b0_mid ^ b1_mid;

    let a_a: U64x4 = [a0, a1, a2, a0_mid | (a1_mid << 32)];
    let b_a: U64x4 = [b0, b1, b2, b0_mid | (b1_mid << 32)];

    let sa = vxor(vand_c(a_a, M_LO16_64), vand_c(vshr(a_a, 16), M_LO16_64));
    let sb = vxor(vand_c(b_a, M_LO16_64), vand_c(vshr(b_a, 16), M_LO16_64));

    let a2_lo = a2_mid & 0xFFFF;
    let a2_hi = a2_mid >> 16;
    let b2_lo = b2_mid & 0xFFFF;
    let b2_hi = b2_mid >> 16;

    let a_b: U64x4 = [
        sa[0] | (a2_lo << 16),
        sa[1] | (a2_hi << 16),
        sa[2] | ((a2_lo ^ a2_hi) << 16),
        sa[3],
    ];
    let b_b: U64x4 = [
        sb[0] | (b2_lo << 16),
        sb[1] | (b2_hi << 16),
        sb[2] | ((b2_lo ^ b2_hi) << 16),
        sb[3],
    ];

    let (p_a, p_b) = gf2p16_mul_16x_pair(a_a, b_a, a_b, b_b);

    // Recombine all 8 GF(2^32) products in `p_a` in parallel!
    let lo_a = vand_c(p_a, M_LO16_64);
    let hi_a = vand_c(vshr(p_a, 16), M_LO16_64);
    let m2_a = vand_c(p_b, M_LO16_64);
    let q_a = vor(vxor(lo_a, swar_b5_x4(hi_a)), vshl(vxor(lo_a, m2_a), 16));

    // Recombine the 9th GF(2^32) product (`a2_mid * b2_mid`) from odd 16-bit slots of `p_b[0..3]`
    let r2_0 = ((p_b[0] >> 16) & 0xFFFF) as u16;
    let r2_1 = ((p_b[1] >> 16) & 0xFFFF) as u16;
    let r2_2 = ((p_b[2] >> 16) & 0xFFFF) as u16;
    let q2 = ((r2_0 ^ gf2p16_mul_b5(r2_1)) as u32) | (((r2_0 ^ r2_2) as u32) << 16);

    let combine64 = |p: u64, m2_32: u32| -> u64 {
        let lo = p as u32;
        let hi = (p >> 32) as u32;
        ((lo ^ gf2p32_mul_b6(hi)) as u64) | (((lo ^ m2_32) as u64) << 32)
    };
    let m0 = combine64(q_a[0], q_a[3] as u32);
    let m1 = combine64(q_a[1], (q_a[3] >> 32) as u32);
    let m2 = combine64(q_a[2], q2);
    ((m0 ^ gf2p64_mul_b7(m1)) as u128) | (((m0 ^ m2) as u128) << 64)
}

#[inline]
pub const fn gf2p128_sq(x: u128) -> u128 {
    let a = x as u64;
    let b = (x >> 64) as u64;
    let a2 = gf2p64_sq(a);
    let b2 = gf2p64_sq(b);
    ((a2 ^ gf2p64_mul_b7(b2)) as u128) | ((b2 as u128) << 64)
}

/// Multiply by `beta_8 = 2^{127}` in `F_7 = GF(2^{128})` using pure-`u64` `gf2p64_mul_b7`!
#[inline(never)]
pub const fn gf2p128_mul_b8(x: u128) -> u128 {
    let x0 = x as u64;
    let x1 = (x >> 64) as u64;
    let lo = gf2p64_mul_b7(gf2p64_mul_b7(x1));
    let hi = gf2p64_mul_b7(x0 ^ x1);
    (lo as u128) | ((hi as u128) << 64)
}

/// Constant-time zero-safe inversion in `F_7 = GF(2^{128})` (`inv(0) == 0`).
#[inline(never)]
pub fn gf2p128_inv(x: u128) -> u128 {
    let a = x as u64;
    let b = (x >> 64) as u64;
    let ab = a ^ b;
    let norm = gf2p64_mul(a, ab) ^ gf2p64_mul_b7(gf2p64_sq(b));
    let n_inv = gf2p64_inv(norm);
    (gf2p64_mul(n_inv, ab) as u128) | ((gf2p64_mul(n_inv, b) as u128) << 64)
}

/// Exact subfield scaling `s * x` where `s in F_5 = GF(2^{32}) subset F_7 = GF(2^{128})`.
/// Uses 256-bit AVX2 `gf2p32_mul_8x` (1 single call for all 4 `u32` limbs, 100% constant-time!).
#[inline]
pub fn gf2p128_scale_f5_prepacked(ps: u128, x: u128) -> u128 {
    let s2 = ps as u64;
    let r = gf2p32_mul_8x([x as u64, (x >> 64) as u64, 0, 0], [s2, s2, 0, 0]);
    (r[0] as u128) | ((r[1] as u128) << 64)
}

/// Fast 2-element subfield scaling `(s0*x0, s1*x1)` in ONE `gf2p32_mul_8x` call!
#[inline(always)]
pub fn gf2p128_scale_f5_x2(s0: u32, x0: u128, s1: u32, x1: u128) -> (u128, u128) {
    let p0 = (s0 as u64) | ((s0 as u64) << 32);
    let p1 = (s1 as u64) | ((s1 as u64) << 32);
    let r = gf2p32_mul_8x(
        [x0 as u64, (x0 >> 64) as u64, x1 as u64, (x1 >> 64) as u64],
        [p0, p0, p1, p1],
    );
    (
        (r[0] as u128) | ((r[1] as u128) << 64),
        (r[2] as u128) | ((r[3] as u128) << 64),
    )
}

/// Fast 4-element subfield scaling `(s_k * x_k)` for 4 independent `(s_k, x_k)` pairs in ONE `gf2p32_mul_16x_pair` call!
#[inline(always)]
pub fn gf2p128_scale_f5_x4(s: [u32; 4], x: [u128; 4]) -> [u128; 4] {
    let p0 = (s[0] as u64) | ((s[0] as u64) << 32);
    let p1 = (s[1] as u64) | ((s[1] as u64) << 32);
    let p2 = (s[2] as u64) | ((s[2] as u64) << 32);
    let p3 = (s[3] as u64) | ((s[3] as u64) << 32);
    let (r0, r1) = gf2p32_mul_16x_pair(
        [x[0] as u64, (x[0] >> 64) as u64, x[1] as u64, (x[1] >> 64) as u64],
        [p0, p0, p1, p1],
        [x[2] as u64, (x[2] >> 64) as u64, x[3] as u64, (x[3] >> 64) as u64],
        [p2, p2, p3, p3],
    );
    [
        (r0[0] as u128) | ((r0[1] as u128) << 64),
        (r0[2] as u128) | ((r0[3] as u128) << 64),
        (r1[0] as u128) | ((r1[1] as u128) << 64),
        (r1[2] as u128) | ((r1[3] as u128) << 64),
    ]
}

#[inline(always)]
pub fn gf2p128_scale_f5(s: u32, x: u128) -> u128 {
    gf2p128_scale_f5_prepacked(pack_u32_to_27x4(s), x)
}

// ============================================================================
// 2b. Constant-Time 64-Way Bit-Sliced `F_5 = GF(2^{32})` Public-Twiddle Scaler
//     40x+ faster Cantor Additive NTT in 100% Safe Rust (0 secret branches, 0 LUTs!).
// ============================================================================

/// Unrolled 5-stage Hacker's Delight 32x32 bit-matrix transpose (constant-time involution, ZERO variable shifts!).
#[inline(always)]
pub fn transpose_32x32(a: &mut [u32; 32]) {
    macro_rules! stage {
        ($j:expr, $m:expr) => {
            let mut k = 0usize;
            while k < 32 {
                for off in 0..$j {
                    let i = k + off;
                    let t = ((a[i] >> $j) ^ a[i + $j]) & $m;
                    a[i + $j] ^= t;
                    a[i] ^= t << $j;
                }
                k += $j << 1;
            }
        };
    }
    stage!(16, 0x0000_FFFFu32);
    stage!(8, 0x00FF_00FFu32);
    stage!(4, 0x0F0F_0F0Fu32);
    stage!(2, 0x3333_3333u32);
    stage!(1, 0x5555_5555u32);
}

/// 8-way parallel 32x32 bit-matrix transpose (`[u32; 8]` fits in AVX2 `ymm` registers without spilling).
#[inline(always)]
pub fn transpose_32x32_x8(a: &mut [[u32; 8]; 32]) {
    let mut j = 16usize;
    let mut m = 0x0000_FFFFu32;
    while j != 0 {
        let mut k = 0usize;
        while k < 32 {
            let ak = a[k];
            let akj = a[k + j];
            for lane in 0..8 {
                let t = ((ak[lane] >> j) ^ akj[lane]) & m;
                a[k + j][lane] = akj[lane] ^ t;
                a[k][lane] = ak[lane] ^ (t << j);
            }
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Precomputed `32x32` `F_2`-linear multiplication matrix for a 100% PUBLIC domain twiddle `w in GF(2^{32})`.
/// Stored row-major (`rows[r]` bit `c` = `M[r, c]`) for branchless 4-bit Four-Russians AVX2 `mul_xor_256`!
#[derive(Clone, Copy)]
pub struct F5PublicMatrix {
    pub rows: [u32; 32],
}

impl F5PublicMatrix {
    pub const ZERO: Self = Self { rows: [0u32; 32] };

    #[inline]
    pub fn new(w: u32) -> Self {
        let w2 = (w as u64) | ((w as u64) << 32);
        let wv = [w2; 4];
        let mut cols = [0u32; 32];
        // Compute all 32 columns `w * (1 << c)` in just 4 AVX2 `gf2p32_mul_8x` calls!
        for blk in 0..4usize {
            let base = blk * 8;
            let basis: U64x4 = [
                (1u64 << base) | ((1u64 << (base + 1)) << 32),
                (1u64 << (base + 2)) | ((1u64 << (base + 3)) << 32),
                (1u64 << (base + 4)) | ((1u64 << (base + 5)) << 32),
                (1u64 << (base + 6)) | ((1u64 << (base + 7)) << 32),
            ];
            let r = gf2p32_mul_8x(wv, basis);
            cols[base] = r[0] as u32;
            cols[base + 1] = (r[0] >> 32) as u32;
            cols[base + 2] = r[1] as u32;
            cols[base + 3] = (r[1] >> 32) as u32;
            cols[base + 4] = r[2] as u32;
            cols[base + 5] = (r[2] >> 32) as u32;
            cols[base + 6] = r[3] as u32;
            cols[base + 7] = (r[3] >> 32) as u32;
        }
        // Transpose 32x32 bit matrix in-place -> row-major `rows[r]`!
        transpose_32x32(&mut cols);
        Self { rows: cols }
    }

    /// Branchless 4-bit Four-Russians multiply of 256 `u32` elements (`64` `u128`s in `in_bp`)
    /// by PUBLIC `w`, XORing into `out_bp`. Fastest 2-group (`1 KiB` L1-hot) 4-pass kernel!
    #[inline]
    pub fn mul_xor_256(&self, in_bp: &[[u64; 4]; 32], out_bp: &mut [[u64; 4]; 32]) {
        for pair in 0..4usize {
            let sh0 = pair * 8;
            let sh1 = sh0 + 4;
            let p0 = in_bp[sh0];
            let p1 = in_bp[sh0 + 1];
            let p2 = in_bp[sh0 + 2];
            let p3 = in_bp[sh0 + 3];
            let p01 = vxor(p0, p1);
            let p20 = vxor(p2, p0);
            let p21 = vxor(p2, p1);
            let p201 = vxor(p2, p01);
            let t0: [[u64; 4]; 16] = [
                [0u64; 4], p0, p1, p01, p2, p20, p21, p201,
                p3, vxor(p3, p0), vxor(p3, p1), vxor(p3, p01),
                vxor(p3, p2), vxor(p3, p20), vxor(p3, p21), vxor(p3, p201),
            ];
            let q0 = in_bp[sh1];
            let q1 = in_bp[sh1 + 1];
            let q2 = in_bp[sh1 + 2];
            let q3 = in_bp[sh1 + 3];
            let q01 = vxor(q0, q1);
            let q20 = vxor(q2, q0);
            let q21 = vxor(q2, q1);
            let q201 = vxor(q2, q01);
            let t1: [[u64; 4]; 16] = [
                [0u64; 4], q0, q1, q01, q2, q20, q21, q201,
                q3, vxor(q3, q0), vxor(q3, q1), vxor(q3, q01),
                vxor(q3, q2), vxor(q3, q20), vxor(q3, q21), vxor(q3, q201),
            ];
            for r in 0..32usize {
                let row = self.rows[r];
                let a = t0[((row >> sh0) & 0xF) as usize];
                let b = t1[((row >> sh1) & 0xF) as usize];
                let o = &mut out_bp[r];
                o[0] ^= a[0] ^ b[0];
                o[1] ^= a[1] ^ b[1];
                o[2] ^= a[2] ^ b[2];
                o[3] ^= a[3] ^ b[3];
            }
        }
    }

    /// Transpose 64 `u128` elements (= 256 `u32` limbs) into 32 bitplanes of `[u64; 4]` using 8-way AVX2 transpose!
    /// Uses strictly CONSTANT shifts (`0, 32, 64, 96`) so LLVM emits zero variable-shift `shrdq/cmov` sequences!
    #[inline]
    pub fn transpose_64_u128_to_bp(src: &[u128; 64], bp: &mut [[u64; 4]; 32]) {
        let mut blk = [[0u32; 8]; 32];
        for i in 0..8usize {
            let x0 = src[i];
            let x1 = src[8 + i];
            let x2 = src[16 + i];
            let x3 = src[24 + i];
            let x4 = src[32 + i];
            let x5 = src[40 + i];
            let x6 = src[48 + i];
            let x7 = src[56 + i];
            let r = i << 2;
            blk[r] = [
                x0 as u32, x1 as u32, x2 as u32, x3 as u32,
                x4 as u32, x5 as u32, x6 as u32, x7 as u32,
            ];
            blk[r + 1] = [
                (x0 >> 32) as u32, (x1 >> 32) as u32, (x2 >> 32) as u32, (x3 >> 32) as u32,
                (x4 >> 32) as u32, (x5 >> 32) as u32, (x6 >> 32) as u32, (x7 >> 32) as u32,
            ];
            blk[r + 2] = [
                (x0 >> 64) as u32, (x1 >> 64) as u32, (x2 >> 64) as u32, (x3 >> 64) as u32,
                (x4 >> 64) as u32, (x5 >> 64) as u32, (x6 >> 64) as u32, (x7 >> 64) as u32,
            ];
            blk[r + 3] = [
                (x0 >> 96) as u32, (x1 >> 96) as u32, (x2 >> 96) as u32, (x3 >> 96) as u32,
                (x4 >> 96) as u32, (x5 >> 96) as u32, (x6 >> 96) as u32, (x7 >> 96) as u32,
            ];
        }
        transpose_32x32_x8(&mut blk);
        for r in 0..32usize {
            let row = blk[r];
            bp[r][0] = (row[0] as u64) | ((row[1] as u64) << 32);
            bp[r][1] = (row[2] as u64) | ((row[3] as u64) << 32);
            bp[r][2] = (row[4] as u64) | ((row[5] as u64) << 32);
            bp[r][3] = (row[6] as u64) | ((row[7] as u64) << 32);
        }
    }

    /// Untranspose 32 bitplanes of `[u64; 4]` back into 64 `u128` elements using 8-way AVX2 transpose!
    #[inline]
    pub fn untranspose_bp_to_64_u128(bp: &[[u64; 4]; 32], dst: &mut [u128]) {
        debug_assert!(dst.len() >= 64);
        let mut blk: [[u32; 8]; 32] = core::array::from_fn(|r| {
            let p = bp[r];
            [
                p[0] as u32, (p[0] >> 32) as u32,
                p[1] as u32, (p[1] >> 32) as u32,
                p[2] as u32, (p[2] >> 32) as u32,
                p[3] as u32, (p[3] >> 32) as u32,
            ]
        });
        transpose_32x32_x8(&mut blk);
        for g in 0..4usize {
            let base = g * 16;
            let l0 = 2 * g;
            let l1 = l0 + 1;
            for i in 0..8usize {
                dst[base + i] = (blk[4 * i][l0] as u128)
                    | ((blk[4 * i + 1][l0] as u128) << 32)
                    | ((blk[4 * i + 2][l0] as u128) << 64)
                    | ((blk[4 * i + 3][l0] as u128) << 96);
                dst[base + 8 + i] = (blk[4 * i][l1] as u128)
                    | ((blk[4 * i + 1][l1] as u128) << 32)
                    | ((blk[4 * i + 2][l1] as u128) << 64)
                    | ((blk[4 * i + 3][l1] as u128) << 96);
            }
        }
    }

    /// XOR untransposed 32 bitplanes of `[u64; 4]` into 64 `u128` elements using 8-way AVX2 transpose!
    #[inline]
    pub fn untranspose_bp_xor_64_u128(bp: &[[u64; 4]; 32], dst: &mut [u128]) {
        debug_assert!(dst.len() >= 64);
        let mut blk: [[u32; 8]; 32] = core::array::from_fn(|r| {
            let p = bp[r];
            [
                p[0] as u32, (p[0] >> 32) as u32,
                p[1] as u32, (p[1] >> 32) as u32,
                p[2] as u32, (p[2] >> 32) as u32,
                p[3] as u32, (p[3] >> 32) as u32,
            ]
        });
        transpose_32x32_x8(&mut blk);
        for g in 0..4usize {
            let base = g * 16;
            let l0 = 2 * g;
            let l1 = l0 + 1;
            for i in 0..8usize {
                dst[base + i] ^= (blk[4 * i][l0] as u128)
                    | ((blk[4 * i + 1][l0] as u128) << 32)
                    | ((blk[4 * i + 2][l0] as u128) << 64)
                    | ((blk[4 * i + 3][l0] as u128) << 96);
                dst[base + 8 + i] ^= (blk[4 * i][l1] as u128)
                    | ((blk[4 * i + 1][l1] as u128) << 32)
                    | ((blk[4 * i + 2][l1] as u128) << 64)
                    | ((blk[4 * i + 3][l1] as u128) << 96);
            }
        }
    }

    /// Multiply 64 `u32` elements (in `in_bp[0..32]`, 64 bits/plane) by public `w` via 4-bit Four-Russians.
    #[inline(always)]
    pub fn mul_xor_64(&self, in_bp: &[u64; 32], out_bp: &mut [u64; 32]) {
        let mut tbl = [[0u64; 16]; 8];
        for g in 0..8usize {
            let p0 = in_bp[4 * g];
            let p1 = in_bp[4 * g + 1];
            let p2 = in_bp[4 * g + 2];
            let p3 = in_bp[4 * g + 3];
            let t = &mut tbl[g];
            t[1] = p0;
            t[2] = p1;
            t[3] = p0 ^ p1;
            t[4] = p2;
            t[5] = p2 ^ p0;
            t[6] = p2 ^ p1;
            t[7] = p2 ^ t[3];
            t[8] = p3;
            t[9] = p3 ^ p0;
            t[10] = p3 ^ p1;
            t[11] = p3 ^ t[3];
            t[12] = p3 ^ p2;
            t[13] = p3 ^ t[5];
            t[14] = p3 ^ t[6];
            t[15] = p3 ^ t[7];
        }
        for r in 0..32usize {
            let row = self.rows[r];
            out_bp[r] ^= tbl[0][(row & 0xF) as usize]
                ^ tbl[1][((row >> 4) & 0xF) as usize]
                ^ tbl[2][((row >> 8) & 0xF) as usize]
                ^ tbl[3][((row >> 12) & 0xF) as usize]
                ^ tbl[4][((row >> 16) & 0xF) as usize]
                ^ tbl[5][((row >> 20) & 0xF) as usize]
                ^ tbl[6][((row >> 24) & 0xF) as usize]
                ^ tbl[7][((row >> 28) & 0xF) as usize];
        }
    }

    /// Multiply 32 `u32` elements (in `in_bp[0..32]`, 32 bits/plane) by public `w` via 4-bit Four-Russians.
    #[inline(always)]
    pub fn mul_xor_32(&self, in_bp: &[u32; 32], out_bp: &mut [u32; 32]) {
        let mut tbl = [[0u32; 16]; 8];
        for g in 0..8usize {
            let p0 = in_bp[4 * g];
            let p1 = in_bp[4 * g + 1];
            let p2 = in_bp[4 * g + 2];
            let p3 = in_bp[4 * g + 3];
            let t = &mut tbl[g];
            t[1] = p0;
            t[2] = p1;
            t[3] = p0 ^ p1;
            t[4] = p2;
            t[5] = p2 ^ p0;
            t[6] = p2 ^ p1;
            t[7] = p2 ^ t[3];
            t[8] = p3;
            t[9] = p3 ^ p0;
            t[10] = p3 ^ p1;
            t[11] = p3 ^ t[3];
            t[12] = p3 ^ p2;
            t[13] = p3 ^ t[5];
            t[14] = p3 ^ t[6];
            t[15] = p3 ^ t[7];
        }
        for r in 0..32usize {
            let row = self.rows[r];
            out_bp[r] ^= tbl[0][(row & 0xF) as usize]
                ^ tbl[1][((row >> 4) & 0xF) as usize]
                ^ tbl[2][((row >> 8) & 0xF) as usize]
                ^ tbl[3][((row >> 12) & 0xF) as usize]
                ^ tbl[4][((row >> 16) & 0xF) as usize]
                ^ tbl[5][((row >> 20) & 0xF) as usize]
                ^ tbl[6][((row >> 24) & 0xF) as usize]
                ^ tbl[7][((row >> 28) & 0xF) as usize];
        }
    }

    /// XOR another `F5PublicMatrix` into `self` (`mat(a ^ b) == mat(a) ^ mat(b)` by `F_2`-linearity!).
    #[inline(always)]
    pub fn xor_assign(&mut self, rhs: &Self) {
        for r in 0..32 {
            self.rows[r] ^= rhs.rows[r];
        }
    }

    /// Multiply a chunk of 8 `u128` elements (= 32 `u32` limbs) by public `w`, XORing into `dst[0..8]`.
    #[inline]
    pub fn scale_xor_8_u128(&self, src: &[u128; 8], dst: &mut [u128; 8]) {
        let mut lo = [0u32; 32];
        for i in 0..8 {
            let x = src[i];
            lo[4 * i] = x as u32;
            lo[4 * i + 1] = (x >> 32) as u32;
            lo[4 * i + 2] = (x >> 64) as u32;
            lo[4 * i + 3] = (x >> 96) as u32;
        }
        transpose_32x32(&mut lo);
        let mut out_bp = [0u32; 32];
        self.mul_xor_32(&lo, &mut out_bp);
        transpose_32x32(&mut out_bp);
        for i in 0..8 {
            dst[i] ^= (out_bp[4 * i] as u128)
                | ((out_bp[4 * i + 1] as u128) << 32)
                | ((out_bp[4 * i + 2] as u128) << 64)
                | ((out_bp[4 * i + 3] as u128) << 96);
        }
    }

    /// Multiply a chunk of 16 `u128` elements (= 64 `u32` limbs) by public `w`, XORing into `dst[0..16]`.
    #[inline]
    pub fn scale_xor_16_u128(&self, src: &[u128; 16], dst: &mut [u128; 16]) {
        let mut lo = [0u32; 32];
        let mut hi = [0u32; 32];
        for i in 0..8 {
            let x = src[i];
            lo[4 * i] = x as u32;
            lo[4 * i + 1] = (x >> 32) as u32;
            lo[4 * i + 2] = (x >> 64) as u32;
            lo[4 * i + 3] = (x >> 96) as u32;
            let y = src[8 + i];
            hi[4 * i] = y as u32;
            hi[4 * i + 1] = (y >> 32) as u32;
            hi[4 * i + 2] = (y >> 64) as u32;
            hi[4 * i + 3] = (y >> 96) as u32;
        }
        transpose_32x32(&mut lo);
        transpose_32x32(&mut hi);
        let mut in_bp = [0u64; 32];
        for r in 0..32 {
            in_bp[r] = (lo[r] as u64) | ((hi[r] as u64) << 32);
        }
        let mut out_bp = [0u64; 32];
        self.mul_xor_64(&in_bp, &mut out_bp);
        for r in 0..32 {
            lo[r] = out_bp[r] as u32;
            hi[r] = (out_bp[r] >> 32) as u32;
        }
        transpose_32x32(&mut lo);
        transpose_32x32(&mut hi);
        for i in 0..8 {
            dst[i] ^= (lo[4 * i] as u128)
                | ((lo[4 * i + 1] as u128) << 32)
                | ((lo[4 * i + 2] as u128) << 64)
                | ((lo[4 * i + 3] as u128) << 96);
            dst[8 + i] ^= (hi[4 * i] as u128)
                | ((hi[4 * i + 1] as u128) << 32)
                | ((hi[4 * i + 2] as u128) << 64)
                | ((hi[4 * i + 3] as u128) << 96);
        }
    }

    /// Multiply `64` `u32` words by public `w` in-place via bit-slicing (used for `F8`/`F9` slices!).
    #[inline]
    pub fn scale_64_u32_inplace(&self, words: &mut [u32; 64]) {
        let mut lo = [0u32; 32];
        let mut hi = [0u32; 32];
        lo.copy_from_slice(&words[0..32]);
        hi.copy_from_slice(&words[32..64]);
        transpose_32x32(&mut lo);
        transpose_32x32(&mut hi);
        let mut in_bp = [0u64; 32];
        for r in 0..32 {
            in_bp[r] = (lo[r] as u64) | ((hi[r] as u64) << 32);
        }
        let mut out_bp = [0u64; 32];
        self.mul_xor_64(&in_bp, &mut out_bp);
        for r in 0..32 {
            lo[r] = out_bp[r] as u32;
            hi[r] = (out_bp[r] >> 32) as u32;
        }
        transpose_32x32(&mut lo);
        transpose_32x32(&mut hi);
        words[0..32].copy_from_slice(&lo);
        words[32..64].copy_from_slice(&hi);
    }
}

/// Apply `F5PublicMatrix` XOR-scaling across any slice of `CantorExt` elements (`u128`, `F8`, `F9`)
/// using 256-bit AVX2 Four-Russians (`64` `u128` limbs = `64 u128` / `32 F8` / `16 F9` at once!)
/// with ZERO byte serialization!
pub fn scale_ext_slice_xor<F: CantorExt>(mat: &F5PublicMatrix, src: &[F], dst: &mut [F]) {
    debug_assert_eq!(src.len(), dst.len());
    let limbs = F::U128_LIMBS; // 1 for u128, 2 for F8, 4 for F9
    let elems_per_64 = 64 / limbs; // 64 for u128, 32 for F8, 16 for F9
    let mut src64 = [0u128; 64];
    let mut dst64 = [0u128; 64];
    let mut in_bp = [[0u64; 4]; 32];
    let mut tmp4 = [0u128; 4];
    let mut i = 0usize;
    while i + elems_per_64 <= src.len() {
        for e in 0..elems_per_64 {
            src[i + e].read_u128_limbs(&mut tmp4);
            for l in 0..limbs {
                src64[e * limbs + l] = tmp4[l];
            }
        }
        F5PublicMatrix::transpose_64_u128_to_bp(&src64, &mut in_bp);
        let mut out_bp = [[0u64; 4]; 32];
        mat.mul_xor_256(&in_bp, &mut out_bp);
        F5PublicMatrix::untranspose_bp_to_64_u128(&out_bp, &mut dst64);
        for e in 0..elems_per_64 {
            for l in 0..limbs {
                tmp4[l] = dst64[e * limbs + l];
            }
            dst[i + e].xor_u128_limbs(&tmp4);
        }
        i += elems_per_64;
    }
    if i < src.len() {
        let rem = src.len() - i;
        src64 = [0u128; 64];
        for e in 0..rem {
            src[i + e].read_u128_limbs(&mut tmp4);
            for l in 0..limbs {
                src64[e * limbs + l] = tmp4[l];
            }
        }
        F5PublicMatrix::transpose_64_u128_to_bp(&src64, &mut in_bp);
        let mut out_bp = [[0u64; 4]; 32];
        mat.mul_xor_256(&in_bp, &mut out_bp);
        F5PublicMatrix::untranspose_bp_to_64_u128(&out_bp, &mut dst64);
        for e in 0..rem {
            for l in 0..limbs {
                tmp4[l] = dst64[e * limbs + l];
            }
            dst[i + e].xor_u128_limbs(&tmp4);
        }
    }
}

/// Precomputed `128x128` `F_2`-linear multiplication matrix for a 100% PUBLIC `F_7 = GF(2^{128})` scalar
/// (e.g., Fiat-Shamir folding challenge `alpha_t` or `tau_round0[t]`).
/// Stored row-major (`rows[r]` bit `c` = `M[r, c]`, compact `2 KiB` struct) for branchless 256-way
/// 4-bit Four-Russians AVX2 bit-sliced multiplication (~8 ns/mul, 0 LUTs, 0 secret branches!).
#[derive(Clone, Copy)]
pub struct F7PublicMatrix {
    pub rows: [u128; 128],
}

impl F7PublicMatrix {
    pub const ZERO: Self = Self { rows: [0u128; 128] };

    pub fn new(s: u128) -> Self {
        let mut cols = [0u128; 128];
        for c in 0..128 {
            cols[c] = gf2p128_mul(s, 1u128 << c);
        }
        // Transpose 128x128 bit-matrix via 4x4 blocks of 32x32 transpose
        let mut rows = [0u128; 128];
        for br in 0..4usize {
            let r_sh = br * 32;
            for bc in 0..4usize {
                let c_off = bc * 32;
                let mut blk = [0u32; 32];
                for k in 0..32 {
                    blk[k] = (cols[c_off + k] >> r_sh) as u32;
                }
                transpose_32x32(&mut blk);
                for k in 0..32 {
                    rows[r_sh + k] |= (blk[k] as u128) << c_off;
                }
            }
        }
        Self { rows }
    }

    /// Transpose 256 `u128` elements into 128 bitplanes of `[u64; 4]` using 8-way AVX2 transpose!
    #[inline]
    pub fn transpose_256_u128(src: &[u128; 256], bp: &mut [[u64; 4]; 128]) {
        for limb in 0..4usize {
            let sh = limb * 32;
            let mut blk = [[0u32; 8]; 32];
            for lane in 0..8usize {
                let base = lane * 32;
                for k in 0..32 {
                    blk[k][lane] = (src[base + k] >> sh) as u32;
                }
            }
            transpose_32x32_x8(&mut blk);
            for b in 0..32 {
                let row = blk[b];
                bp[sh + b] = [
                    (row[0] as u64) | ((row[1] as u64) << 32),
                    (row[2] as u64) | ((row[3] as u64) << 32),
                    (row[4] as u64) | ((row[5] as u64) << 32),
                    (row[6] as u64) | ((row[7] as u64) << 32),
                ];
            }
        }
    }

    /// Untranspose 128 bitplanes of `[u64; 4]` back into 256 `u128` elements using 8-way AVX2 transpose!
    #[inline]
    pub fn untranspose_256_u128(bp: &[[u64; 4]; 128], out: &mut [u128; 256]) {
        *out = [0u128; 256];
        for limb in 0..4usize {
            let sh = limb * 32;
            let mut blk = [[0u32; 8]; 32];
            for b in 0..32 {
                let p = bp[sh + b];
                blk[b] = [
                    p[0] as u32, (p[0] >> 32) as u32,
                    p[1] as u32, (p[1] >> 32) as u32,
                    p[2] as u32, (p[2] >> 32) as u32,
                    p[3] as u32, (p[3] >> 32) as u32,
                ];
            }
            transpose_32x32_x8(&mut blk);
            for lane in 0..8usize {
                let base = lane * 32;
                for k in 0..32 {
                    out[base + k] |= (blk[k][lane] as u128) << sh;
                }
            }
        }
    }

    /// Multiply 256 bit-sliced `u128`s (`in_bp`) by public scalar `s` and XOR into `out_bp`,
    /// using 8-group (`4 KiB` L1-hot, 4 passes only!) branchless 4-bit Four-Russians.
    #[inline]
    pub fn mul_256_xor(&self, in_bp: &[[u64; 4]; 128], out_bp: &mut [[u64; 4]; 128]) {
        let mut tbl = [[[0u64; 4]; 16]; 8];
        for chunk in 0..4usize {
            let base_bit = chunk * 32;
            for g in 0..8usize {
                let p0 = in_bp[base_bit + 4 * g];
                let p1 = in_bp[base_bit + 4 * g + 1];
                let p2 = in_bp[base_bit + 4 * g + 2];
                let p3 = in_bp[base_bit + 4 * g + 3];
                let t = &mut tbl[g];
                t[1] = p0;
                t[2] = p1;
                t[3] = vxor(p0, p1);
                t[4] = p2;
                t[5] = vxor(p2, p0);
                t[6] = vxor(p2, p1);
                t[7] = vxor(p2, t[3]);
                t[8] = p3;
                t[9] = vxor(p3, p0);
                t[10] = vxor(p3, p1);
                t[11] = vxor(p3, t[3]);
                t[12] = vxor(p3, p2);
                t[13] = vxor(p3, t[5]);
                t[14] = vxor(p3, t[6]);
                t[15] = vxor(p3, t[7]);
            }
            for r in 0..128usize {
                let w = (self.rows[r] >> base_bit) as u32;
                let mut acc = out_bp[r];
                acc = vxor(acc, tbl[0][(w & 0xF) as usize]);
                acc = vxor(acc, tbl[1][((w >> 4) & 0xF) as usize]);
                acc = vxor(acc, tbl[2][((w >> 8) & 0xF) as usize]);
                acc = vxor(acc, tbl[3][((w >> 12) & 0xF) as usize]);
                acc = vxor(acc, tbl[4][((w >> 16) & 0xF) as usize]);
                acc = vxor(acc, tbl[5][((w >> 20) & 0xF) as usize]);
                acc = vxor(acc, tbl[6][((w >> 24) & 0xF) as usize]);
                acc = vxor(acc, tbl[7][((w >> 28) & 0xF) as usize]);
                out_bp[r] = acc;
            }
        }
    }

    /// Multiply 256 bit-sliced `u128`s (`in_bp`) by public scalar `s`, writing into `out_bp`.
    #[inline]
    pub fn mul_256(&self, in_bp: &[[u64; 4]; 128], out_bp: &mut [[u64; 4]; 128]) {
        *out_bp = [[0u64; 4]; 128];
        self.mul_256_xor(in_bp, out_bp);
    }

    /// Transpose 64 `u128` elements into 128 `u64` bitplanes (kept for compatibility).
    #[inline]
    pub fn transpose_64_u128(src: &[u128; 64], bp: &mut [u64; 128]) {
        for limb in 0..4usize {
            let sh = limb * 32;
            let mut lo = [0u32; 32];
            let mut hi = [0u32; 32];
            for k in 0..32 {
                lo[k] = (src[k] >> sh) as u32;
                hi[k] = (src[32 + k] >> sh) as u32;
            }
            transpose_32x32(&mut lo);
            transpose_32x32(&mut hi);
            for b in 0..32 {
                bp[sh + b] = (lo[b] as u64) | ((hi[b] as u64) << 32);
            }
        }
    }

    /// Untranspose 128 `u64` bitplanes back into 64 `u128` elements.
    #[inline]
    pub fn untranspose_64_u128(bp: &[u64; 128], out: &mut [u128; 64]) {
        *out = [0u128; 64];
        for limb in 0..4usize {
            let sh = limb * 32;
            let mut lo = [0u32; 32];
            let mut hi = [0u32; 32];
            for b in 0..32 {
                let w = bp[sh + b];
                lo[b] = w as u32;
                hi[b] = (w >> 32) as u32;
            }
            transpose_32x32(&mut lo);
            transpose_32x32(&mut hi);
            for k in 0..32 {
                out[k] |= (lo[k] as u128) << sh;
                out[32 + k] |= (hi[k] as u128) << sh;
            }
        }
    }

    /// Multiply 64 bit-sliced `u128`s (`in_bp`) by public scalar `s`, writing into `out_bp`.
    #[inline]
    pub fn mul_64(&self, in_bp: &[u64; 128], out_bp: &mut [u64; 128]) {
        *out_bp = [0u64; 128];
        let mut tbl = [[0u64; 16]; 8];
        for chunk in 0..4usize {
            let base_bit = chunk * 32;
            for g in 0..8usize {
                let p0 = in_bp[base_bit + 4 * g];
                let p1 = in_bp[base_bit + 4 * g + 1];
                let p2 = in_bp[base_bit + 4 * g + 2];
                let p3 = in_bp[base_bit + 4 * g + 3];
                let t = &mut tbl[g];
                t[1] = p0;
                t[2] = p1;
                t[3] = p0 ^ p1;
                t[4] = p2;
                t[5] = p2 ^ p0;
                t[6] = p2 ^ p1;
                t[7] = p2 ^ t[3];
                t[8] = p3;
                t[9] = p3 ^ p0;
                t[10] = p3 ^ p1;
                t[11] = p3 ^ t[3];
                t[12] = p3 ^ p2;
                t[13] = p3 ^ t[5];
                t[14] = p3 ^ t[6];
                t[15] = p3 ^ t[7];
            }
            for r in 0..128usize {
                let w = (self.rows[r] >> base_bit) as u32;
                out_bp[r] ^= tbl[0][(w & 0xF) as usize]
                    ^ tbl[1][((w >> 4) & 0xF) as usize]
                    ^ tbl[2][((w >> 8) & 0xF) as usize]
                    ^ tbl[3][((w >> 12) & 0xF) as usize]
                    ^ tbl[4][((w >> 16) & 0xF) as usize]
                    ^ tbl[5][((w >> 20) & 0xF) as usize]
                    ^ tbl[6][((w >> 24) & 0xF) as usize]
                    ^ tbl[7][((w >> 28) & 0xF) as usize];
            }
        }
    }
}

/// Public extension-field scalar (`F in {u128, F8, F9}`) precomputed as `1/2/4` `F7PublicMatrix`
/// tables (`<= 8 KiB` stack RAM) for 256-way AVX2 Four-Russians `dst[j] ^= alpha.scale_f7(src[j])`!
pub struct ExtF7PublicScaler {
    num_limbs: usize,
    is_one: bool,
    mats: [F7PublicMatrix; 4],
}

impl ExtF7PublicScaler {
    pub fn new<F: CantorExt>(alpha: F) -> Self {
        let mut limbs = [0u128; 4];
        alpha.read_u128_limbs(&mut limbs);
        let num_limbs = F::U128_LIMBS;
        let is_one = limbs[0] == 1 && (1..num_limbs).all(|l| limbs[l] == 0);
        let mut mats = [F7PublicMatrix::ZERO; 4];
        if !is_one {
            for l in 0..num_limbs {
                mats[l] = F7PublicMatrix::new(limbs[l]);
            }
        }
        Self { num_limbs, is_one, mats }
    }

    /// Accumulate `alpha * in_bp` directly into `acc_bp[0..num_limbs]` using `mats[0..num_limbs]`.
    #[inline]
    pub fn accum_bp_256_with_mats(
        num_limbs: usize,
        is_one: bool,
        mats: &[F7PublicMatrix],
        in_bp: &[[u64; 4]; 128],
        acc_bp: &mut [[[u64; 4]; 128]],
    ) {
        if is_one {
            let dst = &mut acc_bp[0];
            for r in 0..128usize {
                dst[r] = vxor(dst[r], in_bp[r]);
            }
            return;
        }
        let mut tbl = [[[0u64; 4]; 16]; 8];
        for chunk in 0..4usize {
            let base_bit = chunk * 32;
            for g in 0..8usize {
                let p0 = in_bp[base_bit + 4 * g];
                let p1 = in_bp[base_bit + 4 * g + 1];
                let p2 = in_bp[base_bit + 4 * g + 2];
                let p3 = in_bp[base_bit + 4 * g + 3];
                let t = &mut tbl[g];
                t[1] = p0;
                t[2] = p1;
                t[3] = vxor(p0, p1);
                t[4] = p2;
                t[5] = vxor(p2, p0);
                t[6] = vxor(p2, p1);
                t[7] = vxor(p2, t[3]);
                t[8] = p3;
                t[9] = vxor(p3, p0);
                t[10] = vxor(p3, p1);
                t[11] = vxor(p3, t[3]);
                t[12] = vxor(p3, p2);
                t[13] = vxor(p3, t[5]);
                t[14] = vxor(p3, t[6]);
                t[15] = vxor(p3, t[7]);
            }
            for l in 0..num_limbs {
                let rows = &mats[l].rows;
                let dst = &mut acc_bp[l];
                for r in 0..128usize {
                    let w = (rows[r] >> base_bit) as u32;
                    let mut acc = dst[r];
                    acc = vxor(acc, tbl[0][(w & 0xF) as usize]);
                    acc = vxor(acc, tbl[1][((w >> 4) & 0xF) as usize]);
                    acc = vxor(acc, tbl[2][((w >> 8) & 0xF) as usize]);
                    acc = vxor(acc, tbl[3][((w >> 12) & 0xF) as usize]);
                    acc = vxor(acc, tbl[4][((w >> 16) & 0xF) as usize]);
                    acc = vxor(acc, tbl[5][((w >> 20) & 0xF) as usize]);
                    acc = vxor(acc, tbl[6][((w >> 24) & 0xF) as usize]);
                    acc = vxor(acc, tbl[7][((w >> 28) & 0xF) as usize]);
                    dst[r] = acc;
                }
            }
        }
    }

    /// Accumulate `alpha * in_bp` directly into `acc_bp[0..num_limbs]` in bit-sliced space,
    /// building the 8-group (`4 KiB` L1-hot, 4 passes ONLY!) 4-bit tables ONCE and sharing them
    /// across ALL limbs (`2x` F8 / `4x` F9)!
    #[inline]
    pub fn accum_bp_256(&self, in_bp: &[[u64; 4]; 128], acc_bp: &mut [[[u64; 4]; 128]]) {
        Self::accum_bp_256_with_mats(
            self.num_limbs,
            self.is_one,
            &self.mats[..self.num_limbs],
            in_bp,
            acc_bp,
        );
    }

    /// Scale slice `src` of `u128` elements by `alpha` using `mats` slice, XORing into `dst`.
    pub fn scale_f7_slice_xor_with_mats<F: CantorExt>(
        num_limbs: usize,
        is_one: bool,
        mats: &[F7PublicMatrix],
        src: &[u128],
        dst: &mut [F],
    ) {
        let len = src.len();
        debug_assert_eq!(dst.len(), len);
        if is_one {
            for i in 0..len {
                dst[i].xor_u128_limb(0, src[i]);
            }
            return;
        }
        let mut in_buf = [0u128; 256];
        let mut in_bp = [[0u64; 4]; 128];
        let mut acc_bp = [[[0u64; 4]; 128]; 4];
        let mut limb_out = [0u128; 256];
        let mut off = 0usize;
        while off < len {
            let take = (len - off).min(256);
            in_buf[..take].copy_from_slice(&src[off..off + take]);
            for k in take..256 {
                in_buf[k] = 0;
            }
            F7PublicMatrix::transpose_256_u128(&in_buf, &mut in_bp);
            for l in 0..num_limbs {
                acc_bp[l] = [[0u64; 4]; 128];
            }
            Self::accum_bp_256_with_mats(num_limbs, false, mats, &in_bp, &mut acc_bp[..num_limbs]);
            for l in 0..num_limbs {
                F7PublicMatrix::untranspose_256_u128(&acc_bp[l], &mut limb_out);
                for k in 0..take {
                    dst[off + k].xor_u128_limb(l, limb_out[k]);
                }
            }
            off += take;
        }
    }

    /// Compute `dst[j] = dst[j].add(alpha.scale_f7(src[j]))` for an entire slice `src` & `dst`
    /// using 256-way AVX2 Four-Russians bit-slicing (0 secret branches, 0 LUTs, 0 heap allocs,
    /// shared 4-bit table across all limbs!).
    pub fn scale_f7_slice_xor<F: CantorExt>(&self, src: &[u128], dst: &mut [F]) {
        Self::scale_f7_slice_xor_with_mats(
            self.num_limbs,
            self.is_one,
            &self.mats[..self.num_limbs],
            src,
            dst,
        );
    }
}

/// Flat single-allocation bank of `k` `ExtF7PublicScaler` tables (`k * F::U128_LIMBS * 2 KiB`:
/// `64 KiB` for 16 `F8` scalers, `128 KiB` for 16 `F9` scalers — ZERO nested `Vec` allocations!).
pub struct ExtF7ScalerBank {
    num_limbs: usize,
    is_one: [bool; 16],
    mats: Vec<F7PublicMatrix>,
}

impl ExtF7ScalerBank {
    pub fn empty() -> Self {
        Self { num_limbs: 0, is_one: [false; 16], mats: Vec::new() }
    }

    pub fn from_slice<F: CantorExt>(alphas: &[F]) -> Self {
        assert!(alphas.len() <= 16);
        let num_limbs = F::U128_LIMBS;
        let mut is_one = [false; 16];
        let mut mats = Vec::with_capacity(alphas.len() * num_limbs);
        let mut limbs = [0u128; 4];
        for (idx, &a) in alphas.iter().enumerate() {
            a.read_u128_limbs(&mut limbs);
            let one = limbs[0] == 1 && (1..num_limbs).all(|l| limbs[l] == 0);
            is_one[idx] = one;
            for l in 0..num_limbs {
                mats.push(if one { F7PublicMatrix::ZERO } else { F7PublicMatrix::new(limbs[l]) });
            }
        }
        Self { num_limbs, is_one, mats }
    }

    #[inline]
    pub fn accum_bp_256(&self, idx: usize, in_bp: &[[u64; 4]; 128], acc_bp: &mut [[[u64; 4]; 128]]) {
        let base = idx * self.num_limbs;
        ExtF7PublicScaler::accum_bp_256_with_mats(
            self.num_limbs,
            self.is_one[idx],
            &self.mats[base..base + self.num_limbs],
            in_bp,
            acc_bp,
        );
    }

    #[inline]
    pub fn scale_f7_slice_xor<F: CantorExt>(&self, idx: usize, src: &[u128], dst: &mut [F]) {
        let base = idx * self.num_limbs;
        ExtF7PublicScaler::scale_f7_slice_xor_with_mats(
            self.num_limbs,
            self.is_one[idx],
            &self.mats[base..base + self.num_limbs],
            src,
            dst,
        );
    }
}

// ============================================================================
// 3. Pure Cantor F_8 = GF(2^{256}) = F_7[w_8] / (w_8^2 + w_8 + beta_8)
// ============================================================================

/// Pure Cantor `F_8 = GF(2^{256})` element `lo + hi * w_8` (`32 B`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F8 {
    pub lo: u128,
    pub hi: u128,
}

impl F8 {
    pub const ZERO: Self = Self { lo: 0, hi: 0 };
    pub const ONE: Self = Self { lo: 1, hi: 0 };
    pub const W8: Self = Self { lo: 0, hi: 1 };

    #[inline(always)]
    pub const fn from_f7(x: u128) -> Self {
        Self { lo: x, hi: 0 }
    }

    #[inline(always)]
    pub const fn from_f5(x: u32) -> Self {
        Self { lo: x as u128, hi: 0 }
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo ^ rhs.lo,
            hi: self.hi ^ rhs.hi,
        }
    }

    #[inline(never)]
    pub fn mul(self, rhs: Self) -> Self {
        let m0 = gf2p128_mul(self.lo, rhs.lo);
        let m1 = gf2p128_mul(self.hi, rhs.hi);
        let m2 = gf2p128_mul(self.lo ^ self.hi, rhs.lo ^ rhs.hi);
        Self {
            lo: m0 ^ gf2p128_mul_b8(m1),
            hi: m0 ^ m2,
        }
    }

    #[inline]
    pub const fn sq(self) -> Self {
        let a2 = gf2p128_sq(self.lo);
        let b2 = gf2p128_sq(self.hi);
        Self {
            lo: a2 ^ gf2p128_mul_b8(b2),
            hi: b2,
        }
    }

    /// Multiply by `beta_9 = 2^{255} = beta_8 * w_8` in `F_8 = GF(2^{256})`:
    /// `(x0 + x1*w_8) * (beta_8 * w_8) = beta_8^2 * x1 + beta_8 * (x0 ^ x1) * w_8`.
    #[inline]
    pub const fn mul_b9(self) -> Self {
        let lo = gf2p128_mul_b8(gf2p128_mul_b8(self.hi));
        let hi = gf2p128_mul_b8(self.lo ^ self.hi);
        Self { lo, hi }
    }

    /// Constant-time zero-safe inversion in `F_8 = GF(2^{256})` (`inv(0) == 0`).
    #[inline(never)]
    pub fn inv(self) -> Self {
        let ab = self.lo ^ self.hi;
        let norm = gf2p128_mul(self.lo, ab) ^ gf2p128_mul_b8(gf2p128_sq(self.hi));
        let n_inv = gf2p128_inv(norm);
        Self {
            lo: gf2p128_mul(n_inv, ab),
            hi: gf2p128_mul(n_inv, self.hi),
        }
    }

    /// Subfield scalar multiplication `s * self` for `s in F_7 = GF(2^{128})`.
    #[inline]
    pub fn scale_f7(self, s: u128) -> Self {
        Self {
            lo: gf2p128_mul(self.lo, s),
            hi: gf2p128_mul(self.hi, s),
        }
    }

    /// Subfield scalar multiplication `s * self` for `s in F_5 = GF(2^{32})` (1 AVX2 `gf2p32_mul_8x`!).
    #[inline]
    pub fn scale_f5_prepacked(self, ps: u128) -> Self {
        let s2 = ps as u64;
        let r = gf2p32_mul_8x(
            [
                self.lo as u64,
                (self.lo >> 64) as u64,
                self.hi as u64,
                (self.hi >> 64) as u64,
            ],
            [s2; 4],
        );
        Self {
            lo: (r[0] as u128) | ((r[1] as u128) << 64),
            hi: (r[2] as u128) | ((r[3] as u128) << 64),
        }
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[0..16].copy_from_slice(&self.lo.to_le_bytes());
        out[16..32].copy_from_slice(&self.hi.to_le_bytes());
        out
    }

    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Self {
        let mut lo = [0u8; 16];
        let mut hi = [0u8; 16];
        lo.copy_from_slice(&b[0..16]);
        hi.copy_from_slice(&b[16..32]);
        Self {
            lo: u128::from_le_bytes(lo),
            hi: u128::from_le_bytes(hi),
        }
    }
}

// ============================================================================
// 4. Pure Cantor F_9 = GF(2^{512}) = F_8[w_9] / (w_9^2 + w_9 + beta_9)
// ============================================================================

/// Pure Cantor `F_9 = GF(2^{512})` element `lo + hi * w_9` (`64 B`).
/// Single-rep QROM-128 challenge field (440.9b BCIKS20 / 492b 2026/2863 RBR >> 260b!).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct F9 {
    pub lo: F8,
    pub hi: F8,
}

impl F9 {
    pub const ZERO: Self = Self { lo: F8::ZERO, hi: F8::ZERO };
    pub const ONE: Self = Self { lo: F8::ONE, hi: F8::ZERO };
    pub const W9: Self = Self { lo: F8::ZERO, hi: F8::ONE };

    #[inline(always)]
    pub const fn from_f7(x: u128) -> Self {
        Self {
            lo: F8::from_f7(x),
            hi: F8::ZERO,
        }
    }

    #[inline(always)]
    pub const fn from_f5(x: u32) -> Self {
        Self {
            lo: F8::from_f5(x),
            hi: F8::ZERO,
        }
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self {
            lo: self.lo.add(rhs.lo),
            hi: self.hi.add(rhs.hi),
        }
    }

    #[inline(never)]
    pub fn mul(self, rhs: Self) -> Self {
        let m0 = self.lo.mul(rhs.lo);
        let m1 = self.hi.mul(rhs.hi);
        let m2 = self.lo.add(self.hi).mul(rhs.lo.add(rhs.hi));
        Self {
            lo: m0.add(m1.mul_b9()),
            hi: m0.add(m2),
        }
    }

    #[inline]
    pub const fn sq(self) -> Self {
        let a2 = self.lo.sq();
        let b2 = self.hi.sq();
        Self {
            lo: a2.add(b2.mul_b9()),
            hi: b2,
        }
    }

    /// Constant-time zero-safe inversion in `F_9 = GF(2^{512})` (`inv(0) == 0`).
    #[inline(never)]
    pub fn inv(self) -> Self {
        let ab = self.lo.add(self.hi);
        let norm = self.lo.mul(ab).add(self.hi.sq().mul_b9());
        let n_inv = norm.inv();
        Self {
            lo: n_inv.mul(ab),
            hi: n_inv.mul(self.hi),
        }
    }

    #[inline]
    pub fn scale_f7(self, s: u128) -> Self {
        Self {
            lo: self.lo.scale_f7(s),
            hi: self.hi.scale_f7(s),
        }
    }

    /// Subfield scalar multiplication `s * self` for `s in F_5 = GF(2^{32})` (1 AVX2 `gf2p32_mul_16x_pair`!).
    #[inline]
    pub fn scale_f5_prepacked(self, ps: u128) -> Self {
        let s2 = ps as u64;
        let sv = [s2; 4];
        let (r0, r1) = gf2p32_mul_16x_pair(
            [
                self.lo.lo as u64,
                (self.lo.lo >> 64) as u64,
                self.lo.hi as u64,
                (self.lo.hi >> 64) as u64,
            ],
            sv,
            [
                self.hi.lo as u64,
                (self.hi.lo >> 64) as u64,
                self.hi.hi as u64,
                (self.hi.hi >> 64) as u64,
            ],
            sv,
        );
        Self {
            lo: F8 {
                lo: (r0[0] as u128) | ((r0[1] as u128) << 64),
                hi: (r0[2] as u128) | ((r0[3] as u128) << 64),
            },
            hi: F8 {
                lo: (r1[0] as u128) | ((r1[1] as u128) << 64),
                hi: (r1[2] as u128) | ((r1[3] as u128) << 64),
            },
        }
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 64] {
        let mut out = [0u8; 64];
        out[0..32].copy_from_slice(&self.lo.to_le_bytes());
        out[32..64].copy_from_slice(&self.hi.to_le_bytes());
        out
    }

    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Self {
        Self {
            lo: F8::from_le_bytes(&b[0..32]),
            hi: F8::from_le_bytes(&b[32..64]),
        }
    }
}

// ============================================================================
// 5. Unified Extension Field Trait (F7 = u128, F8 = GF(2^256), F9 = GF(2^512))
// ============================================================================

pub trait CantorExt: Copy + Clone + Default + PartialEq + Eq + Send + Sync + core::fmt::Debug {
    const BYTE_LEN: usize;
    const U128_LIMBS: usize;
    const TOWER_LEVEL: usize;
    fn zero() -> Self;
    fn one() -> Self;
    fn from_u32(v: u32) -> Self;
    fn from_f7(v: u128) -> Self;
    fn add(self, rhs: Self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn sq(self) -> Self;
    fn inv(self) -> Self;
    fn scale_f7(self, s: u128) -> Self;
    fn scale_f5_prepacked(self, ps: u128) -> Self;
    fn scale_f5_pair(s0: u32, x0: Self, s1: u32, x1: Self) -> (Self, Self);
    fn read_u128_limbs(self, dst: &mut [u128; 4]);
    fn xor_u128_limbs(&mut self, src: &[u128; 4]);
    fn xor_u128_limb(&mut self, idx: usize, val: u128);
    fn xor_f7_lo(&mut self, val: u128);
    fn write_le_bytes(self, dst: &mut [u8]);
    fn read_le_bytes(src: &[u8]) -> Self;
}

impl CantorExt for u128 {
    const BYTE_LEN: usize = 16;
    const U128_LIMBS: usize = 1;
    const TOWER_LEVEL: usize = 7;
    #[inline(always)] fn zero() -> Self { 0 }
    #[inline(always)] fn one() -> Self { 1 }
    #[inline(always)] fn from_u32(v: u32) -> Self { v as u128 }
    #[inline(always)] fn from_f7(v: u128) -> Self { v }
    #[inline(always)] fn add(self, rhs: Self) -> Self { self ^ rhs }
    #[inline(always)] fn mul(self, rhs: Self) -> Self { gf2p128_mul(self, rhs) }
    #[inline(always)] fn sq(self) -> Self { gf2p128_sq(self) }
    #[inline(always)] fn inv(self) -> Self { gf2p128_inv(self) }
    #[inline(always)] fn scale_f7(self, s: u128) -> Self { gf2p128_mul(self, s) }
    #[inline(always)] fn scale_f5_prepacked(self, ps: u128) -> Self { gf2p128_scale_f5_prepacked(ps, self) }
    #[inline(always)]
    fn scale_f5_pair(s0: u32, x0: Self, s1: u32, x1: Self) -> (Self, Self) {
        gf2p128_scale_f5_x2(s0, x0, s1, x1)
    }
    #[inline(always)] fn read_u128_limbs(self, dst: &mut [u128; 4]) { dst[0] = self; }
    #[inline(always)] fn xor_u128_limbs(&mut self, src: &[u128; 4]) { *self ^= src[0]; }
    #[inline(always)] fn xor_u128_limb(&mut self, _idx: usize, val: u128) { *self ^= val; }
    #[inline(always)] fn xor_f7_lo(&mut self, val: u128) { *self ^= val; }
    #[inline(always)]
    fn write_le_bytes(self, dst: &mut [u8]) {
        dst[0..16].copy_from_slice(&self.to_le_bytes());
    }
    #[inline(always)]
    fn read_le_bytes(src: &[u8]) -> Self {
        let mut b = [0u8; 16];
        b.copy_from_slice(&src[0..16]);
        u128::from_le_bytes(b)
    }
}

impl CantorExt for F8 {
    const BYTE_LEN: usize = 32;
    const U128_LIMBS: usize = 2;
    const TOWER_LEVEL: usize = 8;
    #[inline(always)] fn zero() -> Self { F8::ZERO }
    #[inline(always)] fn one() -> Self { F8::ONE }
    #[inline(always)] fn from_u32(v: u32) -> Self { F8::from_f5(v) }
    #[inline(always)] fn from_f7(v: u128) -> Self { F8::from_f7(v) }
    #[inline(always)] fn add(self, rhs: Self) -> Self { F8::add(self, rhs) }
    #[inline(always)] fn mul(self, rhs: Self) -> Self { F8::mul(self, rhs) }
    #[inline(always)] fn sq(self) -> Self { F8::sq(self) }
    #[inline(always)] fn inv(self) -> Self { F8::inv(self) }
    #[inline(always)] fn scale_f7(self, s: u128) -> Self { F8::scale_f7(self, s) }
    #[inline(always)] fn scale_f5_prepacked(self, ps: u128) -> Self { F8::scale_f5_prepacked(self, ps) }
    #[inline(always)]
    fn scale_f5_pair(s0: u32, x0: Self, s1: u32, x1: Self) -> (Self, Self) {
        let p0 = (s0 as u64) | ((s0 as u64) << 32);
        let p1 = (s1 as u64) | ((s1 as u64) << 32);
        let (r0, r1) = gf2p32_mul_16x_pair(
            [x0.lo as u64, (x0.lo >> 64) as u64, x0.hi as u64, (x0.hi >> 64) as u64],
            [p0; 4],
            [x1.lo as u64, (x1.lo >> 64) as u64, x1.hi as u64, (x1.hi >> 64) as u64],
            [p1; 4],
        );
        (
            F8 {
                lo: (r0[0] as u128) | ((r0[1] as u128) << 64),
                hi: (r0[2] as u128) | ((r0[3] as u128) << 64),
            },
            F8 {
                lo: (r1[0] as u128) | ((r1[1] as u128) << 64),
                hi: (r1[2] as u128) | ((r1[3] as u128) << 64),
            },
        )
    }
    #[inline(always)]
    fn read_u128_limbs(self, dst: &mut [u128; 4]) {
        dst[0] = self.lo;
        dst[1] = self.hi;
    }
    #[inline(always)]
    fn xor_u128_limbs(&mut self, src: &[u128; 4]) {
        self.lo ^= src[0];
        self.hi ^= src[1];
    }
    #[inline(always)]
    fn xor_u128_limb(&mut self, idx: usize, val: u128) {
        if idx == 0 {
            self.lo ^= val;
        } else {
            self.hi ^= val;
        }
    }
    #[inline(always)] fn xor_f7_lo(&mut self, val: u128) { self.lo ^= val; }
    #[inline(always)]
    fn write_le_bytes(self, dst: &mut [u8]) {
        dst[0..32].copy_from_slice(&self.to_le_bytes());
    }
    #[inline(always)]
    fn read_le_bytes(src: &[u8]) -> Self {
        F8::from_le_bytes(src)
    }
}

impl CantorExt for F9 {
    const BYTE_LEN: usize = 64;
    const U128_LIMBS: usize = 4;
    const TOWER_LEVEL: usize = 9;
    #[inline(always)] fn zero() -> Self { F9::ZERO }
    #[inline(always)] fn one() -> Self { F9::ONE }
    #[inline(always)] fn from_u32(v: u32) -> Self { F9::from_f5(v) }
    #[inline(always)] fn from_f7(v: u128) -> Self { F9::from_f7(v) }
    #[inline(always)] fn add(self, rhs: Self) -> Self { F9::add(self, rhs) }
    #[inline(always)] fn mul(self, rhs: Self) -> Self { F9::mul(self, rhs) }
    #[inline(always)] fn sq(self) -> Self { F9::sq(self) }
    #[inline(always)] fn inv(self) -> Self { F9::inv(self) }
    #[inline(always)] fn scale_f7(self, s: u128) -> Self { F9::scale_f7(self, s) }
    #[inline(always)] fn scale_f5_prepacked(self, ps: u128) -> Self { F9::scale_f5_prepacked(self, ps) }
    #[inline(always)]
    fn scale_f5_pair(s0: u32, x0: Self, s1: u32, x1: Self) -> (Self, Self) {
        (
            x0.scale_f5_prepacked(pack_u32_to_27x4(s0)),
            x1.scale_f5_prepacked(pack_u32_to_27x4(s1)),
        )
    }
    #[inline(always)]
    fn read_u128_limbs(self, dst: &mut [u128; 4]) {
        dst[0] = self.lo.lo;
        dst[1] = self.lo.hi;
        dst[2] = self.hi.lo;
        dst[3] = self.hi.hi;
    }
    #[inline(always)]
    fn xor_u128_limbs(&mut self, src: &[u128; 4]) {
        self.lo.lo ^= src[0];
        self.lo.hi ^= src[1];
        self.hi.lo ^= src[2];
        self.hi.hi ^= src[3];
    }
    #[inline(always)]
    fn xor_u128_limb(&mut self, idx: usize, val: u128) {
        match idx {
            0 => self.lo.lo ^= val,
            1 => self.lo.hi ^= val,
            2 => self.hi.lo ^= val,
            _ => self.hi.hi ^= val,
        }
    }
    #[inline(always)] fn xor_f7_lo(&mut self, val: u128) { self.lo.lo ^= val; }
    #[inline(always)]
    fn write_le_bytes(self, dst: &mut [u8]) {
        dst[0..64].copy_from_slice(&self.to_le_bytes());
    }
    #[inline(always)]
    fn read_le_bytes(src: &[u8]) -> Self {
        F9::from_le_bytes(src)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn splitmix64(state: &mut u64) -> u64 {
        *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = *state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn rand_u128(st: &mut u64) -> u128 {
        (splitmix64(st) as u128) | ((splitmix64(st) as u128) << 64)
    }

    fn rand_f8(st: &mut u64) -> F8 {
        F8 { lo: rand_u128(st), hi: rand_u128(st) }
    }

    fn rand_f9(st: &mut u64) -> F9 {
        F9 { lo: rand_f8(st), hi: rand_f8(st) }
    }

    #[test]
    fn test_exhaustive_gf4_gf16_gf256_and_tower_eqs() {
        // Exhaustive GF(4), GF(16), GF(256)
        assert_eq!(gf4_inv(0), 0);
        assert_eq!(gf16_inv(0), 0);
        assert_eq!(gf256_inv(0), 0);
        for a in 0u8..4 {
            if a != 0 { assert_eq!(gf4_mul(a, gf4_inv(a)), 1); }
            for b in 0u8..4 {
                assert_eq!(gf4_mul(a, b), gf4_mul(b, a));
            }
        }
        for a in 0u8..16 {
            if a != 0 { assert_eq!(gf16_mul(a, gf16_inv(a)), 1); }
            assert_eq!(gf16_sq(a), gf16_mul(a, a));
        }
        for a in 0u16..256 {
            let a8 = a as u8;
            if a8 != 0 { assert_eq!(gf256_mul(a8, gf256_inv(a8)), 1); }
            assert_eq!(gf256_sq(a8), gf256_mul(a8, a8));
            for b in 0u16..256 {
                let b8 = b as u8;
                assert_eq!(gf256_mul(a8, b8), gf256_mul(b8, a8));
            }
        }
        // Defining Artin-Schreier equations w_k^2 + w_k = beta_k for k = 1..9
        for k in 1..=7 {
            let wk: u128 = 1u128 << (1u32 << (k - 1));
            let beta_k: u128 = 1u128 << ((1u32 << (k - 1)) - 1);
            assert_eq!(gf2p128_sq(wk) ^ wk, beta_k);
        }
        // k = 8: w_8^2 + w_8 = beta_8 = 2^127
        let w8_sq_plus_w8 = F8::W8.mul(F8::W8).add(F8::W8);
        assert_eq!(w8_sq_plus_w8, F8::from_f7(1u128 << 127));
        // k = 9: w_9^2 + w_9 = beta_9 = 2^255 = (1 << 127) * w_8
        let w9_sq_plus_w9 = F9::W9.mul(F9::W9).add(F9::W9);
        assert_eq!(w9_sq_plus_w9, F9 { lo: F8 { lo: 0, hi: 1u128 << 127 }, hi: F8::ZERO });
    }

    #[test]
    fn test_tower_f4_to_f9_axioms_and_subfield_scaling() {
        let mut st = 0x2026_0753_2166_2863u64;
        assert_eq!(gf2p16_inv(0), 0);
        assert_eq!(gf2p32_inv(0), 0);
        assert_eq!(gf2p64_inv(0), 0);
        assert_eq!(gf2p128_inv(0), 0);
        assert_eq!(F8::ZERO.inv(), F8::ZERO);
        assert_eq!(F9::ZERO.inv(), F9::ZERO);

        for _ in 0..256 {
            let a16 = splitmix64(&mut st) as u16;
            let b16 = splitmix64(&mut st) as u16;
            if a16 != 0 { assert_eq!(gf2p16_mul(a16, gf2p16_inv(a16)), 1); }
            assert_eq!(gf2p16_mul(a16, b16), gf2p16_mul(b16, a16));

            let a32 = splitmix64(&mut st) as u32;
            let b32 = splitmix64(&mut st) as u32;
            if a32 != 0 { assert_eq!(gf2p32_mul(a32, gf2p32_inv(a32)), 1); }
            assert_eq!(gf2p32_mul(a32, b32), gf2p32_mul_prepacked(pack_u32_to_27x4(a32), b32));

            let a64 = splitmix64(&mut st);
            if a64 != 0 { assert_eq!(gf2p64_mul(a64, gf2p64_inv(a64)), 1); }

            let a128 = rand_u128(&mut st);
            let b128 = rand_u128(&mut st);
            let c128 = rand_u128(&mut st);
            assert_eq!(gf2p128_mul(a128, b128), gf2p128_mul(b128, a128));
            assert_eq!(gf2p128_mul(a128, b128 ^ c128), gf2p128_mul(a128, b128) ^ gf2p128_mul(a128, c128));
            assert_eq!(gf2p128_sq(a128 ^ b128), gf2p128_sq(a128) ^ gf2p128_sq(b128));
            assert_eq!(gf2p128_scale_f5(a32, b128), gf2p128_mul(a32 as u128, b128));
            if a128 != 0 { assert_eq!(gf2p128_mul(a128, gf2p128_inv(a128)), 1); }
        }

        for _ in 0..128 {
            let a8 = rand_f8(&mut st);
            let b8 = rand_f8(&mut st);
            let c8 = rand_f8(&mut st);
            let s32 = splitmix64(&mut st) as u32;
            assert_eq!(a8.mul(b8), b8.mul(a8));
            assert_eq!(a8.mul(b8.add(c8)), a8.mul(b8).add(a8.mul(c8)));
            assert_eq!(a8.sq(), a8.mul(a8));
            assert_eq!(a8.scale_f5_prepacked(pack_u32_to_27x4(s32)), a8.mul(F8::from_f5(s32)));
            if a8 != F8::ZERO { assert_eq!(a8.mul(a8.inv()), F8::ONE); }
        }

        for _ in 0..64 {
            let a9 = rand_f9(&mut st);
            let b9 = rand_f9(&mut st);
            let c9 = rand_f9(&mut st);
            let s32 = splitmix64(&mut st) as u32;
            let s128 = rand_u128(&mut st);
            assert_eq!(a9.mul(b9), b9.mul(a9));
            assert_eq!(a9.mul(b9).mul(c9), a9.mul(b9.mul(c9)));
            assert_eq!(a9.mul(b9.add(c9)), a9.mul(b9).add(a9.mul(c9)));
            assert_eq!(a9.sq(), a9.mul(a9));
            assert_eq!(a9.scale_f7(s128), a9.mul(F9::from_f7(s128)));
            assert_eq!(a9.scale_f5_prepacked(pack_u32_to_27x4(s32)), a9.mul(F9::from_f5(s32)));
            if a9 != F9::ZERO { assert_eq!(a9.mul(a9.inv()), F9::ONE); }
        }
    }

    #[test]
    fn test_f5_public_matrix_bit_exact() {
        let mut st = 0x517C_C1B7_2722_0A95u64;
        for _ in 0..16 {
            let s = splitmix64(&mut st) as u32;
            let mat = F5PublicMatrix::new(s);
            let mut dst16 = [0u128; 16];
            let mut src16 = [0u128; 16];
            let mut ref16 = [0u128; 16];
            for i in 0..16 {
                dst16[i] = rand_u128(&mut st);
                src16[i] = rand_u128(&mut st);
                ref16[i] = dst16[i] ^ gf2p128_scale_f5(s, src16[i]);
            }
            mat.scale_xor_16_u128(&src16, &mut dst16);
            assert_eq!(dst16, ref16);

            let mut words64 = [0u32; 64];
            let mut ref64 = [0u32; 64];
            for i in 0..64 {
                words64[i] = splitmix64(&mut st) as u32;
                ref64[i] = gf2p32_mul(s, words64[i]);
            }
            mat.scale_64_u32_inplace(&mut words64);
            assert_eq!(words64, ref64);

            // Verify mul_xor_256 + transpose_64_u128_to_bp bit-exact
            let mut src64 = [0u128; 64];
            let mut dst64 = [0u128; 64];
            let mut ref64_u128 = [0u128; 64];
            for i in 0..64 {
                src64[i] = rand_u128(&mut st);
                dst64[i] = rand_u128(&mut st);
                ref64_u128[i] = dst64[i] ^ gf2p128_scale_f5(s, src64[i]);
            }
            let mut in_bp = [[0u64; 4]; 32];
            let mut out_bp = [[0u64; 4]; 32];
            F5PublicMatrix::transpose_64_u128_to_bp(&src64, &mut in_bp);
            mat.mul_xor_256(&in_bp, &mut out_bp);
            F5PublicMatrix::untranspose_bp_xor_64_u128(&out_bp, &mut dst64);
            assert_eq!(dst64, ref64_u128);
        }

        // Verify ExtF7PublicScaler for F8 and F9 bit-exact
        for _ in 0..4 {
            let alpha8 = rand_f8(&mut st);
            let alpha9 = rand_f9(&mut st);
            let sc8 = ExtF7PublicScaler::new(alpha8);
            let sc9 = ExtF7PublicScaler::new(alpha9);
            let src: Vec<u128> = (0..73).map(|_| rand_u128(&mut st)).collect();
            let mut dst8: Vec<F8> = (0..73).map(|_| rand_f8(&mut st)).collect();
            let mut ref8 = dst8.clone();
            let mut dst9: Vec<F9> = (0..73).map(|_| rand_f9(&mut st)).collect();
            let mut ref9 = dst9.clone();
            for i in 0..73 {
                ref8[i] = ref8[i].add(alpha8.scale_f7(src[i]));
                ref9[i] = ref9[i].add(alpha9.scale_f7(src[i]));
            }
            sc8.scale_f7_slice_xor(&src, &mut dst8);
            sc9.scale_f7_slice_xor(&src, &mut dst9);
            assert_eq!(dst8, ref8);
            assert_eq!(dst9, ref9);
        }
    }
}

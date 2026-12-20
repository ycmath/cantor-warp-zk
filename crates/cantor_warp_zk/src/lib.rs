#![forbid(unsafe_code)]

//! Track B Phase 1: Post-DKTTZ Cantor-WHIR & WARP-IVC Streaming PQ ZK.
//!
//! Enforces all 5 invariants (I1-I5):
//! - (I1) 0 polynomial quotient rings / 0 QC codes (pure Cantor binary tower F_0..F_9)
//! - (I2) 0 trapdoors
//! - (I3) 0 secret-dependent restarts
//! - (I4) DFR = 0
//! - (I5) 0 external crates, `#![forbid(unsafe_code)]`, bit-exact parity with Lean 4 `TrackBGate`

pub mod cantor_ntt;
pub mod cantor_tower;
pub mod merkle_qrom;
pub mod shake256;
pub mod warp_ivc;
pub mod whir_streaming;

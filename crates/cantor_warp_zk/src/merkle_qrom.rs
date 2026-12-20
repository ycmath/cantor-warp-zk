//! QROM-BCS (`2025/2166`) Streaming Binary Merkle Tree & Canonical Deduplicated Multi-Proofs.
//!
//! Supports both:
//! - `D = 32` (SHAKE256-256: `ROM-128`, `QROM-85-BAL`, `QROM-128-32B` NIST-PQ-128)
//! - `D = 48` (SHAKE256-384: `QROM-128-48B-STRICT` unconditional BHT up to `Q = 2^{128}`)
//!
//! Zero full-tree allocation: `StreamingMerkleFrontier<D>` uses strictly `O(log M)` stack slots
//! (`<= 32 * 48 = 1,536 B`). Includes 4-way batched leaf/node hashing via `keccak_f1600_x4`.

use crate::shake256::{keccak_f1600_x4, shake256_digest};

#[inline]
pub fn hash_leaf<const D: usize>(leaf_bytes: &[u8]) -> [u8; D] {
    shake256_digest::<D>(&[b"CW-LEAF|", leaf_bytes])
}

#[inline]
pub fn hash_node<const D: usize>(left: &[u8; D], right: &[u8; D]) -> [u8; D] {
    shake256_digest::<D>(&[b"CW-NODE|", left, right])
}

/// Fast 4-way parallel leaf hashing for equal-length leaves (`leaf_len` bytes each).
/// Bit-exact identical to calling `hash_leaf::<D>` 4 times!
pub fn hash_leaves_x4<const D: usize>(leaves: [&[u8]; 4]) -> [[u8; D]; 4] {
    let leaf_len = leaves[0].len();
    debug_assert!(leaves.iter().all(|l| l.len() == leaf_len));
    let mut lanes = [[0u64; 4]; 25];
    let tag = b"CW-LEAF|";
    let mut off = 0usize;
    let mut block = [[0u8; 136]; 4];

    // Feed tag
    for k in 0..4 {
        block[k][0..8].copy_from_slice(tag);
    }
    let mut pos = 8usize;

    while off < leaf_len {
        let take = (leaf_len - off).min(136 - pos);
        for k in 0..4 {
            block[k][pos..pos + take].copy_from_slice(&leaves[k][off..off + take]);
        }
        pos += take;
        off += take;
        if pos == 136 {
            for w in 0..17 {
                for k in 0..4 {
                    let mut b = [0u8; 8];
                    b.copy_from_slice(&block[k][8 * w..8 * w + 8]);
                    lanes[w][k] ^= u64::from_le_bytes(b);
                }
            }
            keccak_f1600_x4(&mut lanes);
            block = [[0u8; 136]; 4];
            pos = 0;
        }
    }
    for k in 0..4 {
        block[k][pos] ^= 0x1F;
        block[k][135] ^= 0x80;
    }
    for w in 0..17 {
        for k in 0..4 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&block[k][8 * w..8 * w + 8]);
            lanes[w][k] ^= u64::from_le_bytes(b);
        }
    }
    keccak_f1600_x4(&mut lanes);

    let mut out = [[0u8; D]; 4];
    for k in 0..4 {
        let mut buf = [0u8; 64];
        for w in 0..8 {
            buf[8 * w..8 * w + 8].copy_from_slice(&lanes[w][k].to_le_bytes());
        }
        out[k].copy_from_slice(&buf[..D]);
    }
    out
}

/// Fast 4-way parallel leaf hashing directly from 4 consecutive `u128` slices of length `16` (`256 B` each,
/// i.e., Round-0 `k_f = 16` coset leaves!) with ZERO intermediate `[u8; 256]` serialization!
/// Bit-exact identical to `hash_leaves_x4::<D>` on the little-endian bytes of each 16-`u128` leaf!
pub fn hash_leaves_x4_u128_16<const D: usize>(leaves: [&[u128]; 4]) -> [[u8; D]; 4] {
    debug_assert!(leaves.iter().all(|l| l.len() == 16));
    let mut lanes = [[0u64; 4]; 25];
    let tag_u64 = u64::from_le_bytes(*b"CW-LEAF|");
    // Block 0 (17 u64 words = 136 B): word 0 = tag, words 1..17 = first 8 u128s (16 u64s)
    lanes[0] = [tag_u64; 4];
    for i in 0..8usize {
        let w_lo = 1 + 2 * i;
        let w_hi = 2 + 2 * i;
        lanes[w_lo] = [
            leaves[0][i] as u64,
            leaves[1][i] as u64,
            leaves[2][i] as u64,
            leaves[3][i] as u64,
        ];
        lanes[w_hi] = [
            (leaves[0][i] >> 64) as u64,
            (leaves[1][i] >> 64) as u64,
            (leaves[2][i] >> 64) as u64,
            (leaves[3][i] >> 64) as u64,
        ];
    }
    keccak_f1600_x4(&mut lanes);

    // Block 1 (remaining 8 u128s = 16 u64s = 128 B, pad 0x1F at byte 128 = word 16 low byte, 0x80 at byte 135 = word 16 high byte!)
    for i in 0..8usize {
        let w_lo = 2 * i;
        let w_hi = 2 * i + 1;
        lanes[w_lo][0] ^= leaves[0][8 + i] as u64;
        lanes[w_lo][1] ^= leaves[1][8 + i] as u64;
        lanes[w_lo][2] ^= leaves[2][8 + i] as u64;
        lanes[w_lo][3] ^= leaves[3][8 + i] as u64;
        lanes[w_hi][0] ^= (leaves[0][8 + i] >> 64) as u64;
        lanes[w_hi][1] ^= (leaves[1][8 + i] >> 64) as u64;
        lanes[w_hi][2] ^= (leaves[2][8 + i] >> 64) as u64;
        lanes[w_hi][3] ^= (leaves[3][8 + i] >> 64) as u64;
    }
    let pad_w16 = 0x8000_0000_0000_001Fu64;
    lanes[16][0] ^= pad_w16;
    lanes[16][1] ^= pad_w16;
    lanes[16][2] ^= pad_w16;
    lanes[16][3] ^= pad_w16;
    keccak_f1600_x4(&mut lanes);

    let mut out = [[0u8; D]; 4];
    let full_w = D >> 3;
    for k in 0..4 {
        for w in 0..full_w {
            out[k][8 * w..8 * w + 8].copy_from_slice(&lanes[w][k].to_le_bytes());
        }
        if (D & 7) != 0 {
            let b = lanes[full_w][k].to_le_bytes();
            out[k][8 * full_w..D].copy_from_slice(&b[..D - 8 * full_w]);
        }
    }
    out
}

/// Fast 4-way parallel internal node hashing (`8 + 2*D <= 104 B < 136 B`, always 1 Keccak block!).
/// Direct word packing (zero `[0u8; 136]` copy overhead when `D % 8 == 0`, i.e., D=32 and D=48!).
pub fn hash_nodes_x4<const D: usize>(lefts: [&[u8; D]; 4], rights: [&[u8; D]; 4]) -> [[u8; D]; 4] {
    debug_assert!(8 + 2 * D < 135);
    let mut lanes = [[0u64; 4]; 25];
    if (D & 7) == 0 {
        let dw = D >> 3;
        lanes[0] = [u64::from_le_bytes(*b"CW-NODE|"); 4];
        for w in 0..dw {
            let off = 8 * w;
            for k in 0..4 {
                let mut b = [0u8; 8];
                b.copy_from_slice(&lefts[k][off..off + 8]);
                lanes[1 + w][k] = u64::from_le_bytes(b);
                b.copy_from_slice(&rights[k][off..off + 8]);
                lanes[1 + dw + w][k] = u64::from_le_bytes(b);
            }
        }
        lanes[1 + 2 * dw] = [0x1Fu64; 4];
        lanes[16][0] ^= 0x8000_0000_0000_0000u64;
        lanes[16][1] ^= 0x8000_0000_0000_0000u64;
        lanes[16][2] ^= 0x8000_0000_0000_0000u64;
        lanes[16][3] ^= 0x8000_0000_0000_0000u64;
    } else {
        let mut block = [[0u8; 136]; 4];
        for k in 0..4 {
            block[k][0..8].copy_from_slice(b"CW-NODE|");
            block[k][8..8 + D].copy_from_slice(lefts[k]);
            block[k][8 + D..8 + 2 * D].copy_from_slice(rights[k]);
            block[k][8 + 2 * D] = 0x1F;
            block[k][135] = 0x80;
        }
        for w in 0..17 {
            for k in 0..4 {
                let mut b = [0u8; 8];
                b.copy_from_slice(&block[k][8 * w..8 * w + 8]);
                lanes[w][k] = u64::from_le_bytes(b);
            }
        }
    }
    keccak_f1600_x4(&mut lanes);
    let mut out = [[0u8; D]; 4];
    let full_w = D >> 3;
    for k in 0..4 {
        for w in 0..full_w {
            out[k][8 * w..8 * w + 8].copy_from_slice(&lanes[w][k].to_le_bytes());
        }
        if (D & 7) != 0 {
            let b = lanes[full_w][k].to_le_bytes();
            out[k][8 * full_w..D].copy_from_slice(&b[..D - 8 * full_w]);
        }
    }
    out
}

/// `O(log M)` RAM streaming binary Merkle frontier (ZERO full-tree allocation!).
/// Stack-allocated fixed array of `32` slots (`<= 1,536 B`).
pub struct StreamingMerkleFrontier<const D: usize> {
    num_leaves: usize,
    height: usize,
    stack: [[u8; D]; 32],
    occupied: u32,
    count: usize,
    peak_slots: usize,
}

impl<const D: usize> StreamingMerkleFrontier<D> {
    pub fn new(num_leaves: usize) -> Self {
        assert!(num_leaves >= 1 && num_leaves.is_power_of_two());
        let height = num_leaves.trailing_zeros() as usize;
        assert!(height < 32);
        Self {
            num_leaves,
            height,
            stack: [[0u8; D]; 32],
            occupied: 0,
            count: 0,
            peak_slots: 0,
        }
    }

    #[inline]
    pub fn push_leaf_hash(&mut self, mut node: [u8; D]) {
        let mut cur_idx = self.count;
        debug_assert!(cur_idx < self.num_leaves);
        let mut lvl = 0usize;
        while (cur_idx & 1) == 1 {
            let left = self.stack[lvl];
            self.occupied &= !(1u32 << lvl);
            node = hash_node::<D>(&left, &node);
            lvl += 1;
            cur_idx >>= 1;
        }
        self.stack[lvl] = node;
        self.occupied |= 1u32 << lvl;
        let occ = self.occupied.count_ones() as usize;
        if occ > self.peak_slots {
            self.peak_slots = occ;
        }
        self.count += 1;
    }

    #[inline]
    pub fn push_leaf(&mut self, leaf_bytes: &[u8]) {
        self.push_leaf_hash(hash_leaf::<D>(leaf_bytes));
    }

    /// Push 4 consecutive leaves at once using 4-way batched `keccak_f1600_x4` (identical root!).
    pub fn push_leaves_4(&mut self, leaves: [&[u8]; 4]) {
        debug_assert_eq!(self.count & 3, 0);
        let h = hash_leaves_x4::<D>(leaves);
        let p0 = hash_node::<D>(&h[0], &h[1]);
        let p1 = hash_node::<D>(&h[2], &h[3]);
        let mut node = hash_node::<D>(&p0, &p1);
        let mut cur_idx = self.count >> 2;
        let mut lvl = 2usize;
        while (cur_idx & 1) == 1 {
            let left = self.stack[lvl];
            self.occupied &= !(1u32 << lvl);
            node = hash_node::<D>(&left, &node);
            lvl += 1;
            cur_idx >>= 1;
        }
        self.stack[lvl] = node;
        self.occupied |= 1u32 << lvl;
        let occ = self.occupied.count_ones() as usize;
        if occ > self.peak_slots {
            self.peak_slots = occ;
        }
        self.count += 4;
    }

    /// Push 16 precomputed leaf hashes at once using 4-way `hash_nodes_x4` for levels 1 & 2
    /// (moves 87.5% of internal Merkle node hashes to 4-way AVX2 Keccak-f[1600]!).
    pub fn push_leaf_hashes_16(&mut self, h: &[[u8; D]; 16]) {
        debug_assert_eq!(self.count & 15, 0);
        let l1_a = hash_nodes_x4::<D>([&h[0], &h[2], &h[4], &h[6]], [&h[1], &h[3], &h[5], &h[7]]);
        let l1_b = hash_nodes_x4::<D>(
            [&h[8], &h[10], &h[12], &h[14]],
            [&h[9], &h[11], &h[13], &h[15]],
        );
        let l2 = hash_nodes_x4::<D>(
            [&l1_a[0], &l1_a[2], &l1_b[0], &l1_b[2]],
            [&l1_a[1], &l1_a[3], &l1_b[1], &l1_b[3]],
        );
        let l3_0 = hash_node::<D>(&l2[0], &l2[1]);
        let l3_1 = hash_node::<D>(&l2[2], &l2[3]);
        let mut node = hash_node::<D>(&l3_0, &l3_1);
        let mut cur_idx = self.count >> 4;
        let mut lvl = 4usize;
        while (cur_idx & 1) == 1 {
            let left = self.stack[lvl];
            self.occupied &= !(1u32 << lvl);
            node = hash_node::<D>(&left, &node);
            lvl += 1;
            cur_idx >>= 1;
        }
        self.stack[lvl] = node;
        self.occupied |= 1u32 << lvl;
        let occ = self.occupied.count_ones() as usize;
        if occ > self.peak_slots {
            self.peak_slots = occ;
        }
        self.count += 16;
    }

    /// Push a precomputed subtree root covering `1 << sub_lvl` leaves at aligned position.
    pub fn push_subtree_root(&mut self, sub_lvl: usize, mut node: [u8; D]) {
        let span = 1usize << sub_lvl;
        debug_assert_eq!(self.count & (span - 1), 0);
        let mut cur_idx = self.count >> sub_lvl;
        let mut lvl = sub_lvl;
        while (cur_idx & 1) == 1 {
            let left = self.stack[lvl];
            self.occupied &= !(1u32 << lvl);
            node = hash_node::<D>(&left, &node);
            lvl += 1;
            cur_idx >>= 1;
        }
        self.stack[lvl] = node;
        self.occupied |= 1u32 << lvl;
        let occ = self.occupied.count_ones() as usize;
        if occ > self.peak_slots {
            self.peak_slots = occ;
        }
        self.count += span;
    }

    pub fn finalize_root(&self) -> [u8; D] {
        assert_eq!(self.count, self.num_leaves);
        self.stack[self.height]
    }

    pub fn peak_slots(&self) -> usize {
        self.peak_slots
    }
}

/// Canonical deduplicated binary Merkle multi-proof sibling schedule `(level, node_idx)`.
/// Input `query_indices` must be sorted and unique in `[0, num_leaves)`.
pub fn required_dedup_siblings(num_leaves: usize, query_indices: &[usize]) -> Vec<(usize, usize)> {
    assert!(num_leaves >= 1 && num_leaves.is_power_of_two());
    let height = num_leaves.trailing_zeros() as usize;
    let mut present: Vec<usize> = query_indices.to_vec();
    present.sort_unstable();
    present.dedup();
    let mut needed = Vec::new();
    for lvl in 0..height {
        let mut next_present = Vec::with_capacity(present.len());
        let mut i = 0usize;
        while i < present.len() {
            let idx = present[i];
            let sib = idx ^ 1;
            if i + 1 < present.len() && present[i + 1] == sib {
                // Both children present -> 0 sibling hash needed!
                next_present.push(idx >> 1);
                i += 2;
            } else {
                needed.push((lvl, sib));
                next_present.push(idx >> 1);
                i += 1;
            }
        }
        present = next_present;
    }
    needed
}

/// Streaming Pass-2 sibling capture over a single subtree of `sub_leaves` leaves
/// rooted at `(sub_height, subtree_idx)` in the full tree.
/// Captures any node `(lvl, global_idx)` whose `(lvl, global_idx)` appears in `sorted_targets`
/// (sorted by `(lvl, global_idx)`), writing its hash into `captured_out` at the matching slot!
/// Fast 4-way batched streaming Pass-2 sibling capture over a subtree of `sub_leaves` leaves
/// rooted at `(sub_height, subtree_idx)`. Uses `hash_nodes_x4` on 16-leaf blocks when `sub_leaves >= 16`!
pub fn stream_subtree_capture<const D: usize, F>(
    subtree_idx: usize,
    sub_leaves: usize,
    mut leaf_fn: F,
    sorted_targets: &[(usize, usize)],
    captured_out: &mut [Option<[u8; D]>],
) -> [u8; D]
where
    F: FnMut(usize) -> [u8; D],
{
    assert!(sub_leaves >= 1 && sub_leaves.is_power_of_two());
    let sub_h = sub_leaves.trailing_zeros() as usize;
    let base_leaf = subtree_idx * sub_leaves;
    let mut stack = [[0u8; D]; 32];

    if sub_leaves >= 16 {
        let mut h = [[0u8; D]; 16];
        let mut blk = 0usize;
        while blk < sub_leaves {
            let g0 = base_leaf + blk;
            for k in 0..16usize {
                let node = leaf_fn(blk + k);
                h[k] = node;
                if let Ok(pos) = sorted_targets.binary_search(&(0, g0 + k)) {
                    captured_out[pos] = Some(node);
                }
            }
            let l1_a = hash_nodes_x4::<D>([&h[0], &h[2], &h[4], &h[6]], [&h[1], &h[3], &h[5], &h[7]]);
            let l1_b = hash_nodes_x4::<D>(
                [&h[8], &h[10], &h[12], &h[14]],
                [&h[9], &h[11], &h[13], &h[15]],
            );
            let g1 = g0 >> 1;
            for k in 0..4usize {
                if let Ok(pos) = sorted_targets.binary_search(&(1, g1 + k)) {
                    captured_out[pos] = Some(l1_a[k]);
                }
                if let Ok(pos) = sorted_targets.binary_search(&(1, g1 + 4 + k)) {
                    captured_out[pos] = Some(l1_b[k]);
                }
            }
            let l2 = hash_nodes_x4::<D>(
                [&l1_a[0], &l1_a[2], &l1_b[0], &l1_b[2]],
                [&l1_a[1], &l1_a[3], &l1_b[1], &l1_b[3]],
            );
            let g2 = g0 >> 2;
            for k in 0..4usize {
                if let Ok(pos) = sorted_targets.binary_search(&(2, g2 + k)) {
                    captured_out[pos] = Some(l2[k]);
                }
            }
            let l3_0 = hash_node::<D>(&l2[0], &l2[1]);
            let l3_1 = hash_node::<D>(&l2[2], &l2[3]);
            let g3 = g0 >> 3;
            if let Ok(pos) = sorted_targets.binary_search(&(3, g3)) {
                captured_out[pos] = Some(l3_0);
            }
            if let Ok(pos) = sorted_targets.binary_search(&(3, g3 + 1)) {
                captured_out[pos] = Some(l3_1);
            }
            let mut node = hash_node::<D>(&l3_0, &l3_1);
            let mut lvl = 4usize;
            let mut local_idx = blk >> 4;
            let mut global_idx = g0 >> 4;
            if let Ok(pos) = sorted_targets.binary_search(&(lvl, global_idx)) {
                captured_out[pos] = Some(node);
            }
            while (local_idx & 1) == 1 {
                let left = stack[lvl];
                node = hash_node::<D>(&left, &node);
                lvl += 1;
                local_idx >>= 1;
                global_idx >>= 1;
                if let Ok(pos) = sorted_targets.binary_search(&(lvl, global_idx)) {
                    captured_out[pos] = Some(node);
                }
            }
            stack[lvl] = node;
            blk += 16;
        }
        return stack[sub_h];
    }

    for local_i in 0..sub_leaves {
        let mut node = leaf_fn(local_i);
        let mut lvl = 0usize;
        let mut local_idx = local_i;
        let mut global_idx = base_leaf + local_i;
        if let Ok(pos) = sorted_targets.binary_search(&(lvl, global_idx)) {
            captured_out[pos] = Some(node);
        }
        while (local_idx & 1) == 1 {
            let left = stack[lvl];
            node = hash_node::<D>(&left, &node);
            lvl += 1;
            local_idx >>= 1;
            global_idx >>= 1;
            if let Ok(pos) = sorted_targets.binary_search(&(lvl, global_idx)) {
                captured_out[pos] = Some(node);
            }
        }
        stack[lvl] = node;
    }
    stack[sub_h]
}

/// Build upper tree from `num_subtrees` subtree roots (at level `sub_h`), returning full root
/// AND filling any `sorted_targets` with `lvl >= sub_h`!
pub fn build_upper_tree_capture<const D: usize>(
    sub_roots: &[[u8; D]],
    sub_h: usize,
    sorted_targets: &[(usize, usize)],
    captured_out: &mut [Option<[u8; D]>],
) -> [u8; D] {
    let mut cur: Vec<[u8; D]> = sub_roots.to_vec();
    let mut lvl = sub_h;
    loop {
        for (idx, h) in cur.iter().enumerate() {
            if let Ok(pos) = sorted_targets.binary_search(&(lvl, idx)) {
                captured_out[pos] = Some(*h);
            }
        }
        if cur.len() == 1 {
            return cur[0];
        }
        let mut nxt = Vec::with_capacity(cur.len() >> 1);
        for pair in cur.chunks_exact(2) {
            nxt.push(hash_node::<D>(&pair[0], &pair[1]));
        }
        cur = nxt;
        lvl += 1;
    }
}

/// Verify a canonical deduplicated binary Merkle multi-proof against `root`.
/// `opened_leaves` must be sorted by ascending leaf index and unique!
pub fn verify_dedup_multiproof<const D: usize>(
    root: &[u8; D],
    num_leaves: usize,
    opened_leaves: &[(usize, &[u8])],
    sibling_hashes: &[[u8; D]],
) -> bool {
    if num_leaves == 0 || !num_leaves.is_power_of_two() || opened_leaves.is_empty() {
        return false;
    }
    let height = num_leaves.trailing_zeros() as usize;
    let mut cur: Vec<(usize, [u8; D])> = Vec::with_capacity(opened_leaves.len());
    for (k, &(idx, bytes)) in opened_leaves.iter().enumerate() {
        if idx >= num_leaves {
            return false;
        }
        if k > 0 && idx <= opened_leaves[k - 1].0 {
            return false; // must be strictly increasing
        }
        cur.push((idx, hash_leaf::<D>(bytes)));
    }
    let mut sib_cursor = 0usize;
    for _lvl in 0..height {
        let mut nxt: Vec<(usize, [u8; D])> = Vec::with_capacity(cur.len());
        let mut i = 0usize;
        while i < cur.len() {
            let (idx, h) = cur[i];
            let parent = idx >> 1;
            if (idx & 1) == 0 {
                if i + 1 < cur.len() && cur[i + 1].0 == idx + 1 {
                    let p = hash_node::<D>(&h, &cur[i + 1].1);
                    nxt.push((parent, p));
                    i += 2;
                } else {
                    if sib_cursor >= sibling_hashes.len() {
                        return false;
                    }
                    let p = hash_node::<D>(&h, &sibling_hashes[sib_cursor]);
                    sib_cursor += 1;
                    nxt.push((parent, p));
                    i += 1;
                }
            } else {
                if sib_cursor >= sibling_hashes.len() {
                    return false;
                }
                let p = hash_node::<D>(&sibling_hashes[sib_cursor], &h);
                sib_cursor += 1;
                nxt.push((parent, p));
                i += 1;
            }
        }
        cur = nxt;
    }
    if sib_cursor != sibling_hashes.len() || cur.len() != 1 || cur[0].0 != 0 {
        return false;
    }
    // Constant-time compare
    let mut diff = 0u8;
    for i in 0..D {
        diff |= cur[0].1[i] ^ root[i];
    }
    diff == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run_merkle_test<const D: usize>() {
        let num_leaves = 1024usize;
        let leaves: Vec<[u8; 32]> = (0..num_leaves)
            .map(|i| {
                let mut b = [0u8; 32];
                b[0..8].copy_from_slice(&(i as u64).to_le_bytes());
                b[8..16].copy_from_slice(&((i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)).to_le_bytes());
                b
            })
            .collect();

        // Scalar frontier vs 4-way batched frontier parity
        let mut f_scalar = StreamingMerkleFrontier::<D>::new(num_leaves);
        let mut f_x4 = StreamingMerkleFrontier::<D>::new(num_leaves);
        for l in &leaves {
            f_scalar.push_leaf(l);
        }
        for c in leaves.chunks_exact(4) {
            f_x4.push_leaves_4([&c[0], &c[1], &c[2], &c[3]]);
        }
        let root = f_scalar.finalize_root();
        assert_eq!(root, f_x4.finalize_root());
        assert!(f_scalar.peak_slots() <= 11);

        // Subtree-cached streaming Pass-2 extraction vs verify_dedup_multiproof
        let queries = vec![0, 1, 7, 15, 32, 100, 101, 511, 512, 999, 1023];
        let req = required_dedup_siblings(num_leaves, &queries);
        let mut sorted_req = req.clone();
        sorted_req.sort_unstable();
        let mut captured = vec![None; sorted_req.len()];

        let sub_leaves = 64usize; // 16 subtrees
        let sub_h = sub_leaves.trailing_zeros() as usize;
        let mut sub_roots = Vec::with_capacity(num_leaves / sub_leaves);
        for s in 0..(num_leaves / sub_leaves) {
            let sr = stream_subtree_capture::<D, _>(
                s,
                sub_leaves,
                |li| hash_leaf::<D>(&leaves[s * sub_leaves + li]),
                &sorted_req,
                &mut captured,
            );
            sub_roots.push(sr);
        }
        let root2 = build_upper_tree_capture::<D>(&sub_roots, sub_h, &sorted_req, &mut captured);
        assert_eq!(root, root2);

        // Reorder captured siblings back into canonical `req` order
        let siblings: Vec<[u8; D]> = req
            .iter()
            .map(|k| {
                let pos = sorted_req.binary_search(k).unwrap();
                captured[pos].unwrap()
            })
            .collect();

        let opened: Vec<(usize, &[u8])> = queries.iter().map(|&i| (i, leaves[i].as_slice())).collect();
        assert!(verify_dedup_multiproof::<D>(&root, num_leaves, &opened, &siblings));

        // Tamper 1 bit in sibling -> must reject
        let mut bad_sibs = siblings.clone();
        bad_sibs[0][0] ^= 1;
        assert!(!verify_dedup_multiproof::<D>(&root, num_leaves, &opened, &bad_sibs));

        // Tamper 1 bit in leaf -> must reject
        let mut bad_leaf = leaves[queries[0]];
        bad_leaf[0] ^= 0x80;
        let mut bad_opened = opened.clone();
        bad_opened[0].1 = &bad_leaf;
        assert!(!verify_dedup_multiproof::<D>(&root, num_leaves, &bad_opened, &siblings));
    }

    #[test]
    fn test_merkle_32b_and_48b() {
        run_merkle_test::<32>();
        run_merkle_test::<48>();
    }
}

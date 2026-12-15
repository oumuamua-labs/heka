-- SPDX-FileCopyrightText: 2026 Andrei Kochergin <andrei@oumuamua.dev>
-- SPDX-FileCopyrightText: 2026 Oumuamua Labs <info@oumuamua.dev>
-- SPDX-License-Identifier: MIT OR Apache-2.0

module

public import Mathlib.Data.Nat.Notation

/-!
# Keccak-f[1600]

The permutation of FIPS 202 §3.3 on 25 lanes of 64 bits, lane `x + 5·y` holding A[x, y]:
24 rounds, each θ, ρ, π, χ and ι of §3.2.1 to §3.2.5. It is the meaning of the native table
`heka_std::keccak::F1600`, which takes and returns its lanes in that order.
-/

@[expose] public section

namespace Statement.Keccak

/-- ι's round constants RC[0] to RC[23], FIPS 202 §3.2.5. -/
def roundConstants : List (BitVec 64) :=
  [0x0000000000000001#64, 0x0000000000008082#64, 0x800000000000808A#64, 0x8000000080008000#64,
   0x000000000000808B#64, 0x0000000080000001#64, 0x8000000080008081#64, 0x8000000000008009#64,
   0x000000000000008A#64, 0x0000000000000088#64, 0x0000000080008009#64, 0x000000008000000A#64,
   0x000000008000808B#64, 0x800000000000008B#64, 0x8000000000008089#64, 0x8000000000008003#64,
   0x8000000000008002#64, 0x8000000000000080#64, 0x000000000000800A#64, 0x800000008000000A#64,
   0x8000000080008081#64, 0x8000000000008080#64, 0x0000000080000001#64, 0x8000000080008008#64]

/-- ρ's offset of each lane, FIPS 202 Table 2. -/
def offsets : List ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- A[x mod 5, y mod 5] of the state `a`. -/
def lane (a : List (BitVec 64)) (x y : ℕ) : BitVec 64 := a.getD (x % 5 + 5 * (y % 5)) 0

def theta (a : List (BitVec 64)) : List (BitVec 64) :=
  let c := fun x => lane a x 0 ^^^ lane a x 1 ^^^ lane a x 2 ^^^ lane a x 3 ^^^ lane a x 4
  (List.range 25).map fun i =>
    lane a (i % 5) (i / 5) ^^^ c (i % 5 + 4) ^^^ (c (i % 5 + 1)).rotateLeft 1

def rho (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i => (a.getD i 0).rotateLeft (offsets.getD i 0)

def pi (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i => lane a (i % 5 + 3 * (i / 5)) (i % 5)

def chi (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i =>
    lane a (i % 5) (i / 5) ^^^ (~~~lane a (i % 5 + 1) (i / 5) &&& lane a (i % 5 + 2) (i / 5))

def iota (rc : BitVec 64) (a : List (BitVec 64)) : List (BitVec 64) :=
  (List.range 25).map fun i => if i = 0 then a.getD 0 0 ^^^ rc else a.getD i 0

/-- Keccak-f[1600] on the 25 lanes `a`. -/
def permute (a : List (BitVec 64)) : List (BitVec 64) :=
  roundConstants.foldl (fun a rc => iota rc (chi (pi (rho (theta a))))) a

end Statement.Keccak

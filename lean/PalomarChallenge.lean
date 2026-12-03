module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Standalone Palomar Comparator Challenge Contract (`PalomarChallenge.lean`)

Self-contained statement-only challenge module (zero local project imports, zero Mathlib)
for `lake comparator --config comparator.json --paranoid` and Palomar Registry isolated
canonical-challenge verification. Contains verbatim copies of all pure definitions
transitively referenced by the 29 Palomar Comparator theorem statements (`T1a`–`T6c` + `ALL`).
Every `sorry` below is intentional on the target theorems and matched against the completely
sorry-free `PalomarSolution.lean` across all 6 independent Lean 4.35.0 kernels.
This module is deliberately excluded from `defaultTargets` so `lake build` and
`lake check --paranoid` never ingest a single `sorry`.
-/

namespace CDTerrace

public section

@[expose] def parityBits : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, m => xor (m % 2 == 1) (parityBits n (m / 2))

@[expose] def paritySign (n m : Nat) : Int :=
  if parityBits n m then -1 else 1

@[expose] def cdSign : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | n + 1, i, j =>
    let h := 2 ^ n
    if i < h then
      if j < h then cdSign n i j
      else cdSign n (j - h) i
    else
      if j < h then
        if j == 0 then cdSign n (i - h) 0 else -(cdSign n (i - h) j)
      else
        if j - h == 0 then -(cdSign n 0 (i - h)) else cdSign n (j - h) (i - h)

@[expose] def cdSignGamma : Nat → Nat → Nat → Nat → Int
  | 0, _, _, _ => 1
  | n + 1, flipMask, i, j =>
    let h := 2 ^ n
    let gBit := (flipMask / h) % 2 == 1
    let lowFlip := flipMask % h
    if i < h then
      if j < h then cdSignGamma n lowFlip i j
      else cdSignGamma n lowFlip (j - h) i
    else
      if j < h then
        if j == 0 then cdSignGamma n lowFlip (i - h) 0
        else -(cdSignGamma n lowFlip (i - h) j)
      else
        let base :=
          if j - h == 0 then -(cdSignGamma n lowFlip 0 (i - h))
          else cdSignGamma n lowFlip (j - h) (i - h)
        if gBit then -base else base

@[expose] def blockDeltaGamma (n flipMask i j k : Nat) : Int :=
  let kp := k ^^^ (i ^^^ j)
  cdSignGamma n flipMask i k * cdSignGamma n flipMask i kp *
  cdSignGamma n flipMask j k * cdSignGamma n flipMask j kp

@[expose] def blockDelta (n i j k : Nat) : Int :=
  let kp := k ^^^ (i ^^^ j)
  cdSign n i k * cdSign n i kp * cdSign n j k * cdSign n j kp

@[expose] def countSingularIdxGamma (n flipMask i j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    countSingularIdxGamma n flipMask i j m +
      (if blockDeltaGamma n flipMask i j m == 1 then 1 else 0)

@[expose] def countSingularIdx (n i j : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    countSingularIdx n i j m +
      (if blockDelta n i j m == 1 then 1 else 0)

@[expose] def twobladeNullityGamma (n flipMask i j : Nat) : Nat :=
  countSingularIdxGamma n flipMask i j (2 ^ n) / 2

@[expose] def twobladeNullity (n i j : Nat) : Nat :=
  countSingularIdx n i j (2 ^ n) / 2

@[expose] def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumInt f m + f m

@[expose] def basisVec (i : Nat) (x : Nat) : Int :=
  if x == i then 1 else 0

@[expose] def twobladeVec (i j : Nat) (x : Nat) : Int :=
  basisVec i x + basisVec j x

@[expose] def signedBladeVec (k l : Nat) (s : Int) (x : Nat) : Int :=
  basisVec k x + s * basisVec l x

@[expose] def cdMulCoordGamma (n flipMask : Nat) (u v : Nat → Int) (t : Nat) : Int :=
  sumInt (fun a => cdSignGamma n flipMask a (a ^^^ t) * u a * v (a ^^^ t)) (2 ^ n)

@[expose] def singularOrbitRepsGamma (n flipMask i j : Nat) : List Nat :=
  (List.range (2 ^ n)).filter (fun k =>
    decide (k < (k ^^^ (i ^^^ j))) && (blockDeltaGamma n flipMask i j k == 1))

@[expose] def twobladeKernelBasisVec (n flipMask i j k : Nat) (x : Nat) : Int :=
  if x == k then 1
  else if x == (k ^^^ (i ^^^ j)) then
    -(cdSignGamma n flipMask i k * cdSignGamma n flipMask j (k ^^^ (i ^^^ j)))
  else 0

@[expose] def linearCombKernelBasis (n flipMask i j : Nat)
    (reps : List Nat) (c : Nat → Int) (x : Nat) : Int :=
  reps.foldl (fun acc k => acc + c k * twobladeKernelBasisVec n flipMask i j k x) 0

@[expose] def nullityHistRow (n flipMask v i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    nullityHistRow n flipMask v i j +
      (if i < j && twobladeNullityGamma n flipMask i j == v then 1 else 0)

@[expose] def nullityHistRange (n flipMask v : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, lim =>
    nullityHistRange n flipMask v i lim +
      (if i == 0 then 0 else nullityHistRow n flipMask v i lim)

@[expose] def nullityHistGamma (n flipMask v : Nat) : Nat :=
  nullityHistRange n flipMask v (2 ^ n) (2 ^ n)

@[expose] def nullityHist (n v : Nat) : Nat :=
  nullityHistGamma n 0 v

@[expose] def totalNullityMassRow (n i : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 =>
    totalNullityMassRow n i j + (if i < j then twobladeNullity n i j else 0)

@[expose] def totalNullityMassRange (n : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, lim =>
    totalNullityMassRange n i lim +
      (if i == 0 then 0 else totalNullityMassRow n i lim)

@[expose] def totalNullityMass (n : Nat) : Nat :=
  totalNullityMassRange n (2 ^ n) (2 ^ n)

@[expose] def rightCompatCheck (n j x : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let k := i ^^^ (j ^^^ x)
    (cdSign n i j * cdSign n k x + cdSign n i x * cdSign n k j == 0) &&
    rightCompatCheck n j x i

@[expose] def rightCompat (n j x : Nat) : Bool :=
  (j != x) && rightCompatCheck n j x (2 ^ n)

@[expose] def hurwitzRadon (n : Nat) : Nat :=
  8 * (n / 4) + (2 ^ (n % 4))

@[expose] def nonZDCountFormula (n : Nat) : Nat :=
  (6 * n - 9) * (2 ^ (n - 2)) + 3

@[expose] def bdiMaxAnnihilator (n : Nat) : Nat :=
  2 ^ n - 4 * n + 4

@[expose] def twobladeMaxNullity (n : Nat) : Nat :=
  2 ^ (n - 1) - 4

@[expose] def countPred (Q : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => countPred Q m + (if Q m then 1 else 0)

@[expose] def sumNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumNat f m + f m

@[expose] def isNormMultPair (n : Nat) (SL SR : List Nat) : Prop :=
  (∀ i ∈ SL, i < 2 ^ n) ∧
  (∀ j ∈ SR, j < 2 ^ n) ∧
  (∀ i ∈ SL, ∀ k ∈ SL, ∀ j ∈ SR, ∀ l ∈ SR,
    i ≠ k → j ≠ l → (i ^^^ k) = (j ^^^ l) →
    cdSign n i j * cdSign n k l + cdSign n i l * cdSign n k j = 0)

@[expose] def isCompatClique (n : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, x < 2 ^ n) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → rightCompat n x y = true)

@[expose] def cdMaxClique : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2, 3]
  | 3 => [0, 1, 2, 3, 4, 5, 6, 7]
  | n + 4 => (2 ^ (n + 3)) :: cdMaxClique (n + 3)

@[expose] def doubledRightWitness (n : Nat) : List Nat :=
  cdMaxClique (n - 1) ++ (cdMaxClique (n - 1)).map (· + 2 ^ (n - 1))

@[expose] def allNat (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => P m && allNat P m

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

@[expose] def GaussInt.one : GaussInt := ⟨1, 0⟩
@[expose] def GaussInt.negOne : GaussInt := ⟨-1, 0⟩
@[expose] def GaussInt.mul (z w : GaussInt) : GaussInt :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

@[expose] def pairingCancels (n a b c d : Nat) : Bool :=
  cdSign n a c * cdSign n b d + cdSign n a d * cdSign n b c == 0

@[expose] def isBadAffinePlane (n a b c d : Nat) : Bool :=
  !(pairingCancels n a b c d && pairingCancels n a c b d && pairingCancels n a d b c)

@[expose] def isNormMultMask (n mask : Nat) : Bool :=
  let dim := 2 ^ n
  allNat (fun a =>
    if !mask.testBit a then true
    else allNat (fun b =>
      if !(a < b && mask.testBit b) then true
      else allNat (fun c =>
        if !(mask.testBit c && c != a && c != b) then true
        else
          let d := a ^^^ b ^^^ c
          if !(c < d && d < dim && mask.testBit d) then true
          else pairingCancels n a b c d) dim) dim) dim

@[expose] def isNormMultList (n : Nat) (S : List Nat) : Bool :=
  S.all fun a =>
    S.all fun b =>
      if !(a < b) then true
      else S.all fun c =>
        if !(c != a && c != b) then true
        else
          let d := a ^^^ b ^^^ c
          if !(c < d && S.contains d) then true
          else pairingCancels n a b c d

@[expose] def pathionWitness14 : List Nat :=
  [0, 1, 2, 4, 5, 8, 10, 16, 17, 18, 20, 21, 24, 26]

@[expose] def chingonWitness16 : List Nat :=
  [0, 4, 6, 8, 11, 13, 14, 24, 31, 32, 36, 38, 56, 57, 60, 63]

@[expose] def countAffinePlanes4 : Nat :=
  sumNat (fun a => sumNat (fun b =>
    if !(a < b) then 0
    else sumNat (fun c =>
      let d := a ^^^ b ^^^ c
      if b < c && c < d && d < 16 then 1 else 0) 16) 16) 16

@[expose] def countBadAffinePlanes4 : Nat :=
  sumNat (fun a => sumNat (fun b =>
    if !(a < b) then 0
    else sumNat (fun c =>
      let d := a ^^^ b ^^^ c
      if b < c && c < d && d < 16 && isBadAffinePlane 4 a b c d then 1 else 0) 16) 16) 16

@[expose] def popcount8 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2) +
  ((x / 16) % 2) + ((x / 32) % 2) + ((x / 64) % 2) + ((x / 128) % 2)

@[expose] def popcount16 (m : Nat) : Nat :=
  popcount8 (m % 256) + popcount8 (m / 256)

@[expose] def countNormMult4Eq10 : Nat :=
  countPred (fun m => isNormMultMask 4 m && (popcount16 m == 10)) 65536

@[expose] def countNormMult4Ge11 : Nat :=
  countPred (fun m => isNormMultMask 4 m && decide (11 ≤ popcount16 m)) 65536

@[expose] def countNormMult4Eq10WithLo (k : Nat) : Nat :=
  countPred (fun m => isNormMultMask 4 m && (popcount16 m == 10) && (popcount8 (m % 256) == k)) 65536

@[expose] def sedenionAssessors : List (Nat × Nat) :=
  (List.range 8).flatMap fun i =>
    if i == 0 then []
    else (List.range 16).flatMap fun j =>
      if 9 ≤ j && i != j - 8 then [(i, j)] else []

@[expose] def bladeProdCoord4 (i j k l : Nat) (s : Int) (t : Nat) : Int :=
  (if i ^^^ k == t then cdSign 4 i k else 0) +
  (if i ^^^ l == t then s * cdSign 4 i l else 0) +
  (if j ^^^ k == t then cdSign 4 j k else 0) +
  (if j ^^^ l == t then s * cdSign 4 j l else 0)

@[expose] def boxKiteAdj (p q : Nat × Nat) : Bool :=
  allNat (fun t => bladeProdCoord4 p.1 p.2 q.1 q.2 1 t == 0) 16 ||
  allNat (fun t => bladeProdCoord4 p.1 p.2 q.1 q.2 (-1) t == 0) 16

@[expose] def popcount32 (m : Nat) : Nat :=
  popcount16 (m % 65536) + popcount16 (m / 65536)

@[expose] def hasInteriorMod4Gap (n f : Nat) : Prop :=
  ∃ v, 4 ∣ v ∧ 0 < v ∧ v < 2 ^ (n - 1) - 4 ∧ nullityHistGamma n f v = 0

@[expose] def isGappedMask (n f : Nat) : Bool :=
  (f % 8 == 0) && (f != 0) && (f != 8) && (f != 2 ^ (n - 1)) && (f != 2 ^ (n - 1) + 8)

@[expose] def twistedMul (n : Nat) (σ : Nat → Nat → Int) (u v : Nat → Int) (t : Nat) : Int :=
  sumInt (fun a => σ a (a ^^^ t) * u a * v (a ^^^ t)) (2 ^ n)

@[expose] def oddCoordSum (n : Nat) (x : Nat → Int) : Prop :=
  sumInt x (2 ^ n) % 2 = 1

@[expose] def matMulInt (N : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  sumInt (fun k => A i k * B k j) N

@[expose] def leftMulMat (n flipMask : Nat) (x : Nat → Int) (t j : Nat) : Int :=
  cdSignGamma n flipMask (t ^^^ j) j * x (t ^^^ j)

@[expose] def rightMulMat (n flipMask : Nat) (x : Nat → Int) (t j : Nat) : Int :=
  cdSignGamma n flipMask j (t ^^^ j) * x (t ^^^ j)

@[expose] def signedBladeSum : List Nat → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | a :: rest, ε, t => (if t == a then ε a else 0) + signedBladeSum rest ε t

end
end CDTerrace

namespace Challenge

open CDTerrace

@[expose] public section

abbrev T1aStmt : Prop :=
  ∀ n flipMask i j, i < 2 ^ n → j < 2 ^ n →
    cdSignGamma n flipMask i j = cdSign n i j * paritySign n (i &&& j &&& flipMask)

abbrev T1bStmt : Prop :=
  ∀ n flipMask i j k, i < 2 ^ n → j < 2 ^ n → k < 2 ^ n →
    blockDeltaGamma n flipMask i j k = paritySign n ((i ^^^ j) &&& flipMask) * blockDelta n i j k

abbrev T1cStmt : Prop :=
  ∀ n flipMask i j, 0 < i → 0 < j → i < 2 ^ n → j < 2 ^ n → i ≠ j →
    (cdSignGamma n flipMask i j + cdSignGamma n flipMask j i = 0) ∧
    ((∀ t, t < 2 ^ n →
        cdMulCoordGamma n flipMask (twobladeVec i j) (twobladeVec i j) t = 0) ↔
      parityBits n ((i ^^^ j) &&& flipMask) = true)

abbrev T1dStmt : Prop :=
  ∀ n flipMask i j, 1 ≤ n → i < 2 ^ n → j < 2 ^ n → i ≠ j →
    (parityBits n ((i ^^^ j) &&& flipMask) = false →
      twobladeNullityGamma n flipMask i j = twobladeNullity n i j) ∧
    (parityBits n ((i ^^^ j) &&& flipMask) = true →
      twobladeNullityGamma n flipMask i j + twobladeNullity n i j = 2 ^ (n - 1))

abbrev T1eStmt : Prop :=
  (∀ n flipMask v, 1 ≤ n → v ≤ 2 ^ (n - 1) →
    nullityHistGamma n flipMask v + nullityHistGamma n flipMask (2 ^ (n - 1) - v) =
      nullityHist n v + nullityHist n (2 ^ (n - 1) - v)) ∧
  (∀ n flipMask, 2 ≤ n →
    nullityHistGamma n flipMask (2 ^ (n - 2)) = nullityHist n (2 ^ (n - 2)))

abbrev T1fStmt : Prop :=
  ∀ n flipMask i j, i < 2 ^ n → j < 2 ^ n → i ≠ j →
    let reps := singularOrbitRepsGamma n flipMask i j
    reps.length = twobladeNullityGamma n flipMask i j ∧
    (∀ k ∈ reps, ∀ t, t < 2 ^ n →
      cdMulCoordGamma n flipMask (twobladeVec i j)
        (twobladeKernelBasisVec n flipMask i j k) t = 0) ∧
    (∀ v : Nat → Int,
      (∀ t, t < 2 ^ n → cdMulCoordGamma n flipMask (twobladeVec i j) v t = 0) ↔
      (∀ x, x < 2 ^ n → v x = linearCombKernelBasis n flipMask i j reps v x)) ∧
    (∀ c : Nat → Int,
      (∀ x, x < 2 ^ n → linearCombKernelBasis n flipMask i j reps c x = 0) →
      (∀ k ∈ reps, c k = 0))

abbrev T2aStmt : Prop :=
  (∀ n i j, 0 < i → 0 < j → i < 2 ^ n → j < 2 ^ n → i ≠ j →
    twobladeNullity (n + 1) i j = 2 * twobladeNullity n i j) ∧
  (∀ n i j, 0 < i → 0 < j → i < 2 ^ n → j < 2 ^ n → i ≠ j →
    twobladeNullity (n + 1) (i + 2 ^ n) (j + 2 ^ n) = 2 * twobladeNullity n i j) ∧
  (∀ n a, 0 < a → a < 2 ^ n →
    twobladeNullity (n + 1) (2 ^ n) (a + 2 ^ n) = 0 ∧
    twobladeNullity (n + 1) a (2 ^ n) = 0 ∧
    twobladeNullity (n + 1) a (a + 2 ^ n) = 0) ∧
  (∀ n i b, 2 ≤ n → 0 < i → 0 < b → i < 2 ^ n → b < 2 ^ n → i ≠ b →
    twobladeNullity (n + 1) i (b + 2 ^ n) = 2 ^ n - 4 - 2 * twobladeNullity n i b)

abbrev T2bStmt : Prop :=
  (∀ n, 3 ≤ n → ∀ i j, 0 < i → 0 < j → i < 2 ^ n → j < 2 ^ n → i ≠ j →
    4 ∣ twobladeNullity n i j ∧ (4 ≤ n → twobladeNullity n i j ≤ 2 ^ (n - 1) - 4)) ∧
  (∀ n, 4 ≤ n → ∃ i j, 0 < i ∧ i < j ∧ j < 2 ^ n ∧ twobladeNullity n i j = twobladeMaxNullity n) ∧
  (∀ n, 5 ≤ n → twobladeMaxNullity n < bdiMaxAnnihilator n) ∧
  (∀ n, 4 ≤ n → (twobladeMaxNullity n = bdiMaxAnnihilator n ↔ n = 4))

abbrev T2cStmt : Prop :=
  (∀ n, 3 ≤ n → totalNullityMass n = 8 * (2 ^ (n - 1) - 1) * (2 ^ (n - 2) - 1) * (2 ^ (n - 3) - 1)) ∧
  (∀ n, 3 ≤ n → nullityHist n 0 = nonZDCountFormula n)

abbrev T2dStmt : Prop :=
  (∀ n m, 3 ≤ n → 1 ≤ m → nullityHist (n + 1) (8 * m) = 2 * nullityHist n (4 * m)) ∧
  (∀ n m, 3 ≤ n → 8 * m < 2 ^ n - 4 → nullityHist (n + 1) (2 ^ n - 4 - 8 * m) = 2 * nullityHist n (4 * m)) ∧
  (∀ n k, 3 ≤ n → 1 ≤ k → 4 * k < 2 ^ n - 4 →
    nullityHist (n + 1) (4 * k) = nullityHist (n + 1) (2 ^ n - 4 - 4 * k))

abbrev T2eStmt : Prop :=
  (∀ n, 3 ≤ n → nullityHist (n + 1) (2 ^ n - 4) = 2 * nonZDCountFormula n) ∧
  (∀ n, 4 ≤ n → nullityHist (n + 1) (2 ^ n - 4) = nullityHist (n + 1) 4 + 3 * (2 ^ n - 2))

abbrev T2fStmt : Prop :=
  (∀ n, 4 ≤ n → nullityHist n (2 ^ (n - 2)) = 42 * 2 ^ (n - 4)) ∧
  (∀ n flipMask, 4 ≤ n → nullityHistGamma n flipMask (2 ^ (n - 2)) = 42 * 2 ^ (n - 4))

abbrev T3aStmt : Prop :=
  (∀ n a b, a < 2 ^ n → b < 2 ^ n → rightCompat (n + 1) a b = rightCompat n a b) ∧
  (∀ n a b, a < 2 ^ n → b < 2 ^ n → rightCompat (n + 1) (a + 2 ^ n) (b + 2 ^ n) = rightCompat n a b) ∧
  (∀ n a b, 3 ≤ n → a < 2 ^ n → b < 2 ^ n →
    rightCompat (n + 1) a (b + 2 ^ n) = decide (a = 0 ∨ b = 0 ∨ a = b)) ∧
  (∀ n j, 4 ≤ n → j < 2 ^ n →
    ((∀ x, x < 2 ^ n → x ≠ j → rightCompat n j x = true) ↔ (j = 0 ∨ j = 2 ^ (n - 1))))

abbrev T3bStmt : Prop :=
  (∀ n, 3 ≤ n → ∀ S, isCompatClique n S → S.length ≤ n + 5) ∧
  (∀ n, 3 ≤ n → isCompatClique n (cdMaxClique n) ∧ (cdMaxClique n).length = n + 5)

abbrev T3cStmt : Prop :=
  ((3 + 5 = hurwitzRadon 3) ∧ (4 + 5 = hurwitzRadon 4) ∧ (5 + 5 = hurwitzRadon 5)) ∧
  (∀ n, 6 ≤ n → n + 5 < hurwitzRadon n ∧ n - 5 ≤ hurwitzRadon n - (n + 5))

abbrev T3dStmt : Prop :=
  (∀ n SR, isCompatClique n SR → isNormMultPair n (List.range (2 ^ n)) SR) ∧
  (∀ n, 4 ≤ n →
    isNormMultPair n (List.range (2 ^ (n - 1))) (doubledRightWitness n) ∧
    (doubledRightWitness n).Nodup ∧
    (doubledRightWitness n).length = 2 * (n + 4))

abbrev T4aStmt : Prop :=
  (countAffinePlanes4 = 140 ∧
   countBadAffinePlanes4 = 42 ∧
   countNormMult4Eq10 = 42 ∧
   countNormMult4Ge11 = 0 ∧
   countNormMult4Eq10WithLo 8 = 7 ∧
   countNormMult4Eq10WithLo 5 = 28 ∧
   countNormMult4Eq10WithLo 2 = 7) ∧
  (∀ m, m < 65536 → 11 ≤ popcount16 m → isNormMultMask 4 m = false) ∧
  (∀ a b c d, a < b → b < c → c < d → d < 16 →
    (a ^^^ b ^^^ c = d) → isBadAffinePlane 4 a b c d = true →
    1 ≤ a ∧ b ≤ 7 ∧ 9 ≤ c ∧ d ≤ 15)

abbrev T4bStmt : Prop :=
  (∀ i j k l s t, i < 16 → j < 16 → i ≠ j → k ≠ l →
    bladeProdCoord4 i j k l s t =
      cdMulCoordGamma 4 0 (twobladeVec i j) (signedBladeVec k l s) t) ∧
  sedenionAssessors.length = 42 ∧
  sedenionAssessors.all (fun p => (sedenionAssessors.filter (boxKiteAdj p)).length == 4) = true ∧
  ([9, 10, 11, 12, 13, 14, 15].all fun s =>
    let comp := sedenionAssessors.filter (fun p => p.1 ^^^ p.2 == s)
    comp.length == 6 &&
    comp.all (fun p => (comp.filter (boxKiteAdj p)).length == 4)) = true ∧
  sedenionAssessors.all (fun p =>
    sedenionAssessors.all (fun q => !boxKiteAdj p q || (p.1 ^^^ p.2 == q.1 ^^^ q.2))) = true ∧
  popcount16 511 = 9 ∧
  isNormMultMask 4 511 = true

abbrev T4cStmt : Prop :=
  (let profs := (List.range 16).map (fun fl =>
     (nullityHistGamma 4 fl 0, nullityHistGamma 4 fl 4, nullityHistGamma 4 fl 8))
   (profs.count (63, 42, 0) = 1) ∧
   (profs.count (49, 42, 14) = 1) ∧
   (profs.count (31, 42, 32) = 7) ∧
   (profs.count (25, 42, 38) = 7)) ∧
  (let profs := (List.range 32).map (fun fl =>
     (nullityHistGamma 5 fl 0, nullityHistGamma 5 fl 4,
      nullityHistGamma 5 fl 8, nullityHistGamma 5 fl 12,
      nullityHistGamma 5 fl 16))
   (profs.count (171, 84, 84, 126, 0) = 1) ∧
   (profs.count (141, 126, 84, 84, 30) = 1) ∧
   (profs.count (127, 28, 84, 182, 44) = 1) ∧
   (profs.count (113, 182, 84, 28, 58) = 1) ∧
   (profs.count (91, 100, 84, 110, 80) = 7) ∧
   (profs.count (79, 124, 84, 86, 92) = 7) ∧
   (profs.count (77, 110, 84, 100, 94) = 7) ∧
   (profs.count (65, 86, 84, 124, 106) = 7))

abbrev T4dStmt : Prop :=
  (pathionWitness14.length = 14 ∧
   pathionWitness14.Nodup ∧
   (∀ x ∈ pathionWitness14, x < 32) ∧
   isNormMultList 5 pathionWitness14 = true ∧
   chingonWitness16.length = 16 ∧
   chingonWitness16.Nodup ∧
   (∀ x ∈ chingonWitness16, x < 64) ∧
   isNormMultList 6 chingonWitness16 = true) ∧
  (∀ {R : Type} (zero one : R) (add mul : R → R → R) (neg : R → R),
    (∀ x y z, add (add x y) z = add x (add y z)) →
    (∀ x, add zero x = x) →
    (∀ x, add x zero = x) →
    (∀ x, add x (neg x) = zero) →
    (∀ x, add (neg x) x = zero) →
    (∀ x y, mul x y = mul y x) →
    (∀ x, mul x one = x) →
    (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) →
    (∀ x y z, mul (add x y) z = add (mul x z) (mul y z)) →
    (∀ x y, mul (neg x) y = neg (mul x y)) →
    (∀ x y, mul x y = zero → x = zero ∨ y = zero) →
    ∀ c, mul c c = one → c = one ∨ c = neg one) ∧
  (∀ c : Int, c * c = 1 ↔ c = 1 ∨ c = -1) ∧
  (∀ z : GaussInt, z.mul z = GaussInt.one ↔ z = GaussInt.one ∨ z = GaussInt.negOne)

abbrev T4eStmt : Prop :=
  (∀ m, m < 2 ^ 32 → isNormMultMask 5 m = true → popcount32 m ≤ 14) ∧
  (∀ m, m < 2 ^ 32 → isNormMultMask 5 m = true → popcount32 m = 14 →
    popcount16 (m % 65536) = 7 ∧ popcount16 (m / 65536) = 7) ∧
  (∀ S : List Nat, S.Nodup → isNormMultPair 5 S S →
    S.length ≤ 14 ∧
    (S.length = 14 →
      (S.filter (fun x => decide (x < 16))).length = 7 ∧
      (S.filter (fun x => decide (16 ≤ x))).length = 7))

abbrev T4fStmt : Prop :=
  nullityHistGamma 6 56 0 = 257 ∧
  nullityHistGamma 6 56 4 = 422 ∧
  nullityHistGamma 6 56 8 = 364 ∧
  nullityHistGamma 6 56 12 = 336 ∧
  nullityHistGamma 6 56 16 = 168 ∧
  nullityHistGamma 6 56 20 = 0 ∧
  nullityHistGamma 6 56 24 = 56 ∧
  nullityHistGamma 6 56 28 = 172 ∧
  nullityHistGamma 6 56 32 = 178

abbrev T5aStmt : Prop :=
  ∀ n, 4 ≤ n → ∀ i j, 0 < i → i < j → j < 2 ^ n →
    let v := twobladeNullity n i j
    let m := v / 4
    ((4 ≤ v → v ≤ 2 ^ (n - 1) - 4 →
        (i ^^^ j).testBit (n - 1) = m.testBit 0) ∧
     (∀ d, 1 ≤ d → d ≤ n - 4 →
        2 ^ (d + 1) ≤ v → v ≤ 2 ^ (n - 1) - 2 ^ (d + 1) - 4 →
        (i ^^^ j).testBit (n - 1 - d) = xor (m.testBit (d - 1)) (m.testBit d)))

abbrev T5bStmt : Prop :=
  ∀ n, 6 ≤ n →
    (∀ v, 2 ^ (n - 2) < v → v < 3 * 2 ^ (n - 3) →
      nullityHistGamma n (2 ^ n - 8) v = 0) ∧
    nullityHistGamma n (2 ^ n - 8) (2 ^ (n - 2)) = 42 * 2 ^ (n - 4) ∧
    0 < nullityHistGamma n (2 ^ n - 8) (3 * 2 ^ (n - 3))

abbrev T5cStmt : Prop :=
  ∀ n, 6 ≤ n →
    (∀ f, f < 2 ^ n → (hasInteriorMod4Gap n f ↔ isGappedMask n f = true)) ∧
    countPred (isGappedMask n) (2 ^ n) = 2 ^ (n - 3) - 4

abbrev T6aStmt : Prop :=
  ∀ n (σ : Nat → Nat → Int), (∀ a b, σ a b = 1 ∨ σ a b = -1) →
    ∀ x, oddCoordSum n x →
      (∀ y t, t < 2 ^ n → (twistedMul n σ x (twistedMul n σ x y) t - y t) % 2 = 0) ∧
      (∀ y t, t < 2 ^ n → (twistedMul n σ (twistedMul n σ y x) x t - y t) % 2 = 0) ∧
      (∀ f u v t, twistedMul n (cdSignGamma n f) u v t = cdMulCoordGamma n f u v t)

abbrev T6bStmt : Prop :=
  ∀ n flipMask x, oddCoordSum n x →
    (∃ (B : Nat → Nat → Int) (Δ : Int), Δ % 2 = 1 ∧
      ∀ i, i < 2 ^ n → ∀ j, j < 2 ^ n →
        matMulInt (2 ^ n) B (leftMulMat n flipMask x) i j = if i == j then Δ else 0) ∧
    (∃ (B : Nat → Nat → Int) (Δ : Int), Δ % 2 = 1 ∧
      ∀ i, i < 2 ^ n → ∀ j, j < 2 ^ n →
        matMulInt (2 ^ n) B (rightMulMat n flipMask x) i j = if i == j then Δ else 0) ∧
    (∀ y, (∀ t, t < 2 ^ n → cdMulCoordGamma n flipMask x y t = 0) →
      ∀ t, t < 2 ^ n → y t = 0) ∧
    (∀ y, (∀ t, t < 2 ^ n → cdMulCoordGamma n flipMask y x t = 0) →
      ∀ t, t < 2 ^ n → y t = 0)

abbrev T6cStmt : Prop :=
  ∀ n flipMask,
    (∀ (S : List Nat) (ε : Nat → Int),
      S.length % 2 = 1 →
      (∀ a ∈ S, a < 2 ^ n) →
      (∀ a ∈ S, ε a = 1 ∨ ε a = -1) →
      oddCoordSum n (signedBladeSum S ε) ∧
      (∀ y, (∀ t, t < 2 ^ n → cdMulCoordGamma n flipMask (signedBladeSum S ε) y t = 0) →
        ∀ t, t < 2 ^ n → y t = 0) ∧
      (∀ y, (∀ t, t < 2 ^ n → cdMulCoordGamma n flipMask y (signedBladeSum S ε) t = 0) →
        ∀ t, t < 2 ^ n → y t = 0)) ∧
    (∀ (x y : Nat → Int),
      (∃ t, t < 2 ^ n ∧ y t ≠ 0) →
      ((∀ t, t < 2 ^ n → cdMulCoordGamma n flipMask x y t = 0) ∨
       (∀ t, t < 2 ^ n → cdMulCoordGamma n flipMask y x t = 0)) →
      sumInt x (2 ^ n) % 2 = 0)

abbrev AllTerraceTheoremsStmt : Prop :=
  T1aStmt ∧ T1bStmt ∧ T1cStmt ∧ T1dStmt ∧ T1eStmt ∧ T1fStmt ∧
  T2aStmt ∧ T2bStmt ∧ T2cStmt ∧ T2dStmt ∧ T2eStmt ∧ T2fStmt ∧
  T3aStmt ∧ T3bStmt ∧ T3cStmt ∧ T3dStmt ∧
  T4aStmt ∧ T4bStmt ∧ T4cStmt ∧ T4dStmt ∧ T4eStmt ∧ T4fStmt ∧
  T5aStmt ∧ T5bStmt ∧ T5cStmt ∧
  T6aStmt ∧ T6bStmt ∧ T6cStmt

end
end Challenge

namespace CDTerrace.Palomar

open Challenge

public theorem prove_t1a : T1aStmt := by sorry
public theorem prove_t1b : T1bStmt := by sorry
public theorem prove_t1c : T1cStmt := by sorry
public theorem prove_t1d : T1dStmt := by sorry
public theorem prove_t1e : T1eStmt := by sorry
public theorem prove_t1f : T1fStmt := by sorry
public theorem prove_t2a : T2aStmt := by sorry
public theorem prove_t2b : T2bStmt := by sorry
public theorem prove_t2c : T2cStmt := by sorry
public theorem prove_t2d : T2dStmt := by sorry
public theorem prove_t2e : T2eStmt := by sorry
public theorem prove_t2f : T2fStmt := by sorry
public theorem prove_t3a : T3aStmt := by sorry
public theorem prove_t3b : T3bStmt := by sorry
public theorem prove_t3c : T3cStmt := by sorry
public theorem prove_t3d : T3dStmt := by sorry
public theorem prove_t4a : T4aStmt := by sorry
public theorem prove_t4b : T4bStmt := by sorry
public theorem prove_t4c : T4cStmt := by sorry
public theorem prove_t4d : T4dStmt := by sorry
public theorem prove_t4e : T4eStmt := by sorry
public theorem prove_t4f : T4fStmt := by sorry
public theorem prove_t5a : T5aStmt := by sorry
public theorem prove_t5b : T5bStmt := by sorry
public theorem prove_t5c : T5cStmt := by sorry
public theorem prove_t6a : T6aStmt := by sorry
public theorem prove_t6b : T6bStmt := by sorry
public theorem prove_t6c : T6cStmt := by sorry
public theorem prove_all_terrace_theorems : AllTerraceTheoremsStmt := by sorry

end CDTerrace.Palomar

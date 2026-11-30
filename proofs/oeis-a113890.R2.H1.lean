import OMAReductions.R_oeis_a113890_R2
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! ECPP certificates for the two explicit A113890 candidates, generated with PARI/GP. -/

-- Credit: @lnv-louis, @KoaOkano

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The elliptic curve addition, scalar replay and reduction proofs are adapted
from HexECPP and HexECPPTheory, commit 3a1b9813b1d1876ae0c89f5cfc20da05547bd854
of https://github.com/kim-em/hex-dev. This adaptation counts affine points
over a prime field, checks a stronger numerical bound and batches modular inverses.
-/
namespace A113890Certificate



/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/

def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/

def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/

def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/

def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => A113890Certificate.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/

def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u :: rest := inverses | none
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- A candidate inverse produced by the Euclidean algorithm. Every use is checked. -/
def invFuel (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ _ _ u _ => u)
    (fun _ go n r s u v =>
      bif Nat.beq s 0 then u
      else go n s (r % s) v ((u + n - (r / s * v % n)) % n)) fuel

def invCandidate (n d : ℕ) : ℕ :=
  invFuel (2 * n.log2 + 3) n n d 0 1



def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/

def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

/-- A successful division branch returns canonical coordinates. -/
theorem addWithInverse_canonical {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point} (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    R.canonical n = true := by
  unfold addWithInverse at h
  cases ws with
  | nil => simp at h
  | cons u tail =>
    simp only at h
    split at h
    · simp at h
    · cases h
      simp [Point.canonical, modSub_lt hn]

/-- A successful division branch used exactly the next checked witness. -/
theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, ws = u :: rest ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  cases ws with
  | nil => simp [addWithInverse] at h
  | cons u tail =>
    by_cases hu : u < n ∧ d * u % n = 1
    · have hbool : (u < n && d * u % n == 1) = true := by
        simp [hu.1, hu.2]
      simp only [addWithInverse, hbool, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨u, rfl, hu.1, hu.2, rfl⟩
    · have hbool : (u < n && d * u % n == 1) = false := by
        apply eq_false_of_ne_true
        intro htrue
        simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at htrue
        exact hu htrue
      simp [addWithInverse, hbool] at h




/-- Replay the remaining `bits` of `q`, from high index to low index. -/

def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/

def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q ((q.log2 + 1)) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/

def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q ((q.log2 + 1)) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]




open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  let : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  let : Fact p.Prime := ⟨prime⟩
  let : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'




open WeierstrassCurve

/-- Over a finite ring, the nonsingular affine points and infinity form a
finite type, via Mathlib's nonsingular-point equivalence. -/
noncomputable instance pointFintype {F : Type*} [CommRing F] [Fintype F]
    (W : WeierstrassCurve.Affine F) : Fintype W.Point := by
  classical
  letI : Fintype (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd}) :=
    Fintype.ofEquiv
      (Option {xy : F × F // W.Nonsingular xy.fst xy.snd}) (Equiv.refl _)
  exact Fintype.ofEquiv
    (WithZero {xy : F × F // W.Nonsingular xy.fst xy.snd})
    (W.nonsingularPointEquiv).symm




/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  let : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)




/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ ((q.log2 + 1))
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ (q.log2 + 1)) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ (q.log2 + 1)) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (Nat.lt_log2_self (n := q))] using hrep

/-- Arithmetic on numerator-denominator pairs for generating candidate inverses in bulk. -/
abbrev Fr := ℕ × ℕ

def frMul (n : ℕ) (x y : Fr) : Fr := (x.1*y.1%n, x.2*y.2%n)
def frSub (n : ℕ) (x y : Fr) : Fr := (modSub n (x.1*y.2) (y.1*x.2), x.2*y.2%n)
def frAdd (n : ℕ) (x y : Fr) : Fr := ((x.1*y.2+y.1*x.2)%n, x.2*y.2%n)
def frDiv (n : ℕ) (x y : Fr) : Fr := (x.1*y.2%n, x.2*y.1%n)
abbrev RP := Option (Fr × Fr)
abbrev Batch := ℕ × List (ℕ × ℕ × ℕ)

/-- Each prospective affine denominator contributes a numerator and denominator to the batch. -/
def frPointAdd (n a : ℕ) (P Q : RP) (st : Batch) : RP × Batch :=
  match P, Q with
  | none, _ => (Q, st)
  | _, none => (P, st)
  | some (x,y), some (z,w) =>
    let dx := frSub n z x
    let tangent := Nat.beq dx.1 0
    bif tangent && Nat.beq (frAdd n y w).1 0 then (none, st)
    else
      let d := bif tangent then frMul n (2,1) y else dx
      let v := bif tangent then frAdd n (frMul n (3,1) (frMul n x x)) (a,1) else frSub n w y
      let k := frDiv n v d
      let x' := frSub n (frSub n (frMul n k k) x) z
      let y' := frSub n (frMul n k (frSub n x x')) y
      (some (x',y'), (st.1*d.1%n,(d.2,d.1,st.1)::st.2))

def frLoop (n a q : ℕ) (Q : RP) : ℕ → RP → Batch → Batch
  | 0, _, st => st
  | k+1, P, st =>
    let (D, st) := frPointAdd n a P P st
    let (S, st) := bif q.testBit k then frPointAdd n a D Q st else (D,st)
    frLoop n a q Q k S st

def batchFinish (n : ℕ) (ws : List (ℕ × ℕ × ℕ)) (v : ℕ) (acc : List ℕ) : List ℕ :=
  match ws with
  | [] => acc
  | (u,d,k)::tail => batchFinish n tail (v*d%n) ((u*v%n*k%n)::acc)

def autoTrace (n a x y q : ℕ) : List ℕ :=
  let st := frLoop n a q (some ((x,1),(y,1))) (q.log2+1) none (1,[])
  batchFinish n st.2 (invCandidate n st.1) []
theorem card_short_le (p a b : ℕ) [Fact p.Prime] :
    Fintype.card (shortCurve p a b).toAffine.Point ≤ 2 * p + 1 := by
  classical
  let f : (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have fi : Function.Injective f := by
    intro P Q h
    cases P with
    | zero => cases Q <;> simp_all [f]
    | some x y hy =>
      cases Q with
      | zero => simp [f] at h
      | some z w hw =>
        have hp := Option.some.inj h
        have hx : x = z := congrArg Prod.fst hp
        subst z
        have hsign : (y.val ≤ (-y).val) ↔ (w.val ≤ (-w).val) := by
          exact decide_eq_decide.mp (congrArg Prod.snd hp)
        have e1 := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
        have e2 := (WeierstrassCurve.Affine.equation_iff ..).mp hw.1
        simp [shortCurve] at e1 e2
        have hysq : y ^ 2 = w ^ 2 := e1.trans e2.symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hysq with hsame | hneg
        · subst w; rfl
        · subst y
          simp only [neg_neg] at hsign
          have hwv : (-w).val = w.val := by omega
          have hw' := ZMod.val_injective p hwv
          simp only [hw']
  have bound := Fintype.card_le_of_injective f fi
  simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm] using bound

def checkRough (n a b x y u q : ℕ) (ws : List ℕ) : Bool :=
  3 < n && (n % 6 == 1 || n % 6 == 5) &&
  onCurve n a b x y && (4*a*a*a+27*b*b)*u % n == 1 &&
  2*Nat.sqrt n + 1 < q && replayDone n a b q (.affine x y) ws

theorem rough_sound {n a b x y u q : ℕ} {ws : List ℕ}
    (hq : q.Prime) (h : checkRough n a b x y u q ws = true) : n.Prime := by
  simp only [checkRough, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hm⟩, hc⟩, hd⟩, hsize⟩, hr⟩ := h
  by_contra hnp
  let p := Nat.minFac n
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hsmall : p ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnp)
  have h3 := prime_divisor_gt_three hp hdvd hm
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep hp h3 hdvd hd hc
  have hzero : q • P = 0 :=
    replay_zero hdvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  have hl := prime_order_le_card hq hP0 hzero
  have hu := card_short_le p a b
  omega

/-- Recover the constant coefficient from the point and verify a complete step. -/
def compactCheck (n a x y q : ℕ) : Bool :=
  let b := modSub n (y*y) (x*x*x+a*x)
  let d := (4*a*a*a+27*b*b) % n
  checkRough n a b x y (invCandidate n d) q (autoTrace n a x y q)

theorem compact_sound (n a x y q : ℕ) (hq : q.Prime)
    (h : compactCheck n a x y q = true) : n.Prime :=
  rough_sound hq h

end A113890Certificate

namespace A113890Order

/-- Modular exponentiation by repeated squaring, with fuel; the fuel-free fallback is exact. -/
def pmf : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, e, m => a ^ e % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 0 then pmf f (a * a % m) (e / 2) m
    else a * pmf f (a * a % m) (e / 2) m % m

theorem pmf_eq (f a e m : ℕ) : pmf f a e m = a ^ e % m := by
  induction f generalizing a e with
  | zero => rfl
  | succ f ih =>
    simp only [pmf]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]
      congr 2; omega
    · rw [ih, Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_two, ← pow_mul,
        ← pow_succ']
      congr 2; omega


def test (N b : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) &&
  (pmf (Nat.size F + 1) b F N == 1) &&
  L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)

theorem sound {N b : ℕ} {L : List (ℕ × ℕ)} (h : test N b L = true)
    (hL : ∀ x ∈ L, x.1.Prime) : N.Prime := by
  let F := (L.map (fun x => x.1 ^ x.2)).prod
  change (decide (2 ≤ N ∧ 0 < F ∧ N ≤ F^2) && (pmf (Nat.size F+1) b F N == 1) &&
    L.all (fun x => Nat.gcd (pmf (Nat.size F+1) b (F/x.1) N + N - 1) N == 1)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,pmf_eq] at h
  obtain ⟨⟨⟨hN,hF,hsize⟩,hpow⟩,hfac⟩ := h
  by_contra hcomp
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have hd : r ∣ N := Nat.minFac_dvd _
  have hn0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
  have reduce (v : ℕ) : ((v % N : ℕ) : ZMod r) = (v : ZMod r) := by
    have he := Nat.mod_add_div v N
    have he' := congrArg (fun x : ℕ => (x : ZMod r)) he
    simpa only [Nat.cast_add,Nat.cast_mul,hn0,zero_mul,add_zero] using he'
  have hpw : (b : ZMod r)^F = 1 := by
    rw [← Nat.cast_pow,← reduce,hpow,Nat.cast_one]
  have hne : (b : ZMod r) ≠ 0 := by
    intro he;rw [he,zero_pow hF.ne'] at hpw;exact zero_ne_one hpw
  have hor : orderOf (b : ZMod r) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hpw
    intro q hq hqd he
    obtain ⟨v,hv,hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    have hqx : q=x.1 := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp (hq.dvd_of_dvd_pow hqv)
    subst q
    let z := b^(F/x.1)%N
    have hz : (z : ZMod r) = 1 := by dsimp [z];rw [reduce,Nat.cast_pow];exact he
    have hd' : r ∣ z+N-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,hz,hn0];ring
    have hh := Nat.dvd_gcd hd' hd
    change r ∣ Nat.gcd (b^(F/x.1)%N+N-1) N at hh
    rw [hfac x hx] at hh
    exact hr.not_dvd_one hh
  have hdiv := ZMod.orderOf_dvd_card_sub_one hne
  rw [hor] at hdiv
  have hlt := Nat.le_of_dvd (by have := hr.two_le;omega : 0 < r-1) hdiv
  have hsq : r^2 ≤ N := Nat.minFac_sq_le_self (by omega) hcomp
  have hh : F < r := by omega
  have hh' : F^2 < r^2 := Nat.pow_lt_pow_left hh (by decide)
  omega

end A113890Order

open A113890Certificate in
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a113890_R2.H1 := by
  have prime_1031161 : Nat.Prime 1031161 := by
      refine A113890Order.sound (N := 1031161) (b := 7) (L := [(2, 3), (3, 1), (5, 1), (13, 1), (661, 1)])
        (by decide +kernel) ?_
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)

  have prime_114167780436667 : Nat.Prime 114167780436667 := by
      refine A113890Order.sound (N := 114167780436667) (b := 3) (L := [(2, 1), (3, 1), (11, 1), (239, 1), (7019, 1), (1031161, 1)])
        (by decide +kernel) ?_
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact prime_1031161

  have cert240_31 : Nat.Prime 0xa409f0cf3e4e299ddd09037 :=
      compact_sound _ 0x0
        0x1c3cc6928c0fa50db0eb8ff
        0x28b52e321ce074ca21a0ece
        _ prime_114167780436667 (by decide +kernel)

  have cert240_30 : Nat.Prime 0x9d622a281136c9117767c30dd326b40b4e2b1 :=
      compact_sound _ 0x0
        0x3b65f050c7d6b61b4bc32b3b5a3a702d9b280
        0xd632a295c69fdc348918ca3431f37e11f4d
        _ cert240_31 (by decide +kernel)

  have cert240_29 : Nat.Prime 0xa57c77c5cfec2a32e82cad90b44bd87fc29c52e0b9 :=
      compact_sound _ 0x0
        0x3876fc60e83a32f7105e2745e0e4bf106e01fbcea6
        0x8cbb0bfd7649198c3abf54230cfbce57d2016a4d04
        _ cert240_30 (by decide +kernel)

  have cert240_28 : Nat.Prime 0x570a378877c12a2065ca0a5af70ff898b2720ee0703a97ec41e7dd :=
      compact_sound _ 0x0
        0x97679dca5f50fc8616b3dffc8b49cc6bc75a60f8a3d231b3a3dcd
        0x4dd925e8586869fe0d55a0f49462dc0eddccb69444135cfe6f1996
        _ cert240_29 (by decide +kernel)

  have cert240_27 : Nat.Prime 0x366662b54ad8ba543f9e4678da66a92600640ad5e753d75240a96d9 :=
      compact_sound _ 0x3286ae591cc64af8cdedb9fe311f96a38a843d53910da91b9e32581
        0x29bfb744ec64dae6397016f368d4bb324c8eaade72ca6288a8cb179
        0xfeb2a3b935fbf339dbc43fee0f03c2f99402374268450df5b67415
        _ cert240_28 (by decide +kernel)

  have cert240_26 : Nat.Prime 0x716195ee31361ef2464342960195ca336ff79a8127dcb25c87c81d0b6160d :=
      compact_sound _ 0x410a1b04b8d3be089308ad41d986ca5af9ad585728c35c71cf0d6f6d507e9
        0x134457c5f995cac8873a8893bf70f76e3e9aaf3c91eabfacd85c1e91cdc79
        0x1f00c1aca5d3e362d4f4571dc9aadcb0a820fa6ea54b8720861ae2b8a876b
        _ cert240_27 (by decide +kernel)

  have cert240_25 : Nat.Prime 0x9e63f312df7f3afb3367b5e4cdf6e09911faaabc59f52c3a30d41b5c1e0f7e31 :=
      compact_sound _ 0x878e5c338dea9f3bb2c69e9da19d4f69783eb9484383438835d808801c2ae995
        0x12c908f243ae2a32b72080490fb92423c467ad2f1bf2fb669f4d89c2ec2c0d4c
        0x34be4602336822624a422ce842dc8b6fc90f50394ddc43bba273ccc08a68e76d
        _ cert240_26 (by decide +kernel)

  have cert240_24 : Nat.Prime 0x3cdee55046c84348bdd76155386f5a7c9470145918fb79d0dfd99508bf008c6964e1 :=
      compact_sound _ 0x2f4bb70a1f885f30cfaa3f759c1bbfdb8919e7b9594116fa639303674c75f668e2ed
        0x369cb3064571e5cefef9b3c877e658184203043014490f7951affc7674b8cc91f9d0
        0x2d9b0c6fbdb327c2145211597851f19ddb21d9e56e3a483138ba5450d6ec794aacf4
        _ cert240_25 (by decide +kernel)

  have cert240_23 : Nat.Prime 0x2f44ccd30c2ecd35d3e29b56edbc7a789d336d8e338b8c5165364d2b093ffd7ca4207a8891 :=
      compact_sound _ 0x21e4bb122b32bfe2f6934dc934329280f42aa3715051d35543ff20a8ad253bd0de91256212
        0x138fbd22c7211738721c4152c4b3d043b1e242a62facbbf06f2afe5f6a3db9032e2f5040ce
        0xc9c0599de9b989f334fa6ad6ce41e79ec7ba9a8715a70fdcf69a104bc56dff5611d522968
        _ cert240_24 (by decide +kernel)

  have cert240_22 : Nat.Prime 0x8673cb76e55244f1763eb7deaffe5aaca92a7595cddf894aa78320c439f20a482bb91aa9a6ef06af :=
      compact_sound _ 0x8673cb76e55244f1763eb7deaffe5aaca92a7595cddf894aa78320c439f20a482bb91885d58f06af
        0x3c6f848038055b4588f29920c5ce1bbcb4ad7b4a5a0290988d2ef17db303ae1e8cfad68ac2caab12
        0x268520eaa9ffbca00a5ac43109347254eb348855e08ccc87979c932342b7819c878972961ed083ad
        _ cert240_23 (by decide +kernel)

  have cert240_21 : Nat.Prime 0x7bda3a0057d76f848e816e3b235bd6e4988ff4501848364128b79c6a8e5b766cf3656a4b7c86b9a33d386610cf9bd :=
      compact_sound _ 0x1780c7e720630c37ed46cfe98cf12b74979bc35bb0a56d7cb9d2deddebd6e24efb6038fc81f91bc2e662237f43f76
        0x33a0124817bd2db100b2f65d9c70307c55df6c795e0ac51c62f6af224e993cec3f27291141604046176c81decafc4
        0x15c8bb25dce2ad1b112418352b1fda5f4642e94b92d3deb506482813a6bce72a8f36141d7916a4a1879a503d7b50a
        _ cert240_22 (by decide +kernel)

  have cert240_20 : Nat.Prime 0x1de8307c3c783a49bdecbe9fd76070304f41ba03b655e4b4b0dfa319334b3d7d0678a05af22f244ffe702f5e3d63f601dd6d9 :=
      compact_sound _ 0x1
        0x183c8e6eda29bd66c82949063858156dec0bad3df21f7c8e206a83faab3da69a0fa764f420cb2d3013306dbaf982ff8670bc8
        0x10eb957a978ec6dd61c767f4d05f91a891c17b69ba4b1a288bb6f40fd9b7caa4fd2aefdc96fb901c941b5a95880287ac542
        _ cert240_21 (by decide +kernel)

  have cert240_19 : Nat.Prime 0x3f8d6708007f7bdcb3971513a9acee66a86bab47e37685fff7cb6ae8b0bb005a497f824acc8ed16eefd419b29c65992c061c31 :=
      compact_sound _ 0x1c2a6eec19911f2bc1501a999513c98550e652d640545e672f854653f6f89f24d250493501881fd7016cc2c3bcd6594ea72e52
        0xa2df5842e6e87d852b8cbd81f50f1a634a6920dd1f8b92f2c53f67aac559593f82164a1a2f7127a185df1d793754835cd401
        0x1c334008db0e067f0566f6a123e2bd4d9849aebd8cfba0f4b511c229386dc397ecfdc1148d66be6cf011ee67855216d754e8d5
        _ cert240_20 (by decide +kernel)

  have cert240_18 : Nat.Prime 0x5122b24d8342c14d9f771df47e5abacc277c954763314ccaed8633ce538b68e64786ceb6a9879db8d2b87cbb3e71878eb10581f79d :=
      compact_sound _ 0x1
        0x2de7c2f7dddeacaab7f65ee3acd3d808c94c85cc78f51d0d845d9c6847bb80e6efec7d4a035e32f5d9a8dffee970bc702b5f5c34f2
        0xf58ed33a006ad91a6486d37e227dd3fc5cf23620237c9763cdd66724b8873a5f730f9d731c1f923c5a1ea051ab29a69d558a26ab2
        _ cert240_19 (by decide +kernel)

  have cert240_17 : Nat.Prime 0x22765539d6fbceb82c3ca62d056305db344154598ac0bd79563a63eaf6e4b90185e5528a2b1e698d13ad36f78fd1db0f900aa4e56c2e34d3 :=
      compact_sound _ 0x1c80091cc0034fef2399891087dd64707270736de08cc9a967e56e357501c922c9d47db2ee9c63826409df16b6f1de1561bf75c0ec90d814
        0x120b1b8600d631cd486f027ecf720f1688be6d19b938cd9fed009e285fb690bbee04c7d9b2074a7dad6e1192d7696add7028879c862164e9
        0x12ef74c413ec5462e571d5f3573467c1f0d809be2e765541af2e50451c8e2bd03e82f0e561ae46e6a079b04c6bccd643a92c1b408674b79
        _ cert240_18 (by decide +kernel)

  have cert240_16 : Nat.Prime 0x185daa41e50009283746e17dd4cf0323fbf230a34f1a45f6c9f748a5294dd68b23307613f0749649e10e6cabd32ed40dd7b1884eca19bcbd6b :=
      compact_sound _ 0x17ac1a64b223b6316af630442ec0bb1080a29be8417668b36ea7298eb3edabf23ac6b41fd826fc8847cd31e4d148212050f5a74976840d5f48
        0x16bb6d5ef3dfb75a7ba2a10683a7747865399dcef9e0e0e70fb6755f6c672ab9e695fc5019f07370a3f4f193efbeff69d5bac0a8c39c751691
        0x5053ad58b00c96161856e72ac780615d10b13d24822eb4162f758743071d33bd8cdee56503121c7b1079ba68e77aba8eb6748ab381c97d21c
        _ cert240_17 (by decide +kernel)

  have cert240_15 : Nat.Prime 0xc7b73a953b51db0e71942a1fb15b086de2058e49914e0996604baea04007a6eb61f6ffcca883ba4bdc8bec056041469b2dedcfc763c97a241e5bb :=
      compact_sound _ 0x7bcf54488000c43d06c861085f44c695ea6814e92442eec38439e1fa07f205cb0422b1e8824895c6853f8f6dd938d8e11f7730aef6da7c2ffe41a
        0x9e7731f26cf003d8b5c524dd6325992d2a3dce471419abd080b8d0e2fde45b34250e1c5b38cf9ae674fa50c986504e6086c88cc008683f4ab41d4
        0x1c14b8a385fafa1fe31e26cda187b3bf8a6c8d5c0ce4360004a15191b9bafd22e9e16d4dc8e51ae757c0bcdf1771cf71c7f9f353fcd98ac2c56b0
        _ cert240_16 (by decide +kernel)

  have cert240_14 : Nat.Prime 0x2340a7a7376882da9cac572f781e418ce5555b0d9c55f6513b1f5be2e94c9ca657c46f41ae78db36c6c32da3befba7bd97f2582c901fdedf875bed3f :=
      compact_sound _ 0x6c644c337ddf69be0f2ab562e5cf2793378b65205fcc4a00883d1696c27db9d679274d2983f762725632d8486b451a81f7b495459f2d9661ea1fd98
        0x144289fec4e09bb64a6e3aa445b453db793f333e4f3839de1bd8a9a751cbb1c4f047ef78b309194147c06d7bf1094ee90b7344e5816dc07403170ffd
        0x111c204160f0a913c834eab142602491176a1fbc66caba26742746e929edd320dc18e492cac2985018b8816457caf5f6a84d8764526c2a184936250d
        _ cert240_15 (by decide +kernel)

  have cert240_13 : Nat.Prime 0x3b7d1aea2d805cd0e862d3201ab30e9dc30009a6f7d10fa913c4eb0ee9b123a8e9d6402cb30b4ad9912f1843500507fea4469f52f141f7784f2604ad9 :=
      compact_sound _ 0x0
        0x2e5eb5e0af4e659aa45f108e54f97b24b2698655c0772091032066ad17d7cfa1e7a09a3adee36bc849b1e42928dc1fbfb89974b4e00e472dcac71f022
        0x1a2410c0b73db9fb3fcfee7e2be9c62df47d70921380899c4e4d94c423e26ed51ac81b6324fc165c454bc71d212338f3ecaf687db48ba2cf86ea74ea3
        _ cert240_14 (by decide +kernel)

  have cert240_12 : Nat.Prime 0x3b7c3bb356b5f38bc69ed959e301154f2cc5270b609976c6bba1022845b013de7a7e19590fbc130844acd9f1448fe09cc2943c854c90c219151a2ef0e9245dae3 :=
      compact_sound _ 0x37f6d5169a7937302802fe327271b442cbdf1ddace7f2f01970b0b4e9c58ed0bfbbf4f9bae581d28769d2f3cd23c3cdaa16a0aebdba070d2ead0f234a19f2a3bb
        0x25e7b83261bf5c16e6906a0755661629730a64da2861f93d145f3c5cc94eb88ca343d9b23521491cbef3047230676899479e5181633ef4f00a04acfc81b15aac
        0x2e759320688592657b06c487a41fbaaf33a507f08782f6a1e5850227c85cbc33f958f8b5bb8413ab758cb3459eaeba839601cb9db81eb2ccbfdf30627f43cc945
        _ cert240_13 (by decide +kernel)

  have cert240_11 : Nat.Prime 0x41047b087203e7789a3788af675877cc74906d586b30b1e0a3388b8c3362e2f2373de4adc6377dbdd059adec50b8a8cfc40cd676c80c76ff30d15e25046976e196d7abd :=
      compact_sound _ 0x0
        0x383e79c74d0917bf0da040b104afabaa26f15bb6924fe71b5a4b0867d791cfa32674624efaab71f9639d0d9ce7e376e3076dcc3431c0c4d16dd1b84061efe9795cdc1a0
        0x16784a7e72e0ee02eff9c8e08902eb9bf3ba1b9545aefb46a6861c8579cd939446619eb1cd885546d50a6ea710d5c179c44275ec9b63bc53cb0215f2dbb5f7bcae8ccc2
        _ cert240_12 (by decide +kernel)

  have cert240_10 : Nat.Prime 0x7a344f286fb44a74e3b1e93c4562242cc68d990b0132a118f32c47356cf08122ba428748e25bdf7de541c8949102b77ca0dcf611c59b27ec7a745eb0457808901a49d3abae5107 :=
      compact_sound _ 0x373da0aaa0f6990f7a8af25e2fe494004327e56c2fe477c10026b0efe90c04115eb05179f1665ef40ee6a8fa796f5d67b56b685d1cf9fbed7d40714952f4292c76b638fca5383f
        0x6b7087fcce9248a8cd4b3091f433970b8ddb94e938978cb9f070bf2e19f9ea98869e041c18988ba4bd8c1d895b29c5776742b601797d8d90b337d2cea5fad1b78eb2d05296fe
        0x2f8e9bb0e98ac4bfb3b38920a6999f3e2832208d4e10ee4f1fc34cab86156dc833b0f8846306cacd97b3bbda430c87ae50eab9b3c014bbf108452db3754f3f26fe78bd41d6e383
        _ cert240_11 (by decide +kernel)

  have cert240_9 : Nat.Prime 0x1014d002d7d2242c8951203994e565d87cfcfdf200e96b6d20e9c4346c77ec3a7aa46c19696801b7d629cb2b43493dd75a5dedce4e4b4f1147082821fde49454cdcb05dfe0c4788e799e9cd9c1d :=
      compact_sound _ 0x0
        0xf72e23dcb05d44aa3ee6d21b45c49a27617e244a74eb911154d5a4d56663052faec2f3a003750c4148e183e414c0f5c125b96a3f111a5114dd425d320681ab7444123baea6b449a9a0c2942be0
        0x4aadb3483a48b22d258da621b9dbe85c9d9473020aa20072c3f1729f7acb10a02000de8fc4c7d253eebdac2c3ea82d9d196714353e649b922cb8674559b773150d23518ed8cbb44eb47fe398ca
        _ cert240_10 (by decide +kernel)

  have cert240_8 : Nat.Prime 0x169071eba33b2c6f891717812778bdce9a851be254b144f2ade4dd84263ba71300562da90a77165cacea182b9984fda1a57b5b73771bfae423aaad20007d15e6f7fc729243ef6b3f006e2297ae805537 :=
      compact_sound _ 0x9770c56e9023ab5c1be7d04b1d998cb9d4ee85040ff2d421f768d75a167a711d8d380ca2ab5b63b5e00b380a3a3bb04a0b25531e15ec79b4b5b3d4a17fe3bd9f0b1dec9492dd979755526e88997b20c
        0x66b5173cdefce37329e1b72428a4622d1b6a9dc3bb01be279a33adee93f6e16e559aa3ddef8704ca20fd32ea03d46a2ddb536ad845e7563a47fd5b3431ca3237b3f44353c4fb9856f33cbdc1c4bf71b
        0x745b06b6dba1350f80e2368f2256dc5e1fc95a69e03d420f99278baeff0050fa8c896269147339a4eee1321955c3ea620d339745f0f8783680a5bc2e5638c1937736e8127a814bfdab55aaba5c19fae
        _ cert240_9 (by decide +kernel)

  have cert240_7 : Nat.Prime 0x1810823f0e0208565d9dfc6d04aec5bc8ffa6dccc5f07172144529ca4c1c20197c20a3fa7b3f320ef35fd4690087c8bbf383b15e6467cce15d7790a32cf8269fd036582674bb0f9b81db6ecbf3b2138db401e983 :=
      compact_sound _ 0x0
        0xc5c00d3df6e745e9cdd8d562eaa22c583ed4d1926c63042a59c942753f08e81eb80c205826d9a7fad83f6e483ddef1ced6a6d039cb02bf68aee8e260a5526088dd0d4d391213610dd01307d8b39509594783cd7
        0xf62aa2f9caaad7fa35622387734ad3cd5446777a029e8aa03b8339f4defb6f0f92a871a76babc0ecf0bc33381bc3bfcef54f09610cf499be89d4aa367fdddda1b182a663a4cdbfda4f238b9d11ee9d48575fd06
        _ cert240_8 (by decide +kernel)

  have cert240_6 : Nat.Prime 0xf0a516768c14535fa82bdc422ed3b95d9fc849ffbb646e74cab3a1e6f91940fed94667c8d077f49581c02647e453b913f4a993fb89db0e5c8111a7e657f79481e4dddf3e1d2b41ab6d6a5ab3efa12271e5266537 :=
      compact_sound _ 0x387dc5c6d52612d1484c891cda28c5eb5b5c84ba2a6c147dab4c31163d3ca43b7b9554f4486e26e564f62d8a115838fe1b45702b69e3ccf5d9826cef754979eb8ef916ff2a5122d54dcab3ff385be62f71271a06
        0x831dca24aac7688dc4f225c7e533aa30cfd7bec8c6a057634c045fc2eac86e7f3f9557f086a5c132b73fac70f5f6a900539dff70aac758627894f8f9e7ba9c90a12f952f1c63e0042e86cbcbddd5472f5a22d878
        0x449562e4a60359f19d0a448039a07b59efadeb0db42da22f7cc5d2575fa69025a9732c4dd1a0f70663733855c394a499df1c27b4848d3f90915043e3b22fe6ea19678746ef40289bd99e555b8d245d0354a67d51
        _ cert240_7 (by decide +kernel)

  have cert240_5 : Nat.Prime 0x14a2e831227b2e364ff7e2df5cec00015b57b8f8821dd8c8dbf1ef7e42947e66dab9dd9e6480896562246e60a244bd5b71d8c391531c63569c99de01edd9af1b603cb823fd5719203fcf6494cc8bbabe605fe4483381 :=
      compact_sound _ 0x130f66e99e5fcd8eaed7a04aa288196ef31c97a6ab2c9c71f2b47377200830ae1857a0b4fdf1ffa5bf09d23a60c76724f3002a25909e953598ef667463af843831221e3969a45f1b46ba1ad66d00a174f8518ab7b2d8
        0xa7b4dea7897ffcd4e79cea515f704e5331253668e7942d6c49c76a9eeaebac69c52609b94ed2445366e104e0f43090de518067389f4097d91be8528e2754610da0d0451dcd7b6a4bd6080e16a3cfec7e07bbdcf23c5
        0x1491cb7cabbba59a317665f8fc98f1e91bbb0f3fcd956df72892a37ddd129893baf0382e44c21d8bbdb8e975707e59dc57e843eb984cb17429fc00c01c3080b53f3fc8f2bb105f8ecf61a29b27c256e383ebfca9d4e
        _ cert240_6 (by decide +kernel)

  have cert240_4 : Nat.Prime 0x9c634118a2e43f0f2aa2ec971f081239071b484eb7298780ff50b62fc036c472aaa3aa499dadd39b57106ff332bb2dc919396586150eddadd15e03a45df31bd19c65cef387844200768276cb775395b21c0f7ae5beef689d5694e609f9 :=
      compact_sound _ 0x2c617cdf80324151d840a6e8513dea426a9ce390ce3c49ab0cb664a18997c6c4515875829b2a093b23b26ce973ad1495b77a794ce29f8f34b4583818b9589481387ae639202adbfc59909f71d631a2791f032d6f2506c3bda07e91d0ce
        0x4fba64630bc7a78d7aa1bc7a87688be904fd5d66bd49430c6b96885666729ccf378d56b321586f4f4b8732fb6cd0bebdff665078a6b072cc8ee9ac9596da2a995d0dc485b649dfba2cc4b2fb96aebfca3b5902c73390ca8dcd5a241540
        0x6f5f59405c9a969ed5e1576cad8737c32098a39a6bf57a10d51a49677c8f8c531273f5a9ce5ed3d2fbf663591b4aee9e67ba6724fe4b062b93cd6223d1e601c82bcbfa6dfa3d1f0d87ff2bc68f20fe2f1d9496f6b47d62538b82c73e7c
        _ cert240_5 (by decide +kernel)

  have cert240_3 : Nat.Prime 0x5dca66a24e70f2f1908a05f401d44f2dc38b14b57549200c151edfc3533ed880e4e677b87658a7d0418f13a3d284d1bb6ad6c38a6ee468ae30b32ed2e978b257f7a69ad09357848491bee7e3cab310ee1646aeba2ded54563e4ddfa8adafb1 :=
      compact_sound _ 0x197ce97f3ae1acbbdd2d071deb6df773048835ffc800b591c2ac307bcb5dcf35ae1b70b6584856a83ae6d3fedec098018f65d7ab9553d86bb044aff83d4408346f5fed673f708b934ce612e060f99035cdc871cf13d394aa243ca683fcd4ed
        0xafb52ff66790e2a845592f40b27a2f9028b90eb1d32569cffdf8bdc1112047dbd253fd8eda2225ffa75d51a6fd08053ae998970500494f5d65971068c42483ff5e3b7f1bc11bac6116da85946bfeadf8de16b954d05c462089ffa571ac386
        0x2c604658910df847cb68265a618615d4fb02170932026acadbf1f1a3e6ebf78f715bd456e0a5dd2ef8c7626ef511c3ef24c5095bc2e00208dac42e76d2c7a2c4e28923c80b71fd92a1cb6297e7071393ae39cea9239efc092cf3e00ad9ae5
        _ cert240_4 (by decide +kernel)

  have cert240_2 : Nat.Prime 0x95640b7305062b0ea153c05474cbedafea272f17b954de020ec221b48b3fa97469d8517039ccdd2797f4476ddfa89b5a4ce93eab9433142357467df6844f309ad06cae8cd0ba8e9c8764a1df430f3e611f65ab43d5ac93f3649b63c6629f56d1239 :=
      compact_sound _ 0x1f9fd3b20562f1e1a2ca0ec9597488b60c46895d9598c17318b28189485545ad54e5a7e1013d452d351ec52148c5e9671781f8ce774bb47386bf92cbc9858969ff9f8d0df2f24f21b282dd1978e754cb270858aec16074b7344d43ee4a7a7625329
        0x11b4b2193c8c1cf6bc02d5d87d347a715a40ca53f4cfaf7a951b4062e4ef5db62fe29376fc189ceee8c1d51a8b3994d9ad01995fb2f95a5c78e560235fc6cd7f2e7c8ff52f7dcf217a6bd8093ea5e1c6e6d33eb5d76e4796e0e4886a75422e345b5
        0x8873d7b126d340e0eb36d86678f8efc9f6be7c35e2e6cdd9cf9b55a5b6a02b47bc97a262d29826bd6446e87db4af2fd6e4b330358b5f07fceb2cc1160833ed5264002edf24e4f5cd79e8d7f01948fec6f961654e85a48dac8a7436a99daa6db01b
        _ cert240_3 (by decide +kernel)

  have cert240_1 : Nat.Prime 0xc25322e49d89060207d9f12ddbed442dd394f841dc1364c8ad3285d7d921cf6c6dae61eefb2f7bac80a8c0e9ebee521475a88a6ecb44641a0dc977feb24aab6559da6bcb67298980bb2df0eb50ac0077120b8101125083fce06a1ba730f3f2fd51c95 :=
      compact_sound _ 0x0
        0x244f76e03fb8a95d638da998778acba9bb879aa07e394683bb2ffe4daa1718ba14282ff3aab70f3f8b9cdf26b94dc02d190264badf0aff2726812b6d0297a70c728f5d8d6f908a8b80e379724a1b9ab2b401b7e2add5d142611cac34c83e8ed78241f
        0x218b96e6eea415273f92aad032e75ac41f895fe2e424cadb07a06a4629b7301c492d9d5b781cc21c81533ee0fc683143323a41a7d2a919471fc3751f9d2920175766b68087a5d3c9b591246a02b89121c5b4d806c3dac2d5d7eadb4593ce602b3a1d5
        _ cert240_2 (by decide +kernel)

  have cert240_0 : Nat.Prime 0x854e6f257185e0c125fdf0f1da20ddd39a175f15117a4594e628a2e70e17b0aa59267696845beef47a4f4bbd24412ffa6125d64bebeece17f01b7a750a1dc0e877263340b05378e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38baf :=
      compact_sound _ 0x854e6f257185e0c125fdf0f1da20ddd39a175f15117a4594e628a2e70e17b0aa59267696845beef47a4f4bbd24412ffa6125d64bebeece17f01b7a750a1dc0e877263340b05378e38e38e38e38e38e38e38e38e38e38e38e38e38e2b1fce4195b46b438baf
        0x579c99b0ac3945fd28ce574eecd80b066180022bc574d57a76582ed0a3ecf19e55b96a19afd0a87e140a958c0578d39d5c57b42911b9948b879ed0a4b7559aa77f1af8dc29734c0ad986ee750047a1ff4a8a7ef19a53a8a7265009c9a5f9723b05d5362e15
        0x1da7b2eea711a4560c218feb76485e33024c3c51258de8cf0fafd2615cfd3b45a93f10cbfdcc4cf6816b31e23a3ef303299503dccdc58e8f156ee8c67a51dd3ad528a0533b18d3f60949aec6488644d40e851c27b100955d8285eab3764dc1258fbfb8cb72
        _ cert240_1 (by decide +kernel)

  have prime_3042577 : Nat.Prime 3042577 := by
      refine A113890Order.sound (N := 3042577) (b := 7) (L := [(2, 4), (3, 3), (7043, 1)])
        (by decide +kernel) ?_
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)

  have prime_1110498008923 : Nat.Prime 1110498008923 := by
      refine A113890Order.sound (N := 1110498008923) (b := 2) (L := [(2, 1), (3, 5), (751, 1), (3042577, 1)])
        (by decide +kernel) ?_
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact (by decide +kernel)
      · exact prime_3042577

  have cert977_125 : Nat.Prime 0x254336ba8a9f785537cf :=
      compact_sound _ 0x0
        0x1e9aa3cefdeffdf61cb0
        0x2246bb64190a4f41a039
        _ prime_1110498008923 (by decide +kernel)

  have cert977_124 : Nat.Prime 0x11fb51cf57a13416e85eed12fd384b :=
      compact_sound _ 0x11fb51cf57a13416e85eed0fe8d4a8
        0xf1c546836063aff2e47aea9ed0292
        0x522086b2b3fe2a4e60d5eca1a0d46
        _ cert977_125 (by decide +kernel)

  have cert977_123 : Nat.Prime 0x175d19fa9d802fe5029cb9abda4bb83560660c297 :=
      compact_sound _ 0x0
        0x3528c9589446417ebb03b80045aa39df10a7d137
        0x2044449be7e3aebf2755cdc680bec9728215d2c1
        _ cert977_124 (by decide +kernel)

  have cert977_122 : Nat.Prime 0x316dc930e9832896cd1dc95fa8de65d25451d0ec6c224f53d :=
      compact_sound _ 0x0
        0x1cba3c916b1791cc3a69d0f1dfb5a94e50c12ce2bfaa4641a
        0x262e139751fb728a7d5a73b74d2ee7919bceb28d79fc48de8
        _ cert977_123 (by decide +kernel)

  have cert977_121 : Nat.Prime 0x1018e690cb15f946599ba4ac5550ca4a2f90d4d800f146b31042b8251 :=
      compact_sound _ 0xef5c7ab1dd504c478bcb509ba77eb9b02adf64c41e544592dc43864a
        0x76ad4e6449458b046881accba1ee1e7ffefe3c52eea6ca2305fc0746
        0x895161b3565863e56828923f7ce9a634644a2d7b5a7b0ef33979f246
        _ cert977_122 (by decide +kernel)

  have cert977_120 : Nat.Prime 0x304ab3b26141ebd30cd2ee04fff244313eba6eec5a18dcbbdae4f2611 :=
      compact_sound _ 0x0
        0x1be9bd44169a112d4a616604134f5330b3636729186bd344a4d67150f
        0xdc9beafa57eee6dfd3ccf38f887ddab728710527f324053fc3c64c16
        _ cert977_121 (by decide +kernel)

  have cert977_119 : Nat.Prime 0x4aeef7695a1c26849a5a906edb302950dcf26c17e15a11bac0699eafa1a73f4bfa17fab :=
      compact_sound _ 0x0
        0x30c7d9d214fb01063a97d980bebac10d74f03f12aa229f34a582e47ca3f0bf400a3f854
        0x3085ab37e37b3a90cb1501e3655ab32febdd7a2101613d58172e855b22e73dfebbcaa54
        _ cert977_120 (by decide +kernel)

  have cert977_118 : Nat.Prime 0x1cb71965a8ab12c214cc1e76865245457420192629194f1c8d6c71da91a8be2b2c6d78ed8cb04d :=
      compact_sound _ 0x0
        0x4ad05d8f0ccbfef99c992685d9e2e0e4e99251a58fcfc19b57e06068ef536da05f842eb47ad14
        0x5b53a5f7112aca09b1910bedefac6cc068da6023024a2312a1644b94f1d72611fd5929cf08a23
        _ cert977_119 (by decide +kernel)

  have cert977_117 : Nat.Prime 0x4ada188acc839e35c3637edb2624ffbfe23afce058c51d5183780540f116367c0be9d4f9312ef304add :=
      compact_sound _ 0x0
        0x2ea9b28519ae069180bae76e2b272c3a17c09502859c7dc4351382f7ee654c12590267317df41964ea2
        0x3a7c154488a5a859d0dd9d8bc069f402e7f860ba5afe158776dce584146b42883846cb2285bd09a2f1a
        _ cert977_118 (by decide +kernel)

  have cert977_116 : Nat.Prime 0xdcd003c2739add1fb8a032ad47958953fb8614b3e7ab6eb7ef1043f787d156f5a52a68dde91f6981a514a421 :=
      compact_sound _ 0xd74ab311569af1f143599bdda38430ea0a0a8913557201f4b0c36b3a3764f846fb663e529740d0e659307a52
        0x43ddd5c2a688b8e6385b6c487605e2fcdd8b1f5ecddae2a1f73549fcecc59441c4536911cd69db446db8e818
        0x1ad4fe2c752c5d84f397f808c702c6e923c4026206f1749bf87d8c7cf35e99a6fb355df2a91848eda4c6fd9b
        _ cert977_117 (by decide +kernel)

  have cert977_115 : Nat.Prime 0xcb4c37f1ec2a88fd144ca3eedd8e91f26ee80d9d2a5def3b6f216a24307162ea86d5cffb86b17af3fe01e4c1b24c37 :=
      compact_sound _ 0x0
        0x34fdbf4a5d3c0b15604bb6b15763285339215d5a78136ccdc6378bcf3fd796521aa6b45245bb9e718164c5efd6db88
        0x1071d326d9ce543c1a99f51dd6a29b58ed31a9edd8d0c19ce18ab57424370edfe19edc826634dc16106e1c8952e647
        _ cert977_116 (by decide +kernel)

  have cert977_114 : Nat.Prime 0x58260c41e5667165bbcd3b149210d1481e169de7255ebaba24639bc15905992d05658b6d4bc45aadd582fdf01e70809f :=
      compact_sound _ 0x0
        0x3173dd3decf62aebccaef7dc1a6a20cfa0584e8f424f3f4339254ec4938eefd2ae26f3f2949bb753d0a17f708d95725d
        0x54fe9ec1f66447f7392e41d3c6d95d57062648d8afba1b0f9dc45c84fcdc900436765594fd9d8bbcedd8d6fce1a9a87a
        _ cert977_115 (by decide +kernel)

  have cert977_113 : Nat.Prime 0x4c2665af0c4fcda3b287a4ae4e653c7722f9938a2bbfaef3bf5f4c06f07717f9818cf4cc8c6bca7176e500e341c5a2fde8db4da3 :=
      compact_sound _ 0x81566170ebeb2491fba94b5699535a9f09ef06b679d3f9ad4021701e1afff3bc8e7d2d009ff14bceecac390bcfd532c3b7329cf
        0x2efb8e6f43035964f1aff4592adde140d04f72fce2126fcf4937e98277f8bbe15af8923429c9df45f55363ca8223f5746122ea1c
        0x2997e081121119ded0596468e3f6d1e96bc37c19fc61bd279685071f817e98af8a933da91e6fb4a896843fae1a5e6a0b4a0d8465
        _ cert977_114 (by decide +kernel)

  have cert977_112 : Nat.Prime 0x3948452ad3c32c8595fa35ac4101d46a77ea590bd7efaedb4ad3d805b852591cf6b6355ff45cb44227f7f090f69cfb41eca141f402061f5 :=
      compact_sound _ 0xca200000
        0x32e16da45060073dc1cadd0ad53db28c8d69005b8951d662df6abda3b24dc98c7cc7dc96ffd0c0bd394c830c92b765b378ba7fe492e749b
        0x2c92594ed24614cb65ea997883db5b432bc6d049d8781ee4a169094b0d2add844492139316057f72ab31ba3f9acd55b8f4c584e75f705b6
        _ cert977_113 (by decide +kernel)

  have cert977_111 : Nat.Prime 0x1441d6b5cd331d569db1a3cb125d2da646b817cd7834facdfcce3a7cc3c64c2ac8225a2be1d5829d639e6f0d8a0d0f33c3efc51fb0eb5429f15 :=
      compact_sound _ 0x1441d6b5cd331d569db1a3cb125d2da646b817cd7834facdfcce3a7cc3c64c2ac8225a2be1d5829d639e6f0d8a0d0f33c3efc51fb0eb5429f14
        0x1bc2a4c932e54e9951237e9536ad7f2b1c569ae5a306cbd7a0880a86438f93c7a20eb042cc625c0fd23958ef3a523af1d9436661a227797b30
        0x5e118789b2eee7c1474555fe8b1dcb5ea7256449de7230bcc4526d7b509555df72ffd08125749c1905aaa1747fa12a129234630afe3c5dd844
        _ cert977_112 (by decide +kernel)

  have cert977_110 : Nat.Prime 0x67806508e47129e68db7a0e191d4153d9154999dd22eb17477adb2d577fcc006153e298b5edb6b7232f82033db07910cdeacd4dfe16e677b2aee7 :=
      compact_sound _ 0x0
        0x105b7347d5a6f61a4554ae658d9592653bbe39b621f72eb342fccd42974a2c8d2f8044768450dca05b3e02ea27b1431bfa85cc76a04653c22dad7
        0x5c441bfae7d682e690dbc562efdcf5ffff347843bae92bbc4fb41b237adf97cf667a77f9aeb5dbf5049fe1a76e83f3128a4b7b3abf2408333f169
        _ cert977_111 (by decide +kernel)

  have cert977_109 : Nat.Prime 0x1939d43fea934faf13cebefb3217815c452d6f3fadc3c6da8b922aebd49226571749caffd76e2d644024a6e552219cb6be80fc465724efd6876aac4eab :=
      compact_sound _ 0x0
        0x18596040a73912a3c35dc4482dc7c31224c80e886ddd2a46ed545e59d755c431626656ff3a0cf082a1fc8ee4fe8d1e8bd237f2734cc31d30fed0626b77
        0xa31437521a94600ec81ba10551b18a4b54fef01ecf3bd652ad954eab2594745e791e942f0dd9c7673943cbf4b4349be16b2c1eb666f63b9a82f21d66e
        _ cert977_110 (by decide +kernel)

  have cert977_108 : Nat.Prime 0x1d0081ac1b5ba9d0c7dbe4c7c7cdf4a470772fdf109ba004b45a98430f500840a3fe65191fc5bc95f3dfbef87ce4c439085665673444f39132a58823270b7ceaf :=
      compact_sound _ 0x1d0081ac1b5ba9d0c7dbe4c7c7cdf4a470772fdf109ba004b45a98430f500840a3fe65191fc5bc95f3dfbef87ce4c439085665673444f2b4f6a613458a317ceaf
        0xc9e736187511d7b7b2ceb24c4e1cebf329c1b1d67382caa02faad190a9e1a3d49606d569f3e63097f232cb7b90e9d84e73f91737520943585b282c6b280e42ed
        0x1858af5a2935a38e5c4ffe0af4b4d69b55f1114a4bdb66ab00b0f9965ee6c1b0083cab3179eec74859a5da173ce28ad53915d5a59523e9d9edc449424d6fded00
        _ cert977_109 (by decide +kernel)

  have cert977_107 : Nat.Prime 0x4909368e1b256635f64e92b3dbfb7905dbf9265e0f22e989d8efe551609fdbc848069c08f3d3350a03b952a2f590a2785b446949c93a9feb18560d547081182d1c55 :=
      compact_sound _ 0x2098293150788fb66326781b2c0b92526d8c04bf83383a0adc06dcc0b2e21e0d0d33c020bd7fa906b59caaa4bc64ef79ae34c2cbf2ddc56fef304a7448a1def0716f
        0x127cea145d6ad065cbfbaf1677fd6394f0b7a2caeaa2e22fdf11224cbdf53bc2d0365c334c03479fcc440fac00662f47323bb1e7ab186e83549665edf389bfd7fc73
        0x253356d4b8973a33b62e1f6dbee145f5f4549d956b09eb13640984a98264a298bf4e161304980fdbeff8407368c98c57c1f20c3fcc4927a938d5569ca9d017f07c65
        _ cert977_108 (by decide +kernel)

  have cert977_106 : Nat.Prime 0x22df0812ef6bdbd8e1d628115fa83a7de5e5fcd7fef4f528068916d92b88b5738733ab75e70e8905a9725f596b809c90900bdb0412c9e20ba2dc80fd9e7436b50d27f77a16faef :=
      compact_sound _ 0x208e7e12673f31718cf62e0124b4549e1bd42a87a08ff75b5294cd8ff45567e5dc91503535f2579ec8ae3ba065d483c764c591252636fbc946be7c4c3f800dbe395e8f1d171b0
        0xd075e175247eec0f21ffd3960319e82b6bef990d25c6edeee5f4e1cb41815441bc490e43fa575d9f7d7dcde85a99c8e3b46ea2d02f8f59cad35335b6c3753f816cc6b1b8264e
        0x167225bc88db6137f6c98832a51257ede94e877ef5d83bd2cbd1edc2dbe1e6bdf8ceb9b05bd0fcb180f683fa1e6b03315d241249eb0c81b4f18ff3b0975e06efc3cac01b2304b3
        _ cert977_107 (by decide +kernel)

  have cert977_105 : Nat.Prime 0xc7d4134481ff14d3d626379b8f29072f746cefe9c205b8dc5d7395ee7c7867cd07c5178cc564ca16878ed6971726f62ee8b840d35483abcdc7b54623c2db55024b8d747f2a8be0b05 :=
      compact_sound _ 0x409f0427c009f48be7cd76d3cf0e75e0620d7f6f976d6739c886a90cefab06aa520fa910eeae8afd6db7dba413aa1548c61219a0d9481d4cac27fea8e140e74550fc99600fb822187
        0x9a9d59ba064158ec4bcc48a33856a70c23813948836e1d4b7309c58d72153f1ae5cf88ac78b8c43aa4d01c13e7f8ffde743238ee768a8ba8c90ff337cc1caf4e1e27c15ba9b2275ca
        0x9503b951bf17135daad23960046ca040169c9705a43161c73ac9106166db9efdb22efe6e09b22faf4338600dabff315d16c633b33f4a435805527449b531a37c69aa2f454e1f5d1d9
        _ cert977_106 (by decide +kernel)

  have cert977_104 : Nat.Prime 0x4c7f2f6039c3a5f917faa1498ccdb4c02a91b3d77c4630c45bc63f654ba617bc7cf97303e2afd11d710839927bbd1d1f2fd8d654996125df33d1b428b8ad2d94e849d1176acde24f295 :=
      compact_sound _ 0x139c256b95015dbac01140c5c559f80d1b1a04ba1a50fc5799f25cda90ebc938968c85c500ff527436956e96d118945e2c1de25be7a562343296b71469912bee77321fcb93b0b749070
        0x1c2d84c14beb5383feb4a76436ac65d29501245ca98a785967d043379c33c6b02095986a465f80d88b34518c89de1b908f78533973b6916fbb38f67d46058ef33bb200cf19a08817f0c
        0x322626136e3fc6b528675281f24a20380a64145fcf435d02eaed3f1c2c10a7cc935087002917f8a3b52466fcd1be32366d1789357577822def809e662c3f7bb226792da1e397ca93dfb
        _ cert977_105 (by decide +kernel)

  have cert977_103 : Nat.Prime 0x7c10f7a502b7c5c1a22f0a9bdf9111151ddaa5629b22b4808654e184883c36740089926341b28b25a14e1c3875cd585d24cdb21779a4d5531c9600f827e79e25e24c4cd3cf87ffaeb6e3045558e824df002bb :=
      compact_sound _ 0x1feeca75f34d448cb18edf46616a1b9c23e8e820103af09bba9c855ebdf831bec3d93fcdf04f9595b52a92206cf41285922287515828267a0caa64f0050c9f2a126c7c1c9d976b246f27a2e3efe672e2567c0
        0x16b4a8a908f716f014f09a4a1c8d3093abe3c2afe1ce44f8b0d51899b6afdad3c74942bc39cc2768425dda776090c94c2c81e01f09378aa0c6880778b2920463d2375e123f76aa6b6b36932e81b2b484121a9
        0x2560c59f313cbec205d4cc3220b5146f39bc9840f5ecc3e44d86a319806437d289e35ef32ac6da5903d49dbdb8e212c1e557446fa89d159c3f9bb6ab538235f22bda6f8e94d472b304889bffc3d12aed34c15
        _ cert977_104 (by decide +kernel)

  have cert977_102 : Nat.Prime 0x22e4c5a668c3af9e759d3afbd6e0cccdf0657e83bba1c2c425c7df6d4650ef50a026b12bea7a3722955f534098902f4e51821e2d3cee752d893cb395c271c3b3f4021c35f5c374ba5542aabe092b96e33fdcadf :=
      compact_sound _ 0x22e4c5a668c3af9e759d3afbd6e0cccdf0657e83bba1c2c425c7df6d4650ef50a026b12bea7a3722955f534098902f4e51821e2d3cee752d893cb395c271c3b3f4021c35f5c374ba5542aabe092b96e30e9673c
        0x10deaa68be29dc70912017c22e3742071e04741ad3a7a78fd61270fcffa1c5d68880139eb7d05dff06d4630fd2534eaeaddbcd10cff354269ef8c9d6e5e2fbf709d4e1eae121f1c6c84e19129f9beaa7708f629
        0x20a282eb563f7419e37ec76aa76b850fd15ac073145016dcfba326469880006ab6b375b15876016e3797bd6e1aab470b2f28c8273eaeb62cadd04e317591389209c7539458b0ff0608d9692cfeeeb8a015095c2
        _ cert977_103 (by decide +kernel)

  have cert977_101 : Nat.Prime 0x126693df84993080d5b3a2f91aaa7f4739c4fd07e4a48dc19ca0751cef59753d94469c5c0599dd29f2ed0edb83179c81e89047e94fa382d9771ecf0f833919acdb741110ea30a14f02804fe2b9aaa3e1c9f0e56338a5b1 :=
      compact_sound _ 0xc4e74c8aef980e224326e23a7bd069680cb4ca7ac3ab1d6a63756912a4b2822cb6e3816998e4b6e58a59b5d821f35a970a9ed99b8faec001c67a9a5c81150e593c36ba8340e398d6a89f43c2dc2897d5aa57388df32f7
        0xa3556189a50a013506d50d76c6fcf8cb9fb8b8e64946b220d46c413516eb31ad829a853ede8208a444e251f9e91e6bfe4f80fc33c583efd4260666aca0b90738c44a376e2cb75cbbe0dd59232723bd0433e73ca792d76
        0xf4903f660fb1727e9d68c97ac40bcd67c49b2a07057297fd5489bec89078ac0c3b296220c8d8ee7969975497ff1310de66ec6ee71fa4bb25a4661b8574c36aba5d80c10317de75471fcd08d89834d48752a3e581f9e8e
        _ cert977_102 (by decide +kernel)

  have cert977_100 : Nat.Prime 0x32f6178a0a3c4354cfda825be6da328042fe90c6dc3bbc9936c8645922e2c1b38ba78f0adb8321852dca8a2531fda56683fdb1513255ea046b5061b63416904c1eb7ab969cb40eaa19ec263f4e27c2798b4cc8a965be32f1 :=
      compact_sound _ 0xdfeeefe51f5e3ddf36dfb494460fb6971403def8821113d105fdad36f13a860ec1aa51bcca94a9a5f9c7edaa74830ca1c25690a8d5bf1d3ccfb969a647dc132653b8d3336d71717a89de0c068024a8682b51cf2a0815bff
        0x2f8529de621380c68deca1f709dac025fe05f116972bfacf94d6a495890794a5dd5bff563296f5dfcfdf0dd4272667023ff38db4384b9c317b8b5305132d9f5491051f8ce38b5fc5348088d9ee7205321f97c159f262f2f2
        0x29bccbc8d21e4fef86db93994388773ad966f5a3ed427cb998d34827ff29ba90dc4569cd8f87976bb970d9fccee84ee3df76cd0098032afbf63e7ead84f42d2f35c99c42972487b3f80fb8bd84c6a05d00ccaefc81ee799f
        _ cert977_101 (by decide +kernel)

  have cert977_99 : Nat.Prime 0x109daacf6d616813969255f174b61108d963302f3143f4f403a60f82a3c29681c29b96f8c39e19041c0ea001e3f6dc8d3add9a5a98e7e8d50b5f56783871d7c39bed1f0c96915f8984b2e1a26a0984ed53b27f69e451f9822fabf4f257a88d19 :=
      compact_sound _ 0x0
        0x5cca9ced42803b8aaf16fabcac40ab4446ad2f924a86716628b315830cdac59997b6ffa8ebb84cd802c476d91af5a2e167625609579062804be3da5a351e852d772f1f3531f182472bdeed50ebbce4765722ebd76af9c2c402e12eb592be70c
        0xa70640a250b8e79fc4ef13f4ab069e89975922d20cdd8d85b2be8a391ec3ffb1b13f4ddd58affb63f55f71c08949a4d1156e3e3f71e0545c65f9ac63577dcd4139d03bc0d2587ab38cfd1c9f8b4b69c5e04888a90e0374c1b12c5e5d5157bde
        _ cert977_100 (by decide +kernel)

  have cert977_98 : Nat.Prime 0x29585206232b5ff8bdaa1fd9cf69086304ebcee56d9618832d143498117b3080e13d26a8fec0643f39d06424b43d42cb7367603fd87fa42fa0eae8a3c08ddb6e1280f611504c111226e84872a3daf0d02a302e14fed96f0e127641253753e6c661 :=
      compact_sound _ 0x0
        0x183693d247c4a6eb17f8c150e716841c511c97d8afa6517caa76038f177d9c16bce244e37ad2d1c8fd9009695dcef8eae37287f2583c11f16bb03f21b240dbd6d2a0fb1980445be7ab5af2d357bec133298f8a629cb14df258365e1503ddafe2b2
        0x1c087abe3f1e263beae24e9e2604c4f947230ac5a8863a6532a21c1acbf772bde01716badccdeedde32113304af50c0f117a9a9562a50e05a11e089fab40adaac7016da4f22971acafb11b442f34e66d8f92a9a7f9313947c5556ac242d66cdb97
        _ cert977_99 (by decide +kernel)

  have cert977_97 : Nat.Prime 0x52b0a40c4656bff17b543fb39ed210c609d79dcadb2c31065a28693022f66101c27a4d51fd80c87e73a0c849687a8596f449de6ce80deeadb6d3de1e393dabeeed2a1a65d188058b7b08f33039d67e99fb85bafc1f0bad17f601a161d52ffda513 :=
      compact_sound _ 0x436b71ef79cf120b7311933127553ef0a05fd2b8a0686f9cc14975ac264d5bfabd094573d48fdaf4951ee58f54a4d064f1d8fd7656919a600c8684d17ab21f71cef5def1ba058675dffb841bfc10e581f2bcda723f9b4d370a86d9de2169dd8903
        0x322fa813de443f4b33d8eae05ee2334309ac98b46f95c8fbfbfcaea212f02da6eee4d21db4af491340089782b307f0c62077fac6d345601a57499f6df4ad209db34ace834c322dc4a40334519c63b23cdfda0c395ec2c77ad17c65c5687035aa2d
        0x368453df8268f898ccca082e7e45d92f85116cc0daeced921cb6a545be5f95b8bd1d81effda42a087a86581dc6fc2b920413e4ec6193862e5e6c982052a60d7e97de2970d67bd8494152fe79b86f6be2a8aae2bd9f122de77870e7b8211064a1c9
        _ cert977_98 (by decide +kernel)

  have cert977_96 : Nat.Prime 0x272a44d3a1843c97996aedd66891a037b53051f4aca93adf2e0f74b2a71daa7aa0fb11511345450bef5cfa698e8642bdb182ad089fd3a7fa9b37d7ada274cb53c64c0c957d64da150f37802fa7d0fb31a0f5181e8f7c0af7e28bbdc736cff6dd52199000baf9771 :=
      compact_sound _ 0x272a44d3a1843c97996aedd66891a037b53051f4aca93adf2e0f74b2a71daa7aa0fb11511345450bef5cfa698e8642bdb182ad089fd3a7fa9b37d7ada274cb53c64c0c957d64da150f37802fa7d0fb31a0f5181e8f7c0af7e28bbdc736cff6dd521990002b6b771
        0xbfef22a81c2df7ecf80ad92db201f856a2431d2e9f52b4a08f2863c1fc524f5ead60e044c1c6d14b9906f80de73ff9811e57cecead9fd1d326ddbfeb788a1848b7933176904dcfc188949b588c60d40924a47966257dc64b53a1d14cc6d4ef0838aa7e4fd6621f
        0x10f8ce42917f229763110a67e05b85a12b3a5e6bc2064e902ff9cd903e36cc36bacb4c9c75a943184e2067f5fef575524af95af7429aa401ad5ffd85cb768d5abbd14886fda24c8fee79ba759ff8b10843e56ab33b35eef02334044d0502760d6244a4782f17f74
        _ cert977_97 (by decide +kernel)

  have cert977_95 : Nat.Prime 0x11227e1c96a9da82531ec80dcdbfb6185f4523db0b8a09c1a426c30e291cfa95a66dd793786e4e3538b8ad8e2e5abd32fda92bb342655793cd7c40170625089e1ba0ab038e86f281ca587d3c2e054018861499e3f60b043e56d27905fa4b8aff4d9e12e0f1e33a03 :=
      compact_sound _ 0xd6c7b01ec24e6b1740c5424290b0311faa217935a60f849affab174a8aa79834eb7fa011b758f14bc95fd726ce6fbcc5d70dd5625d937f625fbca126b0d3e859b31aac054fe0e67dd0a5a7da73bc52c4dbaf63b083a9af816a523c57f743c64330b0c14a9bfcdd1
        0xa25da916dce40fcffcc6432fd313af7918bd377cd66c15785927a9c1eb2c5e95fd2c87bad7efae62af42b47b878ab9b06503b35e9291241d62db030554ef0e9e96842c3989dfa9f64aae620f32735e1ca541fbc261ef60603e65a3f6dc852edb7b60699fce39b8a
        0x143ee8096b806fdf5bce4dacfbe7a71ed23078ff229c7c1d11167d9bd2001bfc3e2d5e9a9dd5b66bd78ada0954738904264af0ad85932c69884709c619257227663591b71857c195a040073bde32ba9878fa4a0fbb9011f08d9356d8815c33841f05cdaa0450c4a
        _ cert977_96 (by decide +kernel)

  have cert977_94 : Nat.Prime 0x230571158a2c8fa3f7a46c4af8524f28663f7148f6a4aa1e27ae649f922a0b31767276ca94b4fbd48cc7879f723aef0128a96461647dafa94ed415a46e3e8632315d15f83287c2cb6361b616be59ecface32e24a36df83232312c94ec0f8cac8a3d6aa7b0717dd75818e13 :=
      compact_sound _ 0x0
        0xd265a6ca5e22c8a3ebbb395c7320061cd17b020485bb6c51613ae8c386780187dae22edb690adcb13ca5a018c14839dd172789bdb08aab1552e22f2b3edf8183e00be0813b6208443db25d2cc06a6d29c9adba5a09c2ca623f54d27877c3c01e756d3cf9b44bf41bf3eaa
        0x157083301787f46c136f0c1b8623bfb2c501c82a197bce7c337a81628b80d749d1f61e9fe17831e7e6ed659df52e1ca9617dfdc33d52b6c23067c747fc79d1426d036f9242fbc2ae27543cca513e25acdf66ce45c88d3ec4089df536f355f6e1cce683b90dd338f118ff5f
        _ cert977_95 (by decide +kernel)

  have cert977_93 : Nat.Prime 0x9ea5384e9f34fe39406fd57c66e8c4ad3cf9b47239e9b529245cfa3a2940e204e0db1efbadc26bcf2e88f40fee43d845d93aab268a9a94897e037cc5786f1c4e91fbc6b4c2fa85ecb3627bc965e04089ada50ab2f1c5e17cff6945ac7bdb3ac3c949f1498c159788ac21140cd677 :=
      compact_sound _ 0x5ce897cd6860039cdf65cba499775cdc9323408d034eddc8c12c39c1f4aa948923447a368a3829d7b8e1de0ec2e5c6c993519c40e1577fab6867a357df91b9024f2fb7e38efd2d611e189897d3672be6549d6d69c432d005bd41d7b808fb3714bf74ce1d7d6634fcf9e2253bdb51
        0x428cabbaa91600d6d87e948b1c261c8e16c9f98c507d36a2c225a74cfa2512576a139a763e897cdf3216e085115d8fe9140b2cfb223ec7d8d4df2afbf9e1cedab5f70ccaeddc6aad47d570c97fec14ae85d0d9b139fe448b7ee48ea9aff9c09aa2405d2959ffde9c0634350544b1
        0x2379c24776c7d5da0ed12b9ee16135bf747960ba2d463e15efda6b23509ce7f0e4d3fc8b1ac7c64086a6a10bb26369c2c66b80a7b30459bea763f7181730727dab73b81cb8f4f49d43a853acde4e8505bfeccc69198835fdb5ab53a16a3eb4b4d18271d3913f5aeb8d36432f05cf
        _ cert977_94 (by decide +kernel)

  have cert977_92 : Nat.Prime 0x1bf07b8507256d7d59cd4e004410e26a9d24ff1f8d9b5cd4c4509c9cac0dc66a015051026d7d755bed4b5420f9fb6c63a99a273e26310a148b16d3f5c6a476b6415a6f217a6570c5820d3f10dd50c64fa8b179d7bfcdff6a1424b534b1fb01e5a1ceabb29596c7397b8fe9bb72833278f :=
      compact_sound _ 0x1b9b26eb5463f6bb6aec800e82416ea39d047b74577d63f3b7f840f5092e233120e3a23b71a850452bb56e5e6c0316386eb22f142212d8a56a43cd6fc03f0d46153ce3282dd68a8f3512fa4788def5ed690a1548d1c8f9c2fe78676044600a719cb50735c162f11de733429513134b520
        0x8afa5fcb7efefb4b118c23dc9558e7782d167e793a365d4b6f2864c8aab7f8a857fd9e349dc084a8d04170a3964833d7aed4e0c43c7805f7257a78490603947500843566c711caecc93ebdb9f79d2d3aa0999fcaee56b85ac4a3cc6f2a0f240843fefa759e3ac1382956eb5a1994acd0
        0xa21dd43b4ec860e8c227e80a1195ea61cb1ccf41d0360c223b194965a9d4e5677c75fe16b0c9ed782619cc289aadb56d437bff04446e131cab14a929975ee06c0c2c144c28d5c9275d3838e85edee7f3911e4b3342ff7e6702d6a5be812f500e0ed008fbf3475df726077d45f60a45b0
        _ cert977_93 (by decide +kernel)

  have cert977_91 : Nat.Prime 0xbceb13347f5213569637366bcc3e2af6e49129125a8184b2ab6d12f75f61249ec6e213c36a57508c958459dafa4f0de5e3cd57593c3d9728e5191583d681b93960df509ad60a74af9c1b7903c8ac012d09560d82aa009d08a9dd716fe48c34b7094199efa3cd3ed6ae9b4783a593080a3d5 :=
      compact_sound _ 0xca200000
        0x9998560ac400a59bcccb0bff9d0f8d82e6183c07a8aeb3cc8d277e94e212889ff9ac2b21cb30cdfbf578aa786e201e1280597b918b5effb27989152fbf9d7ff7300aaf8a765558f9c6504bdae05ea49dfb010ebca057663fa589bd4e167b248656add364aa2bbb55351d8ec92830fd8caac
        0x4ec96881e9623bfa05cc8f55aaeca93352544585468a7036715478694ea568350ceb819cfcd8be437352da557172830f44291801213291d46c37754af95846ca4c6ba5f64932889ce83b17bf6da4e0629ec8d598b57206fb0361ff9ec5dcf6ef62fb57ed9a056e138015328669971bed2b6
        _ cert977_92 (by decide +kernel)

  have cert977_90 : Nat.Prime 0xadd60edbfe67f5eb5c992e03911ff468ceb1d25af367cdaaa7dd8dc3bfb3d34259e1674f8089f80e5c5498ee8ef35e39d96da2b00c7e6c679135023c9e64e03f4a1be23ac6256c994119573898ba883257922f07881a6ea659c22fc4ead696a85026eb6b3a0a4fa1e7d3cd99c413d304d4816b :=
      compact_sound _ 0x100b31395894cb9e61466bc36ee3640aac7e3f4b42b6c50cb30f01d9f5258a82bb065f44c4d67cbfc250815c3d9088aceac4eb9eeae5a0eec57a9f95954513543aa2ad22c8f87d463a70054128faf486d2aa0be0c6429185787e7a430a306adb28ff71465dfa25b656f8f71ddca4c6b6385453
        0x342a7a4ad4dc1b72ce609fe4af7d7f04b5023f7336508ce5263179e37bf052d2935f54bfc275aaadc56cf6b5f8f779096904bb9b6047166f6f5c3b286157698d6983f4dea18fa9c6cb9448204f23a8602085c921fc524006ec2b87f638af728d04764a720d9086e4056cc07f91d13acc4a26f3
        0x3a97210ab00d0bdddc449530552510d197862a8c84ecc37ccb2042282856cc1245c96047108c68b343d13c1ea0757872533a24b7604dc181678bd540f3dd007f9db5f15a9ef5975d5ccf1cf1b195f44261754f85edbf7c2711c2d11c62eb3cb256a9d016437e34eec12a080d9b107992ee823c
        _ cert977_91 (by decide +kernel)

  have cert977_89 : Nat.Prime 0xfbfab70901e37067f17f03e93674822449ced4c9f4f9355bfa3d364320c5769b6737d78f429f18184d2d462ad9fad05ac381a73ff4aadd241d73d935077ecd3356ea0d7482c17b788674ec3ebba022735e773b1f31f341cff58e81991039e3502612708121c2f6da2bf352d30327a1a52f2eabd24092c8a7b33 :=
      compact_sound _ 0x8d996a73c437a5dcba3c73293dc1fca889ab08b07a9a23e12ca33f1d2ff29e2b473375d27e13179ecc2f6bffdb17aabbda8f0ec35555600d84e43e790dedf88678e0661eec9641af59b29d01c45d5e016c644159b017b82006f92f2f89856ef7fdebc3c89830a402523bcfa2160777909140d93089fb6a034b7
        0x6ed1ad2acb9cc08c0843872714598150395766cb0aa0c2066a81290267c64897ef80c2b69d79029504a4911e6444848f8b773a54865a550cafc24c74b0adbe23330c7131366e7bc0c0968eaf20947d227a5140a1993f8b303abbb181465e6381ef5da25ae8068c5800decba0f08cc1174fd0500211299a8f082
        0xc7735f65eec3b613fabb666d176781b4a63977e39fc00404c6075b04a545a2291206e8514d6e505669c4b93cd34149f1df15fa3dbc31250bd1765f5ea24616dfdceb3bb81d296d727cd37d2da86553cf1ef45260cc77a156bac2b1941d81a0745f56c90bd3180deaaba3194441cd1c82130a31ff2c220dd79f3
        _ cert977_90 (by decide +kernel)

  have cert977_88 : Nat.Prime 0x6e3db013f0d3812d79a791b607d2f8efe04a7d185b2d07583d7ac7bd5e5663e3fd286e4ead259a8aa1c3ceb2bf5dbb27b588b92bfb0ac0bfcce2af073214801439ea01d306d6722466e855492f73ab5c49a669acd9968bb72317de97d1523da58ce9c942e1c1aaa64a039fb698f1895fd6fd552e8bca2c308507 :=
      compact_sound _ 0x50e14e58b0d023896198b9630eb216e48568c490c4f565b897723bb21677544644e8babaa2e6b5c7dd0041b0ad39d09037f6a92d33ee9aa70c9ba6f5242f4ce02e36af5f61b7b712d1b0f5931b2c078d646bae57a7c6a5455e8c4212f28a3bf5a97c30cceac199865c6750df84c2851b05dec0150ba8788e3694
        0x204edd9b3cf8108ce239f04372c3c0a8abdf32c455b44e52a42b44eeb6f1553b41593b0856a9656c6b6df98fcb607aba2a1ded169de87bb83c8104c961e85191ce36596e685435ff8f684e248f0a8ec2a6c56e3918571ca38dbb4329730de4c8c5a68adf7101c66ee6d63591620d531d0ec4b4d1a9f9e58447b1
        0x343990a0d4c57e485a4a381f2b52e9fd3b5a009c3316802fd603b9cc29bc032557cd18332c02ca02cefa6bee9d276165af13f049582beedbca4e32604fbc51aadaee84d9df17dc67d623e4309e55252a9759278556df5a6cfb18e1851fcbfa41fc378ab55c6d470d458db0a7d7851c6d5cd4b4dc44b8cddb9982
        _ cert977_89 (by decide +kernel)

  have cert977_87 : Nat.Prime 0x303afd08b95c8883e5394fbfa36c4ce8f22096baa7e3b3369ae5b762d945cbb3bec1b0426bc0739ca6c5aa6e33b901e15f6bd1033dd4b453e9a32c9325ddedac8e1ae8681a0e182db2ab84bece09d6749f6fad7662e66c6fefe2632510ae8c307f5a15d241ce584d1521817d97d07fa1f3b9b3f67ef025caf5d35 :=
      compact_sound _ 0x211a1277424308fb58c6fb863cbbbfde6d4c0483c3acdc91055245aa3fad2d6d084363b677feb3a811af0efa90865d1399b3066300c08ed39f0297aee9bf0ba0427baa34f9c55d9215e7abbbac9ac2f4500f253fe95a6806a142d1f47882b957bda7188743d4003e76dd7b07ad7a5fefb5e02609240e2f88c7b3
        0x5313010e471bd129d6c953cb4e79f1b5c67bc665df92503d4318bfc87d8e68cea7b90e4ec845364733c549137e2e9b9dad25ae8424d7d6d3368d31be69bfa88edf4cc91ba2d7f4ca44aa9aa6c97af5f2208e1a8fcd9be855980ac475a61448b69d4d51d6e04292a925660b8b944798fdd6181b35ec7a6461af55
        0x1cff41e2ea48dd35e99511686715ec1e5cc5585d48e45b77121d3057825b41b65fc1fd4c6557f6b53649a0ff315720f42c80d6c2598cac76d754beaabc3237d4757ed2b10f408b1ac97453c25adefb7e3757f83841173bb299af985bb897463a620a1f5ad5d18b5e9b90dfef089ef651eacc6cf201ffa61f86846
        _ cert977_88 (by decide +kernel)

  have cert977_86 : Nat.Prime 0x1e24de2573d9d5526f43d1d7c623b01197545e34a8ee500220cf929dc7cb9f5057390e2983584841e83b8a84e053a12cdba362a206a4f0b47205fbdbf7b4de03bac1195c0921fb524dc4f9f2ed83fa900512a920d96011791ee04caf4d84261a17a00fc0e3fd541f0988c5db120024d572ed4eff4749e5c7522849 :=
      compact_sound _ 0x15ed3bb74853b5edd4a7b388f4ca8e7b4f1f69503747dc9fbe08cfbeb200fd2a7b18b7ef1447a58e71edac1955c2bafc341248a4dbb832d8a97fc47bc6366f4adfa63c122b047d579f7b6ee1b7cb11d33e9315fd75aba4b68d7514e4c107ef6734f27b4bbeae81da14b30857fe042a024ead9c9faeae2ea45716ac
        0xe56359fd4276a2a91e32861686fe9ca46fd6853fdc5f7ce4298c159be1c37c8052ba5c19735dfe0abb71ec49264e6f7b66edce3a507f3e5249a5c1b18f4bcc42c88b41cb67b409f4fd46f492be029da8f90cfca2e2415c9bb7a019f80a4083e03b1c54753944a050968a54e40b5c83ad7c2ee344092790cc7ddeb
        0xa5f57e8487828db66c2cc522861a3addd0fd8b712b44a226df61de51bb3d998138acd6c7c2820f486548c4721d228985ca0f4f8d35627e6ef841f5902bac7c70fdb0e954528aeeb7fb130581a43b411b230a72d7a1fb93e0c432e35714f35ef57850d505ca26fe51c725afaa18f36324c4b6c062ceca51bd7897f
        _ cert977_87 (by decide +kernel)

  have cert977_85 : Nat.Prime 0x3dd19b92ce95ba7a0e2e15578157301413580531fe70ba145d49afad92bc95b7c2e0020b225c0c2f29421b12800b8188fe6e114647a041a20dd645821afcf9e2dcb4a2e006353ba83ff8fadf99c988b2b59e4f0825edddab266d251420cb427b05fd2505783529205bc0c696064615e92e15fcd0d41c817e4a85ae0d :=
      compact_sound _ 0x0
        0x30fe2e4271ce69eaa4316a7fc643a14bffbd742f620ed2b88029fa6275780b56dc550544c83d06db15064aebc379c151eb50cd2135161ea6e250b3f403c5e6e5ebf18ecb5d3657ebb0f929dc110b644f1ddbfb25d198643d4722f7e75deef1127c28319ccd970e9a2f5e456e9e8c2a56869bb4279151e19b81efb44b
        0x384cac157d712e90ff6dd0f5bb5640040892bb181561cc1afc6f15f8ae6532d3f8ec7cdddd8a98c9f2c1e23d222a68fab77a0820582ee6465914a803c5b64addba515e2e3fc6a5da6e0209aeaa3c4689c3f30c874e72fcce4cb6e1bfff65d19c650330ab69d8e5da116d6e4f78418236994456196ce18f9d0b914f9f
        _ cert977_86 (by decide +kernel)

  have cert977_84 : Nat.Prime 0x9c245c7da730e937e7aedfc1bc5d531cc4f7d3674d5583d00dbc6ced5e5fb9fc5c0442c95572147a62aacb5713508fd71ffbcc3bce4bc3a6ac09142265e0b538f3934dfe99745511af42584737eea99ce4566c817bc804d83b59d3b3d50d7f258270568a26ea6cd84f1f5f41572029184a817bc4cfd6f989dd89b70b87e7 :=
      compact_sound _ 0xf12264f9a30171b09397a0d3987a58f4237e270da36e1ce1c7efe8d95e558e6de1bae89a6dcbd8eb6fd1c38d01b8361c629852bf624ae04a3745bf630e7d6df988168e4c3a1eabc81fa6e572f88ae41a0a001e4478fd9a2ae934680ddf4f042c2ba3461ab927a665e82558cceb36d101a47232fb2715f93bbb79da93a45
        0x7724fb82ba2b8aca7d57fa2c8efc84233e53f85980265a6a71e2dd8eee67613f5b85c0a244c8c897e4c1c6ff2a61ae4eb93b88240cb6c095517d0f04bb0d2550a6129d3c687514b21f38623d285ae5adc234c37119a7e2db91584843cbfb9e19c186c104fc01ae353949cbc556df2a0ec1a0c73814a7621a1c9964cd2d96
        0x73c7eba19ba63afc302242e0c3b5d7970cd49e8989e37cfab655c19f19510cfc5b19f2a4cf836ee3caf6c7557791a667f30261dc168322d8f463e5d11f6bb329cd8dce01c47790927cf42fc09313480872c6fad120995b2c62be7e18f3a83961996c74a1b719742e0657612e033b44f05bdefb988b2896fefca05f5bc1a1
        _ cert977_85 (by decide +kernel)

  have cert977_83 : Nat.Prime 0xa21158c981e147b392c872c9b7e70993824cfdd27915a8e4f9d552db685c42f65b32c1fc545d524dc82778a4fda5b5d06909a0559d7569957eabc174f560332097dd1a62b74273b4b2ffdb60b6178def57d67d809c1efb631ed9d9bc4224e792d59d845dc54d19040a87cd896e2bfb2867b982313a5427d3be693827cba254f4b42cb292d66375 :=
      compact_sound _ 0x77e47b014c8265808447f4cb495351ae89d1c88b9c09196d204d0a2de28db85ac3abf032e84d51a44e43421da711b480df42783132c44e4e7a22097860013646583ecd17cbb1558ac79e5c98b7770446592a750469c180607661c15924403bd9b918a9518d9293ec3d834de5aeee3e4bee13deeafab9e48735a3950c6cceeab46b4c05bdbc277e
        0x1aa83f1ce88b5d66263ca40b66e7b163aed7bc877eeccf61b19e3f6cb75bbe5d2412f3d8644fbac6e996fdf06607a75c4ae764613d79871a652be481ad163c74bb5aaa985c1c6838d419f8328994a53aa52dd1a959234acc42495b71b3ea562233c4a647f1b7c334114fe31eb39dd98070c74fa13b92aa353be2dafa411172fd3019965edab247
        0x7e20c97ed7d1890e7b77dc7026db7cdc232c8043432bdb63aa5ca4d2d92e6620769796900e6291dd15ec45fd34a708348f0981bda7c355c2baaf0c6cc2f2c173e59d46e4ca6128d654acd9dffb561fb35709ecf1c60fb97ec924a813a50539a321f68c0632dd7412119528304a41f59a0e70397b71026b9e4d8c1dfa823a5c950c53d9d8ee4c3d
        _ cert977_84 (by decide +kernel)

  have cert977_82 : Nat.Prime 0x1463fb38732844174c87a3cac0a49992b646eaf32e39b7f7addff57e5021d230954a04e01b4ce9656f73be5bd6e575459e7aaaeef1e265f370e1d5a72cfc874d5a6b8ac422f8d722e779108c98f67591ae503df19945276481f79bbcdbe745040943d80bc6cb731b6ae5126465ff01dc6b113c3cd345621c850c22ca9baf6c1ac5be9e78e1fab93c8b4eadfe1 :=
      compact_sound _ 0x90c94e2f4682251914d4288f798b2e247511c8690faf0a2fdce578104e662cb58bb907742b5ee2c5198e4a3ab5e0956eb99c584d006d3508b6e5b529fdd245c7be9e65f73f1805d66695ff831baa0f43c4dd143b078061b1f4a67360129db14232cdc73fc411c0d995f49595eecdd5f7907a9cea0d416a38309a303d5ed63b568bed796a170fbe52b84667c2
        0x6fd7143924fe432ef92c6d91d78b8d8fc19d80334d3b736999d3f4c1c3f0634868d08d6427e8d52334d247380961006f06564aec254c3f8ac31cbcde22c2c2d7d65f6970d4537f0d737b7a4c862e5a8433020ec93ab33b14f3d9af72babf5f1cc4810b4d6ae536e18c59d56626194d38d01271bf9c8899016f0a2a10005d393cd42e1446979bc6b7ce16c398
        0x768d702191c94d95fbc9fb05d32a959ea8d8555c6ef5c04890e534b70ab987145604d88e1c578d1337eecd240908b3ecd9cc70debcb5b7d5f2289d31419eb20a23661e4b0161093ddf72035a5462d837e0c1a613346c9576d5a3309aafd8ed1e593a4fd1d170c844d7b754bd88e9540b52753cbbc5d5b2b2e989e3acd9e78c59aae2f26226f3f9f620ff328d
        _ cert977_83 (by decide +kernel)

  have cert977_81 : Nat.Prime 0x3629934df1e2f4dde3484b128fb537edb42c6015f2c950a9e5dae41784d9d6510c8c9cf348844bf5700b71a3f2d17f80ecf5d60ab2815ecea3d7df840f7ec765782da898fce4fc45f116755775b9f1452d705f4b8b04639b8ba7f8c4e8a03841ad128faaf3362c701444762d09347df1c3be095e02ce9dbc74cde4087593e3e01895a87189db633903f72ceda581 :=
      compact_sound _ 0x21f13742e29c0b8d2d4a6e1911a1789571cf88a43da1eafd24458e7af38ef3c32c2a52dc71bc6ce37e9f4f085360d612a6d64e87524910b1dae0f199bd53f3441fdb083c68c5476eadfb6e07b3b76c00a0a6c7aa298d5e31c12fc6e88d636c809364171ca7898ad79c1662f1d656052a886e899efe87997e4f04b9d8912e4f336af8697e3028e7432a521f6d1bc0
        0x20ab903ffef6455b7615181f34c7cd64e91a6319b3097523660f87cb2fe28bac79127b4fa4c85aa0f630aae06dfa35fea1db1812910d6bc0aeadb35746ed7534f1bd903483ff0aa82e8123d336dfe2604f8513c3b3a1905bdb2afb7afa048ff4684be384cd9772d9e522549daad4c14d1fc2c7d9e9980f0cad694abfcc02d28bae9dd46b74702c89ef542028f34
        0x83d4906ab213f64a3eb68f3200377ba7ddc7322af89a2f6b878fbb86d34c372ef6ccd0c488f56dd2dd622b7e0c2782c7e232f49dfd1c57650b87e78eb527cc1b9eee6746f74a6c259a17d517860cad834e464f3885ad7f032a61697e9bb127e027a5f6732d9f31fea7bcf0465e1936e48a535485d035eaf43d96968721d30f6d84c0313081537f5f856ea3088
        _ cert977_82 (by decide +kernel)

  have cert977_80 : Nat.Prime 0x420c94c0157ca8ca643761b9ede51c9e94cb0086800184d21d0d97bbcd503a504d2597667bacc65a87d22873e623b2e781ead93429884814a926971a372c99e256a2b473515fc03b027ddb724f465c8ffabb1930d4d69893cb006037eb902430caf65e1fd40cd04d57d3373a1c47b421bb6046d964f952010ff3aa6a751dba487d30f91f9ff1c8d6d660d72c271793cec1f :=
      compact_sound _ 0x2d9edcf1e3bf68564b95f839262d1927c275ffed2ee8e4b1c91bc98b0179c2eefed841ded3b31afaf21327197a70488499e806ee51a19c289a1a23f34cc421678b8f1d59101a52ef5f3bc87c89b8e7b982fa04574c68923e691f0672140dda211f49ce0dcc539f1b6374dd879db2d352e9f71e1873a3fa93a90ffd4db6e0205f3e0424bf97bb76d07ac5fa7567389b75e9a
        0x371ae09c7f7d4bba2910a6cd3d68ebb86c85906514cc4202006a5ca35a101ba5701758f4ddc5a5b2d2db21d3e16329de9b64422d22fc039380370ccf8c42b90615eb04fe6af6d56d662148636605d58ae8f50f2bd750a705a06d03b81f9d9aaf54c569ea585feedea9e8f0d31dd596c4472fb4732eadd6eafe893f3692e4619aefe4e210f9160e0bfbee23d00abb8c15fe1
        0x2dbf4aa3ac12295c8ee23393a2c43c2fa3ffcd621f0acff518a19e42dea1fad538b58acb769d0f70575922694dc99ebed5adec3e07d3e4bae2d95d205ab60c89b1d5a3d9799f867f0ea1c9b7bd06fa5e035bc59b0f4b3b411b2c62b77e19422c73fcf0b315d23338f9cf90e1294f6b44c22b7bd3a8f679e2d21d17c8c6c0e171453f4ed44c2b4b5985ac50cda6c54aeecf7
        _ cert977_81 (by decide +kernel)

  have cert977_79 : Nat.Prime 0x6fbb686230593148e027efc196ff63ba0394a89386ea91bfb045ce7e220187a57781676dcd96f64b8562f38e8f80c3d4c136580ecd821a6f7364d7fcc8f5e31172ae9d6253d80a1fd2f365e10487e32efd1272b505e422695f022dd6a1c04e5ef7f5f16f745d0bb9953ba0b997123e6cccaaa98a8727d71dfc75eb1c8b165ccf01076787a828113ed694aaf062a3ed3262d10b :=
      compact_sound _ 0x7e8d186917c5c4d0d858dee91a8b64014fe2574e3b07b9289bfe76b0d8752e7ae24cdf2495c0aca35ddf57b7c4aab838c2c41c90d70ec5eae4fee14c9671c1a6ef06fee74c138f1131e63aeaa01d25ed3f340203caf9f0a8112f2b639e065d6314229df8dc49b93f3cd0e75fddea638b9e684bc6102f5322304c57c04937822914cf006a10839abcc61721a2e9e5969f60496
        0x18d176c1adf6ad2c1d292d7c05b4809b3ec051fca5b95b53d29a36d35a312d8e34b63830dd38b9221c3e18da5850a6aa606c87d61485684d0096bf628c4b8b0e52d72c3282ec6df678c53cb6d6909083a51ce77558377c5e27f3da2b00dc0236cdea48ef8880a2c9806c9d7c2af6d489c8ee2426dcd10efc9ecd08b52853db607cd7ffb931b70d4a8647cd075d18d5485b904a
        0x51949ceaef7dca2412004840d53cdfcbe69db21074a23b9e89088fba0a7659581df1b463b77b35d8ecec94e39a173116b75a18d5701c3ea5ba818a30625282ca3ff02caf89a3bf649e4517ed53366b047c5b0b294095294a888f92eb92878aac9b8ef3f1f26a7e0f8bede46611ec91e04099031d0072ce455448da7ccd0bb86b52240255abfacd583dc526e56aff4c785857ef
        _ cert977_80 (by decide +kernel)

  have cert977_78 : Nat.Prime 0x1947c3647ff0a49187512db9d0b9ab47ec4de0a46895d8437d062d4a8fa1bd47500106480188e5ff66e15b837e750917d1e5f0dd59ad00a08fd3cec48cfcb9a909a902b8e989d04f1f7037316c19fc19462649c3865ca4c1cb44220ed4b974a73d5f0dfbaa653cecd77393c73b68ebe2d81fff91251be75488c9e33992efd7049ce001dd2bc7394e1d55fa97c0568cabe1ab3b6327eaa4ea81950e38b :=
      compact_sound _ 0x0
        0xa287626a6a3ac84a0b92a057c4b4a254254d102f12abc5d04af28782e179d79fb03a3ceaea8664286c25995005a5c20b889c89fbcbfaac421da0f7a5314035f0085e38e1c6e97420ee890d6e122f35879147b30481fc3026380c1473d53b196e8692b5df638cd68419e8590853ff500881b22bbeb27b30499f29c77404e99f7dbb5f4e0e8e734cbbbec3c14eb1dbdf68b6e19d5bdb9bbf8e24fd8831
        0x16613458e3cf595aabc3026ed2b549f3ef604043277cd24bda0f7dd841d4727b309730e6d1b63f66a51d7cc0d781ac9e7c78c7dd25025e58b246c67cc3dc4d07abb7fcdbcb7d50d242a9c96acf4e913184330bcbd8ec80a0bef09ecc7a479fcbca0c9aa9d58c638aea75497c9aa1cabf36929653b3b507be62f9d88a47594884105fd7cae425c86f9764ef3706c21cd4f86070111fab3adc34fad8e2d
        _ cert977_79 (by decide +kernel)

  have cert977_77 : Nat.Prime 0x58160cd22dca7d6b137edb537346f0ce9b5f5abcdc6a1d8b27a185cfcc778f847ac391e2e5590165ea793ade2c9fcbaeff5d33434476ce2f75260474db4096e8fda8e57c4dbc31d3b18b005034aa866637c6b413ca886a76cf7a6ae112a3efb9918d3723f2166562881d6b4c1bdf0879de2d7d3807df18e9ccf01951f5585c89943d04297416aeb7637465a457cf6b1ffccdd7782db52c202381bff4b57 :=
      compact_sound _ 0x0
        0x8f0dbafbecae1c1d2d0ed2b778ec5eef9571a97be135fa4416631649ca5ba717d1405cc8b2ce43a28973d0b5fa7963950ebf30b05f5fe7850f116224d3bf03a06b2e5c50b6fa28ea9890a8e5a908751f0ca9bc76c0d57dd31bd8bc456c2fbf18d31d4c77a84d7e9d06ad0feb0b17fe14d12089c442842f7332d73e1de0efbcf0bbe4be74ff207f694f3596469fd152a6ded0bf8a0b416faa8b732fa813
        0x35fbadf6f7b0552741ded8a7466b01e32f6be8ad93ce4e181f2fa8ab2ceeb6bd3f3523a1a9ff342cc986fc3cf6dccc955dfa43a73b1d4fd087b530fa864640ec1a55b786f2b5edf11da9cd5e16130aac273fe125e19e87034752ec9fd68272a852033699ac1024e99dc63d7d92265dbbbceea7ffb17c0ee57c7af2ec05e1052f8ef00bd896b9f937ce5b988fc8742f170620e2fc3d7a2d4e88f457d9dde
        _ cert977_78 (by decide +kernel)

  have cert977_76 : Nat.Prime 0xc80cebc3585174d4c41b5068f386cefd2075a5846a22c884ac8f17250600ddb1d4ab9017e1e453bdb42a2722618cc4bfe64107692fae1fe54d390db78aadd98b8ce81343dd3731604407fab0ed21c57bbf10769dd175ca0f723a4e1a1fdc5c05082dc53bf6088486a9b4d97457cb6ff9f9c0ce6c9ad4d7809f7de7f7a4a6bd1d6e7f8780721e33531c32093bc53d6ffee1c58d39bdc671eb5664c39f0c9207ae27eb :=
      compact_sound _ 0x8c41a42459217198a726360ab48dd83edbbda877e682a806cba9967a5bcb090fc55d49314b67dee66d5c3575c35b0794d680e53686e909a46bd83a1a52b8aafcb466cc78e5ad6f606c3e8bb8f82b5d9cf8af3a6a25d5f549db3397da2e179fa799cf1e2b18f2fd2c1998a558e9fe156c7fb5e6872eb47e8da230da65869e99e0e60d53431394c29f08eb17b8fa8df9ba25170b7981dc170221779d217b442ec64bb
        0x6e85cf60f363ace9a02f7e11f95cc52a95c7f68376b6a630019ca08d19d1d6d63f3fb821601614d6c39b1e11964a5072600e6b0f16d8fe6769a76022ceb6f0fd37d5b3ff39932dad1b6ca4796f219991615d77207b23bd72bbedf939a8c4c5da69c4758695490e296771eeb3e7bc65ff9ae9dc42cab60b67ffbf2386610ae3b0f4e14cc4c878ffbea734da30147eb70c6e71a9ae0e7b5c468aef9b900836205ed828
        0x53de327758b8b91b1a7bbd8f6aaa9dac5f0d5aa3e5182711b9bf6cad27913e40c89683ecfdaa0215630ce169f62d57359a25e759c3f88c291a3301db41c71e814997e26bf488599edbd29eb94191810d8c42f28d97e72bb58dd63ea1b44500199e2397513ad2a584275726c5a78dfc2353387e38378c2d2c355b726cb11af5c789fe7bb9b847db34dc26158c9f344af130cac98322df0750f0a7f95f3d8990350954
        _ cert977_77 (by decide +kernel)

  have cert977_75 : Nat.Prime 0x68b9954cb075fab8bf279b0827f0692fb3a78c6718273a1c9abb78f5727f33e6f150e584e023521fc4651cc0236b85d3f4f92c7933fd3c9a72d0c589b61093b34849473b725fc5faf02f38770f4763f2a5ad9c3e59b776955adac35e214c437adbf16b9cb039d9126e103966bf7c941b1c1eb0ef5787ee94986ce68a05ddfe89a8c55ccea5c429a0274b44ecd15b12ec8f79d69b5e2c27e6154b47f049d47db377aaa047a397 :=
      compact_sound _ 0x6131516c4852bf55fbae0345eb7f60e7c137887d3c6831f0db58540d7683bf5f20dc53f70a08e0c4ccc3d6d0ce7ca7d0e549b2e8494b16ba2b2001deba8e92e85fe74e2e62eb67fcdace4cde73360b02586ddb0c1f29cbeb316e99824eda62a9bf8efb1db432565259cdd1cfdfe3c23e8673bdcd7403c5a58908d0587bace2a48a0c3708cba09de33ff2f1c08fa932f9859c57ebe739ee7186d6c03bd2ffc186b04d31f20c39
        0xab4bfa039aeeb4e2cb97232ccbd93f4d874a4125fd3f21c8e89a838058591b9d361509b6c9f7952710c3e7f29905de34f18c944b7a75fe3878e66e5a8caf00d9e138406f2a3e934a4928be260cf8cbe158a84edd44ee2d92b532958f438c491b50b3e22305e11157ddd28e25a1acecdcae4a868ee15c13ce4f8b2d14ea10de9eb60f76a112de8a52d387932bda25607ed09a87a09baaf849fcd0bd314698b331937046db288
        0xf655d11a77100888f1124fab442f4b069354cb8ace37c366598ebc1e546912846dadb86a36993c1558a21a7582adeac15302e94683d6abd66af1d2867cab5deccffe3ddfb01b676ce428c3668879ce6c6142c62a5fa26b0d778cb5da4e27e9c45ee31526b656fe055eba66c4655bdc7ffcbc844f598c5d45ceec7e5eadcb000dc9d37ec499b3dd9c62e8ae69ee5c8d05911b056dc39d9d83beb42959e98241720934701c1c9
        _ cert977_76 (by decide +kernel)

  have cert977_74 : Nat.Prime 0x55235d40dd1132bd85686b19da88c185503961c8506575777c3d1813d9f8fb5d8a95787dba3fc8db1209b53799c8a1117b971d06ed505bd54d9e38163919aa30caa73d11296f350d1603eaf53eea318ef36d906dd2b83ba2fa6492465ff9fbcdc4253fe733b7462ac4570dee2475a9944948fc7143926a1fdf7b1e16e682fd0945389c04538dd62903ebcb4277671fac8f50fcbb5a21d681fc032498e4a6e69f0c5e49b4b519481d90f9c5 :=
      compact_sound _ 0x34b0977cb7922dd63a93bcdcd507ec62d444b8425b88c8578d438cd9a8bb916b4e09753943368fd7c5e1e9ec91790d1e09b49f9865a82d034115526967b9491cf32cf1787ab78d322a4a59c4507ca0067035c7ca1a3ef2bcd527d6a07e535f99d6b53eae9acfa41f26ef2665298ba35b30d92dcebbd7e22502732ecdc4a4415c0af9c7b8638e152aec02ea624f76ddfb6786d76620633de2e7812002e485c6983c3f6d6635513d51975283
        0x27fccc4ded309b84fa783e1461e39a0bb6b5cc095173344c2e5e6e92e82f4aa5c692d58d106cbb21b2c5cec1c1e389db27dbbf96d4f44ef13e1920ec612ed802d27540bc2c3850414246eb57330ab0b0a464987a32bb9948f0ab53866b02977238e06fdf1bc287a168dc56290948aa3c724bc3b895714e0320a65e407fdf7870b6861efd28d041d1a82b42f2231e900daeda594952c47e97dbe847701666292cbb64dc75afef71e9c762e2
        0x52cbef545b71b7e799c219a106fab45544dabd03fb4cafb57cb2fff8de7f222cabbf22639f89026fda4ad70c3779e984d8d159073a00e165b6bc561d0634a61117eeb71d63daf085c7073bce657705953a651878be8450e644c8b8b300e70adad618b2cef36cc88b4ec627f459370223bf86773389f0fc9167e80dcf64499a9682c32ca0e41cff618a1a190f405abd58d30f4a67189871b27ad8a1ebcaf781533ea727e0e878897df87a5c
        _ cert977_75 (by decide +kernel)

  have cert977_73 : Nat.Prime 0x67535b3ca84acf4461d8297af067d85c7acca3dbcb1221ff7297652897995b90162046ab15f949135e74281dea72acf9e7adf50a582276736ea2f4b1786c55bc16f1d6ecc3f926b251a7e13682cad9052d0e083848abe2e4fbd16e41a7fb151b5b86bad8cbdc89025adc9d2c863c5acd3aaf3ab71fe8cae095b8490de1aadea30203afbe1f7fd1eb4d78582365c7ba39807e0d15d8b43dd61e8be88b8128ee920b905555205880d829f804b52d :=
      compact_sound _ 0x623b98269cae738a7a5e8c2d19706e029552936418dbc4dc7aeee712ae63bcc7a9e84578516b285eecf8c444b1421ea710fee96b44f2926ca4ab74bdc7efc25b1ff6aa8a518c8ba6607ec96d23c97548de373849164a0628ec10b911be0a2ff95ec5de453beb76ebe0309813ed805bf68164f2f7a488ac2cbe32766b3b5a6fa87bb84d86dbdf133f2fd70a2ec96d783b496a85ea1d28300f1deb49a013a75d69009db9bab84d52a2c88796d0c5
        0x28410e29466ca024fa0b3d153040332c065d3b7885d98656444b2a80e59aba889029073f11d39a678f4708531308c2fb2d36dd0435f73273f5656932bfb23ca08bfa8f9c5c8cececcc8a164603cfc3dc277e49f2818d3295159e22ab65f482acee26b76453bb511f7dccf2e97e1e44e58be5d4f890bdcb20cf712a7be75825caaba8e614b5f73a867a784119c7792b92aaa133edf3a27f7b9fe5a0d44cc5b8d5cdb3119f4d672c0750f351c9dd
        0x9b83db40629e002b6ac5b629ebc3135089907d47ff1da1ff8764a8c2e3d845d8c63b0a19d94aee0bf5e9a98a41544b3d171e3ff94b9a1a196cc76e44375ad21c82a77ad9f2dd485a912b36bf67a4c18c9f22e3d431438b229058c4fc5578e59beff9e077865dd069988feb0bf02bf956b1f906f5e1132cf8141bafdaad027994539b3a7b62eaf1e86203775bb89bb9c69132cd1aea135f8520795415f78e051fb60e14828c111886f91e6998b
        _ cert977_74 (by decide +kernel)

  have cert977_72 : Nat.Prime 0x204a0c82f49760c55e938cf66b20739ce65ff334af75aa9fd3cf4f9caf5fec9d06ea161576dde6d60d844c895943d60e18665c933b8ac5041292ec7775a1dacac72b9329fd3ddc17b984766108df63d19e14629196b5b82da2efc614174c9dcfd38bd42f6da674f75af597e23774e79841986d344301b592b5050becaf4afe8a8d1b219e60f639ac069684fd32800bd1b2f1b2fae978ddeb594c02825ecb708e24308716136634e00a51564cdf5 :=
      compact_sound _ 0xd538509dcafc9be106186de2d6cb93859bf9efac439e75413d561d2a28be5488be0b6cefa1ab67df75697dedc9c69f08b523889b93fa8357c6560fcf7d21f0da3c93aa4310c7fed5a238a829ee6df7a3b1b16632301790bcae5dc80254515299f322efd498e92710392900d86eead71cbd5e3b8a3a72a80497fa107b07ddc47e1ccd384b9ecdec8d7eaab39cb6f57b3dbb9033fafcd49e9c667002fe526048bfc485bb9862abf59e5acfca839e
        0xa3b63e34db071358fd39f54083e9d66f30eef7697b468557a92611eec3c2141c870b3899baebeb069f6ef27770140daac1921e6c1ecd990862538faaac7b11a7c35e6196b5a315e821ecc4a08e35e3a778deccda0b1e2ecb7fd55eb15b529bfba87897e2e3619ebad209cf64aafe7c6b67048a756b3a6dcbe9e43397ba991322d65dcff7e0ce10098a98eed62e2402973da829325575497b506e99a66c313c85fdfa3f7040c3539d9d22031a8e
        0x13ee29e8666c3c4770efe85901a885e1eee8cd2180581afbcc0eb5fa36abeeb2660427fbc6a7698f19b127fd55b24dbd0dd8cd575aa56f6cb84a5d58112e5a50bda3d042b6bdb57bbddeefc92e405e65b39072d36183cb821499656f152c6138d5a3f4207d71fbbc66f1f51768cf7e549bf5d7e2e9ce5a5ccd24955611d9eb139e4369b282e3c41c17a38f10c3eb6a0be82bd2547e3a5d3b69bec2c1452286f46c1aa72a5ca8e91e63fddabf6cf
        _ cert977_73 (by decide +kernel)

  have cert977_71 : Nat.Prime 0x422d93b4b5c40a65adfcac003e978f0294a49783feb4d4e5927e58490d570d26136a84af3ead7a5b62de812ec17096d6770afcfa452667a900fc58f2fb6f9449cd5594183fc03f335c52cfecc1eaa97bfbc885ccf3917b1784cc13e70e2afa598bdc3281c1a62a0590e87055e2cd16f065ac366d50566fc499e764a7ba9f8d4133e54be536e61099c11a14748478999059060691aeffca0d0d510590c63313c5427d8c90b0d5aa128e0e6e00555312db1 :=
      compact_sound _ 0x0
        0x3beea7e299d4d6e5a2c1abdf89fc6c697f8bd342b12fdd7e09205502432d911dc91f7af2e5ca9ededf6499ad41f2046de92a7c154e3fa29538446865089f5969ddd3527857d88c37a604b8f1fd0c8cd1f3dcb92446e0f49d597bfe67d5419745830a12802293f7bc396e6186358006918c5ade04360d41029049d7174cec124c2a1b8697d09f5395607ddc74ed15637735c2032ddb64b53887d3d6d6667d7370b1b0e2ec7aa4e98f376b519f6555243f4
        0x17ed87683a30fb2673204d9d0b8cda58188edc2ade4abd717dcdf233615ee5f1af183de915345c2a212ccc040c15c05db2611fd138391977bd9745844c0ab0ece6d1c763cd7d92f8534c25eec32714e274bd63b8702e4c925833a266df13e3173c9d7b6477a256bc16e90fed1874c4362602612bf7bd1f138b3b690f3d41729de43dc375c90fb4a3fbd72b4a2084a1cdfcb635ec583e00bf4ec50d6c6f75cd6d985e77078184eb8c802c83f996f4c9a75
        _ cert977_72 (by decide +kernel)

  have cert977_70 : Nat.Prime 0x9cbb892d9fec06cfc80bc62ba43d598690a1bf87701fada6a4ee927f234406f80943e9b63a654324a72c0fdb07c9f27c75775a1b89fd70c8d681a5799754c626b9f989f95e1c02ae57cb70c82d530eddced36c42e16ab092374b9ecad8063d7618db2329fcdbdd388ed6766663e7c4e431c2a778a7a541836d19b8631a7fae645880bdd43437231d92916e02e305f9ac12f28f049e42c2fe7eb23847e0c3b70e7bca815b201b4b704a2b939ae4d5dd9934b77 :=
      compact_sound _ 0x9cbb892d9fec06cfc80bc62ba43d598690a1bf87701fada6a4ee927f234406f80943e9b63a654324a72c0fdb07c9f27c75775a1b89fd70c8d681a5799754c626b9f989f95e1c02ae57cb70c82d530eddced36c42e16ab092374b9ecad8063d7618db2329fcdbdd388ed6766663e7c4e431c2a778a7a541836d19b8631a7fae645880bdd43437231d92916e02e305f9ac12f28f049e42c2fe7eb23847e0c3b70e7bca8158a2ec77b2183f59f3c219e9c934b77
        0x517d096f7fa63dc320823bccab8353911c644149d7297f5dda96a62a9c81ddc474b3c25ab0fb689a495325cb4bf0e0d01787d39bc15ff870a7be5e0d6425731c056e5607fcfe02846ae4d385d6b8eb75c5f50367d3145642af5d605a511f20d88b8732d54b57a50be5ef6aba72762d0bbdb828b864161a300dd56db6f18825d5ff1fd324a7d72e872f2cd03f1298de94e117b14fe37bf6ca9386b60029c7af0c255a336192e7590d5ad6e99aa80cadefb9c51
        0x2ae71876619b59a196c847437b2708065cb42080afa21e8c5b57cadd105eb75cfb8bb46376c9824b9ba74baaa7478512c4d1039caa42af437b2383da776400d2c7d92673fb260a92d956f0faca94e7aac0bfc18acd482cc66daa783115ee60342cf9f8e8c7a031b591e0fab44de91c6c4b79f04ad98c2bfb4e8e2533a64b8fc359effa99703338247aad94f93ad95caaf9fa48b1dd30a556709b0feabf5d7b92db6f3baa1b78b335cbf64870ce88c805959e9
        _ cert977_71 (by decide +kernel)

  have cert977_69 : Nat.Prime 0x427132faa58d57f5d4216fdbf69825f96a1436d0af71a2cb690efd7279e7c922a9ba11cad3f6e2a86dc646ece78ab12ca88247307e0bd28055deffa636ead7691a10930fb8bd5d3d28fbb472d066bde988053127e54a2bd36ef10e70486505fcb1e58ff58a69d3f8666682ed6634756dab927c845098fe37fe8421b3e6bc4ab1f8615bcd8f4f6fb23d8462cfcea26bb26e27ddea2b699b15b6c459b813d8ae27289b96991204b8d03555cc8bc9ef5b644d8efbdea8ee5 :=
      compact_sound _ 0x1bc8b382da4ff74378d8fe288d2e41aeedb7b7f1d77d6b522d7c932ae59e7bb77c089e72a9f37de65518f58ef102cd5056535e70277b8430093d244f0fc3a186997077199f671d24ce061cffce9c31272d6210a77c53b286b7b847d8ea16084a50cdb6007e959c52adc9c2652bc2c07045783d102e3400da7f8081073af56b0ecf5c4f9c0f55508df23884a84d963561bec451732b23b6a87f1daf0896bd735a2eef48234ec01d481ce8bee5435d72526c71e5fb278c6
        0x59397b93fd4cef7bbf3c5762b5e1a3e91d55e9bbcfdbdf0a89564e6a728bb771df6c717b8bb594ca3dfd24359016faa920763fbb3d220e89cd5114caf738d46ed82438d35a1f4d3db1071a74870bf36d7f5319edea212a764858bfcff127713a22505c6f38a30d26e020355d750bc23f519332dbb8e18fcc9d03a2c76bb151c7bbb44c78659b95f0ad399b8ad259258a7d82c61bb74dcaa242111f6afe2e9dbad76c9a6f1f3ae4926bf98549c56cb17d3b5cecd3aaf5
        0xe122da6fca51be2a984d020b1df7fb809bfc11b38928543f41db54e57833a0ae3125522cd62752350c7e3dd20b58ebd29176782b1e6637e9d45fd88e4c6651d6bb7582c3ec9759d259815afb83a347514c767cb16ce9fbf5a0db6451caf3da6b900d2e63899d247a2eb52f48b16d6d744fcab3bb330e42c182e9880bdd647cd63a590755f098c17aa7ba3fc8f92c34dea17c5ef242df6e2570c34634ba5f6d0fed71def703a4e91a00b37c3dd864534d0529e1ff3423
        _ cert977_70 (by decide +kernel)

  have cert977_68 : Nat.Prime 0xc17b59beea35dfe3a9723a97df50419d148acb3ba4d5fe5b2c7819c5eac41ab383960a2dcf4d513b0e62c2ab81a5dd3e16d817c4531cf7459d8f381f8aadcfb65c59c1ef692cd752c8a73111d3a52009dc0b768bb870042d5c71d0d6f77066eb04794ca69430c7a1fd3cf0f7b5c47634c58c4e8121ac7c49bcf5933215c2bb70d0fc8a43f979c3971e36eabead1970cfee32a3e666590629416caf866278b4defc3bd80f5ddac4ca63544adf2dc8d855b2a0bdb1c1464acc5 :=
      compact_sound _ 0x35e711f80c2e71d771e84d2d628798fb141149b130bad22cb802e3bac5f3cee7a814e2c631b297f376591589e184b793f665e11b1d3c2a54652dc38ce3399fcbc4460bffd3181b90b33deaac686199a85e54e2b934a097283363ac2e534b200ecb5b7bb156d3a63e6f6fb3e8146e3c2fa5cbf356084d60d19f53c64f487eb7eacdfed901c69708d36adf8470103e1fa14b5725766eddb3fa9d0b0e7f1b68a66c88abc8790cc29e1754e7a212bea1bff6c05f8ef2d92db2a95
        0xb523305903c6adffc01837dcf78631d33b845b0264d3ddee16866168468fc4271f8047f63eba9f22ae7254a181db5a181f240021bff7681e1676dfeca257010b450f6a9fad5faf4ebbc5d7ce232fb0c0b8e652cb439ca2e2421733a48e8170f982f8ad6c4bbb77ff926998ad8337ea22b1e96808ce9ace44ddb820438583edbbc1ccdc9f60e1c27840aa9b397ec3af4a7e1348b5ca4f5afc335b650bd9ffe9dc07ee16d8a79ba8446507ae41b5f1c11676562fa587562497d
        0x8592fa608545c7f110b3833f0432912ce0c93dc23ab90ee433c56933bd216332b548a08ee765304cdaae7bee7a4de453992b2ff4ed6bdcd5f0cbd19dcfab41d78da66069a8aeea8cef052ce6e897881ed576b5ab73fb1f75c6e40fee744dcb1a343dac5ded560e68686c626f08e1bd08dcca5484c8b738a78ed6072d10446c354215203a56b4ed0f6308307025e38784b667f2f36d70f6b571b3ae86239c713c8accf2fe700f8eee7a2951eee636a77b23289aaed6ca863a3
        _ cert977_69 (by decide +kernel)

  have cert977_67 : Nat.Prime 0x951af05e56ee27e46f6e0f7f4a94a51ccd148bfd407a238a990ed0aae7c95257d8f27e40fcfdac176d6c2ec0a40fc495f0f242b3d40b496add258bd003e5cc943f84944e0a7e6a901da591974296ff6172ca8966f61880e70436995d85edc25c0949cbcbe71353891d8e7280bc3a049e1e800dc6f01a3c63e7172a00698feb808d3a6499652e6ba9ab55d9cb58b3dd1c8ebd8aece4b14316189ad8927caf80ef69b3c17d75547f24bacbebdadc1b78c9d5e206cb798d85ecb2879b5f :=
      compact_sound _ 0x868d3f20f16dfe546aa1a4fcee37acca51115b0e3bb50489b4d78040c63eef12631010d24d8d8dc0e33554994e3ef98fe96c84c1bb29e0512ebbd2346e4dcb76356b78fca159686f9cf8bf8f67d3d12abab80a99ed336d081615ce182ee26d9a90acf89e7126339156e5099fce8ea478033fd770d21f54a80636cb0447e37d77069b95c40d4238ad7fefec294ca3baf770a1c70140c4d3e029d948cec9e0e355578bce60d271d6ecbd82d9454f91d31a5cce1651c8cbbde0cb2ff10c
        0x75a6478b43b4544baccd4011cce00bcda4b5b31b5f1b031a0b24aa9fd02e79f537eef9cfa7160a2eacc5a3e13fdfe17bf2d1635f95a180caba1159b7e1c0c06ad872f1390538956726000d86811980ded972c4e77c5448ebed48054a187d6d416c26385846453d9833457af5fa21225e51e71bf3ae3521fbbba1c88a31b652bb6e2b382aa37b8d3a12ab3b2efae86864be31667057aaf30cf306683b67d6191f6c5dd2528d3fba2b0658aea0fb3ad2a7633d166391c591ed3e7086d3
        0x44c24e0fc504bed1d7f13eb95bb59bfdb8dccb2a8c43570bc40f4c57a52d0c6f002a9e281d333886816d40509d3d00ae58f882182109cc3bb408f4a02ffffb924f6f89f4b89815def81e77425d9bb82ae3aedbc525b3a8b9da85df23fed89212e4bc1a49aa329ee3dbe894dce265595039b9ba5fb070a305818e1c2ae2999d5e2380c7d1e1adb0d2e7b7307689673ff6416a0e53a8d520f30e783f1d9848ab1d2a683167c3dc6c620fe2ff7fb17797aca090b66bd3672824fa3641f8
        _ cert977_68 (by decide +kernel)

  have cert977_66 : Nat.Prime 0x5025ef89e66f0df447ebfaf637e2896b4964d01286ab445b25021a5dac37ad35480dea41646447318594d2f8d6bfd985c82f78a8b26935f74da0e2683b89843a6102a5e093213e675da496683e1c5bd9a66d6554754c65fa4c60331f7626b60e4bc8f0eea387f5de9f010b67a51eecb697c55efccc6030e9b4fdc6900fa7eebc0c554664278026ac87a4eabd8d591a84656bc8eed8be8fb522acc7effb1a078269ab73374cfb4b0f16e025f3562feabfecd04c903dfd05053ed198b4e639c67 :=
      compact_sound _ 0x251e53353fe62781df6773a6c61aaa8e7f4a14a54bcd70ba4eddf92bec8958ab2c5ae3a104cd74add75446aee5824c825b76f84aced3738140a2f533c28c79fa2bb85b038f41774b455030ae389a6ec333ccb0b9f26830d59d9eb18b602ba09248c977788c6973be71ff7ccc57af871764330d4e76893846dd62163862febc636e5df472c1b731921954a88e994dbed6dabb64f8773407816ef3f30ebbff93dea303f80a1e8271aa4d7104d979f28291a6da7928d365f3221f8c99b0f85106d
        0x2c4b935696d04891bd0c0d364a4c1abb0293f49f5594a1e033b4845519a5351b6c06ca080707d61952f1a62d221055e89ea5cdc71fb5c7ecb32df51dc205fbca0123a872c7babd7126e3814a4b18a47136ffdfeca9e83eca08b2a274766921a08af493eb1436902aebd33fe451b4273f10b3bae31fcb00b9529acf1c0cf9de79a4a8c3c37bd024eff7d2792d4bc66160dd9e833fd0cce6b005f16a5ddfd98d56f8c4c293edbce8f3d76a31231cd2451f1a666c60965f67a950d805e9c3b90d5
        0x23d0c8442497e675c87d592272631f02c4124f2d32bf03a8de6517f94e9f3530d796d3e7e1a63d85f1fcf70f61580bb5836ade4164c4e29f156d821295e83c8005ab501d9d612a373778aa486657a524eb5ec24044aace234f9319793b8a9c996fb97b0c05ae7ccbac820b798cfe43b90d9774dafdbb9ac5d37ef62f83263f835539f86bd2187e31dc3a11a2099adb8ccd3991c25c6e172f570c00d928bc2cb3f2fd8e2ab7adbd92a49904803a982436cdeee8c6d6987511a5d03bce9e97234
        _ cert977_67 (by decide +kernel)

  have cert977_65 : Nat.Prime 0x43f10312573257b9ea28c59815b2266919e934138182ae7909c4acfda910a3f52c5cd70f782c42bb2c52e23f23bf78c332708f7c3fa4bb15de655fce0b13a18267279ea1bf0008bd0faea28399a8d88f1500a686a5994fe62431334137b4270aa8c200442477122840e1d4bdcec1b65b6b5fdb1371706d1aea415efb3865c94ffbef8b0f350af4aa427954ecd5380bdab40e8308bbe158b1619989ba97760fe5ba2be1e3754020a89de6a6221be34d1acc2e8297dcd401a116e013ec060dfc155f74556fca7 :=
      compact_sound _ 0x30c2429c86f8f022101ec6a83340db4440a9900edd02efdb19300a7f0583f8427c13da10417ab4b59e1f952f903e86664985d7bd23dca2b58cb4d161c8b18d6333ea0c13a1d93b991401d8a9110e5bdc2d3545b8965faa6a06f5133675e4cab21238b5fdab73c56b22648aacb30665fa3cbdde8f89a5d15615855980f3389253430b5a685e3f4ab37e61e818fb8bed4b2616205ab3fa935b1fd9e84c85401898631be6449905867ca3e13e4da7de6adb94398bb00ffe77a212250a5e184ecc86e52fc827972
        0x3985885b92f5293dbdeaa2fb2cb2408c00ac2f232512a9a32e4aed37804eb985d27bc92090797c46485a16f590c6981058fbbf4635a4a5d7f036c2caf07080d65b827a090468cc0cf7a86b9bab0eb63a7ccd7157917b9ac74a2001b79ddfb75cccc23bb81ea9e318c1d3f4d5c4f567dd6ebab1a06ca68ea10a85c161fb5bcf0fa0b5e9042fe954e362818ad64d143625c2daa363e5dafd3c55e4d247a7c74cde0b15d6ea56a779dc112b59ef703e7b7912bd5b9fb2d777b267222b751bdfc661291016c6179
        0x3f81c1fbf338dce0bc9834c2577b07c865237c6e7c0f8dba16fc8a6c338152b92f6c0d36b03832fe364a0a55ef3b1ec5f57e69127b1b5a252f0364a68a1f79da1d20ca38ff53bb49bb2c3ace6d2660189a43056449a2ac96f1271bb6791e0e1a67427652f76a23e17e2c38fb6030dc7daa86e3f711f92814592c431b1f66aff7f80b198b0f6e0ecc28c657649075cf1e5e80f6c00169c2e24c8af12678582a159d336a6d658121a77e3a889bc3eac9ce66cff4f53296824a2797a64bb45dfd020a977d6c4e8
        _ cert977_66 (by decide +kernel)

  have cert977_64 : Nat.Prime 0x471204ba44e21a80cb489cedbebc17f010ceae45f66675d0d146461a05d666e39db42f50f94e57d49d15ef1f0092867b0b06ef26f446f4cd86b58bcaefba9aa07016956ce700633d15de50af17dc6580d4cc0c64ee5414886e83eecaf55dc85b5e5e1f10e76498aaafbc3562018e0c8bebef19913b7ace0a225ba4d8355965ebf1c8cc7981fb705bd1204d8a04d97ba72485c28ca5edc53ab759258549ca4eb1b0b1e67dd379d3241b6f23daf88da6a871d624d7b71dc69052241c154d9a7f8562f4cbb9058d434eb :=
      compact_sound _ 0x239bdc0c42ba9aac70321d1371be88a674547c404f0e6e6c7185e1e1d95a8e856b56c2e6db8e2a2113d2ac2d09d729eb656c21ddfa08f4df1557337f16951aff4ac59003cfc94ead467e732f176a619c679be2ca3b5158df790ecff12682c9fc6348b5c1345055c1497d0a194e2005ac530477ed6117ec1be6f35c014ad45f867472e73d91acda7b4ec19d0493a9f9c226fa02dc1b9c9a38463155b2d3ad28484a32af276c1794705a936987f02d94fca26c333badbdbf13c12a39e08a29ba2855e3ebbe918d71652
        0x39a1dbcb498e7ec036f5c109b33ec10374cfe62de44b944f0b23753051a7fa5a5d71990121df36847d48b496797f354b296427b3193edd70e5229fd099d5c90f6e15721eb372f0724418980390fa389dd97f0b32c950592cc85364796d04ddb1e4b148fdfd498f23265356b9f30ac6c23ae77100162abe244f60170214486cfd82258001d90bce852318d26c7bd4b546bea9600d0f7a5f28f5c750eb561d07b973ddd4f36d90f808633ce67287c2b270598cbb9236224d4e229f56cd7695e7c3a031954ab4bdc7925
        0x222602676b463fd2a4363760f42a53e08b1480fb0238d13766ada0261045714e95d0a22404e5f3c5465a0d630e464a5a6628ea16e9391e4049fe6fdb2770713d627db912e1ccfbb84c1d026372ddbceb0c3b6f196db07ca72a034fc2dfc357f696fb73692e4d2f15a3eb6834538354b33b24661704b755b5135fcbf9f2d84882034b2739edb15d2a73d262df785682f312269277c8b3e9dcd47cb5ce2c9ee1c37a24a806ee48b6191581efbff777bad40c995a180975456b61a16c23d608f310f225ae7e8a5bba7b4
        _ cert977_65 (by decide +kernel)

  have cert977_63 : Nat.Prime 0x215b28dbdbd2e4a182e6bc6181bdaf81cff6178b7633d2cc28326c9f0606c3f86f3fd0115dc29fc4c2771a8af6af277429f093c8be8a9a10843e66421d27c8766da26f15d077638c4beb8b37f0f9ff768e9fabc2151474078e9e402765ab23730f1874e64579d4f8907ae2198caf4e0e2593da6a89779df128e3703b2d6b6bd2952f9a7e70f392374bc5ca034ea6158e6f72ca38b45eb8996b29644092d1894b91a7861173a967bd361999582fcb5e31b8b0313794414f7967aeadef893613c106fe69add0c87990b8c2de417 :=
      compact_sound _ 0x1bb6125859af8cdf6c7000948252113b425ea8184a36836f1696066f28eb104a90cb5c3938797fbd20c67611fb9d4cefbd424157a757b206a221b47da77f71fca32a5b609d8403e6e0acdf9882aef900082a2f30460b33090541647efa95b9ad111ea2d2a7900c7548453fec114ac85a012bbd641b9757ae5e039eb0daede4661a6cdb9e6ad0dfaa7485084f198958cb8ec38cfcc0970211e5e1cb4712a10d9001d621ea6578b8ac9afcc85cbbef4375a57a3be406a75c39c89ffc5abbf89d6159bc80c41093d577d62cd1c67
        0x14cacf8505aa2cc671c6fc4a5d544096152683262e74d13c4840a398301d3347b55c5daf2d4f8cac8fc7e963d8e333425e1a537d759922fceae0bbc400639b8eb00d5bca817d2929204e25a592534f6e18542f46f3aff41619476641e6d46fe8ecab1362e826e763e9d127f416dc690729e09dcc71a59c622716eacc4e977b63f1dcdd983a28b53bcd67efc2844a10e8d518f682010a6348562a1a0c6e5c77bd32ba62bfc7bc786fb2c5915980136084aeb323fd08bac32709e70c52bfee7f0b598d644024de20bdbf940676a
        0x4b2f82c2b4b6e5acddad568f9f0c0917b8ee6d4d99b8480910b2eab1592beee0541f50c31503463d64164c79cd10127ac98aa7191db26aa4ea827ec981749432bfd2df2e9f67c91eddc98f38230bc714bb516e3f1ca3c09d810e3e5771a54ef855792e2aba4f173f0ecb75e7b1d80bb50c51cef0a28b074e7557bbd7362a596832798a030b1bf5ccf304fb1b05a374e9bed50096d63b50e60e969058031422aad77ef583fefcd4a29aab0191bc5ac6f03981786e1b1f403c40ebd0c534aee1030b0b0a6b5557ea5e321f2bae
        _ cert977_64 (by decide +kernel)

  have cert977_62 : Nat.Prime 0x21d83eb5144b3b7ae0919da3ef6436d3f6c1f263c12f1522a5c929b65a5d5d5752e0ff5d9ee2399be450592e7fcc38481d8dd9f2ef5521d2422e504195151da629bd9036624523419a083e8202c1a8f48b3682862ce380baaaf51197f9686537fe91109ca4fe5dd8d14ea83bfbbdfbd06480cf96a13c4084abf2adbf04d35fc32dcd289ca0ef75dab6e57d77b989debf0cb6f58f386a0d393665396b2f12ea0d5fd23bdff264a4cd536f7d25c88025d2d440a1571aaca15cf51ece4fa7b9f174e4a2a7009c62fb84c39d67a8acd1 :=
      compact_sound _ 0xb729b530831392c76263a94347df8dd2d0c778d5c64eeedbe97014698a18085d3ce02cc7df1798c8c84d8906fc4959a9352cce092c88cca9700aa4ea1677b55a4ffb39afe5a83c49d7a37aa4a3c935f2bbd1e10339eeef6de84c693858b8a8e9bea4d71ee62149d6d5fc21938f5cde6414167c4453196b78abed4243238954a798533021264f570661566c0c8e0bf42a2638e261e3c3e57b32144fda64ceeb28a71f84a6c5a89a9f776641ff7b03a2e896f846cd84288e588377baffc791ef9ee51f2d87608ff56682675c230c5
        0xfaab2585911fee72221d2ed81e8f16f9e48dce3a8f0b6b3365a4db99f1c631e5a489dc23bdac9fbd2342d1d8d8a61e047b2e8fa8292ce3e5db21fa6523cba0b5f4327af2ee1e20147b29b1028454370d6b6133af061a81a6e644a5e9fcd9393866a4f5d50fb6022dd5d5e21d0eb653fe63ed6d9355844d0217c9cebfe8a7ae88febfa644bffd8546d902b6967239c7e6908bad104d0f4d7c08a366dc54a9736ed4d11fe8aa859e5ebf8b6c6b837fac4f9b2fc12f1070a8d30e68ba81c272467288c25aa9b12e8529ae77e2071e2
        0x13aa0408ea2c7a975172f646d0912965f7dc9d6b08c564bc9370711cca54a3ff2fb37e2a3636e352076fa63097868574819e3f4fba9a0358da430fc9305ea60128b4520b4f2d9a2af9f74383ca5e8f2b7b093c2a27cc9031b3ea1fa539f6c19db1b208fe38ff68758d85d592bcd6660564bfae1d04339fff587474e004a2ab836e0a32be51c2c9a4041479ffef07926211037126c52f8a8ecf367015cfd91151219ea7bdd902baf05ed70aa0fcc1e3e5e29e4bfde2eceb670803c4b67daa6ef61e090ee0cfed8ab66818957ace9a
        _ cert977_63 (by decide +kernel)

  have cert977_61 : Nat.Prime 0x2830ca77081956a1eaaceb32ac47011bb5064fd67567e91924dee1888b4eded7b26b2f3f2caca4691f1f69e737c282d5a31872d07c351829ae96ff4de109133551911b4094b219dde6e9ca3a6345f8a26550baff554e28ddab0304e4782bf8327e4c43ba03ee0f9caad9508d114176e43d69cbcf677b7d681d9d25281bf47652c21daa4f5f6ef7f1467ef9f61378b0366a656ebcba04eb7a1714e71030c775d7ad9b700929a2e0c72463c1ce63efad911b96074b5ed762d338a1c1dd55cb3f08dbf1b3b44750a100fa747e6282e8f :=
      compact_sound _ 0x19c93755ce6537f5ac37cadab1b7719950cc7cd6844d0324af3a50099f1621eec9203027eb9c129662a57f5953f1cb91198f73e2da61b078e4b9d12cd19cb3d8dcd622296c5c5226ab693f326542c49f9619cb40169308819dce2f3ba77f374dbac5a7c962fc0195d63b15ec586054391db2c93a76ddc9801db422e9197ec871588f8c731631fadf4aebf815357749419a828d5c95b041a9e81e9566c27d7592dca057e9458c1204689f17583336643491e8e9b31e8f76113767ea0dd42e20568f056a49140930d99021c0adfc5ea
        0x157758a527f12e19daa54329263775cd284f1671da5f1fc9a8a1252ee209f5fd43bfe03c8dd841a5d529c7fafe2b7ba930016e28fc7915ac79af64fb7740d383165d793738d1bfeafac12d7884edf658271280b4923d8d341e8bac20f500b502ceb108c8c6ec4be251971b7a70cd26be8bb537f5bf50362daa1cd9d085ca46ee3f6332593a8e8b9f01df6da3a594aedd0bbce8cc5d9b99150a2d92d4bd48d786d986821f677d0c517112b8e18bde20cd876173ca28e58c0b6b1453d124095f1223ecd7955dfbd9b785a5a4d70213a
        0x15faba3c77b071e1ad3a60eb2aa63ac7c460911a565a5d4a953c52ae3e3cf10869f4545b2d45a17183ccc39231c6317c7c9e3cb6a196da9c0a8f1659921b31f76e8cf5c52df3cab636003442dcb357a1ce2b9092ab3d33f6d21871267f75a70e2756c8ca1696fc890c6e92fec570c6b3c232b50ab752e8f323ba255421e868673910c272fa985b31b18b65e1b93e3663b94e6a353785bbac68a3482aabd0e423dbad955a976e8d44d4aa4549c9b357b0137c693a394c0323602312e7500e754b07345cecaa20e170f02f80a467c90
        _ cert977_62 (by decide +kernel)

  have cert977_60 : Nat.Prime 0x2ea09ae418656581d9429cddc9de60492504529fce358d6e2bc693a7699e80883dfe59d04ad44abdf51b71dd3fb0a9c9da375d33e01999085b8d2e315a138748dba1589dec82a00270e53b9dbd2c2d74678aa8f239f7ad692b6680ad0f6b02f294867a92ce8f301f9883cb67b591b6678cf6abcb8c8dd9144fc3ca7e75ff9521dd9ece86fb998860a704763b06c34893429a623c18f0b2fe4af7a214ae9855ce8c93a3e4c09ac597dccf0049c29c79fdf24610c7890d95325988654d1edb7ef342b6665972e3c116f6c35389285d6b9 :=
      compact_sound _ 0x2d7e2c208d1ba2872cc7430eb49b63f2d110b7de8eb6dd35c1e5f523e705cc51dc9d7ebdb6c65052cbc00cac04e98b2b96e4502535f79cc26c17c31cd4a2603872865214527d7dafdcd64d8cef181fcd3306f5d9bb440fddd10b0309b634d41199d47f7787185ebf594be97195ab8d36bc7f4016b9a6f40816e821d4faed9258424816ef8ba3d8c61fe54d5206df9facee272a335907e51a7ad85317d095961e163546807bb5f04dd0d26aeb3763d65dfdb1f412522717719917787e8d7e0a53e9937d090bcd51dd9bababfc2d30f09
        0xe824fc413c8ac88d2cc27334be7cc9e6244b4c1df3c631e88c8962f6333146440723dceb2940139c693dad5b02b9e1aaa433a54f5ce24c463612e589c5b6e2604e2692a549a27ee25e0a103594f63a5bc1135341e3e9e6fa0fa20303bb7074509f98ff3ccf5ff28266b485d28e275920d81e1f1d37678eed7dd4e6797b8d0055606d164bd3ec74b8ebaf6dcf29685322439649871eb044305f932672517252a5ad3bc2effab730cd65964c05fe0eae0865250124d6a2697f82a68107c0806056b2c4cd207cb021b84a5a50dd09d431
        0x895a53c7a14434d166f065cd9afedfb3e23c2f84329cc08f39abb8604999e7ec65d9f47307a791a6e67a58a735bc037b891f9aaadd680dc12885b027e7834005de74944d57ab89e24a491efb4151d4b6c1830170e44b94cf74a15c615e5b4b2105561fe7e82f39f42e11a33efb4b2bb6f8442b8a4958b20fc384c7c63d5fab1ddff9b665e71bfa4075b75b665f5d0bed96552975bf1c2ef6045b7faaf35bc1fac1ed800a53bd2a6449b8c28a39df21f6fe9042bb40a127e129e85a921132fb8c191ace08822cbccc2ba8c225df1b1
        _ cert977_61 (by decide +kernel)

  have cert977_59 : Nat.Prime 0x7491833a3cfd7dc49f26882a78abf0b6dc8ace8f8385e1936d707122880c41549afbe088bb12badae4c49ca91f39a878a18a6901b03ffe94e4e0f37b6130d23625135d8acf4690061a3d150a58ee71a302daa65d90eb3186ec8041b0a68b875e7350326f0465f84f2513d67adec2a22c66fbbbd6548e0643f09a44f69e95b7844cf5c9cbaec87e7b7ca78bdf7797db3ece8f48fc2374b8ef63a22ec0baff2735ee53d23f48e84ae379f0294c30d373f488a0107882625dfab441bda3b0f14a2bbd833783d779d59caecffd6aa72260ad :=
      compact_sound _ 0x44ffdc1713e479c720ae28f2827a0e8e428cd3e3208f0f86b018bf431191f660b5447d85a80cc8b68ef37fd8c09cea401da69264bd35edad713a56f0c4d75c881712086f3410b0810da9dcd04d92f0c0f46dcc1946f24e1c7d1423e51a72100cba90617822374f8895b9055e5919a7b2cfa6da25da5503bc957e4825206fd8a0813fac1c682f986b87deedb3148d2328f7ca7f8c3a4774e5eaf2327777a104cd698f71b846b64810f8bda777d6d4e2f7fe4d533d93ee9e8a2e2980552bccff9e6f600eaf803d25640c522a970ccd30a1
        0xc5f3476c70b682eb67151278a543bbaee63a4ddd8fc2a3383736b143db6792c92d460ac7e4d37f449d553ae5c5d65f7378e0f0a0c09581ad695e0cf8a6828d7576e49b413c1e34310bc8bac4e4bab141a7fa06facafebb64d6fa05140cb6af5a523461527bdd572caa6cad7776b67ae203728529c5c18bd29a8adee745c4258e531f2acae321ca1951f25efddaf848c9b590fdb7934b141b6ff5054103421fce3524f66ff5ca0c9e55566d99099fc11db8a81825e37ef73c2edb6f91c2f5af11ac3a692a6e5acce22344f9ef86510b3
        0x6312cd8475a5086865bba925dd30368a28aa8852f01faee02b37c301d2112a921d0f4251c25a0bdce6c03f99e7a1039e6911e82dfaa48145b60f8114d8e78f258746d93f4dadd62a40ca6aebeabf806eb828bb3a725772abfcb8ab544a68ca4bc86a7370bddac4fd32bd4065f63b3f98d443d229f606beffb7ab71e9bc004aab6c589d93b1d601b41a7cf2d6957a84013016087cb8f9a4efc8677176b90bd194e54d7b4a3bd481aec900e5dfff631b853b8f1a65647aff5906217179e9fa769ec6710244d0be4e9d6e7319e4c27eae62
        _ cert977_60 (by decide +kernel)

  have cert977_58 : Nat.Prime 0x260bce5532ae5372a957214e76d602fbe56d76516e991bcd165dd95098a1bdc80dd037849546aa77a47f76e0d7e38729ec735e9d585654a3f2a495733e83ae2d0d120766660b44232a62e175351f51f493000a2bed28308428c37e653103f1c5228f2b7058c3713dd19b6a745e73779819e0613c76b5292c2cc4f36260b811d53318e1ef9f5955107dbc311497d651b4f00946ca461a8ffd928839e6074a299426da789bee6447f8d372bccc785cc3702d3f05c88d415692786aeca5c13955d78c0a106774a2e283048013b824ba4e1ddbe2050f :=
      compact_sound _ 0x183bc4cd78a9a9f52b1e77c85b7ca681cf3df11c1c9bd9a5b586f1279f291456d4648b760c9088cf2d35b11d1ea283cd0bbe929a51ed581ef85b074045d3e2a8db33d0064fb1999f1227e0d44c9556d004b532d712505c106959954e5b16e284ecba5227a699269b9bd383ec6e926a13efd0f8f72989e731624e1cc7b01a130ca2969a2e365fa8ef13c61472a386b08b13b52b4ec9c4605ceb57ceddb0c42f0b6230ed415df15565c4ec29eb018cb2cc09651992507711efb10849cda1d23b008de68f67eb740514b586bb4103b0856631708304
        0x749d5f9f473cd7b3c9803f70ad0291f3c3376dc858be8ef8e60a1a948556c1e9cd7e917c89282be6b05408d97e4d9313c6d2e0dbe0dfb5285ce986031c07b2582f354b32f3f15e07a5a8e5974de8c93a91b24eeac77468961fbd13816649d7313c19e3f27594abd3caf16570b388aa1ecdb6d85ca349a3af02fbd27eaed908cb6b4a50a7a89d0dd82c9483903528a8e63f9cc7303a9ca34cbbdeaf120f8605df19e9e62e5d12a8a957b5c1f5005d900dc8586d73dfe95ba3de28593bf3ae0c91eb24863e9a57fcc4513d9281c72dfc599811337
        0x5ef38fc769699741493b09aae800a08796c0f5923a7aff64698e363a90f0267f78904d6b9a5972fb99fdd18a878b7e5640eaa90a06475d3aeb0fdfb1354d32bc38f0b0fb268ce36119bfe967dd4769774fc7c451247413e32d683e820e01996f2155b4402db9c40c20961524ea6a9301c83409193caaaca46ac6fe68e95283a701d1edfcc14504df6225e6239ca88a2e0b377e7e8e0ecc61089a78bf6997d620466c2d96af9e51fc4653ca2640085e455aee7288d0961e2d20d1e71bd324840c530173f28ea71f2b95db918be2c75d03889eb93
        _ cert977_59 (by decide +kernel)

  have cert977_57 : Nat.Prime 0x923ba46594bd75f92c0d37f3bf7c847b851d3e6841aa33f551f8590cd370ce2d98fef3201523415fd8ab8e51aa593c357dae0c93530ba1301a1606229d10924b98b0ba17358a33192b20f9d5bb6b94fee59567a0faa2f8ea8156192893db63e99c50310604ac280d2a2083861597ff14dcbe227685e630b3088896cb994b14546fc85fe726c3129b6f0288bd6747633c6ffccaacad2fc745fe2ae15103897f691b2d3496276615da9cdeaca2bfb00caab5fea2892ad0031b3afdd5f08f19c83c499c1ae2a5bc6bbd700e9e699649bb4afcebb5a1f1f996a259 :=
      compact_sound _ 0x70fb06070e7dbd6bf9ea396d5a61b35561d0fd5d4966ed8ac79d4c480a0e21bb907a283f71d6e60a155580bc32c36b3996e6b948e7648e25a2570e04c747dbc8548d23cb8717c6533834a2468420d627714a774ca4fdebd5003536361de919d938fe9da238e0544bf6af640a2a394fa6f39c0fd7c35c25c6a6a105df6beb9985f448276ebf91f4ed877d3785dfbd302d051555623fc291fc1eb35ea47b2e0455d19a082b40f71b2c2101a037c30b3967e980b3f8b06a595f502c75330af19eb73648d782626780967baa411ca9123b34373c6c829b0531d75d
        0x45164f452da35404239c65a0aa9f752731498dd75fffc5bd5dc981ec7c2fb5b0efef6889d50833ac7835eaaed0193ff16f183a734593fa66fc1f72ec428b3078fe9519c73d80f3a9f02a579da23820e2d4d5345201af33b83074ba7250abef1b43e2ed516455899823b1320be08ab5f43283c6896ff437b9b5d36626253ca17ad1c2ea8f2e0934348db642e08b068bbf4d13af43cfee5482fd5f2965326ab064897234866e4db9aa8b5a40bbcc112ea55446d0cd644916e70ed530fa2f256096427c37fc4d9cbd5365f8466c1fa51c65fc4578dd594a8c98f9
        0x2014f44cf5555bdfe4db22b2e366d9d8c9c75f6ae19f003f26e057a651df8dea696eeeba2c279bbb25216c32ff0c814aba403bcf1bec2f27ecb133b9f0a0f58768a325d69f70e304e564fb7b023d93720ee7448fc77b11d0dd0a0cdced368544cd613d2891e590455a4667517e00bff7a8c50da6d02157c7681e6a372ef9a2fda289f30cdff4c1e2cbbf9b676222d839bbbb4962cc3fcedfc44325829374574d2b56bfd9a1e791c9a166b35bf23a0661bc6bb5157b726c25d1abb32978f157105332bcc726cd0dcc0ff24bd0f70e2e51e64345c0e2f0c824ff
        _ cert977_58 (by decide +kernel)

  have cert977_56 : Nat.Prime 0x5c89be08481fe4a7ade05d683f2ccbd62a3c817df98db4e13ddf285a1dcd6278dad155da4d604f5ea71c900fadcc7819d98823f53a8d5c007081efe1e7647c93d69fd5c2afe17455ed4ade19409a14494d488b93de9b218465d87bebad90d539d4eabf05cef4f15854a8933adad01b980d7521a80b7151c7c2d1082c7e0769abd17bcfbfbbeb3d573ae616a1395f4bc4ed718ad7e140be0a1d2dbaf1a22ab0630d42d90eea93a96ff033b7cd214b15ad7587cf17fd0abac14aa52a50b445c637849a72b4bcc87dc64a47cd0be6fdc7edeeee13fcbedb51539f49 :=
      compact_sound _ 0x4bf24d545ccaf71d5fec2549ad20ded9f7925d880693de2267a9c1f2e6aecd3c3f62feeb8f12af3d7c75c8631becc5b5b49afdac2c273de9623735a4ad71a457460aaa295bc65330344f3175d6e3183aaf28789594e707739a986b941110736fa5337cd8858a554cd16cd36bdc1c967173799ca776abde46d5b17c5cc1464d8db930f06497b72aa12cec83858a5a55a990f88e052dd951199d9997b207f6758855a92f722c59d2192f19073461df321a9e62e67e5db5dddc43e4b4cb9a7a5f69f77792fdf068c1f98ea0f47444a52ea01f8028773d25fc02db27
        0x57197b396cad9189cc8da10f229b46ba7e36d33924fec718eb0d495b929c153d9d6d82bdaf6ceb5917e54761b77385d45971855cf4f34f9665dc057da0e7d9f798d3063a25c2036590b0256a29f579be04a6aa974a66b8e623e6cb88ba4a896b2a48151bd90a4b0ca9f4ea4d28ba5bda1548c125a37d066fc79cd9847225305cfeb0b76ce5500fe4dc73f4dad8203927ab9ced285022aee144d61b8042361559f767c09e9dcd7fba235ef7ea6bcb521271c59595d27a40de8bc79b1c742539fee4b58928ab3b8676ab9bb1806d029ce8a4b3d6ce387f97021207
        0x1094072b668a2aafea145d208c1e8d7e1cb25c210b5900d95960a02f16b5e65034be4aac866c5e9de7cff160cee4734daf6a00e8821e8b02b17e81c07e4260fddb8fe1f7a4fdfa327bac92d40733e236c1153b8fc75d28b2d6d1675dfb9983d59b4c12c7ff8b57661b67ce57abac4e2ddc91c6cb4c42f1ab36bba735185da96c26dcfe8bc04448006a2c7e8285803df52d12086bc1044710fcf56d306c16d2d24074ef60de721d4745dbea20dcae6bdfc27ad271c15eae4c5da0266d3d7c4bcdd100f119f3a51712911923ddd1d0175ac9d92aa169cd03e858c1
        _ cert977_57 (by decide +kernel)

  have cert977_55 : Nat.Prime 0x29d5d585467b4b233e3f7aba6cef8476e640329aaf9dec520434af021d9126109b0cbb4c1d131661ce948db0d6967c1bcfb3e82191648023c2dcfe2ea4d811c1e5fb6a676ffb70d408b2e4c07290a843d38c57f9ed9729fb16fb0aa5e00b8625911dd033e43c044beae5e5ef8f8440bda36f75f3b29c2073050ccca4b30162ff2d11f77a27b9e8ec133be28a433945f6a33defe7036e70cface9fcad948193c5f4d73c66b3a9a098ffa6d10615887d586ce7de4db1ea657d9c9ca282eee673df958974bb1316a8134f1bdfccb7cce21a2a70d72c5ba8cc4f1b3369a9 :=
      compact_sound _ 0xd08c6fe825c377380dce38181773a0f64c89b838aa805554fe16c42315784e9cc2cccb1626554ba716d8a02dbc59847352965845009aa17401dc15490e48186e006b8f398d3a4b660df6ce4e2fff67a7f3c71338831c0a1c5c1f9a313ccf05f443eea7ee1c0136c8c980b8061c5525f05b53e916ab97ebec79233503f4e4ac30cb4bfd502c57ae559ba6655c5941557b71fb7c3357be744f4455280f54ed62d16c1458cb5f2b84d447eb342edf56e564e8589b400e5f5b28575559718a063bba20ae0f46b39dd03a7c07780839e2ffd3fc0b5b9a91cd799d8d4a766
        0x1066bcf5d37d798e2ee468d6d89196b416be800bf980c59278bff8af46c7fbf9d03cfee09ddc093c476aa13fa14a97dd7b4bb4c64c67744de8890ae3e38c6674d63b06496bea59f70a8ccec405abbb1b875da99c56c31139603fc70cadd2bdb293bf8ef7a6efa9318d9e834203900e7c232a8c761b1c26a18a488e02a6fda4358ca68d1836169f21e30b8ec62f6aeb54f1cf35b15c00373ef3af8ad4a741718f307c02239778e297320db41933d47f06b7eff4518d250bae2c4354c18d8de11e3c2448e08e0409e06e8a05933f46bd0460c632ef205eecbc42238244
        0x1cae9d0daf0dc066b7e9c96d75f46a4d5a5835ac5f04d0e129c4f6d8c720c4dfc75f95f4470cba679b11c880de65481aba63ace4e52ea2b02cc9ba78571b8b900e1ca4aede9b3ce292e158597a8fd84a759b3e7f0d020d8ba1b08084d8e74505fd01ba83b880b6b0f57abdad76dcdcca9057985fd7e9777f32cc21d12f4fcf4d2e5999c6006eb1843046c93828fec6db250543bd93617f4b9afd6aa64d4342c8ee75ca9d88146229ba00dfb82a1f2d6609f6a52854912e82a3cdecace8bd771b3ccc5c6275fb5b9eb7988737e86936183ff3b9f966ede52ed2c85ec3
        _ cert977_56 (by decide +kernel)

  have cert977_54 : Nat.Prime 0x1a25a5734c0d0ef606e7acb48415b2ca4fe81fa0adc2b3b342a0ed61527ab7ca60e7f50f922bedfd211cd88e861e0d9161d07114faded01659ca1edd27070b192fbd2280a5fd2684856fcef8479a692a6437b6fc347e7a3cee5ce6a7ac0733d77ab2a2206ea582af72cfafb5b9b289e1eb0691c77186382362f7a3402871c4ddc5a6a9be328dab65928a50e20f2d4b9595ec13b9bb1cfb6b044e15f9841906a1e54880f064b2b9b30f0d13670ce64c2e980e4b130cbfdccd7f1443ad3d486226649f13ee51e16b744e67ba21e47c7c44c9509453be75bb01a2576dac1 :=
      compact_sound _ 0x14f6a469d126b36fd9c370660a354f57311210a81d75151db4fe6dbc7cd9d16c06e65c135475ee4e8273d6fc8521359c15c1d880d3d409b07fd4a7f259c3b991756f522cf7c1e7049cd8db3e5de00dc751634a1b48fbe90184802956c6bd3a109ad7b63be6ce93b59b18f9ab7ff5d1fc49d11c3e68dddd319341ed0214330ac9a41f88eca1b393efe5fe0811ef929af9565a399b82863fc5b3d4db73b39a6d71d817105b81f2eb4ce179b54134fc971d7eb24a1d07ec5c28c5c203e7fb8ab429370877974347604be393dde98c859dd5d0ad0d4910648842f72c59c7c
        0x51bb9da6ddfa00781d316867c981604cac71e45384e1437cfb6c7df88f74b8bf3d6052d5b57b67541c4a579f8d22706c8a8fe97aa08b70f28270cc1788dc65b7bc77efa0e580682eea6a0ad54a11e259b69bfdf8e777a03e0514453dfec7b0106f170cfbd2b2aa3aa87eef6d28516305dcdf0fbffbbb666196b292ecc0a0f4adc493877ff6ccfa67182e278e55dd43ecb6117b8e69a9dec95d3d2e7fe105385d40e7f09e57d52d22a5f3661602ac154a46cc6b4bc6d6fc7cecc8608b4167c06340f655161c44bbb4281a3d789832e8a9995cec2802c7ed6ab5f71cfe
        0x16d050da92fd32b253095631d524f54a8cb016a459f3aca1890db4db4e2fc655b3d68912990f3bb858906682e122c7d6975e4e5b62b6e28449d4b21c0b3d5cff5c0b37bb726fd6bb74781b453529a7f4b65861f462af4955140f001bbe3136299e51fffc9f2c300ed2d5923f61a691ab38aad75d604884750eb698cd5b6693046999129bd8af3491e1f3b5092083332966fad1b73a5fbdfcc5beab3e59b076d1ee31dca472ca8b49ab6ac8c28f0854bb2c20fadf40f0913a0419c4058521a5781603f1578ef6791bfded880e8c4178a943fbbca55251a87f0b09a62a5
        _ cert977_55 (by decide +kernel)

  have cert977_53 : Nat.Prime 0x1fea29d37c18635e1f7b18cee0c57d17cceaef54aefee9b762282d661d7c8e237aeab79fd6b5f32f0a81f5ba6c6720270ec03bfaafda64c47bee02ce86f22a95a8c32ea43f3a7f1ada5ff2038f63d273904d7a2f13f1cd632da0303fb1eb5590b78118002e95b08476d6cc33c36e122bf9dd67fbcab06b134eb6438d9df06ff67e776d5e309a8b8b3f6af1137e142b7274138c7358216ceefae176e055cca3c90758ad5c9747be146b31dc3db70ff6f5bf818442b1aa9aa120f72d50763c220058b4da987a3cfad7d66549f1fc8efb56ec941d4d936164a722575fb3058651 :=
      compact_sound _ 0x57599b7dca7db543df658597433b867937e0d35a46618635cc9ac6434ff3005117876cc96f003de6beb107a6ddad8cf57a02833bb90fd4d706316f2f748d40348947420cbbe1418f674b0e98736f1ebfc94cabc42aceafc6a000085ea90575bf1447fe973e6ac5ac482b3b995330dc572de65c013b68199bdfebf1a628e5020f70a9a1d8a3a5e7419b2b24dd6d31919f578d2c82cab215f8f8fd6bfa28b798df5dd48298291782e2b6bf84ed5a756282043e6e1b3e511fe1ea423591ca92c793611ec56ad0e4656f05dd020d46885e15ed2e914c61fc517dfbdc4cadbe3a0
        0x91fde9202d0aded5bca4be4c6c57de0c359f8b69c643335440cc042105c790cc5de2dbbb20259f851991fac559ffc7a654481dd5f8ac3c9796372607df6dc3260c5bb2cf435ed35208261b2642e73f97ed6c521f53bc676db5642eb41e6716a63dd0baad884bc8dca96522d6cad5d4ada120048c346ea83e111ed5c6e8c113d5f9448ecab6633e99ab009cfb88f6d87bc94f55560559dc5cadc4d5bd8c8bcce1e5acbe190ef404e6123efbb4185a8b6a93f6f5e8be0161afeb9d1930d44198bcd3e37da2b5910f47f237235b351a1c14c930785ef0dc173a5ce2badfebdff
        0x96f6625faac73119e27c4c98b294c9a50acfd2acf3f69ba01f87f711d251f445f29080300344f5548a925ce95f0426a7b3a84678004014184c984c4f4572afba7a3e21336a94531a19c4b16dcc8ba23042e28e26822592aa3447784f5d3d955d10015f38ddd9f5ea1ded9a299404585d03df006d7c7d7e04c63f5d141d004d385e4768543ab05d0e4bc01fb6417c97e1b1b2454f5e5e404ad022620dd281e78e2c2203536696b2dc784286a091aa83114a8c50c14f5e3207ab5b194b9ad839e91e4d63ec594d2aeaabb347670ac6678f93191ec757a776f5d9bdd40027c52
        _ cert977_54 (by decide +kernel)

  have cert977_52 : Nat.Prime 0xa4e6f14568fc6491ff8138e1e68a3931b15f658151acd2324729d921eddca5861f836b940af86dc2aef901376a650b3548b05ef21e7b66aefb20da7182a236d613e4e8ba586f3ca90f7a28847eb6858421210f451cef9386288621e4445a471b47bdb74af0d39ca6ca58325bc8ba5b1f7eecaf59bd18ea5b16b24c77abe1d0cc734c92fbbdc47ae0d363ba31843734c470d03cddbe6120cb603696302401e82197bd686ac50526897709898a5c764b9ac5cac1f27cb07993e05edf223cf3e3124a46d9ce6ba2598b7af4c34e10bd91d66a4c83c547c6d70f570f8c6c1e2360abfe3f :=
      compact_sound _ 0x823657e1cbadfa7a8a9bf3d064ba101598288204e9718bae16cfdceca906ed3cfdfcfc390f02b248a0a45152fad5b124027518b59a0289161a3a4a9177193082635925f02c620dd8821113f21d54cfa14a7c47e104e1fe8362b9567db1550c73c78f209526b8535a2f907be0702867897c254070ab7af4ead953069764a83cb2e6c3d5c0e1e540ff646666e334587cec87f6b34c83efb1b9cc069dd0cec685ac338c1ba5bedf904dd02d9f2c4047be7ab40fa30198bd44a8ab3731840d8d09ed808def8ac109c690622628ef87c80aac0d0cf4f2a83da0bcac27ac61593afdb6d6c1
        0xd068b36cfb61e60ff47d06eb6e22a24e87ec6bd161cb70b175881b491db01bf825b7178631c5d6c73ef60a121f1eb3baece8bf9753e5a3d79484245392232c0c45c3df674ae589ba758534dedbba76830ff5f0d580039eae36a18befe4f02412aaa63baca0665a0a88d57d2fdaf2667e3b780bd482cd88b5a31019514b8a0970da216de829874a8662d1cc12b4630f03d30b515e46e811622fc33a1e3fb0de23e80c86a91a484623bf8e636e3caf94f10365150730fea03556bc281284958d34561d0556d4f5e08610679c1f8eb1e5831f619536f8a36bd4041c87f3b6d57a0d7f0
        0x717afc1fb5a9e5c193d3987cf45c016bd8a9e41cad99054107b73b2cd6e5db6ce45e4da5b1f72ff6da63091cc2b550c0f8bf6a17cb340129bf5f660579aac48fdd58ebd4fada89e2ea6117908a0fd76f36569ff66db11728d81e2f5bba7542ee6e3cdc78b81b260b7ca3fc75431fb1ffd720a37d8af6790c5a7f6da5a5d50acab83383458994521ee6b3a2d34bcafe41c6672425e79fa2da69e16ea33311128600cf7a1e3638e29e0b4d9893b7d0cc871755f337364eaf2f0ed693e73680c2220d7e544135b9ff2afdc4cd37715fa9cd4b6d19221dd6cdbe7cc25663aa0d600d2984
        _ cert977_53 (by decide +kernel)

  have cert977_51 : Nat.Prime 0x42ffff4b7036f4cc852d87f7753eea16d1e33b8712f8b42447b6d5c6320d81bba30e52a0f3a5c7694816b9114ecc864fc8100fc536326b3867ff0af6e1ebc911c90715e14dc769d77334bafdccca174c40d3ce4fa28189bdd6f6bb04f56b0d1dde32c098a174f5b7dae8d914c79455228bd8dbe00e0cc5109e31fde2a41eb2686814761de8318fbc7dc6556114b54ffd1659413f6ef8a9a5baabd8ce1c482af7c495b7e7fe4b1d5bd90faee866d953e0ba9bdfd666c974319a8f234b642bbbe44f7279842072e4acbfa8225da8a590f6535e13543ced2cc071b9b933da9be91911ecebef4b9ef :=
      compact_sound _ 0x3d6f5ff6930ca6824e948a4fb7f649b3d5f280481cdd8e8a4e97910566ca8a92f5971845da9894aa89f715626684b3d51d5cfbe717d4e33cb4d197464ecbec8df44038d1131e9830fccd88469fa43eeb7d62edf7b34379df90b01a28af9bd3df0a11f905d0a31d2fa39802349b4c2caa2d2362abde29c0e7a76b1dafb45e293c1e3034e969196d70ff054e2bf0750ef2ac6fc1511bb68386321d80cf6491b9dc1a58d4a3896c856df09d7ef9a49699f5cadf7a8ce666ace4b2af299a848a2e42737767759dfd60f0b518714d1a4fc2fdd722297ef83d1ebff185cd9af8c7f34b5f82aa2ee6830
        0xe7ca44ee56cf2c36e80ee9faf8ea0057556732bfaa1a3690a4fefa39786d678e410f7f181bef2aa15b1e9273659c2ae496a9fe855c2ba61b4f6659ea0d1c70f237932259d6978606de563b0ac9255f2c5a89aa869203bd2566f016151d1aecd8637b745c2b5ca46771574a0d446852aca96f34428b02e1d188faa9ed523af1d3eb2000fab9fac87b6afd1e0d86d9204005d9060f7483dcd24633029d37885d244e1655080dbfb5bdbedd84ca083139f543c24b589e18110533ef982221fbf94bdb23ae2bc6ef9105cdb9e6f4190ed8b4f9504a3889d3c42bfda25fefd2264ee9877b3c4ce3e3
        0x18d10b73216488b67d637645d769079d0ee80b9458fe0fb9cdccc4fff1a3c9a5a86c9e5673a9cf6a106dccd5efb1373614c48a8ce33e3f79f51b626a301675218335e77ba526d15b1458da0492db46f23a8698a843359068a1aad6b62c21bdbe37b3be93e3ebae221ae2642d515c3d6a1f457b0c9e61540c951d08570b72ff0b00572fd2dce0f91c9ac79b6e3d3db14b1a48a92dd74c329bb8e3ce9896333e8a55ed33214dfca9ca704a0ed387d21ea5992443637913411335c8bd2bc83edb43df27e3356bd40cd3a959dea4cb8a61e710156cbbedd90faf1c25de697d9b5b3d20d64b720f3eb
        _ cert977_52 (by decide +kernel)

  have cert977_50 : Nat.Prime 0x1f573fab89bdb502ab4c0c5a01182e002cae0b186f1fd643f88bc67f75e9d16f8585f326c9f8cc077f78a111d89c2bd3d1d58360801a15a7a2a58d60fc2e0b4e11c9107c242207c28823ea78388b8865eb5313c1c044182e8d4de9fb91ccd362b8b03d97658675f0c0a66b8b785ba2d2e8eab0da420cc59cb064da3b09492bc15cec72a22dbdffd6fe83183e6b91bbbc570d19aedae05bf77d4684e972fa145a939a49d59f6a47a17643a0bc4dce0d607e06861973e5babe3b5042750bf68dd7b25d9534be58d70c6f1b92a4092abf39698a5b79886750e8d2d2f2db91bd67e85680dbaef64545f9 :=
      compact_sound _ 0x18a44313d2027523c4ae4de1c8fbd43b22fa5fde395f64ad4e84082bd7fe6d3a531b63b22cc5acbacbe4665b1dc396fb90999cc59344a439a45f6d2116a400ea0d6a1ed3dddbca5dfae4db0d048560c1150dd61f29330cc3ea80be4b8363ddd48849f53ca42ce6e51b7eafa84990af9e04162837407183cb436abe1005f072fcab6b3f181209dff2732296ff17a8c44f1b2525f856b3c4bc71f1270657fcca57e20cdb1a3935b621fc7ceb75386a0a2026952baa1af7fa1fff3d92cde040f5cc9891b0aef12eec9654ef1fada3c29b8a253332b669afae8b524fb22d473e9b4f2bfa7695d1bd771
        0xe3b32cc1b91e1a860fab8e67fe1761d407274a180a9edd9814b8bd2b5c0e151a5aa640e378b7d5abb01a732b6b150918e3d0226db0a61ab8cd1538f7c4084eec0969fc22cdc9bc3dd5d895e6c7f4bf3e614e9177f6ffce32f4c2fd5db5ef27ae40c41ab62bb1ea33d644f0b90961cac6fabe46e39490d8485e6163481c3391641b0ae4327059691500776a87f9fc64315f4d7fa718265099e476747675330ce4694fb199a8ed555f3c6cf52ace7e7cc69400698cba45d21aa5f5d2982f0408cd9b6a71a52c90660dd9877db2fd5cc9ec422f945278baaff1e6a1a665615468ac8a79c1e18887f1d
        0x13be6ef11158415972d1a8fabb3518aae2da15299793abd2532b680533b1cdd6fabd4ad7c25fc431eb3066682ebc64b7241e406b42091ca8c6e5ad092cd740582c177369f30e0283affe323a4613e113e3991b59e464b1b82ff27137b2f1b4b10a493141b879dc1554da27f7bc4a20dfbb96f62d515c1c153053fe1bd6f4c09f83f8510255d513e2bf214722f0fa36c1173230c8b7f7b466233ba675ebe93105ecec908021235f166eedaf214d9daf9fcfd608560661ffba5031d2ab5b6ecfbf52d8f414ab3f95b87217e8184d98793d57a3ab8e3475a38be0580809ce2c1baf66e4b69695bb7b9a
        _ cert977_51 (by decide +kernel)

  have cert977_49 : Nat.Prime 0x1a7992ff3e05b56ef3eaab665fd307f4ebec31ba1d022c4de0ce4ef17da0b88a2fcb5bb0fd365b1c1a412d076cecd67a760041e19d19e9650ae1a2f55ff44236ebdf7807b7125f543d4aa17c1c268ebc2bf73eaed17f0771af23ccc1f9ced2eec4b8fb701157d20c9b2345bfa2626c1ea7b5fbb7f9d36fcbb69ba4843297de4637347652bfb414eb368b657a4011b5d998fe6d0640d543c01c1fc0bc137740c7543613cd0549a3b7361be5e94032962eedd22a2914132658ade5c964dc2c208c98ea027a8141764970dcafcf7cf1d1d4426920eef10312abdfdc9a29d49777559167204786f58b07354c15 :=
      compact_sound _ 0x0
        0x9cbe583b60598df857862b2da272ed637cd38ea5723359609cabeabf4d94312262856b1c85817771ff4248f942b842b05b69cf9d20aa2f5e48d65cc508d9c827f03bf4f1ed7f0b0d0bf06b04c99efa10a10f9beb8af0b6aca832a987a71acd6f2c40d04b076da6b6d56b327646d2024dc636d81c7ae90124ed871009672514546828b7398bb3f2f343d7b2e319f5d1f924acd369636dc55a3c2edeb0775ea81d1837dd0b2f8f4e8ea23471ab8ae9a6249b21cf4111c56ab0613723fcd671b8f3bb9f7a2a75f8104df8d2526a4b054363baaec47c176188f12581d41f6045abfa99803a27d7274262027df
        0x2eac047debc79d2c5a620913c437a0d7823dd9fe757093aaf3626c73dfc540d6dfb2a59fd5e485f134d2c754fff164ccf764a9d188c8acaa9cad6bf23393d18039cb5d3091c8823c136d1425e70f2cb655d36678ea899676fb115058e9f04715df44e1e434c0dedabd41422c7bd30bb6079434284b340cb271c0407d2c97e404b37c360e64c7005503fad69c39487ddfc5d39249750cf203d2c49aea15bd4df97bed107b1d05838eb67f70b335c72cf34f86eacbce89867de88013a4080da745cc35b54ea05a35500d4d2c0aebaae6aabd4a3a37b778fda55b4ee55cef738390ad90ab8cc3e509a338dca
        _ cert977_50 (by decide +kernel)

  have cert977_48 : Nat.Prime 0x1a7992ff3e05b56ef3eaab665fd307f4ebec31ba1d022c4de0ce4ef17da0b88a2fcb5bb0fd365b1c1a412d076cecd67a760041e19d19e9650ae1a2f55ff44236ebdf7807b7125f543d4aa17c1c268ebc2bf73eaed17f0771af23ccc1f9ced2eec4b8fb701157d20c9b2345bfa2626c1ea7b5fbb7f9d0e88b9cd598e7503d3db0d8c9bc302f099ee6e2f0134421d6caf1c902fd526171f5c5ccb5b9abb23d5a4324994b85f7bcfd01be63df484509a8fd752d4c95ce86f87494264726d91e93228ffd89f98c33f4645f91b17b2c6fd733813a867e7af84805d0d5371aef7b6e9cfa910ad6f37bad674984229 :=
      compact_sound _ 0xe42cdbeb9a251dcdfa730a15033a6a21e67553f57f83c9683e1c4076950ebcdb045d9442cf78994727d67aa8c920526a9aaa729db985119eb3bb2f5c424dc799544ad507b3d342f5f5c5c471bbd69033d4839f7664bafe7176290f0ff199cc08dd94a8153dc655c900d93a10a6c474c033f466546565d404d59fadd0f06114c90d4f08897a29952d533b5e87e5c5927a3cfef3746eb86d9bf8767bdc9500eeb5be1736c7ab9e5ce44a821ceedb585ca7376bd6d3512fdf2196641e696072642a61e77c1a4d8eda0477d6dbff49d84935bdc0d391c0cb6d19d1587cb892f1c5cf46dfafe981debecd40f047
        0x13aed2b41fe861f7db1ce58d2aafce43e6c79b93b62adc06f091b150ecc496aa16215c80a24945169347fc7d6bc5d46b71552e4d3c5a323ce1e012c333f51f240e3672fe45451f3e73bc382f827164b9eea9488cbcc658480c9e22ab93bffe10b55787701fae4cdd54b09195fc1efb240b703b8bd46b9fd34e9a5c66fbd41628f48daf6f9b674d07c9869bcc2c84996b066fc9e2f7299ec5124db340c6100e704f3db24f754cabd66376b947dbaf6c1a2a637c10d24c6f2f06b1713ca083e77e3104dc91107675aa355adf1afe8784cf4399a605bd5223839b742bf6faa1afb6faab23f8396f9672f1408ca
        0x98168c04037a99e03f139ee3f971105302313983a7bcabae0c3246e9e209096760d3a7bbffacea56f569a3827df08cb272e35e7248320cfe632e090c84412896f74d0a0ab2bd9bb7a69646b736678267be17d3d57444808140392b4e704886606de69cf7d810b1d4cfa714d141499c720159e93e8e98287f6338debda8d0b5e32a53a15eef4b96a9558c4ab0a07e5496e6a97d801feef770f8427a121f7166e98225ed60905726190cf3b24e2581c7528e17ddb8c4521db0b02ff4d5fd61f312cd3e62ac5ec077adc5cc410db68ef4437f7ade78e75e5f96aab77eba5bbda1dc83569dd8f5eef365c3b9a0
        _ cert977_49 (by decide +kernel)

  have cert977_47 : Nat.Prime 0x1ca37a8eb22b54dee141dd2061afdb1f6424235a7ed915c4ce29ab4d2211171f1aeb4e53582808564a3678a18447c191c01d0f43f95cc38418e14bb2c5a7cc9040ee5f6af87c93b6b3bcf6e6acc3856e74df1782430615216da00dc1e4254613e034c99c9e02ab6b3ae10bb6e7bbcf4cb912cf2666ef8686808d2783207df7a02d08e386324be19825c810421c28437ce344ac066f80d4a4936cf844bbb1ad65ce26ad70be4b70a3f980f62a5bde372759e675ac0cf71356fe1f83d4ae26b594f7c7c124208348d621abdf041cc40ebb8f0fe434113e2d943286718caef9bf5da02788cb7a9341e9e5c1c5e3b9d :=
      compact_sound _ 0xd8ef1aa631761a92debbae350d95616149d044289c7f654eb840a584d83791c792e9c350df6233e41d7dcde60045c584f346efb6974cff4de8777acf0f7a8e0a159569f3b5a3a729fd6ead3c0988cce5cbfea8f01080d7978d4e9b76720261d8524f24719aa9b2aacc8679314e485cf45b457486ac200f9d4f17e31e05de407b643523ae883d0612c69e5f18a6678a0971d25f2de6945d721d4e3609e97b79e32056a06beb835493f4752f396af00affde15936fb44b514da7efe389403047dc0b7859c6c381f542f7fd8408f55e911b8af066450e7b88df38be3b3ad69249c5f1b5a499e6dc2de6d531e947f1
        0x693055f9948a60ab161bd99c4c979ec6bc20f69e9c100e01206e374fa3dd17cabe19393c3d38c008730107c1a1cc70fd76b155e9fd5d3440017bbaa6c4a24051cc3b6dc9582e158b638ad2bf99de4ca0a863fa3fa47b105dca03f73aaf01b3e3d4f58d4f03474cc941f2f0e45167436361c60d7bbc33d300f99650eb02adfcc9616cc92fd9fbd04bb82cd66a40732a10d62de4959d3d0f3dc3d0476d372db8d394d8d44cc40e08f43abb1528cd24400831e3655a4cf09bcb35b165dcd6bd40295b86f73e3271d2eead4fe971f7baf14237b91c226bada61f5e3aed0a7459be9fc6f3ca98f54edd9070cd8a8829
        0x10ddc3615b51a2d5dff0aef5187a3fe7fda6cf3f7e6ae3b790919aed2e73f887ada858102ce9ccde53f78bfcffd215d79c4517430cec2b18bb213f102843e3aaca1ec175483e96faf567025149e4fec5634dcecef2ba16305347f331cb5782983e5c206506f29310a1be0520f0210d67f28f219a7dfcc52ed08f15587b21728ed8aa69e67552c03146a950f441f5a04fcb55a567bcf7f93ada640969578d01ef998e4a88b07a47272b68f72f42b7159c29e25df9e0dc43a9d7f501c1dd3e645590b0b3b7715c56cce83eaf23f34afd37913ddb069fcb049109dbbc7575522777f06f675cdea4590a4bf1c955005
        _ cert977_48 (by decide +kernel)

  have cert977_46 : Nat.Prime 0x7431a63704109e8f679ce1d2695725e114a43f1021b774ba45143feb2abfa6f74b8fc20156242c13598990de1059c1f4009be6f7a1b1c5a1eb91d4c88ac0158f25f1235259bc30afbcae251d57e227556e5d43b9993ea5ab686ee8d1324cda9a94212c1d577684cd471b212f4fa395c920c3b845a692c0a3b676d48bbd865e59ad74b1a9647e8f2ba12c3400d4bfcbb87a71797338d8ba52b0bd9b9fb78b8d2721d4e705a843b960fccb781177fe15b127c36924b6cbdfc4df763108d15f5e17071ecc21f71b846cfb8549baf161137ce21e6351d1f50098efad10e88f8cb705df566d024cfa09fd48578558057c87d :=
      compact_sound _ 0x2e6e388428a100ed3e9f8154dae05b8598635c6a0c19ecd1cb3dac5b05937a0f900ccaca5e842fa0957433a09af2c48f10cb3b8e539f93f4834909f14e1dedd9f8c13dee40290600afca19a015b5710d959937f9fad0e0f9ddb6ba68843443885fda87435c6cddfbb3f8da033e9a2af0b6dabcd50531e96fe55e076f041045df56bbbc8ec7ee005c6f6919f8bc90f781fa003ccb75028f778512c4f802c7d73a19c11675021f207a17fb3ed490f654524d9884212e688bfa20f9cb9d714128005640b91f29c8b8573df990665534dfdf963847a5bde4da1791aa4a3e01584a5b3f506ccee10b421b5e0a7e9999a1842
        0x5c8c2bf547dc931b9c3c8a5a38ce019f0f257cd75df41151d02dc7abc3525d5574aac2187e267e2fc5afdcf0f01ac3b0d55c74a4ba46015ddda85b7b3777d41092e2483a83df8b3355ef9b57771ea8851c2812bfeea29a8295b4abba2cfd6cd21ebdca88de6b0425dc668edd955010065a3fda5c0fa77c521cddf478847a8c6e6b7bb93a5d1c2346ef656d5823ea1db3b274211c21521533802273c4ab7dfdb4ec772ac599f2d942e68acccf2f2ee767853cd1918f8bc85aa6c28c835a1faf284eaa682fef9526c23fbf39424afffc932bd40d843c903a67ee8f68ae40bf8fd9ef819da9b15a0218baf3867c3f17b59
        0x6ed37c33f9fd95535c699bbe084888b3155d7a73fbf6e71033388f98379b705224f517c45175638e3d607c86196092d3021a331b1e3d6fb1b68cc5824953128c9cbd8188c72a847dc1ca72c92eae3d8334f39654716580ff7397f1dba36fbea405f9a6d904c9a0532269566216c1cb4b1a8d0f7f256d3c76522557ecda9b8909851f4fd6458931d9f06edacad759e39996038992756e9df382724c79e16bdba0b73cde3a3a645d0510ddbd9d0357e4ccf0e4ec13e65e654acfd9762e37572ddd754a66e50ab5a3e4ad37b5613466eb87811cf771fe444d00bcfe5aec380638be3b06a9ddea6d8afa1afa59388ce9fef
        _ cert977_47 (by decide +kernel)

  have cert977_45 : Nat.Prime 0x1d0c698dc10427a3d9e738749a55c97845290fc4086ddd2e91450ffacaafe9bdd2e3f08055890b04d66264378416707d0026f9bde86c71687ae4753222b00563c97c48d4966f0c2bef2b894755f889d55b9750ee664fa96ada1bba344c9336a6a5084b0755dda13351c6c84bd3e8e5724830ee1169a4b028ebc03caf69be8763ba8b1dde2e1bdaf19e812341ffecacf9c002abefed2240b08c03145eca1189479c9db337378bb5af9b2bce969bb326b67919e8645318bc59f666c1792e46b017774bc4798f9302548be5bffb52b72bb49483934d9697c68d220bba94e1f3af3eed6dea2aac00c6430a045ed36fc05ff1 :=
      compact_sound _ 0x6dade2ae19674a6ed354eb6416d9562785e08f36a2fd3d4e73eceda3676a27c6a1d6102a43e7ee3189c48db3ce55f8fe03bf51f20ae6f78e1dba6b2915b4d71a80cf02ffba13eb0b6cceac44771e1bedcdb0b5c66c984af73b8019dae2715d6f2defb9306c4ede243d3282b55c3dda1859a8e3db6b5d6cd0fe61941b951e75105f36a78d048da6a37f7a45ffc0f9ddc906e7b60ad535f5d2ecb9c81ca8c025f405784728e72326595e14e792c30db5c1bf8fc1ed5f78f68421e944e12bc0175a49882e58a98abc5717398fd245e8af5b65586f52f363d6446c242d70efdbbc43154bb4034e927b10b46cb136403ec67
        0xa7b67797a0f0e0e370b6d75cfdd9c2896cb8a252f9615ec7dbbfc8026977b3a4f95e2c98a177f588ecf36af84ebebf0acede5ffd9c27642a4fb9f3330f6fd9b096ad0778c97b619783d10b71f1765f4d5ee426dce5220885d5934c0be74340c8bfeeab975f102dae9fdf9b3a6072fc7fd78e37ebbaf21f2d4249f06d920ad5f73fa2f9de5b87a87313868b4183819ebdcc02366b48a184014a675630c6628f8498fcead237a48c260c1ee49fec87129d242f316877d10166039e50af56baaaedcc124ad82a550c02c583ba9886dd967a8e8ef9a4317c4b9c9d3652290e7b2d5faa08e7653adfea8caf9aeb2c17f5c19
        0x1bdfa137dad62fb79aef2f57e06015df6c0b3fbeba87ea7ad285402f1869582ab6819862abbe733cde9a5cb40f46c69cbcb3e6e1b134e774e3ad819a2473c94202e233d19b1dde44a8f0ae0ae808d7dd28830d0ed9b9f7c58403242996610b94c0e63273405fa83a8ad9d5103d3a9422dc00125312c2a5b7710c5f102160136f7f9e41e6258915192859f4fa6df176e9d8f59e7aaa4f97202c602360462493a86cd28f781482212a2a463e44049b02ccc7b133aa2b8b4d3589838c7fdbb698262bec50e607cf9404920292bad4ba62df5eb4c75c178f696a8b09d594e1738e0b84d5b8985d6bfb463d0f555727fe42bd
        _ cert977_46 (by decide +kernel)

  have cert977_44 : Nat.Prime 0x36b4539105c0f48245f6360a206a8bd1ddbf69e87e63af25266861d5905bc9854a497245dce4c44fc462291cd2fc0ed50633ddd3aa18fbba436b8ed36336d84fa49bac9af61b091536d08c54dfa497b9710075617d4af778c059592601fabd8e17ccdb4c2e4f665d75e27a8a8fa5e2f4f58f16233e0bec020358c6e59db36f285719b36e2493debdfaed2f583ec79f4d4ebc8348a3160c07846578871f71b98cc88e3016dfd2f10f858536a550157b8442f51248bb97f543e2dafd197e4b8220949bdd806be894c2f7d66bc314d568fb2c5068f40b2ff492dd37624f827195cf5b44918294b33cd49c60933d82aedd4d513a1d90af3ba291b17 :=
      compact_sound _ 0x258665e79f469afb10aa55544f37293e8c0f98e17cea2a3e5f3462f3a1c8a3278adf8abf39d793dfb92849a939a33fab38958f0fc7a51171cc10142bda08ab9e556c0b76d23c39722bf3d47e5dfce8c368489d15203152f0a96adf03d08af2f06a00d8319d038a5038c60f58287ac53783548ba0c2088bfa1e54db1b8066132a61c62778a20b29039ea47d572551f381c296026e066f1207d5c93566cfcab2b0df726fb041d45733bfa499a4e8d0ea889cdd12c028d947825224506da0c0891b65de1c03ce484c59beaa97f2084ca76faee1bc659b3206ae1a2743cb2b1d9b3f3d008f55cb257208d3bc8078ed33aada32c1cccf5498f1acd1a
        0x1777326bb3a8456315a0bfc04c6d5f62fd33d131f572119daceee19f60ae70132df69e9dbef36c2e09d56b245fc72e120c5592ca97beda9a20163619de9900dede9dd49e3d48314f5478e6def7f80e7d86ec40bb3e4caded113a94c33b0c8d35a9e7bc75d30c536c1b252b7bab3dcd1acc80684ce239ac1c8324a5983aeee4f6f9ee2376424ce0eb3e43af46d483b8dc87b7a04a280046cb316014967fd1cf0b9f6e5355c2c87bb365e696f25636a28ee58a60f4574caf085d6e72ecf5574d242fef2f834402cfd71c46bc2190c65ed3af9920790b121702ca5ec0bc62dabaadd015f3119079a1237ab6b009139c628f0a98cd240eabdfc290b
        0x30bfbad035f73ce643806296a2c72ca53e89b4deef2dfdf3f1573d4b009ab0a65da363e065ee6263247ce194c2f92beee58834eb305f486e9aa2a353bbf052d7ab7c501dbeb598e14fe86eb2eee98144423aa77ddc78ec54d60d5980b3496b488000b92017f499ea00ebdf8f3d1746305606be5081014929a9c7e8fb2d7867d7fed68400ef89d80261205ed9454f9058bd3f1764490eb5900a89a66874a8f13803d0904b6b161ee70182ee26d86a80841760dd70129bcd9f0c13e8f103e098e435b4913c5c113f41c6ccfcb25864b1784dc8715c8a38dbd121708ad64380a9b2a5aec8d543e82080a21fa7bfaf7ac4a3b4f9b848b8e7a50ccc5
        _ cert977_45 (by decide +kernel)

  have cert977_43 : Nat.Prime 0x55f82839ae92496080515ad1af0c60a5f9e2f1407a2bc8fd3a59570bbe8276f4638be740b19155503927a10b07c354911ee4df71c4568e0caa36d62ecc716f353d3813637095e1a8a22a0220db8be9de51894ff78a862163780c09bcde695b06ff00147bbae110670d23c042a39a1a68a4acf2b2b7607d4ef3e1726655f28ba991e5fa271c24a823e7c7d7feffb199f0e648423ce1b211a40e2aa3d6a844d0ff49e2443de7bd1095830b888558fedea4803eea06d763ba69431fe5ff61ddac8947a7d3798ae69d2d901e8c8fead17c60de52592fba8dfaf395be96e05f40745d1fe3bad5491b5ec3b47adda602205e0d9ced567574187c1a763dbb21 :=
      compact_sound _ 0x51d3b6cf0d21d64d1c150d4bc933a0125b9d2b1d54adfb3fd5b123c42de620e1912973ab9826de00a03eba480e2647c58a622af499640ac5935feafa5b3ce5f6730bec75575a2ed1730b722b767b20e71091dd9c30754140e645dd0667796ae632a6552ad1cfdebb107b64dd6f06a7a56f3c07c9eb537660257adf90141c711cef1e2414abb53b013bc73728566f424c3e8372a22fe4a4009d1c7040d63363e1e064aeff0356283a857325d250bad8728778d6da1568142d4f594963db29db6c4cef63debef9d601630480f45b28b0cd58c3655b300a4c7768cef04e85a7c731d12c7281b2113d7aae5e0e573ff60bfa43bcdcd483e07b9fa539c975
        0x45975055446d2599dd3fa6f53920ffd9fb84fc712ad56b0373b31e920f5a1208b544295a6ad29d55fcb375fe114ad7d95451c92ccb2ae38c51254e779efc3bef18765d556a3da15948342837370bc84bfdd5cb3d9416308aa8acb4f38a951b6248cc1ac4b3fb2fbe55bbcaaed268e70772a95ce9d98d140ec628b090cd66be4ae18ef3083ad9f537f1ba60dd2e04883efd7b3f9413a65fc7c12fc243a1a4c7a3eb0e0db2dc6b403f4c64b4c9ff65a7e6a2217b45b613eff9141fca4b7d1b7dd5acd2958c184f0fccab6762d4f97b56042ac0db161ebdd4fc2951d1e339e520bbdd15e5fafabcb71bf6a82ec2727d0c49f754939d50bc4eb80ed01002
        0x27de6185c62d0ab24f64680e4f26d52be8c946b9e3c5312023cff3935ea1eef8f9ed6979dff3f79b81239913b7aadb09f0a69b960438e2237934f8c022acb45513714d66562e69addeaf649a01d58f5ff3bce00bcf7a3c2839e54626a4c93f88e4d981cbebb16144afd0e6e545cd2d0cda6f5bb3ff84d943d2c1dff39dafa055c9469eda06392d2b9674b9ddc2d3e8d5ee157c1cea03519be0a29b6659de3f48f0fb855ad2781d4c0331ce189d2cfa52902d11cd49706ba7eac87018332ec2932d293b6fb27d6e63acfe38ddc933e77dc77eb949dd4350f80a8d0f53f7d3d6f87af060244a3602159a81bcf9bd34bd71c8a17685526fefd8d5fc7300
        _ cert977_44 (by decide +kernel)

  have cert977_42 : Nat.Prime 0x5460d98775164ab94c13d8b6acd00b09457e0cf44aa4730b654c27152659ef7e4d36d7d9ac575c67bf55756b753e4c2f22cf73c16fcb1581d576f5a3789b5312f1c18030ff346b50fc4938c1fd1fa24ac4cf1def86d50bd845e998c19312767b3059dd7ce8a0065eb70fbe70729eac58e01ac7110de3916e88a388a9a5b6a655ab18e1de2422d141e93ee6921c394f3ada767546e60ff14e86ead0d7025e10142d2e44fddc7a532cc2f74dd7719c00d120a703708be474054438ed37774cf035f197c16b23a61794c387182958458244c0d777ab0c05a0f65e1cb0cc870e9b7afb1a7d231837bff0c0554fcd108006f8a9cd4b2dc1eaccabb79c3b8230a6935298eebc6b :=
      compact_sound _ 0x4251ab56c588b1f1939dcb5964b868556df8872e4ebe04d07d5042dc7ec92a67cdad5d7cb5dab7cb7d9325d6fce2f54eee4f326a0efc66b1b1d9cc13cb88446814fb06396f3c8b4582b8156ad2eb748a8fa2644f2efb4bd41c6b5a479930aa34e583a429010c44d94d20dbb62ddc0d5ebb6a669323d11eef5540cd49536a592e757c29bfb7fd2b775c3cfd6d30d9536c4ec79b1da0186f9141e70edc92c85f4f8c30ccc99f02de013b6b2d150e171703084c5fe3c4bfbfbc832c7dc4ac57eb32f576f0d22568d30b0ff2816046be05157f119098451ea5a43630dda0e356069c9788e8bcdb9f235493c99b4fab525fe45a159835360f1de6b1aabe9a75be940901f5b9a9
        0x2b9a602173e50f51d1199bed2b98e84d185a8c68c8936522585f5d5a710a9cf1ba9276125977134f16d9b39fc0302146cc43d45aab02ee2fc27089364d1acc99fe2b83f9479c45a2c0b84c057465b8e185446bdcc7bd3f0f96284f0ccb46e669f03c031f10d00914b5e62f9bc90cc8995e65c8e77dba5f1928903bf25eb1b417b056a43006c109bda2ff7c79d2bd431d3b359d5bd9a830e68b4810c85b7048d71ccdcad5466c41edd62a1db050f10484f4f769d78447d710cf9eacbf49b3f5edf9c3d49471c5c06650e8687ca5afeab04b9eae2590d463d27aa069dd236f423149c778b4bf5061b876be3882dd21025cb7e9eaa17add913ce12eccf1b277a0887fee6ba8
        0x2a62c40d48d0570d8684c9f22195443b089a819aceec2794978e0750443c8993502bc60b2c921beeb47e6e60cd0eadf1b0c67cee594cc942267045b71b957074c0e71635e5b2229bf972a3a0f7c98efd374d8b064e8051e457c6934efbcba71968005c3c52819509f6356dec4ce635a7abd2558e2d6a39e293d53c8b4691087476d61ea26abb8ae03e9e4e98c78e7a1ea1e2566241c492382db684392a87916f82bb74269a4e290efa4dcbec51e72670d2a7d2ad851c5221ad314c39270defce8898a73b6138da8ee3b1836e397815bc068c30379acb1d7239ea73c2abe3bb12f51a1654a42796c5ea2c2da43a31afa5d3360ca4d33b9fcae6ae457e124898f4ac7f6fcb
        _ cert977_43 (by decide +kernel)

  have cert977_41 : Nat.Prime 0x1280e4d9269f9e6b31560adfb187f164d43a1962c95c61d7a4fd23ff836be381ab2be2e00d732d22a82fbb219569888a0aae7b487fbb515bbbdac1ee384391050a00f3c0c2f7ebca2c7ff30d25913c735c62592bcc4c518074daae53ea65a3bc775bea267d954a6394514331c93dec31e9f79da0eada83bc1a90af6a9d6e9ee0964be7e38d233212e11915e4c8ded600a364ed799596f659341cf599d495329f910dfeadea3ed64cd93ea75d6a7f67868ea2e8437ea98a8b21542d38ea48a02e50ad1559b5f556f9f4de8cd6f721e66ac2499fd2adc93a5c21343e805bd9b4a9f7f596c3a08c9a09f31becc8c4cf0bc0d60349134ff57689c10242a28f27f9e351e087502bcaf5a5 :=
      compact_sound _ 0x963166f656837c26c928bfc17bb9434202c1691d9c4bbddec0453ce416568eb94daf7f9afce831f24245fd5959341330fb834597657168b2e35b07c143c0ef8d77fe3f09ee27fc3ad75e3ed4aa4ac185e78ab4ab8d1c8aaec72b5d7ac098233c1d978574e837bdd65558201f79f161a9adb9a427d7036595d273387bb4adc57f00f2a589021c5e50e15641a50aaf94f54765b1f0a28f60f3fcde5d6f13838caa73493a931446d155331e5ad1a91657805690663d2734e7d247828d6948846f549c8ef5280e66ba2f6bf34334f1611ccb6a27538e059d1b5b93b50310da59fa58915a56e1381b32962027a91fb0d482eea82a3dc7356cbebd679fbf842a2587ab3a564d5881f28fb
        0xd0196056f95afa4158bfea17dd8a130770c90418b7fa3608ac1da12b74a67149118a88679e30ce126f2534bc462e8732a1e5308da9ec430a7bcb56e3af9a30de5f8ddec0dd04ca411d0f7cf5da2cdce7547ccfa0d694d439a91cbe396c46a4ad9dc86ba5adaf533f0ff3d84f5c0721fa9fb1154559872735c2589d9883400ddcfbbb6b20512f4e222923266a16a1f29bfcfe168321554fea425fefefb3f58e778a6068d5b377e973f3d9a556e2561018ab4a98979ff2bba9b5027f3bf35b7ba67866c22e3f5e7ac9179c2b3c5ed5f304545b187811c849aa72734177876dd0e2ba01a22ba513dff1fa792243af6142fd9e5711edab9ee8455fe72230179493bad87af238f94fdd
        0x9ac0c049af319b83dc3f4476a38a9bb012442b857238e98dd1e17a77fcfbb506daa519a95d32ac46eac1e854a0002aaddee58fe3ef58ca19018eab8c30a0aa18e9eedb35c8214051aaca4c8c4ea9284c2a70cc03a8da5ccda7fe7ccbb0ee8d0eda23f9f3a1885b7030455ae1d9c2e759ce47179a280b61f013c77705504bb4df7d322102b271560b66da0c61b545cd66ca0cf4f1b3c0a0e6400fc8f799cab362e82bcb4782b7b49b33cf8ff903309522d24cc669bf4742471f51cf3742c081ed2256e20beeb97665984faafd3f655a2d89d98e25b603ca5fba44d2ef4f325388a7b52ab51274282c5e4a049fdeca4833ebc2c52d0f528313044c53b520f8885084eab570b030702
        _ cert977_42 (by decide +kernel)

  have cert977_40 : Nat.Prime 0xb908f07b823c302fed5c6cbcef4f6df04a44fddbdd9bd26c71e367fb2236e310afb6dcc0867fc35a91dd4f4fd61f55646ad0d0d4fd512d95568b934e32a3aa32640985879daf35e5bcff7e8377ac5c819bd77bb5fafb2f04908acf4727f8655ca9972580e7d4e7e3cb2c9ff1dc6b39f323ac28492c89255909a6da2a265234c5def70ee32fcf68a9d234e822b42d8a9e3858c8f565c1b40e1941f501bd3f72390b29dacd5695ab6e3b32b3e9652ecac068b3d9fc89fccbece7e9b280fb1989dee67c85c1df115980145a9788a9be10a55db76660ebdf8a76bf04d7d073ad110437711e3cd1bb044edf3b47b3c8167960e862b4187c9b7f0fe1e1faa242910bc1bea47c3d586ec93f :=
      compact_sound _ 0x73ef901d94dabe7bbba0a0cf49c488c65d8c261a12af407a6c7731bb55499fc0341a46ff63ce444766ac1f5610186dfbcd496f394358351290688bbc28ea7f6cf6f88d5ff8c199de88c7db195b2730872714b96dbdb06dff9c75bd4e0bc4a6e1c22bd8d16f298e39403701e8410037b64913829dbd7fb3a109f4854af0d5cd574d0a5ba91b19f73eff0757f4bbf59a841bf6aba9a77e6a8d36c1e3ccbd0054ce5e449f57f3b3835854a0311cbcecfae1090671d8cc2c01a807a8b63e507889358a9ccb941bd0e357c488d4789068373dab1cc2f4b425535d4a1aa920a28cb79b2244a3adda84772bf197b374eb760a2e8bc86bb8e5632fd3bcff5830688b5a30cdad2ef08827fbc8
        0x6236acba6bc8e790b92d3d83ce39b0077e3ab6375544345cf688ed495999ff62aae9cf84b1fc99b5fb6bfc1d494be31907591450f868f5a2f4d5c9b70c4f13ea27cc90c8edd1a218208dd318bb83ef1696cc916d5a80fbfd3b4f57ec1026877c440e6ce49fe1607267f617db310bd64e66fd67dbf285121b16e53b2c4686b7d2c2f645264225aa44fa2d520dc352751f6c4c0732e56ec25efbb556cb814a2c560ec21ecf3367ffaa23e25b074f1bed5bc58a27228b4aa485f6f5edd1bffc79561e33f21e865f7af9cf7c5e7de6f96ae774acb7a915a7ff03edc84477cb63ea290bb2a65f310263a4f70c5509d355e464756ca97696334ccc866412658a4ac082851ca4b10dddece8
        0x1f7e2b953d24e9e040628fcbf6478f183669d41c40f34a6c7a6fdfdd0d6853a8837a4c9cd01d264b77a5c811606ac335ff61cd3ed9074a4199f8dfbda4146bde1d8aa8fdc8248d66ad08a356c7199462223e53eded4ea465aa40ccdc300e6022bb8b352445f3cc1c4b6646f4cad433057b3960ac1db260a18c82fec9d319f173387611d1bd9231973703b58d9789df58bfe7ebdcf999156e7f2aa860dd4cd992366948d6da5297c0b19ed877f3ed317e4d6da533345b0cd69f94f98d0f47b484c0c0692442f17569c8b327da2c9301c48885f8be63db9ff69f084856276a564fea4cffdf4535cf8f9c8e722b405047ff2ab4c7d76b78f0ecf00a1dad8541789f27a2a1d79a003a87
        _ cert977_41 (by decide +kernel)

  have cert977_39 : Nat.Prime 0x55289c9bcfbcdd6f6231b139d3f352f996a77cdf02796420a02bedcdfea3676ac01a249e69c824a782cc9f63aa5a67cf88a0f585944a3373f97491b7302e9e2e55346470568aa743ad9d23689c2afa02bcfb65fefe20163853cf8dcc911ee061bc84e3ce8fe11f255976b7fa9c4ae8e1cbd2b339ee9f5cd8b1502c6a7466f3e0fed6cf3d738ee5f11312dff814a3a47b3a91bf2a06664117de076991978b51161643efafeea25e274c0336836a77e67c1be6f1644d4e1b7aaf3709944ee6770460450cc2b2049a822b2479bbaf8261ecc5e16eeb73752e3b774b3bdfc322b876caef79b99ad1f709ae8fe04e12acca193701afe9a64ea1d9614506134d161dc1b2e5ffb075eb92b75ed07cb :=
      compact_sound _ 0x228e6ac38232c569375c146909a044bc7bba59aa11e4e40edc859012c3d22ad482d85eeb8f454c9c08327abc655fd2b23c3b5274f995c05263b222c0388d8a8676d71bdf01876aa5fabc7635cb76f32b0945cec5adb37ccb98bfea47a4e64a697f8b737d3cbf2df7de4f3d5fa3ca982ff5285721b5cea6e58e4587912aabb2b9c891c72129a270d7268afe280938cd852fca2d67ded6f0e68fd0cdf5afb27b9f00cd2fff4cac8c3d35d1380772e4a1f169bb9b9f8e0dfd14d6fdda58fdc82df93421df197834b6d87f2c282aa44974dd6c3749259e9261793340b066c1f92dc7d6e46ab48270ab4c0789ade4a432883dfdb9a3dcab177fdeb460184f59c1d8b0bc8559f01dcb7c1baefa365
        0x150a994a6f9e52c6f93e4662b5e3246d21420bfe2da2322ed0cbb7e42cf9719e5e84280fe54d403baddebde86397a7c067b73dad3d9bd972980e16dfd88909bc8d8b9bc86e0aaef08a5a947dc115e8d0cdd33e78414acf27223e0389eb4d8342f1dae2ab8d5227089ba049cc14884a485a66f79a03bbf8c130ea912865c188a419df351b73087b2c3bf648d786fe294da64b52df92271f15fc86648e271ca4f6e296f123559ddfa4775e6377a76e8ff910257009b7606a7dcedd42f0c4861d0498bbbb4b6e2d3430e73598e43a345adcc13d3b59d1431389f1a4b82be73d213cfeec80c099ca86ef85402ec2aef6d770f074941b5344970926221b95923ca53cdb67167d5709af248a41326
        0x15b6e0bda166129a4053d04476559d35dac36f5df5a340bd45ef2533fce9b16556b8af75dcfe64e03a4293c23a8c6bb493ca214160fb900b2d5f8ba2551aa870d262dc4de44c1acd6064117c79458d2def101f539150b9c2c11e4765606242d558dbf71e2ad3edd50ff91424d7b38da202dfbead111305df99d01fe95d1b3678a31c39ace8de2d0ab1162239533a48ee6ea566960dcc029027e6f4ba134ef48c8f33c5a5485cbf3703b1ae020071e83c7a7ec0c1cea180c573295dd50f8290a6315918e5b724385f831b1a52a318ac4bc9a388b62a5a9e6ad9386780d79e2ad6226b3449ac0b8c7b3c22eacf3b3fdd6b126f6a9bda690fc34c8be4525a2826065fd2e20fb98d5c489ae5650
        _ cert977_40 (by decide +kernel)

  have cert977_38 : Nat.Prime 0x66fc93d06bcfe02bf8328ae34065a450b9bdb6d0b47281e4ef239d9e26f334deb3a3f2b88b2ae96cd3c407d6bd4eb651b98429c97f7785d860280132cfa603db1de21b026996fcddd620b253d60ef6d913d39c6d6a8ba1e6ae426814de693ce6b712ceed82c0ee030eacd528e0934d21a572d0400c9f21f6313baa719d03b7adc56113b4ddbb22676a59193fbf2ad191d0bc7168896ecbf54f1e111dec5361cead07764168dce50e87eaf330895af74ec47d944e57672d487aa4b500648e554ae1aaaa037bbdc81d8ede21906d51dcb35e7b04b910c1a84e0d0f4d96db55982e1c92816e03d469c0ba03ae4d6fa5878305860b9c044763ea9d86e3981f26122d38698ba7dc30015a4d7368daf17ff :=
      compact_sound _ 0x47f37446422e239f3613e0316f5200a74525efde43d8d03f7b9bd229be7260f0a835b87f833358608e8b99f0c6435a47d4274b1d051d1d26cbebac1f2b2f6a53b3040d861303685210de144752c45c9d3e60cb3f0b270a5fe65a5b2ce25b70677c1279d52fd0a58b105c4629620350e03cfc07ba01a1a770b6984a9922c6b41e2354ccb748804ad340e6bbae21be7e9febbe2d914cf74cff8b1c6a63b76f3c3fcd389167866199b0162ba862b24d9f3f1fa76e5260b783a967202e897eacf1727434f942e1230efef8718764e647febf66a0ac1d0a03171f405445575c4ef367c924fb47a6f8e3bfeb5f35fb5f7965265d56253f6e1d1de4f37920725d4378797082cca617f6033c67538f8666ac2
        0x242d01e7117762905e1f957a38aad5a050992730dddf3533274fdcc27e139ebd045c6dbba8b0b946b3b184af2d8d24da5fcad293b60740ca6b439c3c72be1770eab1f6f21b044e5537d5895b6bff2344ecdf2a7c9b942a8cf0d87ac5316101388e031dd6b7204bac31d8dd5172fe053ae9eae1cad80b9c56596bb71324b222503a014b9f5be728a37ee60e17978b63f7d66e5112c63fe8da884abdeb73e5e0ddca31acc72c843a9b876c8b659ab66cd1cc46e5c08805016b77a3bb8061a5b576cbe5768377c59b07805406459a5c1110c81be57bcbd3fc1f670ae63188247bd3f3d7e3a80701dbd428db32add45f63261c12aa511cdec49cc7ac4a4b70b65165f69bb5590e1824b2877d05ccb5bd1
        0x20a6737c6c47afd515cacd55e4774656e7a7341a0ea8b3ce4319947ebfab74bda4b4a1805c88619fa3cf820f7de85b606c180b29a5cf28e200141008a6c9980f09e2640c0542aebec23d2476270cf500e5002e4bf3ea20da59c2ba9cf25950e0d18c18b36de8a84c6071d655fa9e206df44e5b13abeda6f4e6b13f5826e520765aab7317648cf8f902bd1eee088c6344a6768a02709672b47e27fbb8670b59f78bec3c46b81f7714e037d67c2029d8f71cc2306f60881d46098ccf2fd1cf666bf72150f94cf20d8fd4372aadfb61808f3ffa6f34aa8f5d485820ba6345a2eb9a7c3127557ba07535646071ea630393d642c2ec61dfa2c5abec299b0b4137b1dfc67271a107d585b20afbb5694ce62
        _ cert977_39 (by decide +kernel)

  have cert977_37 : Nat.Prime 0x5f1b9260c52cdaeefcaa0359239f45bcc9fdc676ed092efc1c56d7837778d6ca6970509ae694cfcf1e6c64f49feb693e4617b11af0d1d3acc8c80ae2df6a8595cd1d9c038786d4009d534be2ef4f7b47d775c497e7306c2ebb205690cf19ac4420da26074dcbf237ae07f7ac8cefab922e3c7519adddb553da783c5239fa5bc5858ab7c0dc8295855817548c193c183614499008a006cee9368928e4fee9d0e2d9ff41c74ccd5c9cbac0410797622b37823e91bfe2d12294946e585956772ca9d04fd615322f65aebe35d077dbde988eb6e7c2cdd1e4df1bc8fe12aab69a6820aaf8697e95ecc118e71ca866f97fc74661ea9357a74516bf7348e2e141162cc71736e55b2a67f69ef266e637469331d0c3d48509 :=
      compact_sound _ 0x5e12eaf8487ec95ce21b1f2a046743e4086dd3e8cb547dd746ec15aa26ebd6b43d076f5cad8d2b1bdb8cd1335bf06007110d2d64c7eaa3b8e23afc6022e8e8601c473db8e9a55146d914342fbb2f0d32c155b501bac25412e0fbddc428d9ad02c651d95c7258eccbcdd3cdca85b5774236c4ddad45945f787cb2c6d44d71f5e815b4c96d4854d7dcd485f289b3546a7d611b6a560649bdcb16287c3329f67e5322e979c0dae9ee1917bc1328b701862b994592e46015a8b9f745644332a6f0b5de0bad4d3e057abdb18af4589f0e265a27ff784f0ac4c05f7866fc9e342d2e29beec4ea331e2d43637a6548bf99fd1ae818f9dc2d95aef0dcbef4910c98793a9dbbe2c50226ed8082a8cdf16dfb2b8215ccb649f
        0xb10ddd53724c5cf3ff70e571865d7209f157d3de996921c4dda063a4503a36bf94f74c1fbeb0414a636c8f6aca7bb25dcd7ccb18256dd033ceee76e609d8338b09bbdd101d34ada0bb93105512e4328c29c8dff64aad571b6fd746b463c7ebd79df26cc7fccd54b8305cf12b7f4c6e0cdce993f948a606c287b1882b4ba8d700d3c180bd666f0bef1fe4f71377d7d3c1605b1ded91eafcf68d3607ac39ce10b3caaabcc0dca946e67071aaf2287d535ed78456ca15da1a5038f8a10bcda98d2dac298e696b1a41cdce660be4955bc16a3a96d37bbd02d8eddcf269d180b80bad3936743e5efc99771d9c4ec6d169d7a3a8db29a9e852a8e5e5144d44e153977fc18fd5abc538a8926bf407d2c7b48fa8205d3a7
        0x183e5537ae0e761865b685d91f4c0c8bee7533d87137cc33cf0e2c39ff714173eb99e26350c510ea8fe51f2d3c988818252c0a0c7c30e4e3bbc224df45b63de019fe4dd1befa87fbde681e8e6b166fa9a39410835e505a6ca09b76ffb9d6369a94d18f98b786ef0204f9874120453e3e2705c29b07ed51721bf62e7393b2d690bc10097de0c9de2dfd00588ce7ff54eb377e1b80a403bcaea31b45d6645d18db0879e16630bf4616506025c3671cdbdf3c1be788e2acb2bb36624bd9000ae8731bdd5a896b1e2a5c9367d77101b3ab11108ecca198eeddced907436cf76e2d32a303d6e64063cb9d7588e690f254d8286a7a1a87180f3a1761fd46d8b49efbfd362ade07d4e1491e713a42a78c625732a24259cf
        _ cert977_38 (by decide +kernel)

  have cert977_36 : Nat.Prime 0x138ccbfaf1e1cdab8ac79a1744a3d19a0c4989056bfee271126e55f1f02906aebaba0b9681531cb12b8e9020eea375357538a83a788a46b2d7c70aff7b9a89eac5c089231e696788273b92f92dfb2a21d32e121b97dc8f1b1179ea849d6a23d442c7dc298fcaee4c7c70d543a97a327972cb323eeb6d05c6223fae22d6f896d0559ca1c88350d765181210865d18791d367b79e3320204f27c8bb0d81fc278083ec544d03459eb17d6a1c0384574fe8434c836fe9be5a405d1614a6f3ee21c704b696d058fff0db8b1f6fb2ef54d890a96c68e160f787dfa15e1818571d44489ed8f96b113fe3eff1ddac6db439a1323506b732eb377231573eb313df223d75f7241ff9bbafd605be497159fc59c84e0ccae4f5b7482a3fea7 :=
      compact_sound _ 0xffe38bd501cd59892e288cee4d86b95cdec5d85e922a5f6519909baf9308d6c433aa67864662257e590425010b68c1293adb65f3d9183f51de9ddadb597a30b06f7da43aad8396b60665dec32940a11399304d6704b61a5098992eae5344f0ce71d439b88cfabc12a4fa9febb5d262e573899a7803a15a78ee51c92d47d9a8626bd69eff43c6f3b143a04f14d0323df933e745193ca28ce51e37a040573a8499a5df0ae7b29372468ed64c44260b913bd352a9fdee3ea73f51839f1111bd26c8c8e4b9d948ce62bb3db1d881573514fad97fb9792f5c0ac4f73adf5be5452c7e7845f4a239bdb776bc4c45451987c51e782e49eef2849d7e3344b05cab53aff1d32c46b1feaafa8c6b72e83b29542714a243ec2b1e6496662
        0xc5aaefaa08994ce9a37314794a9fac8685d11cd30112d80d82b85f98ee8effa1b60f24ace6ee15355ce3f464b29ec24db2a9b82fd7b44e80780b8b2d8c70942963115d041ec38d60b2b8b99950e908b2f65f0e3afec5a0a223a5a7ecb955ea943526dee0f53c431567c2d5eade39f117af7a8343c63abbd94a2174e0bf4737a02171585bb7fc0d6dbcec898169dd6a93baa5fc9dc8f51adad6fd223cabd2e0cb850e365591d07f56a7683a465f28106d0614cb1b05ef5600af1ad0f20fede57806651e13a5e8af8a1f5061f719e9c74190465f8632bb78cd07b5fa00f5882f4633ba0b6d8efce702b77983dc687d91a81e9a4167a6d9804034890b2019a03a2ee79e7a9aecab150b03170f06f71eedca63b23382b6656e32e
        0x4efc2335801c6f36761655fdfd9aea8d1c47921e9f826a19155c32980f88b78ed88a553b78a75545fc5cd8b81a7caeb062ab5355dc008caaa5aaf50cdb393ca6d493f3bdaee965d62a1937b9a4d913fa2279c78d574da0193730e32c6fd5dcf4b0818ffc523bfe6d8fb4e622911e037a9083c25abfa1fecd502e7fe67ee6d66869a82cb90707e220834f330cfd918a51e68a76cca9cda257bd9ffcea0bb460e4226b6259d1bcc26443fe78eb5e97651e2b77e6ef9faaae559d93f2b234e753eedaa0682c05392dac9cbabea7f3454d3dd09aa3e4b4c8a53fbc4542ce6b07f44d1a539184d7b60b3ff7baa21275ef93616e79c23917529b6aee0dedc726bb61275ee70036e149248075f8553a4090f8fc244e4cddda2b9cbef
        _ cert977_37 (by decide +kernel)

  have cert977_35 : Nat.Prime 0x1e52c90ea08895fdc47aa4427c028ff6e4c78b23a54f24494dbd795f695d6b64615e88299538d9e8f8c8c5a1fc2a2607fc059f071c33a4bbe5450d60655d6e5851ea7327858b05527089efdb597e94afc13b19c05735f1d5b2590d820aef5b8415df7997c45f4ede797cd2a5e5309f3c68468257cebbd41648f0e0ceadb57836b506580e946e78dc1b7c0b249362d3277b58ad254f5f4d2be4194e9b41e4216d7038a628ad84072e393882b8960fb9fa23feefe0f3bcc5919d264f6844301746f1508d23a46027d418295b6c766b125e82abfdaca3f8c0d822dd6b70417ecb6ed4fdd9d8e1995be2ca712990ac31263b3ea81145de937fee65d80e0e2aa90d7ca8dfa4be2a3501bc07989cff032ed15aab58dd23784c6249af6b26e58fcb :=
      compact_sound _ 0x0
        0x63037ac48482d9875c789a472e58ec713473a88122c9ec364244b83a2c3978eeaf399045b5378b0a6f0b0d7af6afe0c6b8d7fa0cd4980624ab45b918dec1cf7a6e5e0573d766578c48bb4c82eb2e739cfa6d2bdb34b94a36324e061b68b7c029732d4f8855535dd10eec72bb6c9d3340ef1ab4c7cd4a73665c6a5a1a40399c75d8dbb4048d0671bf2bf9c8cbab883aba44b250fb1151c642eb7f131101bdfd9c8b60fa9f656d213df55839350b190710b38d6305be56a3e68e96378d61985161ed43ef69f86520284cfb4d5e8142efd5a69de80e42b169493ddde0c9296ee2eb855229b42ffa9063493ff484a6e045bd6fd29af62a6fda4f8fc915d6cfc5e18fa1da53304be7ed13b102396d6e62bc3d6080f18b33b9a6e8119485db09e
        0x18025b11e36bcc8f232ff14a71e00703d7760b932e59cbdfd9d452ad0806d22d0f47d81759a61078a587c84caaf50e7ec7ba18d09acb0eb37e35626266ceaa4cc285afb2625d66a2f861c6a5d82a8db4288baf6a673fbfc331addd7ec9a3c5b0fc17666de4d86c409a006df4e66b60b79084bce475c755018f29b5dbb0770f6d8b4bde8bf34c5d7d79a5c5ac1850f910cedb1c94245ae4844d9bbfe80a19e940524f081158e17b8c1c87162260ab0363bee12023f05dc3b559a24acc1914fdb783c4cb4831703ff214fefb1ddd91fe0be5668ee2dde9de7177a03c243cbdb6734f12660a6ef7d157ce4dfb8fc0e5f18b9350ce839270681c2014feb50526ee68055fad2f8e8c7c1c8c20f57201ac4626ca0636734f8f50bf62cef1a241e3
        _ cert977_36 (by decide +kernel)

  have cert977_34 : Nat.Prime 0x2f792926b751759a473ee4f2d9f75ef4ce516a13f14873d607061769608bb22629f427f9e1cefe1f1ca50a704630d884560da8e4f8a5d5f1edc2e81e1f1192c5a356a5022ab11277fd91e3140f0f0cb55beb0fa3c048c338c7742d06cc3094ed3ce25a739afe1a108a806c249a5cebfb695c0b0589f6ccdc5777a46371b1ef50ddce0b91eb5f2794cfc365cde6022284bbb2fcf120c6ad9db9c11e5c0f54d01cd8c1a7754f0ba81e8176dcc47a65b684b1658e2daa370a6f96957f602be751aa5c4122d8a02e66ec7f3a59ffe31b6353346076f927a0ef2a1307eb42c2c0a1c77090b1360b0f21ea69822f3534ee1ebf02ca35e8afb0f2dde160738791e9ed7d605c4eb6394c24a74173a85c0a6bc339df3a1e6deff46c4c428e88bfc019e70f :=
      compact_sound _ 0x1455bb053ea5b585ea7e360e8615a097b3d690a0113f93c64b41ad3a8bbf17df9285de8ee8cd14625c7f0dc12461e7360178b4b0b0b2ef099c15a1c4c6314b5960fa1b9b75e0304f0dee34ad441afcdb56d1ed7f36cd419906c1d3993d91db8faee6b45527c551fcdd232db2ce3656a9e571b7fe521c74325fabf087e366cd595fbedc4d46ce6d656e1ac9e5cde49307fa95826884140aaba183a595aa817a1de584df506bfc4431a8eb957a09fac133cc47342fd76ddc1675ac5d85de050ad87257908e6191f26e303b17463ab7d35cf79ae315a74d10675f51dd05299de70bac0cd063bf0d60ccf623063eb2579536aa0cc5acd1958d86ba5e7b3839a19f0b6232712abea336f007564b699417d679c973eefacf9e60806ed226b88a0f9364
        0x91f41e4fe0b746379c58bd97c0ef03f936a0f94b12e6a02457b5556f4b5c9f45641ee331e3e8919f04afdc9a76f9e03250021beee04bfd7f5d204b7ce07cf9ba0115efaf4aaf5fd10e0098671317535c548b182c2ac9ee3a3f02a5b570c93a8057b7f0a6ed12f366a18836fba398140c07e64af2b59afce84ac54cacc6444c580eb0529c97659339d4ad06652597f2ab74fcaf546816a2a9a8969c81899005e9aca5be4f8e11d74c7a38fd4b8a74ed53efd7bf7682287c1f148317d388d9c2bbeb657e2d71ffc1d83f06b803156af410e9ad158b69158db82b1dd0c784719ef1bb597d87789e922a52d262a98ada20ffdcd91edd1849f59994687956a0d006b8e79e96b480f5ce8172b3356d069c02dc37d770e73bfd20fd68496c3ff33f778
        0xe9fa8611b7c0a7116e76125d58658f9d5901d2d27b76a1cb267b70afd8fa7e4b09d23091eacab69428f04012c8ca5491a8ae61cdb6bdfadfb4915ade5dd8384b864a4e5905d7af76150ead939a8c9c6c0f62e4c9647313f3187500253531bbee243b1e8780d9d4a7facc0430690b2815f42308a9b209f4f966590ba40e088292fa709c03462facaf2e8c58504fd4fe5e02ddd5dd013601948ff550f922942c5f422ad3052081a58fa059010ef6cd131bd7ede85e7d7e9a730190be6889e07d2b294dcccad39db2d7bd56eb74511c7508dbe6fde19878b04d0dfc789bdf94168ac761aac13719b68c7866ce1e518103e63614b6c4de9b3cfe56fe13824166acf1783efe30e52d445cb985188dbf03940031639f26553161e325e0d34962ab3a0
        _ cert977_35 (by decide +kernel)

  have cert977_33 : Nat.Prime 0x6382f389e302ff92d806ded60fd374a8d5da20624c2b3513f650bdb4d9ac101ec699843ef89f0a8c1c16e48d7becd44b755ca7aa049f21b2fbe80afd02a5951b7e248d1fafeb24f365f4899662a952f4ca465e2a3ceeefea265c9e731c855c15cf8eae05f9ece6a603a5e2eac003dbd206e278ac9a4ff723a16a7e0df4b691c1cf00ced5cc93ffc041b6648b5cdeffb7070c8e8ececeb6495b9b0370e4354ac3f265617d96a44efd26811a664eadd91addea4cbc8fefb067b205f402a76429b7a910a0b92ad33668c127e0e5bc8276ffa93ff7b99685981a93879a4adef801e0774f962518cb84902029e9bdb204ff5b9a8fefc5d44c1aa50c7c0cd0f75c6e08639476bbb775fea66c7b15c98e4e60016eca175dd9b96826e94707e0efe9fa002e20be546f074efd930e8dc3 :=
      compact_sound _ 0x6382f389e302ff92d806ded60fd374a8d5da20624c2b3513f650bdb4d9ac101ec699843ef89f0a8c1c16e48d7becd44b755ca7aa049f21b2fbe80afd02a5951b7e248d1fafeb24f365f4899662a952f4ca465e2a3ceeefea265c9e731c855c15cf8eae05f9ece6a603a5e2eac003dbd206e278ac9a4ff723a16a7e0df4b691c1cf00ced5cc93ffc041b6648b5cdeffb7070c8e8ececeb6495b9b0370e4354ac3f265617d96a44efd26811a664eadd91addea4cbc8fefb067b205f402a76429b7a910a0b92ad33668c127e0e5bc8276ffa93ff7b99685981a93879a4adef801e0774f962518cb84902029e9bdb204ff5b9a8fefc5d44c1aa50c7c0cd0f75c6e08639476bbb775fea66c7b15c98e4e60016eca175dd9b96826e94707e0efe9fa002e20be546f074cd9c1ae8dc3
        0x118743a8ff212a2a4b982acc4e20045eed2497d1cbdd5b7cbd030fc405c9850c3cf4d7c045dbe88cb34914030a3dc2844dd8f9b95164a679604942a526aea59e28fa70d9c87d8f1d215213af2704a8f24fd38e11af0f38d864ddba048f83dafad1347028f4439917a15e6bf225d866d43728816fff5b97991e3d1fdbfcf0f3e823eb939da75dcf6d47531b3024735739e7896ae6b17b79bb37e322bf892718f93778c5b767764dd402c4ec21e39df6bc60d407c8f10906a8976559d8ce1b36d340b954633f86bba9aedfb12eabb931a27ec47126bd8420b54d32d07415f402defe735aa2fd18a1f8578373f974d79e1651edea2b84ca1bbf93cc60a26ee8c457ee6173299630eb4e97f38dd9aec43b8cca2682451d03f2daab31a5a839bc20ee4aee4cba67732105321dd423
        0x571dd3114fc85a907b1ef88b29f56d4e53974a940750fa9955d5f11a8aacef24c5cd5c18fe59e6e1fa4b6901ca14fa5915156eb64d5587f847efc543e5911d0c28fb83812b8dc16f7dd16e291253f78ab46a4528cfaf3717a4b3c455c8a4f4365e369f19fcdbd374ab098cfc79eda42d3ae82cd24e9d8e79ae01a56a816a868248da5733d2ac49970c00ae30f30b6eb32c168e033b829b9a75393e3c3d2c362b70db1a05b8e826b468ce74fe96434b1910359ba6ad76bd6a4fabee27adf771d8cae299449b2163ed05b8e2925d57753a6fba597c0908da90895e3e6274c594bbdfde970257a6f96cf3c324c833a4f3400d64e27a007edff7c9fd3d2523f256b3450657b52e16e17f13d48bdf3f11487cd3070fbc8bd75454637e1b1844f1d6d88ae8e2ba0a8fa89a893b11ac
        _ cert977_34 (by decide +kernel)

  have cert977_32 : Nat.Prime 0xa1e8bc2ee9d5cc0d4bb89f86ec6fa01e4e1006411375a2367a14104822910d7c9fff45d568830b1cd8f7812d3e652566f885cca6d87a5e4201a1770985a3477503a165b4ea91073e3aa89b0b5851dbf993ff18548d9f07a756341b693db5f6232077314e2332d54b7ac57b63c0c380f54fdd9668e847aae587af3cf361943286eb3fcbb7f47e17556959c44a9387a8a51da9b9792dfca6e79db912cbdd4b717a625d7fae3b744d13bf5273a5c37e28038c618a31e080c4406de1c8fe0e6530ca9ff54513459a1fe2dca997a69740cda18bc526834bcef7a291c2b9d573872ed3c80cb50016b6cac62846d99edcdb96ef493e4915df1920ed936e92f86882a22b35419bcb7305b2393349a75a3a9c2fd8b7a8377ae8d5322da70ef671ad6a1e8909878aa48c704270a07a8e48d444eed719b8ed :=
      compact_sound _ 0x54221523ef98afe3c10cd07f86ae568157e61aedbb46d1053460ef574e91bd37584a15e03209dae278b810d2df4b94958cefec56162a61e380338bf9aa427d5b0cbc813a9175c3fe435fda82de87a3e1acc11b2067fb29816dc329ce0a4247cd8417bbdc6192f472fabc5dbc73b21d1d9596446220edc0acb7e44ffa2c6befbf60bcac27d0eb967454a5cd8650d97be989b9e6eb9169d4be62e69bdbd4475d479d0c6a60bb9145a9bcf82e310b9bc7e851cc45e9e7c4657c4dfe5a68376da753cd01486327e96f1970dd508632e6635bb637167e3fda34d640f574f94a3bc2c96e2f6632c57fff0b4879ac7ebe6951d077f8bb9d7fb751402b5341bfdc55941455398d873785c92fee6c278be4f9b51befefa9ec2aeb0ca0d8f8c01cb5468017009295dd060a49e3bc3811fe3faf2e4bd7b80d
        0x3300f6d658a95275f718400208a6a205763ac705eb52587a8a582d62543edec557a89a34c07240da399fe764191ae1277d90fde767042d467e6b3dfb89d2eb40c7b4305a6cc8de56cccbe5ebb78ac1e8a54851ab183b68cf2e067f176ff966b9993097bfab45bc3c48c962f4606ae870492424d7d28ea8ae93fccfb13b54ed1fe5d0a67ed8e6add7eb4116c5218d7b230bb2a0af3e80f619ad8161f0d9cc5cc1eb7777cd6c7947c24dc1b2e48b5c18089f30e90def9ad39dfde08f7ba46070a8c995e05000cc13b41c39d8306d5578c3d8b50d62eee70641a6c69a74ac224a8d6655c33d0264e3576b2c932544c33b9348a91ba261c107bc12d840c2949e749527f3ada39e5adbf4a4d6132e2334822d9ef5ac54f4f6248641f974cef6138e05f5b7b6b1540bfa7a7c72b5e872f554bbbbb00d
        0x740f7200e36f4706738e425e1691b1d26ba49a950530064e0b5a0f2e596c77810d5c396c0dc5bed6dd4add2242827545dcac4ca39731830ea13405963811d2ca685e49b7a1bd606e707b79851085eac4e5fd4cf239860809a583389848099f12bba7f3b69a3d2db5ab6301b5827e1c380296cf795705850884556638b49ae897e7b9427cf11a941a26e39ce5068e9debbc6f0a439fbde6887457d5754b057a22b717691f1a7c8e7221cb8f99cc13269919b3f797f7c6662e6e6fb8b0efdefdf2c9f4e09fa19fc35342f2fb20e6bd8aee9a8df2d07039cfbb956a0ebebf2131754087a12e87f409cd172d92ad6fb9d9d78576088d0201a427bd9b09fd9830ce2d1096bfa46c3401a273f926550521ec4ba2e1fc57e23636956df7d36d0fa828e2f3bc13b563d5bb5e93bb11947dd2fef7501063
        _ cert977_33 (by decide +kernel)

  have cert977_31 : Nat.Prime 0x17e6b8b1824e211145160d84a5591da9e4b9bb7009b68d2cd9bcbad6abfce93690d7408db215171b561f50a15e615db8dd534d3b3c56a4e9022484de822f3d9d44bc1e07bc0987bb03b9f4ea0ecb9c8742645e6017347dd3a70149ebe16c363a093b375c8d8a1b90e8de7ae510229c5b3664978b95e047142b8e35a39991623593c4d29c26a99100130ab93c44a0b7e4c07d3b20a4af3cb936aac5ec4639d8a48429be0fdba9f292c37a6bcfd583f17babf2ae4fa0dcc5346346c0bd9102e4cafd77cc72a672b13bcbffb21f89145ab003ff8bca8f6f5f00c4b723a7aaa0bf02e11ac805e946596dfcf3df46e432ff3f850eda1841f04c362c2cc9f514ae5db5ac8c9e94b6c2b138cd019c9adbc35ffecb2693749ab3c3a00dede2ba0a7e9cdfc72907ef314379418696878a069575fdcd898b9bbfe9a5 :=
      compact_sound _ 0x145e219b350c9e7f93875f971c02888703337cc1870a586a748a0a61631f1b7eb531ab42208c024319bb08fbcb719cb8bc4223b1892ad5c47989bdbd47408c2e4c4426e7123ec66e37795782593098c03b0ecccc472c33986223390c3e491ed674be41b5b05a63f43b4d39af037bffe0da9f645f868dcd5dc60fe0fb2aecd410088c367d56432240353462b73bcfdecdb98d4d002f58e7e3eb8ce64028b3004e71b1a58066a53f74a9e4c0a55a7c91f84f64010f64aa9e07b6dc66da5094b637a95671265bc89b8842bd322b2f794d04aaf5abc9b78ad70c015d18197378a531aecd9c34f486822296f7a08c847bed0027d0b3abae5bf257c345c06e1e71f19e96df4bde54024da8b101ee541be8e4a4daa7aee6e99e37be14a117873bfc87065eecedf5481eb5d4cc518461be8c424a0413557580503c
        0x138ac1f4748dd0a8dad8188be3e093e7ee0f6f87825f027e66b7d9621b87fd6dff13af5e3ee3bd0473551b7e24d686943ab26eb452bf0a9b47e74e8f92b1402bfb9b31bebad72b311cf014435c4f8c5312e617102e58042cb59ccd676a0ee79ab47a17bee82df5927b746b09e4bd303386cccc40bd0c881265d219fd0d3e2f151a340678c3cc8504339d924a38dc7ccfbfa584de298a29d6e6518119de6d2174b2bf9539e33496cc8fdc3c4909c9d674d0fa2b6103c0ca69180363c092e389cb8bac019509530754730edfe15e83a8bdde59a4132b271375e4b76584dbfe5815f86d838325d8ace8463b51fe6615ee2acc99cedbf3cd00aa4a23df3fc26a0080bc306be6c69d2275684bd2ac01e9fe4d2080ed5ac6cadfe781c4a57c3b66af9b88faaa0358b304d2ef298c314eb38d3d1fa335c5e36081
        0x15b64f3f180ab3c21374eb6aba01698159697acd93280bfcaa297a6d00619ff2e02d1e466bbb4b3a4f08e176583e89b92d26c99bd987934b7f652de85ef757bf5e23694ffc0d5af886b6d0d10d56c92eaf782bdc4878207cf79c20e7378951b3046e66051a9dbfe0e823435608beed2a7c50816db032a3ae38ecddaab6f1639abf26601fe1e7230736cc8e8b841b4b98e58ec5720336a7b3355630aab1f0dcfd4e37c1290aeafb012787e9cd7c9c665ecbde9a91f46b028f34ff0ebc930878b96e46c240bb4d4cf14eeae4e81c4a5f570c47ccbd121bd2ee44cda1378fb4cf259b4d6e006acb498d786b6be6c4140cca38e17fa129153a8a17c0bae0ad2946a6fc81de12f7c71170f4bd039e0899871c51d8e1a61e625bb55704695015ea51e0c742a2b8b55207718eb9a3c5297a775655dc84295de6b0
        _ cert977_32 (by decide +kernel)

  have cert977_30 : Nat.Prime 0x109d9c671ca7f3aa394f67d1539f8e002521a5fd0178731a5dcbe6fddbcdfc653f018cef5813f62f35abe3c15c838d586d7ffa6504a2efffd2656d71b85b2c12c2417055f043f1dd076ea914d60ec97d8d775aebe83c29404335a32655053131c23f476ab68418fa3b605b179d1063335e5da54fa41846effd4a9e5cf7f9e983e0bc2b8b0eda11f31386bac45247946a917fd848827745a63112b9c79479c81a522baeff0dd9d7686fd65af26c31aa74f1bc7ad2aa5638e4116f7d05956a33bc0c2f3fcf5e1e64688fdb07c2aeeb0a54d764f3f878cb33ab30377612fb65e4f204df38c53bb08651599f876fc1cbe7876ea0827b23f94cb95ec7bb3fb3157c59a7bbd856a20114b0b2668f65c06b0a9ab7a0d67a021507ea269cd993ae0c6ce63e5b218888a22f985081d913716b6e347ff8001bfadee39da16acbca8f0270ad :=
      compact_sound _ 0x92fa7fb6f4b3f7e850e928594cdda5a5cc84d8400162a5e33fc97a5fc1c5c3c5c60e98c3f75857673e108439895db34d0d6babc24405006a182016d6466f299977e58fe0191734c74e76d288da0ab35b489b8ef98bf1f283b70136091c989fbea1d71bb7512143d4c0119c4b998ac6a3fc772a5bfb03ca70aace24beb66c96f5660bd8896c0fef42057c7dacadc32f2b99fc2f0ce97a7351da6e952d21eee55d868905ca51e72db9f89acc1f1b4e88d7e21015f0a3a2ae0034e66734200e2838400898f734dff38c21755575c0c978f211bec97433356ae52af50d9b6cb8130b961fe732832d3f64233cc819e22a298d22bef278faf416051ee4f100bbc9109fcc6c63fe3e3aa3b0f2724703db2cdf02b050b7b3c889193408a10080edc0210f4919763b6d3b9aaf8afdbf8427b5bb3c59aabe763fe832c15eb4d57128f0e15
        0x7ba798d28670e0013034d292a647b3bfee670c991e215828a480193d02d3b782dfc33f51480c94a9efe2db970df634a58e491d4a2cd1eecfc1e71e2554c3a21a5357bde19db0f31b28c1465e7413fd9c8975a4e2ef1d74ead74574e1826cf81a4fe24357024eeed382c4e65005a2f055b8deca9b4e3f930d1f5134beac95e4efeae374b50f570f4d260ecf085eb06d81bda87dcbb23c5c0432dd1a08ec33d49b70d42079d54950385b38f881271f00da9357380e696ff96ca551b1f8d9d894c17f2267c398c7b33efd88a54a9a99b92466af5ebeeb14f4bd278268db4a92d8bf91ef917d0074ec3cb45cc932b2c36ae4600c47f4c8ac8aebbeacb67507060f06b7b2d42ef6043f1e2624c05be7992332189a0d9faacdc2e389f31bb2aab288359772941902d49236a6684c7ec6f9b75e5f5a2c750b240f460e7674dab8cb717
        0xff36968511f90721a8e74c3928d915fbf1041f31eb005b2d7e6248866fb4baccc24f74a0ddeeb2eb0dba195d65c34f3a85df7ac0730301ba72e214c7f16d4b63afa40cc0230457c19913e92148db7b027912d44a1ff028f421f403be7d692d63320e006b786b8f032acee57eccc644151a5f769c84bfcffe03ffbd883712740bbd5a65ccd1ac1300fe14959f7f29ee2666e4b58537f5d5bb2c65a38fdc2bf7613e243b3bf9fec893a9b687ea189aa1cae02ae5393c858c504ea2d4b885141dc8d7353767bfb33c22cc26aa29d66fc7d62d2e95fe32795e6c894ef7da46e2ddb72cd79145a7f9bb857b54f13a42d8b86a6852dbe5d27357c5ba80d2f2807ccc1e6c08bbf0ef67a8ec5cdd3e738a7c717a56661360aae24895ae02c5f8a4feb0fd52df56be3119e8d267defac4acddf468aea596d6b640f981c19b6614e0bd6b7
        _ cert977_31 (by decide +kernel)

  have cert977_29 : Nat.Prime 0x2b7b4cfbe9526f5ee56b510dceb81fd6970b63cfc57072223745852cf25c95eb1d5b552dd207565f83717082d8e33233f0868e6cc97beaa35fa8bd418e9de6481bcd666a63a1551bbe18657c3aca88a5f5437faccd6fea20f75589d16270d7307f5c2f7a94ee343b5ae087a73d8d83c24bf5fac7d78b28287d007c67892df51764bcfa688e0ad9258228e4c9bbd3a967285fbd68a1bb42d1e046d96f1546f82f8997288809c6c392206c4add70b4a43bd6ff43a1c8397d6fb35407c8da4727b727a155bfaee9244d42b66ca3c2cd2ded834b1184318530276a2088240fa888ae181884ca346cec87573397d38b538994ee11406b810c9dc997153c1d4310def15990a780a0a2509a6447b690158db48c1884a52d22f0811fb6f631bc2df89f1e6720a22006d233e689d539f271edfefaa1293268b30afdfefe4eacbca67efbf24d9bf :=
      compact_sound _ 0xf483ac47d7923a76669edd9b756701e4b3d719d80bcc1327301835fe08fbe166be3be816bf345a4e626bfe22cd787b2fb1f9d1c8a3cdf510c517e6d43735f44ce9acbebf1e704c883584b239fda8669a53ecf4dbcf61b380325e975cda9e214cb72b2d954ad68c562ea1a16b584f9bb264510ce2318354c709b37b4f97f38e4a3370f45b8775bbc46389e48b434ea59475d9f9193a16c999bce1b96404f5a383bc4f89b8a143bd52e67fe4dfe072f38172ae94571155f5c4a19bf1c80adaf59f4d82b510e0e586ba367a84a5a6de57d52cac785e51bf22734dca2c929903d37674f41870e51af9e7082068cfe345121aadc2c7d9fa2440ba38d171acaea90f06a991a20c86d073d4780b8176770edfadf0a83341978fee2fd68ebafa87c0493451168ef9b9d9f0eb69df892ee430de6f6e120ae84d15cf0cc7d82baf579381b3bb92
        0x11b0562c662fd3e62edbf34d841ea0dd03fedb4ee1faaa9ee76b0534dee2052fa0df4958ddc6a0d5b56a2b0ed2d40cc4466fc1639fb39d9cf060e440d2b7feb9cf7d57d5f0e9060d260ff89e756f6a5550402affabdc7f421e2ae3c7b9e3c4b2c078f2516b05f5e95d90f3459fca979c9fa1d2736974e62760148c953e8d685fa2fae0f3566b505c501618253804b042ecc360590e25adf77c72f3449cd1005868175aaf5e03d08a138e23b089947d18dfaf9cc5a042a0e6a36c0dff5659c3097e311e172c4ab32d76aabe11055536fdf15a0c92bfbb33427304cc2f2bfcdb3fcb42af5ab3e74e5cc1e8f489c1db3ea8c76b6784900d086c076689a3fe097971a6bb3fee89cf22417cfd74a559b2a943f4d33c531b89b8e455569a8bcf21ee51826265ffaef9feb1a0fc0cc4735aa7904f2621d71b51163aa94cbf6fa612687321099
        0x2db10bdc7bd90bdc20f3ea270b7610304814677040e9a0a955ceeb3508601736ad838c477f0fe3b99b441cb4e18c0c3a85195b23e1a49d1da2081698da83e03ef7baaa5a77a3b41da9cfa655d7936bac6da9523fdd1f04dca308000d461f906c7bbcde57545f97275646a940bff7be5402148d4d381a8f4dd1a7e4700a24db5cd8181a3aae8d94e661df77ff7abbf8bcad72ab2182072ee966fb4faf5831e08901b02f3c4f7f4d4a9ff5122bc57a8496f984e1ad899597ec754e0b65d5989af7b5aafd28060851158c0063adc90196238fc269b6a45ae56c1e3b2b10aea4b17a119537bd979a860f5c12c43be084cfe057ddbf399e86045e2d059bcb220d3b1e33be7b4bbc3f78060143579229fcc50b90304f1c703d6b8767147e24aed90cbfcd446feca284c258f5c371437976d6573d22e41ab8b8e579adf17b187a1f342ad4b8
        _ cert977_30 (by decide +kernel)

  have cert977_28 : Nat.Prime 0xccb77d1effccd3f1309c9a93dd56104d16ab0d3ee31406f6f566a4e4e1a9b5abac2b51d42f91023d5977db3d30c763b969817f1735ab6c17b20955b444c353775a317d3aff6cad1c136ebe56280faca781762d93ec0800602b720364110dbabd322663770cc0249c5ee30a99dc2ef35d30b3ed03f7fca78b3690f2113214e212d53b3f2b2baa32dc048df7154260dfb95acf9deb0d2aba57b7545c92c8adc89f052969748d5da429c78ff81d2e1c75c8ad40d8847a3b68b40bbcf920248e2ac8baddf518ac1411a614143b1b200e4078fa37eec489adcb3c785c635b38b7a193d5fc99274004041e7926e9ff7cc0506b4e71ebcf081e916c8a235adb62eef39a40e3c3941ef49d2310da1fe7de747d73b21d73b50aea4f3756f8ec0a0aaf04d5b5dbd891524f63cad4e7324d767c4a42581ad80b0e4e9cfc3ebc194ec69e3988c49bc8c53cdf94bb9 :=
      compact_sound _ 0x39dd6428c468decb5e5cd1ee3dd6e825f6bf5b58ab2288f54c6d264a87a9bef7e0dc19c370b43d0f56fbd8c4fbcdc1b90b5ac3ab72bd1fb90523691fca37f2b3b6ba04c7e9cc3142c03436a41691c48bc43ccc828a1ef5cefb4af495e394a3698b872fc26972ceb893c32a4341b588e3b6870e1be70f1fa6a577a4b70191cbb5442da458408bcdae3333d4c2a52a6d30b5627512dd00ad26b23cd77eadd5fe1d6c02bbf2f63cf297208d1f5aef26eebdd04495d5742ad126e2b2c1f4ad9164acd78fcc11008b6cee0dfd132f75780e2a14bf41db9f3626cd695635009cc568df92797b133e6f419d1eec0a556d17a85a6fea14b66219caa25a71db9aaf7c8fbebff24f595bd31c32a0ffc73d8d0f8600970afdb9a37e397d8ea4b1d2453b8170444f18ec579e3328d5b26f69c72f7f0d07a1799c8c1b16b80837f912c58432615fdd03742f41c7af8
        0x185c90090948a95a6ef51ac5ad7b0c707618f70d1e782fd9c762945c3eb56581e272f6f9e09ce4c3b5e8dccce7c37e857fe9be7f73ece7d791d98924ca572fcbfba714c6bdc3efececcac7741e63dc34e6b5109d7300d806c9b3a3d551d57c26b576fe156d974ced828680ace11b35e89a2352ecba335acd78fa36c153d010d2bd98cd699bdd7c42e1de2b3c83033583301e2b7d48893ca62aaf8ec4677a99416956893cb16ab0bf31707e7818048a12aea480e944b916e1b1c34862bb65d24b0e1185afed6f7c0e2f5ce89c4fd25935d98fd3a2aeb6a3673c1ef359f675411413c7ef57ed7562fafadfc6b5c66570769757acddeafa364c5a123d80f54c4d4a973e488b752688570888ce6dbbcf6d1c8591d8e4c27b465cf34427933bc725320b51e06b0e540049b13ae2fa77168c76cda1f8abd7c9542a8d36aa2bacd04452303f7c514d59137d0
        0xbd0363e8fcf13119fec44d3f795efd33d7f211da468694ffd1b7ff3e8179533b4be0db8c131792389e132709dcd74c231917c39b7ad3312b68f484be9d87f16beb971e651736fbcdf5d41d352dd07855eb380b1834ce6cade3c256c346816e4a67b7f7bbd375e162bc6e5e3ecb5444fec6c7118f8a94b37a59b790922afa3bf69cdb0a0dda85a71fcb22e54228ad876bfed959f617d63ee431cc4fd7483f761dab0c77f37a7a767bc86cb4ae836e01b14321ec597373d29a5de137a51fd33eec9a8845b1d69b7f136b59af86a61b853c1261527f3d186253801206b1a1f351e5b1ed398c5a824de7bb0701f0352376e008306390fd62c94ddd3d112430bcc56592d044f79031fd2197a0b7f971693d044cf7bcc581ad465c5fb98e7aaba3bc6aa44ffd7e9dc73e85b213e87c683bd11002d177d64c7ede75fb092df8561c994a7cbba6419b87c4118
        _ cert977_29 (by decide +kernel)

  have cert977_27 : Nat.Prime 0x152adafdb3241e99471b65b82c551c46b4f6f43d387435db7470a78e24d69c8e68a50dfa6e6897195971b8c9a8bc8cc2200941a3ba5934d4f1ce92d7411acdcbfac0913d77033df64dacd2087252831a04af6a0f8550b6d3089d13da497c686c119b67b4e48ca809bec9a8b8588a89e13da9e58dc066905a97897dd16382e9d6652bd0f78cbedab4e8cf879d7011f5fece88c8a1dbc3fad776cfa66bbca7bc8d73631aeb0d0184c17d99d7b251356a9116ee1172058bf97908ee0f0130bfb8ea5031afb76393018c91b16490eeed68ffda80de0fd29728b46e1bcd6522a8b8aabb1d8bc9f0067bffa9afc713d7deb12da386ec1dc725cebc1266b97cf6fbc0b09c07f53bec406278e488126e597ce449204076ba95e96da4e06c58ebe668b486949e58bb0a3605410c623a68b52bc8ea64b36e20c3340fdb974767c2746438667bf5a9e460f00a4325908bb1 :=
      compact_sound _ 0xa9823ce69a45e6a77ed9141c5f732aa328ff1bf605d1169c1fb860fc9327eaeb6660bf4444e827f278b9049c1351d81d841eec4c5964c0b0d0ecb5d18585ab4c3718c69bd3557439b8479d6dd5b6ad7a4d85c8a4ef048c2f24ba6b533532868f0fc64b18f7526f54f77cfe2c985fd7be57a57609528a3c22ab6e14a853c1cdb55f59d10752d5d09599ecd21a4a14114da71e94b5fac18dc46abc2d34419d2364b307a2b9349d2a3e8f84ab06120b22b207e490f8da0f44453f3b4ac77c47d594ede532ea38b0ce6f6846316d9fda630dacd75acad1e88e1cd87de04cde310194c84bd22660ca8daf9c47eaeb52a28271078ca200773f1c0dbe63d531a4bc6de108b65e5334a7309ea38d22f6122db6448d0b2c66e66780cff35b5a7cc804701bfc2451949796060ca86f87f4356789ee6582165f28d5d8e375bf42f632242fabd90680d760d42d9dc131811
        0x8a075f2d1942cbffe0b628095df48e522c411959c5ea27cc2a107ee596bfe5677e428d1e06687dcf75d2a012af2069480ec7715c4a8ea1729da363d780fb1bd99d8638076a23ed447eb8746e6bef6e0d151e8dbb72d2714ea640ef0d71ebfa990940d15c1131b388fa6c8edb1c35928d8ff2b3968c6efe9afef26677a83eb4185d53e7ba22ce8fb3237821396a2cafdbbfa7075427c3ea28d22aa7f32224542a25fe3fbded531ad54d8939e5e792ec5d5e0824e13a1e43bf8b71e606eb915fe7bb0399b91389d99adb79c4ec29d548fac6216d7473fb10568d6691fe492b743b1ca04d711fa5766220979698280851e735cba8180e3735f1bb9171ed507fc4bb3ab72b6e41d30b17621c5b7d98da1f62ec157ef7f6cab620aafaa4cd79f43e53c7d7e34e458a81bf4ba01f40f319875f1e148ebc84bb57d4c6a3df67630bf8652ae495f60410db4c84011b0
        0xfd25b3814572117d35628659c0b431160606f5929e8d95a47d18fd30ff1f6c65fe54ea377d84c09423905edd32bfa34863bc55f0e77c7451667fad759e082460c588562f61eac409dfdb473bff98153a027ae6022ffe5e586897d20eb341633716f6b132db9f5c66c325d135ecb818d38b0fb899b01bc985c7f488e32f4de4ef5996d4a31154d9d423a60bd7183eb9cbee920d995749384e102351cde7ca67cce9caeb12db948c7ef361a35f3b7cf399363b802b7d8cc17e5ccf49bd94916a8d9e3c2cbefef610960500552a811c0626d73baa74af0d865295c3f2440d1cdb22ff6db4dac3b57eee2f65bb2503858640bb647129195c247a8d7958c76c6f573aa6e2165eccd72ea98e41a38d2450066271e836f8c01a4b93b6e98e66b799a226b73958ff1dcfd9d2233e7298adb330221f90652d41548e2de9e7d4dcdf3e8e425f26576deb56b2c7a150b7f
        _ cert977_28 (by decide +kernel)

  have cert977_26 : Nat.Prime 0x4c428f771e2734c252f0c5b42cfc60d9be82d091f126e5711a5d4a0d9f66a42284be545d1e24094eb888c8f1322f5f0705b8825dce5d5531add595fef495cf0eb140fc26d098c9fe64634eca38e79940bef92e5d4dc5a1cd54bd1f2e5d01f3ebf20c52a253cb4f85e7d4c7e871bae3ee6ef3570d5b01342d11da869cf217318810f1b0356d41488cec2444fc40cd3e903ca3ee7b3ee050441c10075823b963fb3af14f91476218c6c7aa84cc72b811615a8f0dfc543ed37f8f97319977b32daef2dda3af4194d9b5d556e914cc81b147e4aa464eca61546039572752e6f5ced3d6dddee0d12076c9c9bb39566bc7b4e8c3cf59f1ce7ccd33069ff3eee653d4975b29f8fae55f0ace26fd21b7e8f0654b459062f909938c9c5c22aa800f321be556d03778f5e902013be21a7dc208bf13f896d032d01065e9e4369294c60eb1ea0fa9e8cab5c096e8d07a028692338bb9 :=
      compact_sound _ 0x50fe1f426ea0cab0969fd33db8dd86e002aecf6e203542ab4306fbfd1e85d408ebb62d797174525bb2471758f23b25cfdfed1b7b368ba31f95703d1d2c5b696d06f58cf83d148a0adda39f9e2bc5e2c9f08a4c54480ca5593a10d01527e9b7f354b797fdcb531b7c7fad9c10383368db1a968de74d177de8d2405330d30baf58c7df63fc7739fd011a2a3608fc426f29e28fdb61efa470df04e3a5c28297adc5ad7ff158840114baae7ae4f8dab0c004ad850cd0439f97bd10e84fe7928e498f687b0a6d00e65ac50553a9cbf82d0b3953ac35400777e8d274b061ae51211f7979642a27b8af6db4db4b0e994eb0e535d7692d3d34952ef1d660b4ca8b87b3466893c4e083a717ed41315fc74addefdfc7e985d372b285b737f71ceece06aed61d305de44e1d437c1e8692eca92ee1e4a6347770e966487e5e88661e37c8fe8a8fdb12fece8ab288640ad39ca1cf0a1
        0xbfc811da494c751d4dfc525bd4abcb2a9db7bd71adbc22621eab4aec80ac62471295f87bb06b5472f8381182b96ae192eb0201a49da033b81579badfbd39ca93fe1bca381a1902e66e03fcad29fb39cb4d8bcb8e6af71c5f498547c870d191effb41e317ec7c9aec5d7440b37676cb10cacba9c19ca1664993ac172b1cec27dd1f4a370778f9fe85e4a3723e0e0e146a97d63ea35b6e945c64ce2ff6b42505e2afa143c6f99ecad55da842ae56082c048e9f58bf5496ec3560b40b2c51cd27687173ad3cfee3b274207c89c10d8d3844d9b5d5c22aaed8c021be7b989a039ac87aa519c7da0329cc3c52abae304c6f1caf84080b744198ac8023bceb724239daa629da025f3a83fcc16e550e611f60ac1b3417e5c713aa384bcba8c5dd0acc3933a3d7af19c3ca6857f74d60428631cd8ae22185ebaa51d930673b3f56bf85d5e605822d87964b2942c6f7904b16dd
        0x182bdb22e1ea9158cf399b8f39997cd90a555adac4e92f4d620b3d7d8d52f870e18c5fd436a0ce85d7b23ee1d76e1f0d243183181e6efbe4d13f2bd5e89a8efa22f20bf70b1986fe434f0343bea0a01a494c7d18fd6e23cd0731f66dcc186e5f39ce4f77a27b354f336b12b8b41b2fea501b9797328188c644658fbba85c0e0a576d5785f84c21c49daf2232d13a268fa1418d6a4267a57cec29b736f483de02bf121eedf983259e3e308f28471de031479aaa651b36de9cc4aa7ec1d5f423dad6cc98d71ab5ce944e2b8058b7adf251d8b0c6cca325a7ec4bd143fed5e5aa723c4d32a98e3fecf07ec0ff290c1d908e3bd822b47d323fb1456ded10b148751427086e3b668aeda7e65de1ef7a6d7694399a53974f183b4b9148624037543b351fb7aace66be4fe78027c9c24da4a1799a04cddfbe82a22bbef33382466805bcbb067b2d8887e04a601f67154853acb9
        _ cert977_27 (by decide +kernel)

  have cert977_25 : Nat.Prime 0x37f9eef808a5e5024b006b229d91f14d2d184200715a2fe10f2340a01df2521bb0390c7e22a433c350b73d16cb5e94879517acc46ee519f0d4bda5633503c0307ce4087a1cfeca38c4b70caee4971e2626d0ac89797428fccf4e9d98f6f82d0f8b8bf8caf740f2704e7482cd12e711b1ddba9b6df9f4dee4b66cb35248396c8e2ccd7ac40c1906c1e398d09231186a839c5ca5ff5cf5825ae2cc7338aff729d55d46b192edf71098caf6fdf306e030e396c2fbb416c2a402d3f73143eaf2f0120cc8f687f9341d9f7bfea1939ee8131f73ac311c7e211dfb59ea88d3a1d46c708e982cfb5c7eab256640a0b05c337bb89cc57342d6d1c85538b656612d44c7f02e90b2a2dc0feb0713352fddbc2a8042ae3c1021e9353e99affb931a64f0f971fcf278a222184074891869f3aa1f312e38d6a3981374d23535ff0b33816b08310d4bd658f95a71d20a59a766ed416b45cfd8c49e1 :=
      compact_sound _ 0x33126002d3b4b152a8587d8d818789946e45a09ab32d3bd2f65c885edcfa3ea3ffcf6f0fd62108ce8d96e0f0e982f14e2eb44044186e8377b67e5542093a22d60371793e496162c18627969dd9234fb1f464787a2e5b07db3ff59d1276cb0da25e280422d7c99c08957a1db51ea740971fb37b21474a5bdc93073588207ad3efe1b9c3302463a41cbb2946eddb4210cee23b299a2213c96b09d4b642b841533c1c66a7ed6185fd7de6a1be41fd0713288e3f6de34150ec9a3c0e27ca89b22037d854c30e923b57898a8fb5d3ff910d35c97d03050349c34a4891d623dccafcf7d25c51649324cd5dcfb92532e93e6404513111d6b82d861dca8a64d5a806ffebae2c6cfe8be87aeacfdcb3337fdabc591f128676f4991c97971a8918f597d9c4ba5ff1f4e0e185077102da38d3b4f68950f7d2884c293566a28bdd10f3405eb2f6fb752e4312d32e97318c91549ced153e54969b4
        0x5c5c6e0b06654fa4243e15bb9b238b5b5cd0b5e93a6267fe0a5e71108e6b072eca728c03130f365936eb68ff59d335bd1cc28722c9be013df1f8acfc3491d2f012a439562b91eb64f0de1540126313f5032a2f20fd3160be19324715bef9ba1f25961baa5c66015f549bc17465a11dcf09b1344ead29e4aaaa8c7244ad4aef31d665361fc1995f2b919fb94758cf3d09d49bc6f11a2b846dc1a80852d0f774fe11dd631763cc82154b815bb2e58f5e4e449e03b2a05cf556f35441dbc8417cac3a0f78c8569d21b0fb97d7430b139b45f7cdcd724273aba70a2e533980e20a7b045c9f1f8047bad9c03f7e521fe09c6795c9d78e5cc37fe2f53050437ab0db532e127a94945797641804e180a4f43ca5677defa454e2780482439216bffbeeaa0fbce2678a3b3825dcfdd1eb320aed90ccaa00e3c2bab247db095f6ffa7cf6dc1baf5131108fc5258bd7fbc76cca50cc1cd60a6e
        0x2526d37d87d4acb40165c2046e5cda6f5c778e6b21fcc2c8b67ecd050d4cb7de5a756cde1bef2cda86f84d609825727a8b6602d0ced02e88dac0156be7273c3fc338ffd5e7bcdc71e1cc053d8f00da23f332870d6a5a726a16e55110b23c56c0fc2dde505b0e424067d78d54a68b25c304cadb3746681b19ba3b7f1722910e2dcdf9ea7621efda7bf4c7d44fb925c442143d824abba91068111caba1d67e8f04562595d05e52834bcc7104308a1ccdf299fc1719f00d3bb96b295de1ee02529b8c88d19b13e969508f857364b95a467ea8c34f433baa48d95e34e57d80780d5fc552bd9d61800d67f8ce1098c81e16f9a7043bc358b12db64f4f3c453fdcb61283bfd6e52827fa3f1132668d42d5063fab4a1dfa67bdaa516b718db518a24b7fe728b851f247b99fc6663d63996b2db1057a269836f16b6eb50d567e35bc7aacedc7af7632a9d7ebf46f10b3ad8d0623627275b86
        _ cert977_26 (by decide +kernel)

  have cert977_24 : Nat.Prime 0x524515780ab5d1d49ebb5d75a015bee5ad86e7012698ccde867f8fbb5403652d31bfd89c6269d513cf614f88c065c1cc44e00babb3fc376034abba530eaac337438e2575791d78b5ef1e08640b771a0f928c31950cc0f93d8faf4b2010fa403a18d878684de534518f4ebd3de7081bc1aa2182f0629e2497a51d428daea665cbf558ffaea2c7c82e76c1588adca8228bee8f2af8905fd4d613d4fc58109f033bd657267c323e5e24904d819b1fb0edd2b0bdbfe012d3a6b4a87bac6bc6be4ce737f1dee3e556adca25c7fbde011a7f8dfd665d081e4da70fdc3656db568bd6f16919b26e12a4bc44bb61ce766b1b87ccef36ab52b759c33ce1a948b28efdfe234c61e59533076a0259ebd76249ef703b511845f6fd8de338976b31c3aaacc1f841cc275fc1bbebfddb2a4fa87508c27aa4550e44ce59cfe7c51e3020029b1f72cea0f3d9f54bf1aaa68e5537a8280feb18916b529d87 :=
      compact_sound _ 0x3c26b01fb858550f045840e2d3ee798990a871c8eb3e10a88eee13279fc0991d36fe9af19b2e8a409a1a8fe142df05522c793d7313e81ee483c842f6687ce447a202483f95a5bd5434165bf15ce091aedcc79038b17ed0371dbdf3431629c38d0c175a12a4a56aef34c37fe0b69803a78e58a5a21e582e730e7601763c8ec2710fc3402a395fa27fc5fd781b54652e6382191af21b77d3c4afc419ed246cd187672cb6ef12328942bdf7dc47b798972ffda641ebc2e35a9ae297756d2b6c2820327d89ad2628c1a05930933fefe8aaf50c50d539929e146bd523f84901f2d2d7296ca64d13849564b6ae13f72470c5ced24c3ffec56fbf702bae75f86d633c661c8e5fe19119514e5f2e3ad74685b5b188ac3e90fd336e3ea27bca7bb27fb42e6957b05cf5c7a376935f642cf1a6bd1aa5b141f98f84526ae7fd12e176870ffbab1f0bbe3926f3efeecb5c34372967721705c670fa76
        0x41cd131e9b737c5174585721db77139ee609d2f7450374852ad7d3383dca20aac28fc1067ab26abe32438449e83433ccc3c9e3c29746222514ffe0ab31bc996d3dee747fed265a4d0407a4bae208ede9a43a01f6e54ec7fcb95865add59372e7519adbaa4a5442cb6136927bb1775befac71f16d9ec1121f2ce8a8d81c1f03f65709f321c156f0817139d0c8842c2db78dca75a7cc177212cfbe8f30b4b9a8f3694237463476214a14d762d5f8622c5cce025f8dc54b05e1bffd32a14133f49d9220e7aab39e3c4c79d280b6e27044d4762a40008d09613327b3c4d559e20294ef620b4171d97986b616dda322483204e7e36ce94f76234aac9aba5d855b636c009287c059aea85975896907464daf6aa2b067ef3c5d347886c0d6d86bc55846b7c6a785a0afdbbb8ab6c1fe70cb78c66b187ec68f962f210d5f58e5919dcff09718af1b762eaa6d33adb41f882b51f75fa502182914
        0x32535777c8d15a093a5de7a2019b416969691e63cc4e7a239bed30db2058cb423594c1c10d624f4ab25b8f631c4d53fcdf23a9d14d1c9dc263a3aa202acbdd5ab9ee551a4d4cb51b4b297e5b1882cfc00b01a021e3e0b7a71695cc7d1f0840aee7bd4d5ccf9e1ecb1befa1490aba44fbe4a9d8f5610700bcde88ef06be21ed450601dc707d8251ef426828ea19ee7db4ae2ca23ab2d92663be15539d7838b604d8042df11c3524d0aeabcd86a7976ab7288af65c25e5d1315d917b54562b953dde6a0232abd7bd7f3ee5151c19ec3230093802fe1bbe29e22a586d6207d454209dd2554bed8c0b3a71a2936d4a9f933f6cc866247626df3543b2b96cf8268460bc99d4de531a54b5fad21f961966cc6a9f16225039ca5ae450ebe8dec22976563edb2893f969182deb17f8a09e737af22f17c6d96d9efc782aea79b98f7bc829b65646baf16b831520537fdde97c20bf2cdec098ec69
        _ cert977_25 (by decide +kernel)

  have cert977_23 : Nat.Prime 0x446df9fdd141902c3eb8c67a3db3c260b444028dc1296d7c7185634e5f7ed47475beab44c06bf8f51a98b7ca560ecb705e844e3914e46fd3d7835c0a4465b940ac22e0487c49cb56acc85e18edd8d45756a3f7a0328414f78c4e9ce7c79b14b2cac932b3bad57e92bc47cd501875aaad473960741fb8fb9df9bc6ccace9623d123de432832e195f164b32cfc7d4de1ff1de0c96d103f13ad01ae2255e470310db1f5cc70e2bf07e85fde55a69ffe1ad36fa8764be4d58b63550c091ab14742b2097596c4b64804c4b317db26a591f4b8f60339a8eed527dcf6717e0a3f5ef2e40ef054708fe7a676eb69583ba23a34312827306b4fcd168fe92593dd687c190d0e6369275996687176ba81f0e1bb14b0777234bf6937fde8d8f603d21ea58ba17064990f85f51770b46828aaef39129791b5ba09b0b424a1357d0f89dc5e9e67ea2759f64a7f07b4c405cb3cc7e09f11a72121146c74d210d :=
      compact_sound _ 0x2ab3990cc7ee9d7d0eefa392eb890c94f66f95486733c8de4e1dbfb315c26e703c74208b20609cea9b6b5f71cdadc26623cf01bc647803318d545eb011521810a99f49791a2e32069381d1dcc239c973ebcdef7e75061c4c5df26930919fd815c4bfef4b9392c295feeb5d680850458d962a588de8ac930df3aea5d4fea34f133360dcbd7ee3289adf289161eb04d83ec10ce695affbdbfc2f8b34a28c89c16eb4960faee30d7f92a5296df10be58622516ce3c8498db9be67729eb414699e4091c6ff8ec0800d31d35b8c8862c710f8a83915addce86ed9a5e10cf134e4d65ae758e5bc5a646cb92c252cd6f0a7c75554517f841e2964d9c92409c0fe4c3c8a688f8cd64dd35c3fed16f3c6ead679c49317ad7377038d621a4ee723d94bcefed9afc7610dbe84661e65fb5ae31ceb7e752d706a21451519e9d82f7ead3cdc9804dd4cdb42fbc0d6c99659afc1101314e4cb8e10a7adaffd6
        0xca3487d54424ec958cc407661006d97ffb9fe5a636308ecae5c2d2f3f24ccd49cdaef11f473bb71bff5ec382bfcdf76b16e772d0876ab652ed06bbedff0a62a8afb95d90731eb5720e0f3e3ccb866db3537a2a79fde53fce7aadeba18c84b237961bbcff9855f94b87ab442902f5f47ca51f144cfd468802901605ebfe9b84fb19bf7a642d59204f547301e5667e4a1d50420541112b0db5e2d4e875b6dc0e135b6e1c9c07cd7454b45b0c304d6de7c98cd86951c9cf3384478e94253dfcc76556d36dac5fc014b3b07b241e4f24d83610ed0a135bd48968031dbcd794f98ca6b4fe0688b45c54a9658e5aa1ba4acd9c9715ec5df496fcc1570811217710f78309a4fab5e1a8d8173339eb16f6afb9506b70a32bba4012f20877f5112ffbd734592b86f857f9d18973a8692e75f9ac82cffe998aeebc4428cfc1143b5c4a208fb7d5d4b8628111cc1a338be28857a355c9ffc25f9e727d45
        0x45f41e56101d4ead9b5501a3fc933ecffec3d74aa9ee80bf4715c0dbbe46295fafa016193d03d107e8239a7b717a6521b21cda5fd27967bb87fe8d75bc9e6ab2e79361eb8e11de7c247091f6a340080f2bd4f513bb84fea8364f92769b679111468decc43791c8ce18c71376e6304dafa8978a06f7c2c0701a0c2ca376fec3cf89aad87cdc4d1828aa1caf74731cd02ce072913154ac37f398414f476c1885f1b58fd0ef8e06ab36b917de3683372dcacae8f1c489e1142db3f3c78bb4d260bfac555db1bf7a8390d9b7266b8dd949ab1e4657d123342eee7fded4c2b1ede04217c420f132efa5806d26a748e69858109fdf8fabd2ebbe50cf93cbdb9cbb3767cd8e7708f42d7b1dbbb766d3c4bcd32445f80aab5616904e143ce6d507c32b23945339790a131ccd6fe7073eec0f7c736371f0210068bfca262fa282dcf9ff1c0e9f848c2f58ff9a44f5438cfc57a36b2871b5283545977e
        _ cert977_24 (by decide +kernel)

  have cert977_22 : Nat.Prime 0x4bad9592964e15e33ee3e29d2cc82c88a90487c0590be557c7cce5fa10df55feaf830713a0153959e9665e083faa89447bb4f24919babf935db331b90138110a3aa2334d0d214f93c3385cc0c22d98daf6b80092b4f1acaef44bad2f8ab0c642045132b4c49ee2a4b463b506cc67d082f56001916ee8ac97e5c2649795e4431e87c2bce2a055c5349cc071cb6459eb10771907d863df5f82185cf04c2c417073816b0adb25e7574558e6f0fe8d0d1940f6767321ebd91981415050509736b6b4b77f9fde39481ce2dfaa42f221e3e7aec3660d3015836a38cb275fe8933d082e219185dacf4f38ac83c3f9d26d1693f226f2914f4930c450556a05c3d9d0ed44e53328f83d3c4c5f0f6387a240adf9fc4c089366e7ab6214132132312608cbd90325f34a00a06a7e62fc36fb50581185c107d691afaa8b2d70d0498a552225537aed76e64584c1023e6e3d9a680422c45d31b33b8969d3daf049a33 :=
      compact_sound _ 0x3bae5e2fb6b1e18158612800384bcee72f41a97f1bc377dcabc9d2a65d8cb8551522c325d5722ead47d476a29a895b73696e18b4ec25e6ceb0ed32c35238f02503964689c36a7a647aca251203d13483358a2d09b32f3904a48b72c633f1b66584d8c7ce8960fcafbc9cd6de5611802918a28de5436ba4a099de9972b0cac74140467b802e2d3076cb0ba82aef3ef3d3728738be70592c66a2a23ef72057a91af01a697318447b630288abf351cc5a82c66eb6b519fe2e61b95f131efccc292d6913d9669b31ad189190203dffcad33576877f6b90888ede24ab7830addd1b9f2de8d0696bb886724f6c034d1af3a2d80b6845bd77fc97f541820f243da3dd1ea2f9d53898f8d64ab6177b7547507adcc2d7c646387dcee38316ddc53a09fb8ff3b6c2e97fd5256fc83cbbd2871e5bb0e2aa94a72e721d877fe0132b6f32ced70d8674511b13ea402765e1f78c0b4d9fffb57070f95e1d2aead919
        0x1c25e572c3d6ec6f0d61f9c0b24ba8252d09318a98cdf0642bf0fcb8e69d206fbb4b5bfc00746bfb93696f6dc3a435862168da729274e587230080770ea004ddbcf8eae250c6905820e00b0de70e01b7f229f5ffc6c456c488ba179197ec20cec17dab7e241e71634d9bab09f021da033ba1263a1b62eebd855cea9b4a13381f73b7fbfb7c48a586bd97b279520282b8fbcb8efe3b1c74e5266d8aacb2f1e1609f31aa5452723efde430a1145c299feecdc91b8aa8e289f82fd57e9392e3adcdbb1e56180b280aede9cbbda06e0daff1b4daa6f740e53f21d9d5356940a63470b4039ffee479a96d2688959f2b23802ada0e76c77fe5a7816f603289a511ff2e0f7acc7e108e6093dbfe2ac08fd9c572a99fd85360d54d4842294fef68c8150e06b101b19ea18db27aee6ef5bdb6a02ba221b14e7d5cd0e0e22100690811a2dc69a074a2692e01d906b2676b469fd03503dbe2b819c8d60dd2ecfd1
        0x9411c1e86fc8a11cd2c8ed5b58b79b0529a92b7ade8507d29c37b81f0a214588720c79ef5acae0c6e5aa987391c38d4ae5a08cb48542262a1f2b22e5184a883e85b167a336547ef8ec0d5796a9fc27ad24a278c5cf196665beab6a772d73684377d2709bc24380970696ee9fe72ae2d63394c50bd12cc2d49cb6f4684671c72cdc465e4e28ba3846a7b7aa6ab3643bc0344850902bdffd006ecdabc6ce0e5df2966f314cfb68e70a8a0fcdd5880f889296e5a3be99ae95232f06b31ee85e75b5e97e155f2a118d74973348548e7751b6c6236e248cfb67f5cf6e76583e4b9b9abc13e358ddbb2bce78adcbeb79116a888939374f6e5655d216e2416ecc38e878c37bf1f2891b213a176e52427a92effcfd9fd2385ec6dbbbc3b0f763d3368073396fba3bf0426da187b679d91adf671302151249fa7e6333957e4c973c547f92dbd789859b073215b664dea9513e4fae76d507f0451c5a1085ead6
        _ cert977_23 (by decide +kernel)

  have cert977_21 : Nat.Prime 0xf184fa58d1af33da3bb546379bead6202367753cdc2ef6ed24a4e9f30fd8c171ce212995a1e3bc07f1dfb218532f40138ecc793b4b1cfd654e08e1af6ce3ee61a51fa5b8e6e74ef69206e0032bb384d2cd6139d43377481a59a583b4b99e28b8afc722d2e77f114fa3b234bab2575071f117650122f48ed0c4416307c55d7a346f447ccf41b1ba5ce8422b2a1b42f72f8c16e20996bbdfce2fc09ae3193cd7e0a0069da563f74d8450b9071c60273ed5e15724a67a5267a743ee510f579888f210760487d9275e8ada5f1dda48d6cb0d845ec8f69772c2403b0cf70ae77e9484a8bd6f73ac3879cc0a0ee7b2dbade7462e9a3d30fddff728d2838bbe8800b02cb3a87f34acd1176a777f40d5ffe6f1a447caec9333215aafe431c7aa66d9cad4731fd75e229ba69c2f7e0c282c6acf5fdb7e4f8119b2a396a286c9e0873d05f604d88c329ed7da3ed4fbfc6e88b63078a0b39de44897e947f046932c7 :=
      compact_sound _ 0xf184fa58d1af33da3bb546379bead6202367753cdc2ef6ed24a4e9f30fd8c171ce212995a1e3bc07f1dfb218532f40138ecc793b4b1cfd654e08e1af6ce3ee61a51fa5b8e6e74ef69206e0032bb384d2cd6139d43377481a59a583b4b99e28b8afc722d2e77f114fa3b234bab2575071f117650122f48ed0c4416307c55d7a346f447ccf41b1ba5ce8422b2a1b42f72f8c16e20996bbdfce2fc09ae3193cd7e0a0069da563f74d8450b9071c60273ed5e15724a67a5267a743ee510f579888f210760487d9275e8ada5f1dda48d6cb0d845ec8f69772c2403b0cf70ae77e9484a8bd6f73ac3879cc0a0ee7b2dbade7462e9a3d30fddff728d2838bbe8800b02cb3a87f34acd1176a777f40d5ffe6f1a447caec9333215aafe431c7aa66d9cad4731fd75e229ba69c2f7e0c282c6acf5fdb7e4f8119b2a396a286c9e0873d05f604d88c329ed7da3ed4fbfc6e88b63078a0b39de44897e925b330932c7
        0x9af3f8842f96add28dd7aba975802d0af04ccf1e4b253ea2a27550fbeb775d3f4b5db70c47a2c0a5fcaa0e994b42ce49b42d30d9e671c3e55970040ed3f2dee345943c044f55a772fc2bfe8b9978a660c68030c03e3f5e29531414722e737e061f5553cfdc813e98ff15b95eb0b356f5bcc3d810d56b71b206d4ff79305ca54fbcd8941f6b8358e01479c64f443dae0ab87609fd335ca501b88be2d58188c9058060db28c5cf6e6b1e0498f05e0cb9a2fac05cea01efe653888096454d27075a085b9b3b3cdd280927aac1dc88ea4e16468f3035a8460cd942d226cac4437883da63ec016f0c33f5399d0dcc91692098a68e8639342765a6a53b49eb0518861b86294cb23b1019332bfe67f4911dbb90e8b7db19e3288cc61769fcb23e0cc6a2deea4f5b3b814df3ba11dd41be5f63e31c081347ae46f280a5f1175563255c6c85646fc69ff5060e3b03b8560481accd2fb82ac3c9feadcda1abf994e
        0x47c317e2c9fc6a1bb739eb916c6368b4f5bacad8d912f3819f968dbf4c8e604006577553f7ecee04c65dbaf7be4cb63d60bac0158db736418ca947d680582885f294fd62cb95d3b56feed37b26cf4b06c8018398499577f5503a10b6b4d11d18a66e511c014b1166e10d2904019eb8631e5df6cae310ed6c9f3c5a9dbc3db7342a9e524638184424848ab70ef65cc46d8af494fe8212022709f2dde118e6cb001ea6d0ded2dab531fb495071aff44f3289840727b98e6825de7db26f3e596279e5c72e2f8163935cd472c906313cab4dbff2cdb82c0d663d3a69c5b0f9b1ccf5b23b02d6962e2070d31c14fb83dae02c466ef534f93c5b6a2f42814c10b3b61122996390e83efb81972162bd8ceddb08ff08811a911721550779ac066ab0147c7eeecc600748414cf29514506680a9a1e694fdcf5eccf455edefe3e2aabfe054473460553ee6a4ec6ae5398a8f68895be4d2477f1f1dc93a76e733ac1
        _ cert977_22 (by decide +kernel)

  have cert977_20 : Nat.Prime 0x4e7b6619bca31ea97a46f7c131fa5f7491812e68b6cc82dd2f5856c5abb63f5c2b2b66b34f8b30a9d4e8e0af4787eaa25af711a4f4787b975b4b82d6313251065ad838aa058849f8bf939beb07c365b9401d07faa47952be100178bc4a1114db839e85a0e8999a70110178826ad3bf740687ca224e8bd82876c5ff5e16725025e9e8114e9928f0bf10b90066bebbd2b2c355af937dab2cc9d0246654abc375664e00265a2e6bec806efb1fff887ec1c94d2fb425370235f30042065758fc6a1a887c45132faf9f972219230ac2785c708102adb1a6b357bc5c83b299667b7698f7c2510b6a47d0b0a86a9602c40dbaa6177b81be3cc82172f5887615bdd3aa0a322a311960120b33cb73e07a0a56d843e69518201121c6ace09d889e431fec6214a4dad545d445fd1041ca890c36a6728fd85a25c92e65a1505daba8a4019b64e2c0cce1a16e81e54d7a29809196fc249d8999862f11df6c98a67a63cc27 :=
      compact_sound _ 0x28ecc0e14c8470f5b5925cf5368abfb8845f9a5d3a50e2fc6d446a0fd505c6028e5eb379cf8dc20a5aa390a65187f56154ba3357f275bcd9e97dfd059fb553d76eca04531e0ed7488a8968578e9cc97963c75e5ab03ffa0b0a862afa0c95101e3a359eb076657b88e5b3cb07af7022e473e690f1c2c2869feddf23e23c26faa874ae4a30656327a52a8b1e973db94ea5a447e83636e211f63687cce0b2bbf1255441767a1940d614cc0ed69c7d54fcb6e9ccd7ec48a3b809e218be6bb44c938907c94167f8333779488a6d82f488a167c31f855a40c1911d032a92173cf2c1b93eaf4b46a40d1d0238f7561dae06b6f120f03cac627c8866f87bda2fe7bb673dd5b1d7d4bc996f47a57b14214734fec45dee65a9022e1f9502670d4136c7775987226f3814386c9ef76151e7dc311b54298c7486426329975c6ad7b26744d8a6bc9eb19452f1f970691874b585dd401e6ed05297a6c2d4f812d1d2ad3a30
        0x3a5badf357613a4db2941c40f764217167f4221f24f079b153f1e0fe0eabbe8caab911104bc07f25b4feb6bfb10b5a56f69cdcb902a4867ef01df67a00bb7e530a9c3eac61dc3216491dbffd1feeac2a5a0a06f0a397c10397c8de21b8ba9ec90484694777efa96e08ce9ead7e412c5fa826751d90759a97747f8a98c5cce88a29399ae2f28004f95cb3a53e4c76628fd01d681acef5760667b81ecb535441a9f6d5ba30db7009e94cf6ae931864e965cba1b8ebd9e928f2bc3a3cd360667beb5004dc08a669152413cd396793b1709d0deec76546fb166c8cf30f389ec337574bdfa6a289cc5d198fd77382f6efdae5493cc1b40c626835d5643cc708882a1dfa734758f91e7f26bde84099411104b9f6b07a15396b203eab2c7543476402f59d6b6d61a6553b6313de8660483ea34d72c7062884204522d9ef6b76db0c7e3c06a36c79d4a017d0b92545f4ddab31067461008f93c005df582f7c6890ca
        0x1c9373482e9db055237ed6615720cd19bad0226a6bb4e7dde3887fce7ca7e545bb488121812c63ff827a393a09f8f019be586e21545f39a7567216143350000b1f396a4135a714d74807d106cdb71d6a66a875c1b56942029598b2fbb6086732c92754487cfff18e4f7feb31f30d3baf0ce1ab07e60bacfe5d04e03eb33fad812c2c97302834c43f898a98a88cd8522ebd1ced47813fb3e82ff44721805b651803ade680ed4c551803632005951b36363e3b559344100fe329c05aa344217f17db3895d1d11667552a7e3baff354a566645adeec77d66e416091ed4525940175c447878298c9cdb110f28b481ddfc6f515a37925fb999c9806f13a1e08beb821e24ef8cfaab0cbf8bd5d9cdbb22e8a680a0f5cc14c7eb6cb11dc17ef4acdb90beff3a9926802e0a6c6ec3d152363552978bc09a1b694e9692eba3b4521d473399089b7b7baaebe0f185414a322ea82b4f273bf808953cd8602fb68e0ae4b
        _ cert977_21 (by decide +kernel)

  have cert977_19 : Nat.Prime 0x5e01c2307596375c06d091f73605375ed6a25722d2af0403701c195a58757dc15eafc5dd6988205d7a402472e5bf550fe21373af08ca51a2905d490f1fd846025b98409203fdd36233b99ef59819d84862f43220e4aab8589bb82242519c193eaea6150e08c28e774a77a5ecffb563d21a2b3e32033b550e1a623aa9af2523a184dedebc8858246c0d57e7f381c84640ead6628d6bb9e55739483ca07d2860cf476fc1105add1aee48273e303edafc4ec7746dbe5b458e53b27221a8923fe8224e2f875227cdb1f974861e3f38e72209dc1175fb7c10abb59bc5c412327e01e3e1f5b12adfc907a10044f992e798d87e7e1dd86bd170b440c7d6b560cc715818d01b12ad28cb969005361fa4c29c11a0586edd7baafda55d1d368bbcd87db9d60a473da8b4906d3749d474877641079d7b4d8c5b68efad6936bfc5513c17598df8a3a1ccc9f144622d4e2e22b905a456121904ddc1c5c457cf468998b332db7655 :=
      compact_sound _ 0x158092d5534fb8cb6c79c12691763eb99e6f6b3078fbcbae94ed98f89478badbc0d8d379568af216c3a6e160cdf562cbf5006d8268f249d028d6ba8938514b63e3dcac135c65ed82f6ec7bc50ea891c96e7b6eefe58439fad359fdfdb49b05c72653bc0df219494d2d2830654ce255b01452182b21ab55d9da79d1919bcd51a4874f050a6a29958854ba739755ff4dc9c262918071c0f92be5dff2fe9aa9ce6bdf1cb1145ecd14a8e417d5ef7292b645ea8c709a8a9522a58c64a697f0ee9bd027a9457312db538c0fd35435194ce6ee2d47ebd2c9c4dd819e034a3dca55af9e4ee9883acdc877328758f3b9ef9a23b4dad4d48e2ffd6844868ac1df9acaa86be32ea640047967cb07f62dd8e3d6d4cd51b48e24ab06e54b3b47095daf3ef36ac91a1f8d176dfa3973a2a2c6aa517aa1c6bd9360517714ed35d88c7f92510cf2f05759f8684bfccc82fb36a9081ac4813599e29fdad144d50bda9b1e10f97743ce
        0x3ce6effe2dc1932eb6ac121fc71b7542d53870d0d35480f7f32cb0accbcefe959fbe502085bfc230acdab7854d313ff383b83e66874e1e33bffc7208ef375fb9e3f946416ba7d30586602ff0848a8fcf81dda569f6c238d81ba70f1eb4a7187252cb498eb16643321ad680eb830817a08dc336f27f66cb8aa698dc33cb16401dc84b4c180f592b115ec5faba0496ae5809a8db9c4a2f34a61cc7f4f4d206def96a9cefa7776a3715b6a9045391985cfa632f5113bfe0b38d8494b1b27df5207deb38dbb7d2b2ad7ee07652e305482c3f5f4141ba691dfdffc694738850f3a5ace8eef018a0ca0c891fdc38c7028b24b94d7e50a5f2f0dd4c42390b443765793e624fbb2e09dbb50c338e9ed078be60ab5386794f007335c9a5167011c57a17ed3bf4bc8ca4ad475af9d8c73545e25b87231a16448d4f83d9af74a608535b56cd88a91a196923de341cc3d291f63ccb724478f75bc1cdb2f58d27d31bf9ea615272
        0x31b365d9f12d159366b4b57919b174806569482f916ca4762256fe3afb06188e057ffbdf1c84769c49e821d8647db585a74196e47fe403d9e4e6c3d824aab2d65733aa71bb44d69bcaec74b70744ee450d7f01e05d0d3557e1c26cb9e478d505f1eec8ef9ad30b6f1878ac5d35b2239524a2e7588a997dcfdd3d44ec8e1e38d7dba0de4a6fb3bc1404b5f0a14fcbe5439939ca835ba21b204a4f83bb6c8803278e5bd00d356c5bfda4b7ba07f9455b971d329b8c2698cdd5a815bca7d5385ff4cbc2ceeae4457932eaa0303d9c00b512c9f26aa8f7db7a2830ef99e97f969f4713c80aa9e825f8294ab0416c4a7f006dde8395748c14b031f7bffcf541fb14811e439d57205fb75774185619a924215ed44a3baa7d02ee552e5adb8b5558ce9deb9e869c67f27b1a3da06b1390a521ce85badc0d7fb03aeb7c4a2b7133a321a522f7019935f0ff86d786dbcc4f41a2e5a44df2b3fff61db8c83c0af68a37d6d2fb
        _ cert977_20 (by decide +kernel)

  have cert977_18 : Nat.Prime 0x9e495e04b03d6a3e87c977860b89507743cd604fb65687f5f9e890004b29f43a737a5e5d0b0d20dee533b85f262fe52dba5d58ad1c0108ec84abd25fe3529c0140519fd8db9086c83dafef52ee96a45801fdc3d7ba86245dd2524e4f4281a1d1b6f9cd3b9d67f6f983f6edf5c99e5f8f67e807bd1dc90afabb149d5e6dd3bcba9a457371da62c9739f879fa1d6ea43aa9669f1f8b6ff05d499874d750a3cd8e182fc7f4795be82b46ea5738a2415a10c7591235b577eec9f45bfa8049cbe23cb0442115d70e2a6953d7923b3df3d61564a0aa2fd225ac716b8883238924e1c368f8817d583d073f1e9073b0ab8311db09a78c5d3ca91d721f0da1e23f61beba165d4f6a43b8c9855be75c40e034c0e0b815d1875c62ff2975eaac32cb367cd58aff1b95dae643c2bffc98cffeae62aa8cf63a40c74a8c0cf79a1164a8c757d6ff33b66fc07031469e81fb7c2cc29b1afe7eedc0a54b1e286e20880fd5fd901f4320a5f :=
      compact_sound _ 0x2ee152f4b77180a15bd7bd5c79b16be4231fb3ddc1b03ff07b7723daddc1634179a1e7cde0f30d59b91b6b4931c85d5f49a8c1c1409f61e45178acd572afb685ac25fd079d978e516d9431ff81835a54bf9a23ba26a68d560fdf42f4e4ad7e6c2195a76024d9f9c7ce8bcb16065c5820cf1944fe31afa66918b88b9983ef4bbce3b7de366457ee55e7e33188cced1403a325d15ea08a88030b7e4ac920e4333a15f0ea40fde2a815ef40801861e59c858356b2009793dad3f913cbed84e58dab643d3f50f233e2ed618cdcf3fc2707d508ad41d2be3896304de3bf7e038ecceb7fa560e4ebed510cedde7c7d55bf06274991239da84032f6174daab200671fdc47f0e429cdf1e6f148fac425da2f1d81a55602acc16829c5ce4100e090d47b9c1cf4c55d49a126862bcd241d462fe3039836fe225ae088c6b35b9aba29b18c8df6e7a4ff5db542c18dbe4efa7aeb6b07c62b520000447fbbcb8076992911433073ca07
        0x4cd7847caffc1f5dce125fe0a27e62aada5840b7cba14a5cebb95a86096609fbd053058dfe5d7a3fc95e3c27b1ce8b8d81d3c1fae177d915358f3690531bd1a25105833053d8f058d7b44a990285c42edd9331a6bee6e4fb57187e067d66c525d200d043be56fe0ba7b465bcaabe2fdd371724ded11494f56a652a92ebdbbe9dc8e9d7d1d96fe03eb2731de87f43fd1b88eac3d481778863b772eaba755576bc1cddc27f96c475e0e27924331845e9606c6ea903100106052e03f53a18685edbb1436db712846af69d35b658e12afedd4473205be80f05522e7cdec787f27b55b37477a3804e669ec44cc1e3bd2bad3cd6112ab115e227bbb40a0ce1df38c099a4ef1d9d399f0482e45d11a38cc6a1b3fac8b677afc8ec156040cd49bcdca120e93f1728c11e845e7d3f599d0f1bf471e78d72c17525bc7f4b409c610432ff56cf26a74c9bb052af461b61ad98aad594bf99d0cb49aabf3a611d47d46a5bdbc22f376e
        0x717fd156818064075fb27e683662471e232ef5a812423ca97d99944a11d19c07741f3ac39d94f7aa1fd4092dadb4d6239ba1938d695eddd7892af88300b8667680c50ef562ebd9974be1f968daaf04ddbe5cea2757bff8159db246a94b2ed43395a1042d60413b9a43ee1c97924337f739e46e59cb76efbdaba84485a8423229a2a9a27ffeb0509dbbab50b2e134547dd3580e9fce4d19c9e91843695f93fdb5dfcf57ca3b5d75252b8e0b6c457eb40fa0f54957ef6454bf2525e28e63976879f3ac268ff7bd3589039ce49b664e688ef7589d81c496f4f45035c4e1f5d342a58ba7a8bc1c52fb52254d01159209f36c12cae1f590fe50b30fcc6820aa9d38efaf053325ba760de60f82f8b516dd77cdc05365b6d183ae38a0adb8a5915558c7a97f8fba752b4541733d91b7ecf83b6355d1b4d62dd5bae1e12913bde0b5c912ebbd0a7e7262a806f785573e649e14fec6a18c5ff955b341e15d38d7558e5667f59a22
        _ cert977_19 (by decide +kernel)

  have cert977_17 : Nat.Prime 0x1bcb1372d7cb7e84300b8084523dad3a2726965652dcf99bc13caa5c7fd2a9399f3131f8956474ff2086d05c8bb2ee473d02055dbe4e9e5c7c729de5940cb02557168590b2c77e8b2a0f30d246dd851e15a8723d30aef327cdfdc586e432463e386758b7e0cb3d78de5a6caeee9e02a30893ed1b6c5a503132034562dad5d708a7fdfa0091314d2bd2fe634205ae298de890f508ad9af968bb3dbab8351652a204d20399e36f0cf20e3ce5ce94f288e59da6ec75d87f1f0630b876e93922f7db990683ec0a8cb73cfd207d6d4fd74679f5f7686dab4d255cd564bc1b9ad341314ed932d2de6ea5deb60df03a4d5d20da19bf99082dbf6c22a88c8fb02ad3c8b9497fee7ce9d99e47a03f38f8e119cddd0e80a98cb6d9ee6baf62a80f392894f41950c022c608b0a76f453075d40e4371e95bcb7bd3c673623a7882d460a53e8519407c24d57699abd3449f0a887fa613d8fcbffd8bb623baa29aa3725e6590529036a4ec44a9 :=
      compact_sound _ 0xaf0bd48de6f4a5941cdea7b1c6ecc5792e30086b618e980ee3e09cc1dbbf50efcd66698ec344430782a5fc4c7231ce8b68e58e0b191c6d1b5abe83198c3f66a5245a9e3daf28790a110f71e5031ca60b1a4f7268cfcdbf1663ac7bc6ca99fef9baaed18c98755bdec4c9f73d230ff7130a179472b201ad84a58038a001db579d86e666b37fd4b1170dace54ff2f37c0fc54cd1a61eeb098416c692c4b943df2c58dfb98a83346754c9402e6f80b2b79ad25a85c81a0395719b3e007bd87d782ed8e0811026f0366ed4854d2e107191488694fac60fbf5375b97b0940ee78396671ece71ac885fe4a6e54e071fefbb63b096bc43cc5375b68507940e65661de0d47e098d7ff7c9a5be71c0c7a433d0f2e161eff5ddafea42a758fb957407282ca01bf99efebcb6e366927a3fe7c838380d51b5f63b117e724f6535c7d03e11f52f9f1f212ba832d5647ad885e3f1cc8584265c89b4f0c162cd9fcaf2014b4deac3596a95955c
        0xf74578cc3eb2d19c892adc050b35613447be7d69232b93f8324c83841c9c283910f098e1ae24a5c9b5ab5300f9265c85a47a24c5f34ade769280b1afa58141297ddf22f1c779e02e8770390c39c9d952e32ceeced6702c6b84cd292928d30afe0896eccfa6e32f1d5d0d727e696b7737d8e750e9e6fb3a54f6fa3456844937c4a39d608faaf189637e16501f0dd7b692a25159f299721fdb379c36dd5e297bab82dc399f4ea8705c400176ba8e9d3ad6ed4b731a7fec079ad741499b772bfc368701b71ff89a07917d4624094ead7ffa74b94ea476b4a0ccb768323e7a4ba349d8c97cc9a9644159f743d3d212ec61af3c607c88d7995543f1407299bcb5024f16626f0b13a6a791f2e255a65a031088e9e5286753d9c7cf3b928fc25b67a453298d1b5c7ac0101bf398c51a9b685affda7bcef64f7d17f83b014e03832680266196327a6e9b3b86c938acd5999de15fcb631dab8dcd9619c6b56a1568c495f94a3288fe29c
        0xc83df6cb79f908b3eaf41535de65d67205ef1cd8d1feab143bee6a4060729db90f9cf8f3afb4f20492ff104605d957b308b138cf71ecabeb97b143a09b08ee138d0594628086a21d25844006fe3456f9aab8be77ee77820685ad57b33a3b0dab05553bf3ccf4a390655e64291d2a066e8346321c15d28bd1f5c3f09f70f1af629e261a9f68ed970c0b5f35cba5bc8d2ce60f923ed3b4b2de31bff452b14aa0eff162bc5e7b260cbb23ed7925c8c007b4b1d7dc9117323071cc497c2afe332631bdd6d9c50ef59578d6a62b6e07ef2d880f66e48170b8d935a7cb167045589fc30e88956efada2122f581187ac41e7cd00e1827b2fbc76e5fbbaeaac175bee1b83cfb774e475532913d969a4e0d95dc975f25124a785458c302c532140d2881bfb9e1ea47034fc41651eee9039521bbe1ed3ae7d6432f6eb31c83f9775a25aadd4f4348e2795f3ea218801d4f66be1788628857ac616a85f586c3351220e0f4857bb6c298293
        _ cert977_18 (by decide +kernel)

  have cert977_16 : Nat.Prime 0x24cdeac113c278890b9f3b2f38e7ac6401d819144fba9e8940e355987d43f6174dce252c2dd406edd81285ea8cfdf18855c9ad1b23021bb478cbc717030ccd417252d2de9cbe2c9248b21da673d75746d6ae0f470777abfdb5c70c91a02e930464b0da7b7ead22670e71bdeba5fb3d7de45be2fb507b9831253a54e1e7c92bc07675520ec04449310866dd706d85a106eaf7f47a7de43845aff2be41ee4c8f6c8c621ac4c82c0e2488daa4508f3d2b480fc40b14d978a70f030ee7f5e1129f3225bd64ca4c7547c469660afb59030ee6200ba92666dfb046e2aa2c3ae6fcf54b22282368cf4127dfd33c2f6361ded9772361917bb74011fbc62ece11b6b38e644b7d683ca0d909d718b04887d10370b2081f65c9c3fe8ee15ddd1350b282f7157948b003ae860dcbd036f380a0e37686cde837e680935bf6bee6ad315b83a7adbdd21b7e09e69d23f31da4b3a7c02ca976283a5ed7c00784dc5bf2e0986f71457b557cd87582ad :=
      compact_sound _ 0x13a73b12f43a8c248c6dcdc15c4f321636e7ee9cf68b64b9e5f810014a978bfad13f5a29d856d80fa28ad494c169f22e98e722dcd4741df2af7143f6497dbb0cc46be14121ded769e277074d603ebd701b104e8c9eaf45b9b125e7c2c5d45204deef2bb1c249f2007e2bcfde6b193c28a09ee46cb31a9f1c9bf0ae2607b84b9b1112ea43dacbccdcf9a9949c5fe0fdb2426e48cb96e9f035d18233fb1b157a682820a790b5b113ae909ca72649ec1bfacf6bd088d7d3dfe2aeb66e8fdce6d3bf036af196565a2cf56dd7169f32fa4d7003bf53084633073ffbaa1831ff6ca178f810230f4f84ae325cd4194aa67d2086245574268063556cfa4b1a0169ae2fc9d42ba64daff3093a34ec80ba60c7325d4f694b3fd8b853e32435e5f4fc31e8b3190d9488acb2d540e97d582f34977346bdffa3361f512182dfeede12293fbd2a2b30c847d9a6c60c9182a318372aa59114e9aff805b3b7f95a7368ee3986b155d708cad3acbe97
        0x1a71214acfa40ada981b6aa8a4dd985a4e49ec4fae604e259eab98cb86ce344ec561d59c7734c2af18326980abd05a36a1ed6c01241566fe73e0419b9546cc8912feb1c780b0ee47717f433b4986113a448adc2fd5a83df352b476c6d322ddba2eb23b89e1ebbefeadddc1db35cec292fc116a271ac74b4a5cd510a6724c24c1e0f2be5f176b1288e583c6fc352570e70d32cd9f175a788782f94cdd473f43bfdaced722988d0957ec41cdbe6c0993ca972d6c075508e0770b78bfe773376aa9a02cd643f86926c07bff367e3552e995be20caa739eaf20fadd6246704ea0bc97ff1d259e7c84d389631b9b916ab459f55a9fcd64b7094c564be3327e393c5cb5c135c65117f409d2b33d406916442d7cbbb5442f57feb7c1be011eaa0376b2765db189968f70f66c0ea1e2ecf85ae4700eabcbf89e4270eb477461317f0de7f734e1ac2e8af967849e7e7c85576279d17063baf0fd6b7322d8d5f3f8692bf0d09661c1ee1ce27
        0x1a6aac74124abd507f85e46babfb4f30c41a83a331af987638698c49cce4d4220a10d3945c97189efe0324fa9790a4b8a6aa1d6ba47b1a62c13d9b9d1c22a64fc0682119e0118361dce4b3c21a3a34c9c0f7ed9af35f9fb4af458ec216f6435cd02bdc5502612bf5734c68be6567d637c109aad990898854273a50f5d419d91bbc224c90d909e640ae1d11d6d313ccba674d27759df1691ab07ad106b4dd54f703207cce21814ac63e2e064c88700b5c52837f6354cdf9c896824db87b79f9bb2350636f42d3afe8edee9629eac97f3c5cc15ac1b2e82ae7db864dbb3616dac523a3c92146824601c229b594581d61f1a2cac1d766850ba44c0ba0cae9aa35bac7bb52479488541e83170d662655ec7f3ca7479cfead2066c7c68b462532c6c3d16f0be781c0f7616eded211674b13985ef0caf1a12147f65f82d03a9c5899d871030021f9dd8275ae406bb1aab117aaea51263dc56509f055189ad2a9decd861887c45b101606
        _ cert977_17 (by decide +kernel)

  have cert977_15 : Nat.Prime 0x11e3d7cc3a0ad7771d963654c4391cdbdca57ab0cf81466fd77a80eb4f63b8eef3e1e431a986c01e3cb780f832e8b017b5333814e0d4565789778d963f8b8905800222601550b0ca5b36144998eefc7c7efa3b8d16b13baa230bf12c094ca39672b1b73367634868f81569c13b7e4fb3e1b06a2508ef13ca63888aa28f1ad9345d94a7130b953153c5858043563ca475ccd6e6e64a919f1a5fb68e5b2c4556f7537cefe3070cea1fe245c73ee8a04bb9d729db22d0b99a4251fae10729ec59c433e390938ea84fc2761b24a91bb5f7a9cea71d6887120d97ce4b93c196c6faf4ae20e85bc2915778c585d234b218445e96f88e42bed9d0a760969a22c238e67574845b43c431c61017c335aca30e7a29041ecb38d46680e503f7952e0d0e88326b49a55030da376192ce36b8128bff7aee595f823107c0947d6f578bc2ff4bbf4fa89fd5db4480198c50ecee3c2f09343ccaff4d0199444f56b3df80b2b1ba712fff9b9e3ad693521 :=
      compact_sound _ 0x8dcdf63df0c44bf2585d054a8e993a7c6975367e61eb912fff1fde4bbd23572b5ca56b950c24ec26816c4bd135723ae0426d0197355ee202ce71977a40bc650f61bb80009c1844f6b3ae9730a689b1d509349139287b017979f177a81e3c99ae69a123b11c1c9de44fd5c4ce51343f98fb4f9c6acdc4a34319d15c8f5b481668384f580d843ea3242cc9d89b459c8deeaa0bafb8d28b17ce38512f57a3d10c07e455e4714c09c10b6f3be3d5d10e6ae1cf2444cb7318515501bca63769d4a37b414f060a316ba9e0593c6c7b8bd1579c7793e035d23c906d588206e8c23b3d11bc0e6694244c6ac6e2819eadb5031ff18d2608937eba14415af7f19e7d92c14ea27f72943a2cc2127b3ca907840c2b6ae312753bf85e666f9a272ac551918ee0539d203795b2cd0857510a3556cf8c908b93103bee985bf245d17d8b9ce07f32e5f0262d0aab90d9bcdc76dcaff1285706dc305a8e29bd645b271aaa9175d09fbfa030155b42a44a
        0x623863c972b9cfddc1a81ccde3938c9dba24860bd120b614767d950e66b294424e2cea635af76eb8c49ae59f5a6f6cbe4ef8f9caa0409afae90ced91ad8a1d6b30f46fec6bce0a6cd0e3aca9afbf4edf25fa64e636f761adc9adffaf759c8b79ad68285c4a253a8c4bd6607898bd99362ad0f6de0c784428aa57113442c7738d36146d7f86a49f24dbf7d9a43dafaba6d08d134a8c0e42d22ce0639d31d79688f8bb13107651a71c7242d64115eab62edb059287e024d0a4df89ad7b3a57d62cc3afedc609aa4f30660db5a5bffc7329209667e088d491e04363dff2cecd93a4426e52a534393e2b1ae87e3f947399bfb798877cc8454604727208a5ed7d50e1227f2c7317f3e4fe8473c3a567576b3a3898ccbb7209bbcf84582f23984eca27c08099be4163893073d9f0c9635443d07a3617c4dabdc3c697c65ae014781de1222ac1653320ab40dd86246da37ee18c3708e985ba464afdeeb11516ada25d902ac46453adbcbbcf
        0x44cb9a4fa1871db0265601bd7db26caa25ee560bcdeaae35da0ad36667998cfefabe83c93ed07f7fe4d77cba20c7d233634d56d5bb2dc6c7806321df64fc126cc814f5f5ef5f3254432ed30478439488c18e1547e68fba826c8912d0646cf7d718f40f24cc2b8d56835d12fbaa5ab1ade56c4665a64e11babf9ba6194491396d2d66fb584c035ff8e32a4f858f29d3b446bf7d38ed37022c5c4b1258fd44209cfaf553ff1ce28b09d64559d7471ef0aa96ed135ec90f1e56da243d1719aa5b82d103e1782258cf6fa3d1c2955e0872aa82d353b7b5026d24dc3b834c22d96fc5b8a1564f9ee7b0e5a0e7e9b38079740aa786e671fa0a00da0184936636fd1cd544587d1ddefffda75796cfedb89c5cc9a9e905eb75241cd3f89be3de42f65ec667e932e02631adfb32a4568c361f49d00019ee0afef87a75125b213aad9c39629185048008feee8803b382c96f41c1dd157357583866080c68af7fdd2bb40974512287c5d5ba1192
        _ cert977_16 (by decide +kernel)

  have cert977_14 : Nat.Prime 0x13d0e7fa24c5152cf2d3dac9446cfe9e81a6f106bf22883e13c82763f6005fdc19c9c419a08828ac087144dbf14463f421bd7f409a6c60d14da9496bd6c5a8ccd69152fc51280c25a9afba14db79584b7c73335a50485b0437cbe279d261395a91d0d3f0d1987acef4c3639444224c579f32939f3f1bb390b7d73c11c6c500c8ee476feedd2102547d016b13d67217c30bf7fbb936caa3e706b1fa0231f8def8ffddd94e434605e635299764142887307772bb2a3807fb07dedd66f5d44da2cbe8d133fc29085e39ff6cf14290e27610ea7ccbabe4b3b9db3b0dbbdfd95722b4ed7a119dbc2784e6a2e1440653c83a2cbe6d662ff37c25356d105eee8fad354c1e21fbdad04e776068d85792c1a9ef43e00b1e6b8141ddace43484390e77adb3dd29b394968a55ca34d6fc090cb1a357c31d528de81e52817b98e9ea5fb618997cd7f5844c71797a101daa62707105bbf8694bb648b24df8e0414f5a02dfed17e7430f15a7e744d08304f6b3db :=
      compact_sound _ 0x11ade467438a6c46cb8215569219f5d21a642212e3ee062f2ec80f7c4084cc6a3310685c16cb717b4ce363cac350e567514b2ac594808c485a25d5cc7c2a5b4d73432b047ad03b2e82db54d10311060a2ce06bbb3380c3c75caa59aec7a51b559f118b005b3615d9c0c2c3778283fec684eb70d3ce4158d38a0989ab5ac7f5761d6725cbf5d57aa280c16d8d272470efe11fd5632f42215f1991176bbb01192fb9b850591fc7cb2d5d7cff9d0b6f79f962976bc375bcfac431610231a51d29db5c36d1bdc60fc8dcf1412c99bb362ae63508df0683e241e5b5904627b889c4c715b340e4346bcaab95bf9a9f8562a5b55bfca620c71143b217a4f3259e42c0a7540cdce2bdab080687c5b6685c99373b087da8f45904248296668acb3e4b258ced1d053ea31aaa4172bc91a32125fcb2d6a0a6b6b114bb21ba24e22819b0dd7752e8158c467b91c192ae08492178e69d5bb869243bd18b27f93f39c9596e4175ecd6c99d95e09cc67ec586b135
        0x10fe3d36bb54f475c130bfa657daa7f0c6f4c15077ecb19de0d8e4f565f53a002fbbe50d96020620d6e2f2585418b3f1482f646eecec59ad07f1ed02c41e9329a5558a493e71302f7068d4063bcb28eaa81395061ec65d0b81206ad3be4abaffddd30224dcda5146eb8c7fc6804d8419ddc8fa55811643ac7059c972d0af0ca5b524df8d3d107f71509a8a175058f31326efc3ef3b142530ef584d53757d9c81bc26f434e84c9a2ffd9d5b48d6738f0755327f46b41ad053ce360b6992902ebbb2f41942e6f055640e801c1a5f86fb2c51e1e49648aeffb30091e18d984ea7fd6afc2ebc4bd70569eced924892ecaac4747898fffacbd45865f7f0319a4a492585dd22f4dce040c08a42d37a996f3e1892f217af2511621c040b7f6dc3cbd0e8916381498678d6dfb0405a7426cb02bdb2f78ea35d16d718a6d6fccd2a4258490ee4ebcdf35122d04f7cbcb48dce0a36e1ac54e31bc60192f75025a5360a01e3711d291efe7510c130009dd270
        0x11dc47185bcf8c08ddd6c039d1dc24cf7735dfbcdeb7aec76cd4f667866cd354f06e1a78cdd03597100546817c0ce444f59a8e4fbd4de0848a9bd01460ca78b62f64a0511985c608d8e955ad1a4a8a52419726bb7d675150a798324151e481e24030ad019b2936f4b5f07df18e21e75e569720d74023376b1311c62b9bc5fb96b51766f7561dd4f072f875a86a1036dec7770f5fa5712edd74a32b7d05ecdbbab7aa4a88ac19ef1e4f25cfe152ef406f7e1aa6a4134f5daa119af57c3324fc32c710d8eca67bddc3a631709c8bb19a900efa7bfa850f3e30e292e0cd6e6c3c3f5d982020f8f61bed4dedc111c8b164f0e63a430741c62f6ef863cae34909873d75c0950b95bcfa6fcfd9ecbaacff0a729340c2df6f9567b306e84cf9c329bc07787d3909cd8410ce97e725f44b06167bdff6e360ea8a27cc4f764254e11e3d49ad001f44c5fcf4e841e5a34580ed266eafac238d3d957ddc62ce62bb439119393614a40ac403a72ba31152c69d
        _ cert977_15 (by decide +kernel)

  have cert977_13 : Nat.Prime 0x12d1f462ef900dbb919a36c77f947faab7ebba9ef4349b90ffd3cde7f49848ca46e245533bcde624fa169526c0de7c2b7ff47eee18cb2483470011ae6a507712a2050dd948c8583da3059666e85c9d4c971e6d4402a6769c9f1f1032c4465804b4574ad4e5dba2fb97c1c691807f922d7713a55cf68f3665f9de886398522dcc655ecc3954c621017de2ec7ac342fb31e67e2884a2379b8f75d6b4e0aa471574267409f10b2b1a46d274a703e0e8714323c847bdfe287f104f52ae935d79510ff63540e79bf49778d23e496c184f79ffd17358ec891c5934f0aa17fbe8e6305d05dc83fb969bebb97dc53b3c5c373dd690ebf51b7453496f0fb4ec98d717890bbf97d1396f6a9d02e1835e799dc56da587d017585b8c26c55aa1a6619bdfbf7d0bce2e40a9d2288c77e1bfc2e50567186e9b63165cc94ca97ac033dbbcbc5164ccc826943369506767b265c1bec79cb6a968c42dfd7cc77bc76d67bde02fd8de665f3ad60b5e55c7a719a2423421189b5 :=
      compact_sound _ 0xc768fdc3e3a12343a208b42dd431475e40f07d367b0d02fe340cfa5a7a6db867c26184f9fd083f049fcc728db890fcea366ae039cc66eedf08eb8df6da5d89f3eef68b0c15050a648edbe5c2ed12bfdc89e421bf4757131d134ec013dad2616f37296567e7da8c8330c589161d251e652e8b138170406d72935515ed2eb7114f65aba446958a0b05304394a533dcd9c7faa7faf3a78a7a4cd149ad0fb375ba0d73bff367eb18ee7a79c8beb1ba9d086c4f640433bb7628869486ceaaf87347db2084a71ef42ec87953900192bc3955589a28c91cd54b0a89e2b3816a8872ccded3dc81542454503f7e6949f91758f4901d15e4ab94d5e8ccba5f2deb908b65e99ba69288e3820a2012bd37d03e18481bae512ef78a9d399641eea32459e3e5d402fae40fa7c22c1f33b4430bba8dfb0586d72ab77f387cfc7e7850f88ac674994523db17174b9757c6ca8686cbfcc7f0955c6acf95fb5aa40626d66b9456459854206f62f3851f711df064eeadee2d3
        0x2b27ce345a3d72585484bdd7687e1b9a2606b97c2f08129d04be8977f577e358c8331747b5d347481b53e65d6c88449af94435d6d2f7632ca7a6058cadb6dd513ddc15693b59ae39304ab7b41df710bc484756bcdaf85fefda87805374370504c089e4fc46acfd5356e5a395c31fc75c160d82e694d5ec7135695742b3c5cf3059a318c39c3c96c0931c1d16ae769c005cc7df12742bea3a9c98eee6d29c25f7297e62aeb6f731abf818cf173791da73e01b39b08a6fe3e0f0fb8a07601ac9fc62598e58ec74cc55d041ee127c71bfb7c803ca4ba8df07fee6d5fef2b0c964f68fcce36226f7069f0f1649e78a7bf5f3a272cceddb935da19ae4a37761b2e35d830101343f627198c8d01a081132455985842c6b95bac0b0d502e3b416ef82e5dc6ec0effbb5572fa8d9faa4b3de0076c8945703969a628b25c08a15f345029c285e32d78e65154b314c497513f92433f8672f0819c1c2d642c517267407219e7a747b319c68895fb8db5ebc2123b33f
        0x68d76e7087dd7e054e734157c0f5c628ba275cb8bc8d735c970fcd1c2993d7fbeedae7eaf0d4f6c2763c9daace67d5e92511d4325ab051cb77b4bc2df47704e597b8ea70d5d945dfa3f9efe00468ab8b7130cbd2292f683ad094112c8f2825aec3a9327780f01579583291db7cb30d7ae2c862ec11edaa4ace356be12257789f9c77f05c9bc24998c7c45d848a8af8cb6b55415a8cd5a2dc583b2947259c9bb7cbf9470285b9b6270a3fc96010c5683eb2e88d66cf69070f637c65501053759403c2990f92a4959fefa702dd87f5a575e4d80366497dd956030595428970e51db614243ea84f874a54c1ef4c6ab699821aa0ca70c810c9c69f2e678df0e076f3757a2444d5b3bc5480b8a142e5ab12871d1c530f435a41962c72074854fe49d74d28267a96ffa3aa3921774cbcf2355943ee1383178dfa649d90a73f73bfdadbb981ff8811a733e92c10da495781d07893e159154ae0cbf07541c390dcce8244ec6b7a95f32590a5d01e56219e9df7cf
        _ cert977_14 (by decide +kernel)

  have cert977_12 : Nat.Prime 0x70abfdec53e677f2f7dac383e3c2ed9028d67cd7fa762dd0fc5c821bd53d7c987eceac20925fc7a5aa63d1382e36144e4ac6280a4cdb41f625af92599ccfdda95c3343abfb4d367e047c953845f05c4e11da74dc146931ffe076fc94d5491ec69b3527b205c0d7214d328a7b54325a89369f31d46e548409a8c38b767b6bb4d42899a8daaba8af02226d40c6aa1ee83007ca16f30388ecbce0a43241f525b7f7be1b1602ac03441374cda66bbd2f17436c4adb6b0704e52af42ce35bc0d984a7f3e6cddfbfeed8620beeb0aeca39b501756829f51cd4d93996c870964d7940ab3c9b62e45bc1bd43336de65a6e6b985d7f35ce0d6960d0d7c5c87d4430063ebeb4f1777bc44a1452786a5cf4b58565dc8ef9e103f8db3ca02fe85c69a28bfefaba047cb87017671f1f4df0589dd677249baa05dccd1683654e954d538ffbc89787dd11d1e267651269ba2abbcba4fe2d23fbeeddd2b8801feccdeb2d5ffe9d8cee379ef455781cfacba78c91e7c590ebf725f69 :=
      compact_sound _ 0x5855371891b107075c0e98fa77817f8c7dff9615341efce961a37dccb819dee108b8650db5712b01c59cee30634e131f7ad2e08d7e60084187d26a8e491964670e57f45fdcd85f11d9843b8b4b221f7e4859622f8b53475c000adcaa44532bfb11039acffd3e22d6a86370fe2029b5385e7d5f53cb62532cf2351d0203b77f7a80e6f06915b67093149d52035b35db38506fa87ba0bd80f1172a0d24a31f1eba64c379945f48d4d2b507a3b40d4998e324c12f82726696a8cfcfe9ed40913bb747537e55e66d7049954583cbb196d7625335a4508018c61ca1d82560f1e1f6956f931740abf93085ade2249498fe932271b328be45931220b9ff1476eaad01493f77f30c44f2be3fa0e0a84b533342a45a8d0c5a9a0809f6cd2ada3dbad65443370a70afe825670539da7149ccfd4963cec832a452afd6ccd0e3f62c551bc30cce39c4c75a6629a22aeb2f190bb125e530cb1fed28a4f8ca382e4a1da0c311d59bc505353123cf6a950048b166d9c349f6efa71
        0x5dec9297a3a518fa0e41f4827bcd573c582a542e88f2d85cf52b4fd149c8b2fb1293b6124cb1602cc3ef251175790b2c68dad6669f4c8795f246c4188c0688fbe7ae5e639b20e645f77790243a283d5f1f75f072e4d5bcd824e93a7b62d3498be0a7d849d0cd17f5e002b44a0dfd004af3938588cba5f866e52eeb987418405a925802a73f085e31754c4a339b9c0243070620889491eb5968dc6bd11dd5fc359c2370880dfce88266c8af8af289e79240cdbf93a159baa4af8c87a0b2c55b20b572faaf4d12d5ff4393e0ff14765e844b5a3f6128486cea02957cb263c648c2c99f0c9e25a4adbc9a5b6823e90ed59014336cf937a3e8be2ecc679e6a62a57d0224c170d6ae0aa23a5139fae08aa68aa268952c4e14b76975517e6ed411dc1aa5fc2f723e3ae647e6c17794a2d82e26a38c11678510600eb26b486c3ecefe3c3511be6727d19e1fd6343e34b7e893bea014d7faeceb2c6a320be1237ca5533d401466a31884b862eb98f2fe5d5888b3936574
        0x5937fe5ae72256bf45e762b465eef2437928f68a43e2756c75f610838caa65505efe4729f0bae89ef8754c50fa891d98de84476ae74369ed2c2a162480a1537fa3e59bbe0d07f3faec254b77c906bb89696537336a903935bb1c8ec18b9f9d77785affbb44f986033ff028d97a2e557cbcd4e8308eb5583f83e019f60e0253132f5c4fadbb5073f8594a716228c3fbb77b51dd16be9b1151c0d1dd5a912464ba480ccdd5f6d453986d311e03056945a9ef30b6ac6525188b7b7f2a347e783a3347b47c317e063b3d18738f21b0677f2cc78af4394006d7c42cdd1bcc7e742fa75d81fb3919dfebfafd320fd478c950549608daa4e59418cef6dbb641a39c19aa47d7fae13837e7b276fbe51cd881a57c5a832791d67f69452296021f8e5d74f53202207fb553c0a6f0493b528bcdbd5c688fd490b3bd921823f271150a983bb8156260a236643b986f5311a63e5efbf95cecd49e3eecef875bdb81863fe87de6978e719b2f6da20ac4e5cf5d441d88d47b3bee8
        _ cert977_13 (by decide +kernel)

  have cert977_11 : Nat.Prime 0x5c3f12cea5f3bae28b03e3f720553f21250484f12771149a310f13236276969cd9ee9fe3c4b54ad0694a0fe480aadd6a666d5b73d0f7010136d81a1e0a31cda1339bfa438d4531e702af755768e7fbd318734159976da51e0ed67c1a685df0e66dcdf016d6b07efc7625e2d9453ba7c43d8d5c54f4f455a4104e90ab98d76b15ac3987e2bfa30d2867aa77ece76b98e02be65877819ffca3e21423abe4d14785dcb181166ffb567284ae9b184e68da7e1ab88a5bb848a229758622cb8b095bfb1a273d0bfa533c3e87654ae68d411326870ae9d2fd610baa475e29cafa63dc8487c8a85597769c82ca636454d4be363de2155a08157bbf677aa9e8207259d9ab0bbaa309b841c4479144de9e11dbbbf3008ca953d8b92cdd3447100f73369f683d01f02b3d4ab4018949b4b1e27f20033b69903ea1d54ec678101b89271b2eeb1427b07ee2929c3c64528bca83f052dcf0291d5a4af12e121185c9da437d53d195e050e5868fdf3286361ab66a04e8ebc0143f8cb60b7 :=
      compact_sound _ 0x52a69bce16ad0a909a88ecd182136d84c7d9ec92cdf7807aa2a0162a1f2b886de37d5e85c92ee3bfc78126704291281f9dd4578cc523189330405a822ee202b9626467bfb8052fd18d9fe35c21f43be5f2b1e6bada6f24e1fd0374203df51f27d87cd211d09da95978f26758e33802ac778f05022547fd42aad889305348bb1ddc3dcdb5509a46f94419dc895a4c3851752ddfd8fcea677782fd0598e414043f3c723e29539ae942e598d9bd6a8b7350d1c3272890ad35a6acdea344a844a96f8a01a494cb1780872f8ac74dfddd981bc1a6d34926331f6753db14e2129fb7813cff000d9809def1b2a2d4f00653ea7fc60a405632d9bc4f04a6a84ec3b62271d18932902600ea8fc054ef9c054aea47624095f2458c452ff8ce435e2bcd453b80776b047f16ef031f22bf06fbe9fd02a0bdc167919ddd30b31ffd2c6287f7b0f3ec3bf4011b41b0860d36d1575fe4a0d8a051c0615abf5703396c214c81d8b62a9abc84df0b9eee7a3b6bac591450742f1e3cd4ffbc0
        0x2c0e398950ced425648587bc7b4a809e5567a9212d660ad61eecd68908256e52a341560443ca5fc854cb862702fd85b4b3fb96476ae96504396205a54bbf6d53a185c877eb06d5b17956bb0e188a04255d8b14620e9d6d88a6ec33d811297a2f7c8f4019742aac26e8bbe6b027ec798108fedbcd4cb01cea3dadbc6858f144241f89eb46f155334a57a360406a4ef73f99fe04589e18031db83541e25be07c3e18c1b127f7e8dc3ce3afc715c1078cdd09074edce5aa066e322767158d61909a7ec51aed67876f7729d08a80c1ea845215fc9425a9d5a9fafcbcf61961837c1082e85958f3b88d3795d58f08ac4d2e5343e0113bff4ef73f22c7c6c9e57e300c1beaf133b1120d1e2fe5040713870c1721247c68f0a74a32c99b1d413cf314f0fb0c8a6396a0d884eafbeea7eb293bc05f711eb27508b518593448316409e5d945a1d5df0ea040d48a35feb8bd7b0d72f95e83804cbe94497985f6f80f68246bebac1d36fab2b75284df9259af93c5357d737eca2e9bf
        0x29527666bd67463d61934c56b38c14f232e60f3339789f452af82b2e2e9b718c3ab3130b0c2bc9fec8f77acaec1eaf5b584367d93f54a41ab3cc2e4a17ac1c3dbc6d3d6958d9c24f183dfca9ea5a197bc8fd8bc8f2f08498486b95f7a97b2fdabedc72dbe326ea398d1c1bccbdf118a98fd3453575ffa8f127d56347e14f6500c8e7743c3454dddc4cde47964c3030e7af7d01bf32d18d2f673d72726276becee112db2e5df31798d7011d95b9e7d7537d0d93abedd9b22b1eb4e3755f96b7a0a94b00ba1eeb9d9cedcbbcd390f82854d51a5be1579a0eabab3be3af90a381738b096bd2b71cea553b1f82e050bffd9a8f9fc5a588ade5ecb90856e0db45eaf131eb24f59058826ce14f32e9572d56b131ced4bb0f25da9cbafe7c0de48683621ddbad3df9a81e7c991b7c99687bcb2f40897e73b78ce000c5984d3c4106a2f0fb23b03b4cab54f95b724e9a7d11aca8bc70a82793b1d4acc05b5072317207e3574f2232bdeae8f54af23f1bcfa544c6cd6e7baf3baba
        _ cert977_12 (by decide +kernel)

  have cert977_10 : Nat.Prime 0xfc68284cb6268cb3b7eafaef753528fec7ab23e75f1122a4a02cf4b891bea67fb9b2b5780880a36f8f1c61c8d6cd265c4eb8095c3ffe1fbc8bca2144829a825b6db831f0fec7dd798e01ca755680c4753c967b47adbec82ca50f026e7ce2cd346d629e4869dbca5278228dbbcab7293dce00afac49091ee62c8b8ccb3b332cd6baf121cfa0271bf476d9396915bed1bb2036a4c02d0b9bd686cde593ead65fb1279c240bbe13ca2bd48ac7c96ba9d89a4d4ac23a53d7a3d02b7db0ec7543b1b58aaf3c1f398b432649ce5b0c2dec6bce58f45eea7eb2a1004ec9925af8888fa771ae758c67c28acd9063031bf5d265f45f96161dd06d92254f3f7c44ca8fb801c991aeaf22af3b399821d588f030065431e5c7d6ed7dc37375c3231ce136de22ef7e2858b541715e5f059dbb6238efbcdd2550096d332d8dac9c730bb372cf86758490072984c0ebb2baca483cd7d726e937e83cb195225a8a882b5610c453c049498bed6ab1ffff64952e8050c355bb47226b2e38435d935d :=
      compact_sound _ 0xf9305ee9b55730d02bd5cdf8e638d6c268d0cf4c638e8352f5d1b35902c8e0d5f6f403e8ac63592a583bcec74ed5acc693d66a257e4e02b9a8aa5c82686fa7956d28aff957eb1b3a6dd94f374af3142302b30a20ce339b9e52c39fa0638601b7823b37e11885f3cac7a84f5679b446b8172ea09cdd5e6ec6e8992b5c3e21b1b5662586b59a7343ff18b4e47fc3fd6ac7acc201f6766f00f08f7a942cab6555af92578a1e94d15ffc23387f23313e35990ecd7f2ef72baf7a84b1f4e834a2e85d5b49b4ebdfe84a1bdc09997e3e497ef602304f65e3f9269fd38bd0030130d3b8ccb9e27de7369862e65128539fd1e6dc3633644d2f1b134bb06eb1688f43c6cb6e057b38345e4667a38a0a6f74e8e4fd3b623aeaf0b7ab11b393c6b23eedf9f64a396830bc36f233e26cedc5d2aa3a116dec012bab6c6b96be715e540ba5d9358d08045c87aec010774125db79d9c3ada712fef49eccee61767a7a8775f4b531c91025ed52d95f342e0a7b76db54b7fe9cb79d422e319c40a0
        0x55ddb35ba4bfbac12118215b01157ce18b186fea764313898d124c3c0e56b298d8222ad310f281840b7a7c98a00cd703e0df681aee77e10bbc2c278e364fcfaa678ab09478a62ad765678404094aed4757a7dff3e83bf7bcbf10d7401e10013d144991d83366d09b0cae20a10097ed5b00c9bc13ee8f28d06c6675f998eb9e5ccd9178902f3b63d3c2bb621e68845794d1e18449632432a43893d02f4899b1a470a982d1a4aac987800b7404dacba737219ca71b3ba4871ce8037ac89c57e62fb840776c48dde8e59bdb1f5a054fa9c8d7d7fc5a27b925af4815b86577d5fc2b74f5b55ed9c27d25a73bc718fde6193e728edde7282442af35e28c7fcf0c614e40a20e2b2dbbf2d94eac40f43c3db54d6e1134324e7c73b08a195e01d24e22218e55f0c926bb4f12850987c475558118d5afcfba335fc417399173c81032466206100680a5188d0baf8ea018c9553fbfa8212c221bbe9093607ffc2ef8cd68b6cbe4e833512bead08b3797bf082215b8167ea9e4073aaf5e1c
        0xe52185e44fc2ff8708352955ce8b2e860c696f59aa35d32a73ddbe135f7d0c06dbe5ebceed7fb65243e62162fac7a158e4c8fe1404d35111274abedb13c827af207acb2279cef29d07f0d8a756ea8e0c2429837b5b4d313add5fcaa85128267522d9e2995e9ac01d4f07bde421cbfe482e7d6a6b1752d7cfad50ec1778095d6102d234062db4d31cbd7adf7ccfaa5297ac7e9148e84bcec08a7ac058dcedfb38d223012277d7a572e16288c4e948488b036eb6ba60962451f152d81694386a846fe2b37a39e857233ede37c3d38af2721654c2f42fc8d835ed6bd910f05ededa1a3b741d7d15e1113ee64b2285b5a6fa6ac04e539a34e3b8bbbf842102be7de2dbc033d147b286856e7c1a2f0b4e0322063c5786c9079b63aca334901fc569173c89f63e0d4af3b0c3177b17c4b6ac15d5b6ef6857f854b14b8b6f40fdac0994b46ba1113f76f4a10cd3cd5c3b2a121cd0623fb93ad1165a9d04d01ebde24e07948d530fea331d90989c05a7b13eeb435881f39d3587d1f94e
        _ cert977_11 (by decide +kernel)

  have cert977_9 : Nat.Prime 0x128bdb918680f02a8e947e401d8e6b42731751626c941d97bfb4d19032292827b955adaea2113ecda38946ad88ff08844eada5284a9e2612aa33b7bc911b9a410ab37a07a35187cfd1d5b7bb1d6b38cb13237a2f6025c91a13e75f97ed54155aa25b1827b1e43dcc205347b67b95737cc9c4b47c88d8b7261b441a8364c0985057c366d9a297f0f9627f03765661e1d1ef284b8fe4bd126b77b2600e049bdf2069b1abd1687fab07b08b7ac1ed008ed44524323a67b4271d573aedb9ee9c955820e76526c60114a1960f190c756ecf83a1594f4cdb3e9a828d875994a4631af90da22b10373f779084c8eda3bfbe46dc6387ab865bb183b9769dcf957756332ad3bc7c40437d97a1e2cf308acc1be1086f96dcb5deefd96ed1c61316aedc7fd385566b08a8f3f18f3d61ed58f05a6bbac4a987785b1659f4f5dc71a91d1fcdb084bed2087bae8d1286cd811362b415040d2ec9a0e152ba9c24fd4c548131442a629202d505b6838f1a6c2f52ade8a308f6ac5620343f94010a1f939cfb21 :=
      compact_sound _ 0x10d3909d8756b4c4a26f046e212081bc3b86b4386f24a691e16e4b45af3eef6599279d26d20eb255f1dac26a31de1a9406b8c8904f3de8d8090e72d8017d9c63a3c863715366acf93fa172a6ea9c8335ddb57a2c37bb18289ea51d3d6094513e773a823ddf54804d82ce1d48a663f4beaef147f474daf58b64f7e5ba36926527baea728ce8b07e723ce9c1e2582c70583aba8489accbf63056e40b2af50248e294bfc7971216043c0719b935558db8227ded65f0578f257b28cf708afb7df8e199d8f23077447e9f8c49154dea74fe2e2493055e440d807f03959ff97c5a51f1638e9ad51b62869a8bfd73b15d0c09fd39f780d3eb97f8c8d5206cdcbf59c43baef0d811bda1f8b219d01c332614853ed210acc33de6bde20a6576a2baac19896041628575ba034451619e6ffdd49283930fb660f7b3dcd59f0b587c18cb072a1c598faa0ba76d9142276d2115edc7e4bb54afa501d7c29cba1a77c8e84ab8831217aca51a080cf814108e6216f80baf1467985dd6e53b651ca6ac32205a
        0xf0ae14224426e153527e16ac59e8a68e303a09ec1e27ade81e0fdf9ad2850dd342e2f5fd80aee143d83fbdeaffdaa4ec764c7257b0a0bf13f17209f4a735e3139f1d3fabf2c93a7a0532ea48c2348e6dbe4fc8c7741f96dd01c344635fc8091e63494adbd79ea82d90941174ef209310ac71e488d3f7c9d593931d20a734d02179921b59284459bb82d3fefd7d9300bfa1d4e6395e00d46d91bf8f036add283a2e3e830d1d82c07b103859263771d70ad3ee1291b9040daa91878a75f79472b7eeb7fa30fe2195ce499b5050f3204ed38d0ceaec71c059ef6ee33df8fc9daacbfbb9398500b33cf5ee51a406da1c75edb98762e6c64690d039dee26ec9b0c3c1f8aadd3410b9f729d7f2bb7d921f48f5a3d0d061bf660ad81efe29823c1c64b9a80a9d900231bfbf5ef2518728059d30746e3dcf7743448f0549b1f6a20a66e210d01ff7c1b4a04c4188a7b65777488bc73dfcc91f97c6ce167e1c642307c7d52ba0efe29a63a8d55ee51ed4a35dbe0bc32011b56291efbcfa237dd2374
        0x31383b0f0dfc6cc7ffa4f4eb66f24f2bc4602542bbf503468dadcac775d1c7dec3d9666734af1d1780f199dba3638ea4a931d892ba20be060f97636b99a205059f87c27de70fa608d936d27b5b5e0361fcfda50cf0d2945077c1a6cf447b60330549490457185b5074a1ef355932e49c536ac888152eceb59bc5307aac9863cea1db17ce5795fb07ba6d01efaec700c6094551747f7badf5930c964b99bb8698fe31c64282afa43ada5cb8bf369546edf26e53a6a3be50add9db93818c39732e87605cb2984a8c733e80a113141bb5af4009de34fb4ddb6eb4fb37cd5e1b4f99fe52f508d38b5692dbd3a7393ec2d83d1b5c1e3fdce5ed13d3f3c4a4386a716cc124f79ec805cfcd3456ac0d3852240e3e80651c825b20595f118d68abff80b7cfdab64214dfb909319c0788289d22d9c77480f4ec4f8475a30477d5689f50a2f8ecd50187475f2d56e1ebea4604833abb6ac9f0aae2fd529d9f5df07ea2247c76bae3525a4c722054ed95c865ab1bfe1bf83043355fc184aeac05d7b62
        _ cert977_10 (by decide +kernel)

  have cert977_8 : Nat.Prime 0x12b9bd8be13dd6a5378d2cc39802ca39f402f64166f845e219c13a51694a1093ade42312898af741a7dcec69e08e659d0ba81ea5531507e550fec4210e6003af9fbe885df7b8e5a2b4cb91da611817af1b213a4346dc4174e1283f4f1ebb5c105a8da34eab104939b693fc5e749c9f0ff8ac0add20b47072ed4d2cf6907258fce8ff1626d3e13da8ae265d3a1223c487cf3b5a9b1ca070e0ca8b06dbc129ec12e1ecc73b3f579667fa589142c645f8e69f6fa3af9ecbf800dfc45c66504a52bf6562a0b5854ed5c97f1999440c7d59dbf6789f61ebe7b6f243bef629bbdb8c53a76baf8a69695ae34b99a74ba076e661df233b968502b6081e64e50c20fa6a98843100b8c7b66718121731f4bb0a94e674ec695e0f90d0f2daf9e02a21ac0241e388220f102b750c26f2da7c04cb90a06604968f676b5db4fe6bc2f79d60daae0109658120c14a1d3ca391e2938f9a971919c570391ea84e632dacf4e01a062122ea4fdb7cabaf82bef905b4bcb04ae0de39e6f388db9649b3b63193e9ed1e4d977 :=
      compact_sound _ 0x74c45fd86d90d783644ab7d3a0c1d04fa624fa97b1cacde26fe3c3826730a7fc282a64fb0ae5e6a7369748214071ae5fa0ff2867496bf1d5a97b5253a410e8b3d1076c000de4ef7b5dc3fb226430cab45c9a1bf10bccaff1c1b05716f1cde37f7a5ba15b330a85cae30e331661e17239e1fe2e779947a8aae7b708aab5da2ba1f5a8199199ebe654fe357180337a111e346b9ac733744c4cb6a73a702bed48b800537b103fd2bfb6df9cd05a0280a30eb7f903d3b67e27fcf27d0288bc40b4d67c94530f4edc55c7b4c3d9f23289a207cf1595e2d7782008afc572346ba07e41fb96e1d799767aca1f8a695c580329ee9be5b2a7010367d0b530e81ff9406ddd7b281232a7f8b910d8bd137e36658a8775eeb345185c6369a0d843f4e1f04e7e8bc106b8188adb9eff0cb7d7e43220b8e94d146beb26619b434962168a164527d661d28159abff6650b16608c0c8b925dfa575043784d42f45686f147d1d2cf854b8dc17331adfd4e90fdfb18fb49e4c116721a919fdf2a4a745af84352dcff5f3
        0xd81fa32e7b1b63098ea482cb0bc76cb3ad504383e3c1c209336fdb37f68b21785516fb485cca14190997d12784c9670afb12e9f9b28f6edabe43825b66048d5ed405cb8ff5d61838fc49455bba708410d05cfb359e9e0e823658bc2ded71bb7eb25a23714cbd735c9b1cfa1eee5a781ed5602f3353e0309316c2f012a21c2584c7275e411dee596a584a325cae645147cc40b029b9dd2e02edf744be6b741f845371bebb0f0468ccd1d3f9b88a0477452da09ea338f58f4019a33665b5a9f8b9dc3848d348bb1f36744d15496821e4356b24c1a07d98a2daa727fe4078d17375131bc1f8323143a31a7b7dc986d5fe7b4752f190402ea3d29beaa5bc9dafa882a64d18c48def52c86f33ee69d84a39701f0f6ef902c2a97525fad2531f48b0c7756d3b554bc79630e8db0b267d67654e041ba71b81b6c17473fd0034e958832df9109ab82cd7ee91f318ec4c74121ad9c0f3c28919278363a8cc6184774284c6e8b36ab7e19a7c427022dfd2b450fa3348c55dbb070743a4e5d39cd21e1f9fab02
        0xf9a52efe367365ec91f960307e6141c3502f02481846e89a0129a2b7416aac5488cf871b0df044f2c86d6251bf60d1d83d8c3159a934ba5dfc2fd2c38ed29be01507dca4c67bbc263a6330638a1df28ec5f483fdaee68aa013e8e37771c4f577bdf436b5ff9a4e9bba3fd32e15c5dba183fa89974a7d2f7e64c0bcf04d5a21bdbb300ca889032a60d2cf8c7db0e1ac00601faa5da361e2c53199b395cf26c92e793a1d9a36b06ecda7b65cd3ecbe55a8cd1be13150a9f67f35453b70634e2da7da75d2080161c5c9b812d76617971539624d24c0b5224219c2f907e2cfae4b79d7b15bcb84f44d03ba18e440a7beb349cede00a25df3373f096e8bb945c109671a1fe648df6a3aa8bf906bcf17361b9f637463f1211c31af99497b363d9c179d6a8c06b56425fc9823f70bf86f89ed6d1bbd1239f57c331fe1a45b84e8ee7bcfc9a2a95cfaed7bf3bbeec2c3f4ac329a3c567f1ea69797ddc4cb73fa3b34eb1073592d28740f4723f3e1443b5c661e62c9a1e5049caf5894b4374bd441737a01d
        _ cert977_9 (by decide +kernel)

  have cert977_7 : Nat.Prime 0x207e6862b09dcf2789807c1d493f587f285fa0361a835805aea41691c65e7ac9dff8ea23d329af27256aafeac7a34729abf6d8b396a6611fc0c649ed66a59869eff0c91a6f6ab3b51c9a54c23b2c9d5c37c1c2a1bf700876ee6b83c38405673ed81706357cfe5b798579296eee9219fa3c2177a50e0c019e5efdbbeabbbc3f20bfd2496216da2edf649012153a4b6258b088361d2bb0cc9f13b9bf85f6d7b648ae337442306dd9826a67325304221a6726aa3684d1cbdf7c41eb852caddd7830c3c4b3e8ccd913940eb2c0e12cd8f6d64eedd3c5dff8cde8a159f2a5707f5d4ecf0a01f71b221f9d0ceb12e50e93da1b83e856bd0a9b31e0b2554b4a3870a2a86176dd1b94b439a1691c97743b3a066646d928bc6d5d961ddddc6b6f8f024cd5d37837d63890d642fefbe53aac3c3550988923156766f9c3989a58d0c9104d4c6bb9950e561abe94de13dd0080db8099e490468c4fc3dc0037cfbc588409b442e0f083a8a99a7b5386a34017014fcb5116d59a40561b6cc93a1472302dd80987997ceee93 :=
      compact_sound _ 0x170a07acc274b9e9e6acc76f22323b0c05a8381cc974c041e3ba5c05236974cf8e1ef96965ae1f51f527cd8bce8c05dad925e50e8e10d6e29865ba8eeee97c70752fa4e4369abba0d5f24699a2ee55a2dbc494f317ed6b62bded8d282c7c329d160ba5f1ebd842b906a512d60c361f756c9ee2d6c0333e457f55b2a5e3b62a4ad5311c557a9e0933ce39c6a2f666004c96ab282bccbce19ecb2f1a9834469077a9a7f4a4775904216b1529558f90051f4fe3a96c906d06d9c0a90debccd7e25ff420bd941f0e8e5ec8bebb8f7a0ff853b3751adf381465ff1bfeae24487f6e5a30fa2b68dd9a94b29501a3a571f10626d9227ad023ce5ddfe76b0c7a4a3cbe25a1cb286045dc6942e67d41f72063a869968085a9f848c3bd546baa4ad07474cef363642bf679e220f8b0bb256aae4c0df80e8d6f4c67eca02398822054bc7b629e72107873636ff36dd9f19c4c0fca3185656880eaa9595206b747062e2a6b447bff6bada6df7b90ee64de768e6175ecadedf7626c99b3f84cf3db93be936c01298b7d0f6
        0x206d149a8d8ccb75b11fff2cfa06739f43152f9e14ee3cefb3ca76fe977530d5b4740fb1b159e3e6a04890acd3c25a703d44ba6e6a61f423e519d4711a673e8a1515e018aa29f71ff0be3271761123ae802ec09490d748ba5f891cff7dcd3e324b5dacaf418250c4711b6cf4d4c7a3e765e15c7029f69b7ac71e0cb7d65774a1e43284c624aa0ac78fa3297089b35f156549de4d78bab63d443f103898507b59b9cf34c60bd65264bc6ff7f3cfdd0803a2fc889330059d06955dc29b28fc07c1aff3d9311b835df1680dc31ce0de53105f8735ba94145aab0bffc73a460aeaeb8622f9412d8417bf467b96352116b174195133543bf0118d40333db93f2664d151245615c7bf8de2fb50f326e8543dd006f532e98f20e654efdd02f4c0ed2a325572d09f409cc7f62afaad247123e814622e41a49fdf7050d88b469b169ae953806d57e4cd9a4b7384a380a165ad95197f981794899aafad3e27f743996de8de6dd6c356a922993ff7c1174479801021fe0381b994e96d2452b5c9bd04639be74aa3c48d7
        0xad5bd887b5b8ec7fdebf5f131fc8a50d55518d44d5326dfd8b0c312a348fbec5468909764cb43555a57c95e009e43f6b9fff4a87742fb678bd742a3dbd02861f10f94f0c57e51663b8f341117f730df786cb5549867c39d4152332169cc7660f117f388bd3763adaf22e1a27462be4dae8877862373c404b90d0a543b71cda7825655bd3c867d0f343423c21aa30c134979d25fea8b778bd4cf73065b22a4b3b25e2e02d051a56a270b2f9f1477ffb59c9e389552d7b088a4984283965eac7e7a91eb603fb3aaaaae73c4f747753a1a455f79e4efcf164a7a4d976328e11f8d8a84679b74b87c8f52000567ba444100e482c7cd9656ebf00d3ee326312035e07a7e9b502a6bf2027c6ec1aaeab671d583c96d0a6f911751f965b4ef7543e18b573a47de8d19309c6a10b88d804489ee2724eb18863be37c1fbb4d8a70841f18156029a9d3c4ab046a405ce022ea5d55a59033a87fdc17d6fbb84b60ffe6bd52c006947cb900b2d569b14ec94d1369bbcc39d619aa446a41ea841af9974e31acf2b114f23
        _ cert977_8 (by decide +kernel)

  have cert977_6 : Nat.Prime 0x9b297d1659dbdf438c7fef299c5722e659daf838ba04751e4a19fce1a21c0116e0a64a9487818927ce947cfcfbc1f57cc5edde7136fc85c1aef71add45e9f756c546695b624da51672101781e6ae9f7e6d2314137bf2c9fb61a6979569f8092dbfbd999f03d75aefbcd13b507de6d959be87d3a0c19e66eead1a5f06f6ebfbf5b2d8f6780a9d6458ace450c92b781e22ff1ebd5eb533e268112235c3835fb7a6f90d25435bdf5be5d774bcf717b994d1d54a440ba50a2431098ad2d2044e8ebfe3a1d51d706c6c85747434ecfc2bbea16179a23df93d2e5c4d1a7125a6a07df73e796cc6110075ceabd81aa15f1a71f3574a7e4abd48163b9d8276c96e9657ad5e588f43982aef6721d79953675837a5b8a8627cfb08a7fe710fec1503af78f45ed52158bf1c9c266666717faecaab039029d4bb8f84e9c6321838d28856543bcac398e80c75188bd39d97e2c355e7c6755d9b771b2bd4ecf0c87fd23c5a7a037ad1a20b710e192bf5c2d2785d50f773f55621f96d953b9f9bc46cab43c26401459b4e3495b33d :=
      compact_sound _ 0x27d2ed3be31ec39a722bbf3d000000
        0x33c22919e4d5ce3ab43ae50863a45065dbe1c1ea1d72adf8ce5e9a514bd428ae3f35c2d886e74d8aa0222fdd8e0fd1a877053628bdc7313883d49f33ed52754951d067650f0a8cb6090de382b565398a0a2ca37b424dec389a20f11f388d5109149d6c2726d6616e9eafa79d908c4280e1fe6975b64058059045456b04c77d4c042bbd9e67f7b6aff4e888c2220f12682ab70d6f3f92d65a49afbdade1ad4c238423f3b52807b921610cc476ba4eed2879e3ba9248d423fad87d310ca993d767142bb49585356796866c028bfe74f8a4b38c34b4fac2386a6215cce8b00ee15558c617cbd313aebe337ab2d8fb6fe89748b55e31beabe4bafe5351eef4b473d534f052601e6683d0190c9a5536ea5e8d4b0f836a8951985eb6df0ada7e48c6227e3aeadd7671bf8fea7420e67fb574fbfb8e03c6477f26a48bc435603f8b7f25ef0502e72e2813d909a6310b35084883a3d2ed2ad73359f95705abdb52aa73c1aa5943c365681a5db317c7ea0b84783c31c5b42e52423f75c00cb4db22a571c44e5de032420f1c
        0x1a4ac8fe442661beb59a6da9d0d4653a3e9896fd61ed449fcfff5ce8d7620301a22b2286a9e28620ad9b2ab9b8d425786b752e9cd6f01bca448b77e14ca050b2632cdc4c4f1af6fdbc8f85f2a54d7cf23e8b51aca8be9b627ff37a3e5905174f0b93637281d1216963a1e7737259cc1fc3ee3e1b25adf61d055ddfc3c7d036fda8bc57b11bb87832c829cb44636bb4e7197c929ccc4a752457fdab2b94ce3df8c1b51296e4e2067b0e0eb9aae7480728cca207ced19de24dd21c2cb1190dde4336085ba486b4a94693c3227f10420508d337e23bec4483d85b71b650435eb3a825ccef8eed71606666eb35359caa06329a144ea7df8c3f788eec6d8d7b6869bca4f7d555b70a5c6902d78c07ccfd57984b6f0740af2f72725b90cef595eb02a94d33128d76b47362066d273aa708b2f5e7623ca12fef1f8aa035d1742bc35f1ef0c88edeab49fab46208fd5c82eb56dc3a499814076f226907952e7e007ef6ebfacb643c6dcf8f8c4a67698b91c429b08f1ee95357953449c0217c1078a871499323fe487e6e98
        _ cert977_7 (by decide +kernel)

  have cert977_5 : Nat.Prime 0x6e76494d2978c7b1d6c614035f8d08987d782336626dac60d0410047a1a86fc6896e62983d77f7e496d135fb1a3ad50413e8979c1965463922cf6ae00705d05585f160814ebbc6c73ab3f4bc3a79d10bc132390adefd984b3644d96a1eb0d488d1c0ba9d747c107d2c2bf47a0da1983c23e4326931d704c76abc0626b549801faa92f576f58e8cb021158a83373243746a1fa250ac802fee96329ac67046e47e9ecd9bc73427c32c60a2db86e8a3de3262181ef14a3e7843e90b14960390ed201bcdf5f8294911a65a911ac27666071e855d5195ec5a257aeef5c41024370379106abe8076dc6e5262c956d812f7bf8f6536e3e334a9424c675feb051ddb28fc33c35061d1f427d29b6db7cec9656e9dc8401a72244b47979385028bf2ece3962de1f807c41f64a5eda0ef6407955225efc324b135be742885f0e0ff0927bdf1e16d6d9bce22f4732e146c2e6b89142483e9ee50cc49f4de29e6590c1793eaae05f78fff5cd5ac27a94f9efc3fc59b0a3dcef04bce9d714f66df28684c08741bdad7bef7765b9f4ed :=
      compact_sound _ 0x35c7b858031856e7b77c372429abdf6ba26fcc6f679beb1a0f74cd26d5a2657169b41fe2745b64a246bb7526aaa1340c1492bdffebb6e4ca11ba3c93cc48dd9734df964a18db5b68366b509d2fb9accd5c545d22f049a9a579c2b65ecd33b91acfac60661128ab60b941356e5354a82622495104a2b5bede081aa1f4781aec9211063789158298c1b96752160b00571cc604a443e092bb4d81868ff8e33ea658f73245eaff6d769846012898f2494443d9f3b3a039f3ccf2b89175dbf4311e55f3c70c9bcb74481abea3c53572c8024af4b6ee8dfe834e217e4ec65307711a3a7f0d23f766dad422fc198193d111b91912f9914e7962603038ccf7559315a32a979b259a27d677e88ef50c738d6eb97cdcc0ae60a4956f1963e1f38ea327462702a7423e3cd62314c3b6a3a534562c088d9ba7d9912c4eea781a6ab14c305895afa03b14edd9898f07fb7d002c867497ee8daadf9f92bb8a9eac2cc414835f1d170e28a42ba39081dc17c964f7cc9cf69c4e5c43de70abb5bedd75552174c8565ed8d684097eec22f
        0x345eaaf17831f4e971ac7109d4900d86292286c429d1ca67df7dbf9f6181060634a58b7edd7307424844e6f1020c6bc113c94d2c8455aeb5eab5ab0456e3c36050a7e01425660f57184b8c82127bf0893dd89eb2f0543888b84c3484a20ee3ebfe6fb3f421ba09532504bdfef047049e655d1b02c3c3b1bb953c11d175927c059c4f78dfe919ffb121d12dc1e69655840d09bc883190a17eea990cfd817854f94af33981d6b86daae57ad219179e8f48cc4b944508d36812589e4fc50c2b1a9b695c8a0831136ae8b5727dc962c76ab73345184e58686c84de21afde25a1591ec41c2d1934b0598bb83f43b0bcb8070ca37350af5dd4000ecaed1c57841107c172c61472d14ae0f1d235d5793eab9fddb385f21aae0c6268c77da3da261e33ee542409b03d8aba0357fe3ee8f797c049b9928fd6cb7f8ef1b815fc377996545c0c490f3033437d7617e0264824575063fcf5c844861286038ee064b8aa26fbe55deb53d1ba96911b5644f5ba7325f8ddb51d2635c9aa06ebee5d5e91dc7d42a3115640ffb902252a0
        0x4f6cbdfb59697af4e2b6a0e7d3c002d5d63fa0484579a826b773a8043132d7ce1209a5b3a8bb0c078557712fb4279bd2160ca7233960de38608611fff41c774142b87d818d4326f166860aa8f1a63d7305a3761e66c2c4d01818924402fd4637f61fb748559d83f58ab3a366b4d0560c9a73de46103483f70ab795c762652570230e2272e4bf1a29f0d1bedf91b0fc7bc259cf230661e726cdc6e28c65896b455fb9b8fef4f577d487aa60112d7d8ecde1f86cfc56d448dd26de7b743e3186e415214e682af1a57f4784d8341ea20709e7fa316a00da17f582d0f829e4b4ecfaad8b480c58157cbcd61450387573b5b82b07d082a2c1ee068913d81beb86c0b95a515ac43b01e1cb83c5f41a41432ed8e3645f2dd58e0bb851deb3e9bff18447ffcecca881a1a367ea8a17f38644a7716d0c62b05c2857471e9faad65ae2016a152d2394b40aa37cae8b49a1f2dac82cf4d0c80c15a6550bd934622b7bfc92e14698467939ead7abac6d5005a4231110029c063323d77fbc017b66c57958ece9546e0bbcb15b394af
        _ cert977_6 (by decide +kernel)

  have cert977_4 : Nat.Prime 0x1607fadcf50c3e5a16af6d1189933f4926ca0863f11e64b1d2444b34a75d83aabb2aacdb72124840218427fb66c4e8667ae9f6301711ee8d0bf4c5d25854d0e9790693945b71d92565f7d480f02cb2046969c3a5d67c249539fde823bc74eea03993839cb4a5a1156cf1b869cd65c7fc707493a59a65c8ee73503a1119911fc10dd210db9049fcc46639d6766549d20d78010f186188ee26508931d9e17058c332b572fd815f8548feee36711c185bf84afbdc8cadd1bfc2476ed7cc9ec428420aed65607f18120b4952648e57167f9b3e1a8d8a7ec9aa04921f858de030945de0e68b58813d9d9fc1ef7c4392fa3a523839f852150a8980b70162f59d0b3079c5e61da5819d1910934a67f91c4c7b01bc6dafb2c50f032176b85410228a4e9d7eb85b39be6ddfdde5bc2066ab0cb41350badf00d21d9716fd65813eb3c48b3a5986872e253293056b9d62a4e312ebd3040e1e4588d53748220aa60139b6558e91cc0083fce1d5aa9bfee4665d9ad9b9a760ac065ad24a0f7d6ae41a0b404ca29af3d3ba0d4bc48442f13d5 :=
      compact_sound _ 0xc856dffda0f9f8d95a3c14f09fcf47f12547c2b3fab5bea8ff40b4c2c4cbca8bcaa7fef1ac2612d6a3002ae6a0c674d140dee5e454284a10b83da47d55506034d9436a88b913393629f2e03594fb068280b206080a65ad1618cf3373921eb9ec2d71b25501657088f72a39d5bc6df4923da05f10326bb490227baf68efb70759bdca7dff21fc2ee2127c66747741f2aa6b0f9f06013b9cb85676d7d1f894f09411ce5b9df3b38c1c052c8ebdafbc2f8a9f718db319a02526b5ba9000c7985222d2ddb6c0167d4bdfb02ed4cb3b9002a858632f2ed859d20701e58da13e81afcfb56e7fb94b2d323eabf3718a6704cf9b5d6c8f7f348a940e18d94bf7558c3f08399cc00a39d53b580821c3212cd89959263564ba392064f24494eca5f01e14e4dd3301696797c485bca0959cb671ce22f20716f56181f68e6c826d19b40f1afe86b971f70c9d985b7f31a865b19780717813db339fb14c097b1b154a633b94ccba735ccebaf7b130f332385b82565668669608923b0e63dc7b5a58cc7db5d7526f76291ef3d7d6179f5e4
        0xb772290171f709362fa6faccb5109fbebaaff22addaeab42270b64f5af3d17b512c63abb67eb18ad36a5f5e91533d0d1fc500bf52923436b597d224bfa4a1278604d42e8b28ad74c1e5b07c98d4aa838d638c4f2ffcff771f161412628d1a0c403ed1d26e98d1b417d6e3bef01f8470945b820b355812767a5ec616d13d311a398a7c138e4ee8c7cd2d0d90080487b4a33a5910911aaa588ac626158b62c6914bf638a35dfba1791ddd9113cf2aa94973303ec043cf59771f670a76834afb41f74fab31ee492dc69efc4aafebb7c665b2865a99d2fe5b94936e073d324f56c2813f3516128974b1eaad5b70641f7cf119ab14803a67c7fc65e8554e1b0c33a89a32e6c2047d048c22453e8ee8e461abb902a54d4b3e9d216647c185a4b80c3c3631b63ff4a93d64a9200227159a4eeb674348f2aa1242017a05aab21569a81aa22447720ec1aadf9dc21feac81270920ebf607b490b0a23b6d0fe8868f6984ad41bf147c99448d37021cdc78d649020d8cc34a48be0bfd019768b64114805eba7a89eb658e33d0f76a711a
        0x15e74ad919fe144b7317bb512f9b046b7223918f983e8857a28a42526ef80ab3b708e1782d9b04f855a17c0d3b236990f9a39e5e3181001628a1cdc44c3010650695c688438ea21d887d10017a70257c283bedefe921d3c39f71b9304021102fcb99b988d602ed56220ad34b489fb0a151c516f86ab7aa020931df3c977f1ac071069ce7cab91caa2bf829a3ddedcccec0de04fd3f9ce3acc6c15f6a32d174db94eaacfea88da056abd8006b693f8b725809f1313efaaa3ad8463263f8e7e0cc6935910d55ad87f81195da02ecb43f1beb110890592ea1467a97cab45a0f1bfba77de3bfe07de491ff4405183906f16633382272e3b79d574178fdc070f596c4f3bbda5d111772b6fe2d308420e7c43db3dfcf8c03774d95164413b82fdc9acd51924c996e952c744bb9c779446f39b4d89c529de0fe133b111e055f4106b3af4a0269a1aa46f566ac02171efb5228932065d59390cbe1f35ba845492a51d3c0f10276e803c470ab42e9a4560f14d8fd40dda00065324279420145386a37f049acc38d0b22503acbb0f501b
        _ cert977_5 (by decide +kernel)

  have cert977_3 : Nat.Prime 0x3a5c6ddcb453ced4573ba95ea91065b21ea2b0458bd0c8f38ffcca461684865161967d8203f9ed97c8e3451070e571080f0319ca9f70a10713a042a93f92b91188c1f557b24a6612be8729aab2d2ca96da9903eb6974e97a0c2b9e08819dda151c50eae1a03928b7e2a5765a8346385447546c67bf98b64a5f179693c8cf05ee635072c4e789fa90c4f85bb9e3fc4e26e6b8755b1d3d14dcdee43b5b909e230b2e95bef0340e791159028c3d92b8f0342fabf8e1231f6c8fcfb4905a90646d02d2392ed84ed521c58195616519c1bfabcb3f0ab5c62d586f2b40400f041f1df96716abb1524e660a1467cdcd051a616b6e87062dcebed51945bcdc2fecb67134180ca3e8b2a09239afbe6a7c32ee973e17a7e8dcff77ae9c710aab227d82ef1c850a42b0137154ab27df767e65dcab9094755783562695bc6334a3a252e61147115637946f38f48d0bca8e7567b69ee34f94254b309ce09efd8d69dba44f4e785e37ac5390a9b428ebd9d1c9a2472e68799c61ccf3045de9f9980cb40a245a0907cd1ed8e78a6159c3f284f29c445 :=
      compact_sound _ 0xc7abab03cace2f871974bfd46b1456e27ae0b7d6e1e7d5fb44e694a39bf4d48673d2fb79a9bfbad5067738c06611407d6fb814c9bd835d2dd59c7560c82b87ebe64d7b52c8b92a39b5e39d54e6b067b6880af1e961f47134c02382f02b21ca70a416623542d4fe76e4b0b8536e93e915d9f8c86e7cc355d989ab89fed362a0330a9ccb2c36aa1c549c511050e299250c082a3e7cd66373b044ad0e0737013939bc80105b28bc8f0a785a4f65810bb0ad448eb8ad5911fd2231c0914ebc186868bbd385483ab367a6a90078618c4fe1dcf12155a77554bb49830f37ef2bfbafd0de724f1f24d30d250ee4527eb1f75d9a941f9699208946a46613f0bf01d4390dee322dddf31d3731e66690723d7c8a8e130573ba460a3f890723338cf441e769edea3919e685034b2964cf71bc43bac9eb186df6856081e9a05f01eeaa8b5dfedc3aa4ff9c6c539cbd68ee82475aa5be23ddb985022dc9b361d820d72091c3c3ff69a12b1dab4da861e75249d67d5701e5bd02c4e9c668637deab6f6e490106203e2559a6a39a900e8aac26d0683
        0x5f812f1a40c967c8f385f147bdb0d40f083f849122233dc17f085846d3b8cfbdc181330a256b95db490996f604c2c6619d62e71a7ad494d08652958829dd0daa0a1c51ac9f92ee875b6c16132c1cfad986dbff44f54fc3c3e43ac893bafc5dc25884ab086dbd67b55f375338ee7287e434e26b51205296140315bb2b53305c8550c9984c778bc661d6c5c7437bf7d608279271e8ad221da3ef7bebfcd9a46ac953e1d8b68ea7b980af7a0c549fde6f6c6abb874772e883e88bb5a10e728a8725400c73a73a5f4fbdc1bd43e68d41e3ad0bf65fb5579938b8553c5a9c93a4cec8ba23f63e27788b0541d96ad608eb8bbec84aa096c72a306aa19dd1cac7229d9c6b56850231fbb404cb64351bedf7f5577f870891ecdee81a23f1443c0d1c1fa302d718e1f8e1211aed64b895e7fce8d97ce9f8e6846c508bd889fe1ae5867083aa19649bebe63807f03439049b80839581e511665af28a904326e7e6a2e2d9e66f4e52b571ad0ecd9904415b0d427edf9d997b22c82e5a498e0165d3537c4c10807d5682cbf247b17c4a843013a0
        0xe4dc72de362eb2ac752598ad8c13e45bae56541dd57e83ca86c501fc0a2a09749541f03a2a9f67f0ecd9ad2023bb90aa0615d234174f1c569f616c115d926c64f79402278bf9c2a2fac5bcd2549169483bcdd5eb0afe9e597bdc1bd6e45c23b6670826550b8d539dbfb98ca0f10b02328651d5e2fc2d5d498a376bd4875651a54f66fb37a24bad7d4ae01be8c7990ead2fa4afd8b40dd382f83237829b62d49bddd4e25f6de985a6fa4473d0a3af7592f6f4117c4524487bae912def018be42746cd497b967f3c3ec23366652cbab820fdbf6c7a2bbce2b9d58d9102b7d59ee57229724c1456f8b7a0acb3bd4a665186e5e0abec4cb721b8f7e9fd2d8d58f1f0b978a84eb394fdc7198711901485566af91ba8a7d0a7545944dbd5b202df5ec87f4936e1a2b370262eb897f6728624332b9e75e38a2199ae990b063540c10bec187bd39be6c374c4c4c44645d9f9a32ce22adf23446e13fec3e3dd03696327096cdbe88d589a5e295d020903f34347f69f23e273a958c06ca7340161d8bb8b8866ca9a9db2f99e227dc93a56c0eb
        _ cert977_4 (by decide +kernel)

  have cert977_2 : Nat.Prime 0x5117aa0f28f86b657fedc048adbdeeae4d1d6219c253ed189dd3ea36ff0dc87a582f110885f26828657bfa58e63e6edc888bf8f85126895f4b3f3060177ba8f2e31c311d0895ec708f88e2df555570cb386199383c9a18e23ba5232825ca0ba45146573ddd972c19f20694c1a863b408ead4c858f072fb5ababd5093fc87d867cb332a58a510f28ee4106fc3fd4ef5bf8199d1e0c8527d5b1e1cf4922ca41b056b8cc63cd6f5142d20c3d049163cc49323355e6323c38be29b450e8c369dea906986c09d4319995aa0b7e4a068cc12b130ba28d84fe790b4931fced10eaf676d29c0764b066809763d8f5a82fb3ddc1db559a36d683854cfd8799eec28da2ca944007c607c52ccb133bb6911d56aa8033a16847c9f3885eff056473968e66e1e7cc0dd413e904b184697cc85c8ef980344848b59470dffdd3292fa643e0c915386f2ea4099d786676d2aaeccb0ce34f36b2959b9de861f1d26c002bcc3cd3c636cd4d613fc53736426b406c62a040857f52521953a3d476951808f7c9c4026522796a001fc1592e18ae6d0e847ace5bc3 :=
      compact_sound _ 0xdb0817f3823a12ad9f80baaa19931e7be8c054c30300f938282760e1145264c698eb8504b0d9cd010714e8064be6ae3e1b42565162680422813c49c71e8fb54016c2667e8119131ce58aadda496ab09958cdd5660f6da6396ec0b3933702938bce1b2fd3a22a938cd30ab82bce69c58c6dc0c6bf2200e3c046e3de5f7f305375415edbf8afbc73eb812c1b0dbc7c8b1da1e89b934fc855064997601b4f8729dbc0e094f6e24cc6658deeb05c101e3a44e06d9f06b7c3b3ee5fced9fa54b8205c0c6a25526ad0993642f96f3322c42c238b8c751262867390980eada63e234067253b2e78a4b8615f5722d864a19622be3a59ee842ffd17f37de4c1cba33ac721a6eb3ff802a27223b9768c6e6a7bf376e2a55423629325f8d395240a5500595c3c48e7e3867722df964f32bb597f9e6757283a242b90159aa4ffb257654ada3b8722e17648433d92203476aa14a44e31cda07ad26e013db517131bf461dea0ebc5b89bfcd25b2cda8202298d4366707d38f745aad7eb526411b5b78d0e90117a1aed1b914e32844b5be2a9774c8c68b5
        0x31859e30506f725278d16907996360597db97967e0e8d02e5d3f02eeac85668d48984ada34171e833295f2569e72b003067c0be6aebbdb1bb276a8af3d9d23f717b2fd039e12af95bd361110140dcab2cfec8c514081979ead6e640a0398e02ce3ce55c71bc670ec69f55961319d64e210d8976d34cf136b6da20af3cb27ad7687dd4d3653f83c4c725bb4995896cf7ec885dc7d347a872d4543803c0377bf1c6dbadb98fe2af2394fbcbcae7507ab44e1ff99b7dd8ed34560ff7a38f97d5c6c929f0b8a1d8cfa40736c0fc46c03120a6290fcaabf1000fe88d42757bbd270eb83ae05714c15c127599155ce21786435166f0c6c59f36e1244d741f5e121c3b3c8b0a25cab8d8f7a264c4e942179ba53dc9f8aa8fd847afefedf4eaa5272d2b987579c85ce07aef9dda1bdcd17b6daa7aa86c7f84efddd456ab13eaf0833135a2ff6f2b38d8bfa47bcf7220678d3f81c6c8194b5f866d611a09792228a57d5f0f49c706429ab120563f1f550e4c418408efdec315e2b176695e738cb13f1b6bac00ab1d7e0854309c5a07cdbba7d72b85
        0x1b80de3bed41b5ec1d4426118a9a9f5a2b0666603202c01aa6038c5a7a2136b96edac23bea8f6557ce067ce3fd576676d25a08618d363d2c92eafa0bb20fa5c5abecc351c7d4f99af9d10820c4738dd1a2d4f36a0b286c45b182c8323063442f365773d42d3eca322b9745142dbaac3a40da7b9dec128da96c6cd7acdfbf3acfcde8fe1dcf891d5055f92915ccf3d301f7174cb8e5b47b4796cd6245116d9743f7c9c2bb7590e1776caf3dbcb147977b261dc8c48f5abe107b84fb831d6a02974d43a10d5fd2e5720a4818a77776d5c94c68315b94ea456c55706e9dc6a5511d45dbcdc0cf7914e2ba6f6c69c93cc5ee8f17e1edb9051cee1051394a4e11d3ab798695887c2f23e3377df51ebdbecb1a7269add0711df1645600d09fdb2355565662248d2e7548d61766d6edec50e231909458bb5848129694c0db501f501eeb456d030ec5984e5a5fbbd21f358c66c0cc645e4ac4300cc56121d973bfaab75a1f038a87cfbb6a93b704de18eecec318e3fbf2962059e181e76033a39aa69d009bbe2d19f0b3a79e22d028e04d1b64653
        _ cert977_3 (by decide +kernel)

  have cert977_1 : Nat.Prime 0x7507fe534353454aa66011dbe77d4b1c7c8e8d746fb24bcca260bdac1d067fcd384153759862d4937a275c6dd1af36d16d401d07fa69f4f976bdde48128decd4c154ceed7004b17ef95697d69a7487a169b322be2fde2e34c95f08990c0aeadd84b31b2e7a9a600384e881496c8cbd5a0d4b03f012899999fa3f30a0a54efaf7199a3c1f589f018549998c5355d356d2f01939eb666c03b53a893ed22f94b8d6da4d04951c23472d6980d649654ba49bbe6c40a304c470e291b00930e89fb68d882a3adce93f1b0051dbe07d623ef9703e33c6aa7457b9e0d5b8628f0e8d9adb75a0800ec36e735e1bc6c390c652d9cedb5c1ca206641e3e68a2c0439dce947c8a852378a62df036cb6eefc5312d62b70e670c64f6d0b8f6cb7e1ea582b6561c5e5b1fab0d81ea0e8a1a1af3823a1920bc7c39f5a1b006c91d1a78d0ba3223e8ca0ed867f7506eb85d263f6a55451c863e8ee41cdd9cf58e4ce102b4eeba4fae473ef219a22ad7f10f8cc7b1b7e154c13191218d00acd370c3c0a06ec32d9b17e0e2f897e3e5563c2118cbf70d9b0edf2d77bb :=
      compact_sound _ 0x5329625c4de030a5e66b3545f7ee2f1e521b09cdb6b7aa1e82768751a234d95374ea1f7a9624f951eb18564ccaa165843e4c78b21375ed5e5e555d969f4f27d5c5ad3ccc7218160b583f8b5fd4111af6b3c8c18e30752f781bce8c455a30be5f1a43677d7652401d8d44fb06a7d5bd7998ce8359ad88de11005e591a99393de0a1a307c149e67b695ba6358d47660074276026e6563eadc52bfbed4f5fc621171797607ce28b4db2358dbb24b8e606f0045a3b84ad6dea5ac94dfe40613039d715bae987451e3cf23f9e48997456a40c35305bb90be353655a3b32c56289b247c573d0e479e1fd757e9553c64fded4832a8b1acb73f073491fca07343e739724785d1b01f8dac298bd78a9064ddf4fd7ee144af3b37659f38f5f935deaff0ce8ef4749d6eeefd11d927c5619faf92f312337618a2b655bfc11cede7585999e734ef92f0382ebd104f98e998743570701735d2aaac1eb9022a8ce3d4093048f12b9a0424c787cc60ddd611d28f5c324866614e1a359a05bcaed4d6c1e171140a1e28e2053b8dd6305be71cc9b96bbc3a9dfe95e
        0xd3d27181d6a48441c9f2563739d93e10d45fd4434a6932d451db124860591ad44fa612e1ac7b0115f7af25524600953b54d0de85a1dd5df1e41af50191e3347a415c1e71a03014dd9f8b4c0debcd7d5ae0457f1d2521b1dbdbc99a49376e1293ccdb12ab402389797f1aad6ef546d893bc1c775c538a417eeea092e0358a0fe96d756894abc6445d99e2067bccf2ab6da7e6664e4127f1d4a733531801c8e6a3db6a3c803f7309229fc17f6eb13db3899fa62e23a65a4cfe006162b4d35f2e2038e36f63bd2c64ee71e33c3096f6b48c671713fc6ddd8f2d505ee76828dd93cdd790e53b9355522e3d29b04410d8f648a4a72cdc3c3893a4fd92599669ecebe210fbe1d6cb0351ccd58e244411f3a7bc8a001ec7fe8ae74b62a0cfc9a8e1c72f2097b2cbb950e5f07ae67de6de2b5e8986dcc2ddf5f205db4ee6c42e487b371ce11634b4b80a3b761e28da0e7c91f0ef1f0a876e7799d42d6f9246f13c041b5003c2e5193ab6681649150fff9aac8892b11a08e3abf8f876dfff592a1957e7e9dca2b6d38012819b8455b1988784df1f648a5
        0x4c7ea0cd20796afa321bc7ce5d62ca6ead80b43701479e115497ab7d16d73c49a77522954ed35cd43205bbcf56408e33a99ee3f70bc75e0b7a7728c5fd1a0be5d3de8d3881a49dd614df3c974f7a6770ea5068f3790d8651151e387ac8e9667b4ed86525370e87430c76655f67c5812079d59670f062db5088031c231f96bc86bfd701fcb445c1c0b52c4e5a517aa340b2d631e60809a4e242c3f4f90454ec0ccb235b8967693de73e171701309165d629fb161a9f2265df026a7a724e9df97d4e014eb669e70986c57ad23e3c3812e0e6724de2b89a08def0a94efaa5dc1b1a95c48e5e7ade7e6ad81a056b9e3e882e038f7caf987516daa464d02e76ebe38209792364b6055af4e8e48964c2bc8c1093a182e15d0c94f5f69d394dcf0895e9af7ec54acf24ce4408a5e6fdc1f449a102d2b020d120f5cfbbb8e9d6eec2cfd2324637ffa06500990d33711d1ed9b2fe5d197ae848bffcc3e5e105faf5696143077d7d01058d8298041d88acd330fbe5cad265bb2c67779d60822aa717133b6151319c114895042e3090abad83aceb10437d94
        _ cert977_2 (by decide +kernel)

  have cert977_0 : Nat.Prime 0x9fbe2e9c46196eb1db5572458b5e23f51ebff5611794a3225743f0f0f305d64f552df6f397f46e1507ec8b5dd9759109e18b77400aedb00df6a8ea5a39895d8bd90060b9c85b9cf6c8ec1aebb14983f88488194a19f4575b293c6513ffb2e1bba82b34d3fb1ff736f0fc6ffe57577cb5a63cdd043ea3e460f974df32b59925ef0b9939c543bbb04b78692785cb12e78a4ad1cb229febb5d96ed3de1d40bcd71e02e6060ade45c2b53096babe4324050a28fd924ba16b595abd75fa0130cacf9c0e6902e04aeb9574f80af81dedb2adafd0375e2a296eafe5331b48bbb23d4e8ff61b64117e6d70871bd33de9256d19b66ceb1a77d25d897a2d77537561a3d85a7fdc3ec3433d2859b70e9d0ebea72473d93a8ed9034563331ff39a2d638e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38c77 :=
      compact_sound _ 0x2ff673d6ff0486bb83ff35488e46d055a1350e899817224b89d18372ad68d7abcca7daef118edfd209feded69a05c4e095b1a900b29df568d86c6cee197c0537a1b43bd9fe1ce1e73413ae976c3c631022910057074a303c60e228e31a835615efef5ed590568a7a78594926554a3515f9e46734f1b4e66ebb555b1749e84e10e07f18d574ba12b8345a908afa9fe044d3f141fa1a323de4d3645cf31775caecdbbfbceecb998ccd9710aa1398619dc65d0d1b85240c423f78a220458e0345f7812e6859587e84af4446d899725654757604467e241fa40c5d61cfc7aa391c70d95d5b6edc7e128b2896c06062c24d572d33855aff6db2d816e71c6ea318a37d85b9c4c9a0483daf31eee43c06f7a59a4ea164ca9a66670c67dd6b6dec57a4b5c03346b3f67208d3be87edd9c4326d57e3bd234328cea0c5a5b7a9b17e279bccc7e9025957c616237cc51304d458768a7c698bb9ffb739ebb7b6d7e5651e43c72fd33ea86f10c3e5e7d275f7b20785ba93dd397b6a0d985e787f188f312323f3a7512d98548f4637d10c536d39855eea1760ec87c151d1
        0x8548a5c0893d1cacdfe2d95923c5e649e4218225934aac1f238d99c97259cc640c6c33d392853bcfb0cc0bb2f0a5e6cc7f9a108c0de4f2773e09ef3981b00392e1e51d03938cb95640dca22548bbae86a91be39ac7c21292b079f29d5a362c3573825f0e2f7dba7905fd30d58ad796af6cab4f32170c2d4edc987b20c7a56c6c2e88e6efe9c19058f2121128e8e586689b6f01947ad4416906881bca113fdf927b2d1a7e22d6114e65e22620ee9aadd47c78d7432b7b5e9cd5872e18c70cdc20fe18d217fff5f9ef36aa602022fa54d07c4e32f008d4b001c329a93020f4342689d29ec1e525d067bb52f13b5da3305737fb1a2590f37e1a17c966069ecbf42e4f6966bdd206c330b405fe059f192cd2a4ade300108ada6b40e309af5ba4d41df0f5d000c94f878c2eb18cc777bbab271fce9927397f75b07ebf15cb7f3c2676a05fab600c5934835aa2ccba5aea2948573f07c34a97d3f439b4cfedce2d0d8042e12438bc5c8ade46d0e2ad06cd348833f7522577e04805ec9b5b14b924e8dd00fde8d44c3d9471a740a7a7c75ae5fc6dd046454149da
        0x77ebf1c4df91887bc75a99cfc6310a55aeee55a9f4aa61eac1a2277742ecfce0b897a1f480dafb31a07d67a0f22dac18d15d52d5c2d8872069ff1ef3a06a429ecd57d2bb7494780a118e8da6d8f7e173b1258e140bed026d0bdbf99803dc874565ba2f1b8516fb51b1ab18967edb96bd1fc6d71122fe755f497ca3b1567c247a183a6878b025c3c9d5c2b64ad9bb2aaa56373c42bfac48ff161bf2fe539f9ea526a92633c55fb4826a8e548c9d7ec0a25884f487d5ed2359d6b3eac3e05516e5166add7fc4185dc4e74c3dc5e9bb4205cf00c3d7870940b04c3c07d3232aa04d384c2ca25237c848707493deed24c1cfbe38949e81ce137cdf9ec930246e57b8da3bd2555c2a5837c78b03ef6b0e734f088568983e4fb13aa38b7b2adfba3641ad714578957fa5f996aa67f87cb9a235ba7d67c3fc3bbcc5fe1fc88db1dae3f4762f398a5dad370fe85f0bf3bd59c03e9a8c9099d1bb6e135fab69c8528c047566b4c4a0be24a4c0c506392610cbf9f1e7f64ba6af28752bc693d6c44a13e18a8096955aef3b02e3b858f8b8af6efcc4c398b8556ab653
        _ cert977_1 (by decide +kernel)
  change (OMA.S_oeis_a113890.prefixed 240 239).Prime ∧
    (OMA.S_oeis_a113890.prefixed 977 439).Prime
  constructor
  · have eq : OMA.S_oeis_a113890.prefixed 240 239 =
        0x854e6f257185e0c125fdf0f1da20ddd39a175f15117a4594e628a2e70e17b0aa59267696845beef47a4f4bbd24412ffa6125d64bebeece17f01b7a750a1dc0e877263340b05378e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38baf := by decide +kernel
    rw [eq]
    exact cert240_0
  · have eq : OMA.S_oeis_a113890.prefixed 977 439 =
        0x9fbe2e9c46196eb1db5572458b5e23f51ebff5611794a3225743f0f0f305d64f552df6f397f46e1507ec8b5dd9759109e18b77400aedb00df6a8ea5a39895d8bd90060b9c85b9cf6c8ec1aebb14983f88488194a19f4575b293c6513ffb2e1bba82b34d3fb1ff736f0fc6ffe57577cb5a63cdd043ea3e460f974df32b59925ef0b9939c543bbb04b78692785cb12e78a4ad1cb229febb5d96ed3de1d40bcd71e02e6060ade45c2b53096babe4324050a28fd924ba16b595abd75fa0130cacf9c0e6902e04aeb9574f80af81dedb2adafd0375e2a296eafe5331b48bbb23d4e8ff61b64117e6d70871bd33de9256d19b66ceb1a77d25d897a2d77537561a3d85a7fdc3ec3433d2859b70e9d0ebea72473d93a8ed9034563331ff39a2d638e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38c77 := by decide +kernel
    rw [eq]
    exact cert977_0

import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1

/-!
# Progression-free sets in a short interval remain progression-free modulo the modulus

Reduce the elements of the given set modulo `p`. This preserves cardinality because
the elements lie in `[1, N]` and `N < p`. If the image contained a progression of
nonzero difference, let `xᵢ` be the representative of its i-th term in `[1, N]`.
Then `xᵢ + xᵢ₊₂ ≡ 2xᵢ₊₁` modulo `p`. Both sides lie between zero and `2N < p`,
so they are equal as integers. Hence all consecutive gaps agree. The gap is
nonzero because the first two residues differ. If the gap is negative, read
the representatives in reverse. Either way this gives a positive-step
progression in the given set, a contradiction.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4_H2_R2_H2_R1.H1 := by
  classical
  intro k N p hk hp S hS hfree
  let : NeZero p := ⟨by omega⟩
  have bound {x : ℕ} (hx : x ∈ S) : x ≤ N := (Finset.mem_Icc.mp (hS hx)).2
  have castInj {x y : ℕ} (hx : x < p) (hy : y < p)
      (h : (x : ZMod p) = (y : ZMod p)) : x = y := by
    simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using
      congrArg ZMod.val h
  let E := S.image (fun x : ℕ => (x : ZMod p))
  refine ⟨E, Finset.card_image_of_injOn (fun x hx y hy h =>
    castInj (lt_of_le_of_lt (bound hx) (by omega)) (lt_of_le_of_lt (bound hy) (by omega)) h), ?_⟩
  rintro ⟨a, d, hd, hterms⟩
  let x (i : ℕ) := (a + (i : ZMod p) * d).val
  have hx (i : ℕ) (hi : i < k) : x i ∈ S := by
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hterms i hi)
    simpa only [x, ← heq, ZMod.val_natCast_of_lt (show y < p by have := bound hy; omega)] using hy
  have hcast (i : ℕ) : (x i : ZMod p) = a + (i : ZMod p) * d := ZMod.natCast_zmod_val _
  have hne : x 0 ≠ x 1 := by
    intro h
    have h0 := hcast 0
    have h1 := hcast 1
    rw [h] at h0
    exact hd (by linear_combination h0 - h1)
  have step (i : ℕ) (hi : i + 2 < k) : x (i + 2) + x i = x (i + 1) + x (i + 1) := by
    have h0 := bound (hx i (by omega))
    have h1 := bound (hx (i + 1) (by omega))
    have h2 := bound (hx (i + 2) hi)
    apply castInj (by omega) (by omega)
    push_cast
    simp only [hcast, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  let delta : ℤ := (x 1 : ℤ) - (x 0 : ℤ)
  have dif (i : ℕ) (hi : i + 1 < k) : (x (i + 1) : ℤ) = (x i : ℤ) + delta := by
    induction i with
    | zero => dsimp only [delta]; ring
    | succ i ih =>
      have hh : (x (i + 2) : ℤ) + x i = (x (i + 1) : ℤ) + x (i + 1) := by
        exact_mod_cast step i (by omega)
      have hrecur := ih (by omega)
      change (x (i + 2) : ℤ) = (x (i + 1) : ℤ) + delta
      linarith
  have formula (i : ℕ) (hi : i < k) : (x i : ℤ) = (x 0 : ℤ) + (i : ℤ) * delta := by
    induction i with
    | zero => simp
    | succ i ih => rw [dif i hi, ih (by omega)]; push_cast; ring
  apply hfree
  rcases lt_or_gt_of_ne hne with hup | hdown
  · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    have heq : x i = x 0 + i * (x 1 - x 0) := by
      exact_mod_cast (by push_cast [Nat.cast_sub hup.le]; exact formula i hi :
        (x i : ℤ) = ((x 0 + i * (x 1 - x 0) : ℕ) : ℤ))
    rw [← heq]
    exact hx i hi
  · refine ⟨x (k - 1), x 0 - x 1, by omega, fun i hi => ?_⟩
    have hidx : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by
      exact Nat.cast_sub (by omega)
    have heq : x (k - 1 - i) = x (k - 1) + i * (x 0 - x 1) := by
      apply Int.ofNat_inj.mp
      push_cast [Nat.cast_sub hdown.le]
      rw [formula (k - 1 - i) (by omega), formula (k - 1) (by omega), hidx]
      dsimp only [delta]
      ring
    rw [← heq]
    exact hx _ (by omega)

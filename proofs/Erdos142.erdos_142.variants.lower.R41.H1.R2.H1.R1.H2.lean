import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R41.H1.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H1.R2.H1.R1
-- Credit: @lnv-louis

/-! Powers of `log log N` are eventually below `log N`, uniformly in `q ≤ (log N)^4`. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2_H1_R1.H2 := by
  intro C hC k
  have hT : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc : (0 : ℝ) < 1 / (C * 6 ^ k) := by positivity
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := k)).bound hc
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h3 : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  filter_upwards [hT.eventually (h1.and (h2.and h3))] with N hN q hq
  obtain ⟨hb, hl, hx⟩ := hN
  set L := log (N : ℝ) with hLdef
  have hll : 0 ≤ log L := by linarith
  have key : 0 ≤ 2 + log (q : ℝ) ∧ 2 + log (q : ℝ) ≤ 6 * log L := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simp only [Nat.cast_zero, Real.log_zero]
      constructor <;> linarith
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
      have hlq : 0 ≤ log (q : ℝ) := Real.log_nonneg hq1
      have h4 : log (q : ℝ) ≤ log (L ^ 4) := Real.log_le_log (by linarith) hq
      rw [Real.log_pow] at h4
      push_cast at h4
      constructor <;> linarith
  have hpow : (2 + log (q : ℝ)) ^ k ≤ (6 * log L) ^ k := pow_le_pow_left₀ key.1 key.2 k
  simp only [id, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hll k), abs_of_pos hx] at hb
  calc C * (2 + log (q : ℝ)) ^ k ≤ C * (6 * log L) ^ k := by gcongr
    _ = C * 6 ^ k * log L ^ k := by rw [mul_pow]; ring
    _ ≤ C * 6 ^ k * (1 / (C * 6 ^ k) * L) := by gcongr
    _ = L := by field_simp

module
public import P.GaussianGeometryEstimates.Ultralimits.AdmConstMulLeft

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)

theorem lamStrictBound : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < S.lam i :=
  ((S.tendstoGtLam_2.mono_left R.hU).eventually_gt_atTop 0).mono fun _ h => by exact_mod_cast h

theorem tendstoGtLam_31 : Tendsto (fun i => (S.lam i : ℝ) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hJImpl := R.hJImpl.mono_left R.hU
  refine squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp hJImpl)
  · filter_upwards [hJImpl.eventually_gt_atTop 0] with i hi
    positivity
  · filter_upwards [R.hU S.lamLeExp, hJImpl.eventually_gt_atTop 0] with i hl hi
    rw [Function.comp_apply, div_le_iff₀ hi, ← Real.rpow_add_one hi.ne']
    exact hl.trans_eq (by norm_num)

variable {S} {ρ : ℕ → ℕ} {c : ℝ}

theorem tendstoGtLam_28 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ q, Tendsto (fun i => (ρ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 q) := by
  have hs : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) / S.lam i ∈ Set.Icc 0 c := by
    filter_upwards [h, lamStrictBound S] with i hi hl
    exact ⟨by positivity, (div_le_iff₀ hl).2 hi⟩
  obtain ⟨q, -, hq⟩ := isCompact_Icc.ultrafilter_le_nhds
    (R.U.map fun i => (ρ i : ℝ) / S.lam i) (le_principal_iff.2 (Filter.mem_map.2 hs))
  exact ⟨q, hq⟩

theorem tendstoGtLog_22 (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => Real.log (ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hJImpl := (R.hJImpl.mono_left R.hU).eventually_gt_atTop 0
  refine squeeze_zero' ?_ ?_ (by simpa using (tendstoGtLam_31 S).const_mul c)
  · filter_upwards [hJImpl] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · filter_upwards [h, hJImpl] with i hi hJi
    rw [mul_div_assoc']
    gcongr
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hi

theorem tendstoGtLam_16 (C : ℝ) (k H : ℕ) (h : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ c * S.lam i) :
    Tendsto (fun i => logInProof_7 C k (ρ i) H / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
  have hJImpl := R.hJImpl.mono_left R.hU
  obtain ⟨q, hq⟩ := tendstoGtLam_28 h
  have h₁ : Tendsto (fun i => Real.log (2 * H) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hJImpl).const_mul (Real.log (2 * H))
  have h₂ : Tendsto (fun i => Real.log (2 * k * ρ i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
    have h' : ∀ᶠ i in (R.U : Filter ℕ), ((2 * k * ρ i : ℕ) : ℝ) ≤ 2 * k * c * S.lam i :=
      h.mono fun i hi => by
        push_cast
        rw [mul_assoc _ c]
        gcongr
    simpa using tendstoGtLog_22 h'
  have lim := ((hq.pow 2).const_mul (C * k ^ 3)).mul h₁ |>.add (((hq.pow 2).const_mul (C * k ^ 2)).mul h₂)
  rw [mul_zero, mul_zero, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [lamStrictBound S, hJImpl.eventually_gt_atTop 0] with i hl hi
  unfold logInProof_7
  field_simp

theorem lamBound_12 (S : IndepCondition R) (a : ℝ≥0) :
    ∀ᶠ i in (R.U : Filter ℕ), ((⌈(a : ℝ) * S.lam i⌉₊ : ℕ) : ℝ) ≤ (a + 1) * S.lam i := by
  filter_upwards [(S.tendstoGtLam_2.mono_left R.hU).eventually_ge_atTop 1] with i hi
  have h₁ : (1 : ℝ) ≤ S.lam i := by exact_mod_cast hi
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  linarith

end ArithmeticProofFramework.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory

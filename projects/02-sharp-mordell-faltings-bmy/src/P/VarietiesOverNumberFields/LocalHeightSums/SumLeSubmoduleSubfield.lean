module
public import P.VarietiesOverNumberFields.LocalHeightSums.SupportLeFinrank

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

theorem sumLeSubmoduleSubfield (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (N N'' : ℕ+) (hXIdentity_3 submoduleSubfield_3 submoduleZMod_8 specInProof logDiscr mvPolynomialLam : Place F → ℝ)
    (T : Finset (Place F)) (m g : ℕ) (ε E₀ : ℝ) (hm : 0 < m) (hε : 1 / ((g : ℝ) + 1) ≤ ε)
    (hfK : submoduleZMod_8.support.Finite) (hfA : specInProof.support.Finite) (hK : ∀ w, |hXIdentity_3 w - submoduleZMod_8 w| ≤ Real.log (w.bound N))
    (hA : ∀ w, |submoduleSubfield_3 w - specInProof w| ≤ Real.log (w.bound N)) (hD : ∀ w ∈ T, logDiscr w ≤ mvPolynomialLam w + Real.log (w.bound N))
    (hB : (∑ᶠ w, submoduleZMod_8 w) + ∑ w ∈ T, (mvPolynomialLam w - w.logNorm) ≤ 1 / ((g : ℝ) + 1) * ∑ᶠ w, specInProof w + E₀)
    (finrankLog_3 : -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w, specInProof w) :
    (∑ᶠ w, hXIdentity_3 w) + ∑ w ∈ T, (logDiscr w - w.logNorm) ≤
      E₀ + ε * ∑ᶠ w, submoduleSubfield_3 w + 2 * finrank ℚ F * ((2 + ε) * Real.log (N : ℕ) + ε * Real.log (N'' : ℕ)) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  set L : ℝ := Real.log (N : ℕ) with hLdef
  set L'' : ℝ := Real.log (N'' : ℕ) with lLog
  set S : ℝ := ∑ᶠ w, specInProof w with hS
  have hL0Impl : 0 ≤ L := Real.log_natCast_nonneg _
  have hLEqLogNatCastNonneg : 0 ≤ L'' := Real.log_natCast_nonneg _
  have hd0Impl : 0 ≤ d := Nat.cast_nonneg _
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hKs := (supportLeFinrank hL N hXIdentity_3 submoduleZMod_8 hfK hK).2
  have hAs := (supportLeFinrank hL N submoduleSubfield_3 specInProof hfA hA).2
  rw [abs_le] at hKs hAs
  have hT : ∑ w ∈ T, (logDiscr w - w.logNorm) ≤ ∑ w ∈ T, (mvPolynomialLam w - w.logNorm) + 2 * d * L := by
    have h1 : ∑ w ∈ T, (logDiscr w - w.logNorm) ≤ ∑ w ∈ T, ((mvPolynomialLam w - w.logNorm) + Real.log (w.bound N)) :=
      Finset.sum_le_sum fun w hw => by linarith [hD w hw]
    rw [Finset.sum_add_distrib] at h1
    linarith [logLeFinrank_9 hL N T]
  have hAddIdentity_10 : 1 / ((g : ℝ) + 1) * S ≤ ε * S + 2 * ε * d * L'' := by
    rcases le_or_gt 0 S with h0 | h0
    · have : 0 ≤ 2 * ε * d * L'' := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hε h0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hmSImpl : (m : ℝ) * S ≤ S := by nlinarith
      have hneg : 1 / ((g : ℝ) + 1) * S < 0 := mul_neg_of_pos_of_neg (by positivity) h0
      have : -(2 * d * L'') ≤ S := le_trans finrankLog_3 hmSImpl
      nlinarith [mul_le_mul_of_nonneg_left this hε0.le]
  have hMulLeOne_6 : ε * S ≤ ε * ∑ᶠ w, submoduleSubfield_3 w + 2 * ε * d * L := by
    nlinarith [mul_le_mul_of_nonneg_left (show S ≤ ∑ᶠ w, submoduleSubfield_3 w + 2 * d * L by linarith) hε0.le]
  nlinarith

end Arithmetic.CompleteVarieties.ArithmeticCondition_9

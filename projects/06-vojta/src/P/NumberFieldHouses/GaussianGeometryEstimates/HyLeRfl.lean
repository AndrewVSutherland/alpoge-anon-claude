import P.NumberFieldHouses.GaussianGeometryEstimates.PrimesIntegralIdentityCondition
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MulLeLog

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubPrimesCondition
variable {A : SubmoduleMaskElimMaskData}

theorem convValuationCondition (good : SubValuationConditionCondition) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.SubGenBotBotMemCases (Y j) ∧ A.SubGenBotBotMemCases (Z j)) (i : ℤ) : InrInlCondition_3.ValuationCondition (convInProof r Y Z i) := by
  have hNeInProof : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold convInProof NumberFieldFinrankCondition_10.conv
  rw [← Finset.sup'_eq_sup hNeInProof]
  exact Finset.sup'_induction hNeInProof _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem hasSumGtScalarColumnImage (good : SubValuationConditionCondition) (cellInProof : PrimesScalarColumnImageCondition) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (xEqZero : A.RangeStepCondition y) (subringInProof_8 : A.RangeStepCondition z) (hy : StepLogCondition y δ R) (hz : StepLogCondition z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.scalarColumnImage ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((convValuationCondition good (fun _ => ⟨xEqZero.2 _, subringInProof_8.2 _⟩) i).fin.summableGtToReal
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [cellInProof A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end SubPrimesCondition

open SubPrimesCondition in
theorem hyLeRfl (good : SubValuationConditionCondition) (polynomialLeLog : SubPrimesCondition_2) (cellInProof : PrimesScalarColumnImageCondition) : SubPrimesCondition := by
  intro A y z δ R hδ hR xEqZero subringInProof_8 hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.stepEqTop_3 hδ le_rfl
  obtain ⟨hZImpl, hz'⟩ := hz.stepEqTop_3 hδ le_rfl
  obtain ⟨q, hq, hcountImpl⟩ := mulLeLog ((one_le_div hδ).2 hR)
  have hDistEqHcover := polynomialLeLog A hY hZImpl hq (hy'.trans hz'.symm) (fun _ => ⟨xEqZero.2 _, subringInProof_8.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have hMulLeMulOfNonnegLeftIdentity_25 := mul_le_mul_of_nonneg_left hDistEqHcover hδ.le
  simp only [(hasSumGtScalarColumnImage good cellInProof hδ xEqZero subringInProof_8 hy hz hw).tsum_eq, hy.stepEqIcc hδ hz]
  simp only [NumberFieldFinrankCondition_10.conv, mul_sub, mul_add] at hMulLeMulOfNonnegLeftIdentity_25
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory

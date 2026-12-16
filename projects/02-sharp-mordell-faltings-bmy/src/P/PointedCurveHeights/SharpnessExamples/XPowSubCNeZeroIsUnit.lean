import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace xPowSubCNeZeroIsUnit

theorem adjoinRootEqAlgebraMap {K : Type} [Field K] (n : ℕ) (f : K) (g : K[X]) (hdvd : g ∣ X ^ n - C f) :
    (AdjoinRoot.root g) ^ n = algebraMap K (AdjoinRoot g) f := by
  have h0 : aeval (AdjoinRoot.root g) (X ^ n - C f) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  simpa [sub_eq_zero] using h0

theorem finrankIdentity_3 {K : Type} [Field K] (n : ℕ) (f : K) (hn : 0 < n) (hf : UpdateCondition n f)
    (g : K[X]) (hg : Irreducible g) (hdvd : g ∣ X ^ n - C f) :
    finrank K (AdjoinRoot g) = n := by
  have := Fact.mk hg
  have hg0 : g ≠ 0 := hg.ne_zero
  have : FiniteDimensional K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have hle : finrank K (AdjoinRoot g) ≤ n := by
    rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim]
    have h := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hn f)
    rwa [natDegree_X_pow_sub_C] at h
  have hpos : 0 < finrank K (AdjoinRoot g) := Module.finrank_pos
  by_contra hNeInProof
  apply hf _ (Algebra.norm K (AdjoinRoot.root g)) hpos (lt_of_le_of_ne hle hNeInProof)
  rw [mul_comm 2 n, pow_mul, ← map_pow, adjoinRootEqAlgebraMap n f g hdvd, Algebra.norm_algebraMap]
  ring

end xPowSubCNeZeroIsUnit

theorem xPowSubCNeZeroIsUnit : UpdateConditionCondition := by
  intro K _ n f hn hf
  have hNeInProof : (X ^ n - C f : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hn f
  have hnuImpl : ¬ IsUnit (X ^ n - C f : K[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_sub_C] at h
    omega
  obtain ⟨g, hg, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnuImpl hNeInProof
  have := Fact.mk hg
  exact ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g,
    xPowSubCNeZeroIsUnit.adjoinRootEqAlgebraMap n f g hdvd, IntermediateField.adjoin_root_eq_top g,
    xPowSubCNeZeroIsUnit.finrankIdentity_3 n f hn hf g hg hdvd⟩

end Arithmetic.MilnorWood.SharpnessExamples

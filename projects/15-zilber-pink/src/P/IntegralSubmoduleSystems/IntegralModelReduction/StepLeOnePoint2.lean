module

public import P.IntegralSubmoduleSystems.IntegralModelReduction.OneBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem stepLeIoc {k : ℕ} (D : Data A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, relGrpOver_3 P (D.saturatedFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator 1 a + 2 * R * valuationIdentity P (D.saturatedFiltration.step a) (u : ZMod P) q := by
  by_cases ha : a ∈ Set.Ioc (-(D.sumR : ℝ)) D.sumR
  · rw [Set.indicator_of_mem ha]
    have h := sumLeValuationIdentity P (D.saturatedFiltration.deg a) u hq (2 * R)
    push_cast at h
    have hr := oneBound_46 (D.saturatedFiltration.step a)
    have hq2Impl : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have hordImpl := vAddIffValuation P (D.saturatedFiltration.deg a) (u : ZMod P) q
    have hsum : ∑ i : Fin q, relGrpOver_3 P (D.saturatedFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.sumR : ℝ)) with h1 | h1
      · rw [stepEqConst D h1]
        exact Finset.sum_eq_zero fun i _ => constEqZero_3 P _ _
      · have h2 : (D.sumR : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [stepEqConst_2 D h2]
        exact Finset.sum_eq_zero fun i _ => constEqZero_2 P _ _
    rw [hsum]
    positivity

theorem stepLeOnePoint {k : ℕ} (D : Data A.M k) (u : ℤ) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, relGrpOver_3 P (D.saturatedFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.sumR + 2 * R * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q) / q := by
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a => relGrpOver_3 P (D.saturatedFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) :=
    fun i => integrableGtStep_8 P D.saturatedFiltration _ _
  have hAlgebraicIndependentGt_2 : Integrable ((Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator 1 a :=
    hAlgebraicIndependentGt_2.const_mul _
  have hordImpl : Integrable fun a : ℝ => 2 * (R : ℝ) * valuationIdentity P (D.saturatedFiltration.step a) (u : ZMod P) q :=
    (integrableGtValuationIdentity P D.saturatedFiltration _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, relGrpOver_3 P (D.saturatedFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.sumR + 2 * R * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q := by
    rw [← integral_finset_sum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, relGrpOver_3 P (D.saturatedFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator 1 a +
            2 * R * valuationIdentity P (D.saturatedFiltration.step a) (u : ZMod P) q) :=
          integral_mono (integrable_finset_sum _ fun i _ => hint i) (hind.add hordImpl)
            fun a => stepLeIoc P D u hq R a
      _ = 4 * q ^ 2 * D.sumR + 2 * R * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q := by
          rw [integral_add hind hordImpl, integral_const_mul, integral_const_mul, integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.sumR := Nat.cast_nonneg _; linarith), ValuationLamCondition]
          ring
  have hNeInProof : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hNeInProof (f := fun i : Fin q =>
      ∫ a, relGrpOver_3 P (D.saturatedFiltration.step a) (u + (P : ℕ) * (i : ℕ)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.sumR + 2 * R * ValuationLamCondition P D.saturatedFiltration (u : ZMod P) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hq0Impl.ne']
      exact hsum)
  exact ⟨i, hi⟩

end ZeroFreeHalfPlane

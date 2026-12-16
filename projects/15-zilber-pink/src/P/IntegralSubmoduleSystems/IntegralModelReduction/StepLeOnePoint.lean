module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationLamCondition
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SumLeValuationIdentity
public import P.IntegralSubmoduleSystems.IntegralModelReduction.OneBound2
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ConstEqZero
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationIdentityEqZero
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ToFLeAlgebraMap
public import P.GaloisReductionEstimates.FiltrationReduction.MonotoneGt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem stepLeIoc {ι : O →+* AlgebraicClosureZMod P} {ValuationSubringOverCondition : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)} (Z : DepSubalgebraEndDegreeDepData B ι ValuationSubringOverCondition) {k : ℕ}
    (D : Data M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, B.relGrpOver_3 (D.saturatedFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator 1 a +
        2 * R * Z.valuationIdentity (D.saturatedFiltration.step a) ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  by_cases ha : a ∈ Set.Ioc (-(D.sumR : ℝ)) D.sumR
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.sumLeValuationIdentity Z (D.saturatedFiltration.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := oneBound_46 B.matrixIdentity_7 (D.saturatedFiltration.step a)
    have hq2Impl : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have hordImpl := Z.vAddIffValuation (D.saturatedFiltration.deg a) ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q
    have hsum : ∑ i : Fin q, B.relGrpOver_3 (D.saturatedFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.sumR : ℝ)) with h1 | h1
      · rw [stepEqConst D h1]
        exact Finset.sum_eq_zero fun i _ => B.constEqZero_3 _ _
      · have h2 : (D.sumR : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [stepEqConst_2 D h2]
        exact Finset.sum_eq_zero fun i _ => B.constEqZero_2 _ _
    rw [hsum]
    positivity

theorem stepLeOnePoint {ι : O →+* AlgebraicClosureZMod P} {ValuationSubringOverCondition : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)} (Z : DepSubalgebraEndDegreeDepData B ι ValuationSubringOverCondition) {k : ℕ}
    (D : Data M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.relGrpOver_3 (D.saturatedFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.sumR + 2 * R * Z.ValuationLamCondition D.saturatedFiltration ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q) / q := by
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a =>
      B.relGrpOver_3 (D.saturatedFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i => B.integrableGtStep_8 D.saturatedFiltration _ _
  have hAlgebraicIndependentGt_2 : Integrable ((Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator 1 a :=
    hAlgebraicIndependentGt_2.const_mul _
  have hordImpl : Integrable fun a : ℝ =>
      2 * (R : ℝ) * Z.valuationIdentity (D.saturatedFiltration.step a) ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q :=
    (Z.integrableGtValuationIdentity D.saturatedFiltration _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, B.relGrpOver_3 (D.saturatedFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.sumR + 2 * R * Z.ValuationLamCondition D.saturatedFiltration ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, B.relGrpOver_3 (D.saturatedFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.sumR : ℝ)) D.sumR).indicator 1 a +
            2 * R * Z.valuationIdentity (D.saturatedFiltration.step a) ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (hind.add hordImpl)
            fun a => B.stepLeIoc Z D u hq R a
      _ = 4 * q ^ 2 * D.sumR + 2 * R * Z.ValuationLamCondition D.saturatedFiltration ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q := by
          rw [integral_add hind hordImpl, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.sumR := Nat.cast_nonneg _; linarith),
            DepSubalgebraEndDegreeDepData.ValuationLamCondition]
          ring
  have hNeInProof : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hNeInProof (f := fun i : Fin q =>
      ∫ a, B.relGrpOver_3 (D.saturatedFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.sumR + 2 * R * Z.ValuationLamCondition D.saturatedFiltration ((ι u : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hq0Impl.ne']
      exact hsum)
  exact ⟨i, hi⟩

end PairCondition
end ZeroFreeHalfPlane.Field

module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.UltrafilterFlat
import P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ValueEqZero
import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Rename

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem FlatMassMoveMoveData.addIdentity_88 {F : Flat} (Z : FlatMassMoveMoveData F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    IsAdmissibleLocalCondition I E (integratedColumnRank Z.F) := by
  intro _ _ _ _ _ _ _ _ _ _
  exact ArithmeticProofFramework.addIdentity_88 Z.mass _ Z.F

theorem FlatMassMoveMoveData.massSumCongr {F : Flat} (Z : FlatMassMoveMoveData F) (I : Finset BinaryIndex) (E : Finset ℝ) :
    LocalWittVectorCondition I E (integratedColumnRank Z.F) := by
  intro ρ _ _ x β hx
  beta_reduce
  rw [diteEqLeftOfFintypeGt]
  refine (matrixEqSum_3 Z.mass (fun j => Z.F (x j)) β).trans ?_
  simp [DensLeOneAbsLeMaxAbsAbsTheory.valueEqZero_158 Z.normal (hx _).1 (hx _).2.1]

theorem exists_primeFunctionals_of_finite_tests (J : ColumnFunctional BinaryIndex)
    (h : ∀ (I : Finset BinaryIndex) (E : Finset ℝ) (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
      ∃ Δ : ℕ → ColumnFunctional BinaryIndex,
      (∀ ℓ ∈ P, MonoTriPrimeUltrafilterData I E (Δ ℓ) J ℓ ∧ IsAdmissibleLocalCondition I E (Δ ℓ) ∧ LocalWittVectorCondition I E (Δ ℓ)) ∧ IsAdmissibleLocalCondition_2 I E J P Δ) :
    ∃ Δ, PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration J Δ := by
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter (Finset BinaryIndex × Finset ℝ × Finset ℕ),
      ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a :=
    ⟨.of atTop, fun a₀ => Ultrafilter.of_le atTop (eventually_ge_atTop a₀)⟩
  choose Δ hΔ using fun a : Finset BinaryIndex × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, DensLeOneAbsLeMaxAbsAbsTheory.matrixGt_23 (U := U) (I := fun a => a.1)
    ⟨fun I₀ => (hU (I₀, ∅, ∅)).mono fun a ha => ha.1,
      fun E₀ hE => (hU (∅, E₀, ∅)).mono fun a ha e he => mem_filter.2 ⟨ha.2.1 he, hE e he⟩,
      fun a e he => (mem_filter.1 he).2⟩
    (fun ℓ hℓ => (hU (∅, ∅, {ℓ})).mono fun a ha => mem_filter.2 ⟨ha.2.2 (mem_singleton_self ℓ), hℓ⟩)
    (fun a => (hΔ a).1) fun a => (hΔ a).2⟩

end ArithmeticProofFramework.FlatRealization

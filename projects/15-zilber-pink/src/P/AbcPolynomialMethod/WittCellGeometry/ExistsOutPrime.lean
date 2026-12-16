module

public import P.AbcPolynomialMethod.WittCellGeometry.ClosedConditionDimCondition
import P.AbcPolynomialMethod.WittCellGeometry.MemLiftValues

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]

private theorem cardEqNcard (j s : B → ℕ) :
    Fintype.card (submoduleInProof_39 p j s) =
      {I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) | ∀ β, WittCoordinatePolynomials.mapDomainEqDegree p I β ≤ s β}.ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  rfl

private theorem cardPos_11 (j s : B → ℕ) : 0 < Fintype.card (submoduleInProof_39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WittCoordinatePolynomials.mapDomainEqDegree]⟩⟩

theorem existsOutPrime_2 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (w : SubReadSurjReadData M j c), Nonempty (LiftSubLiftInfCellData w s η) := by
  obtain ⟨s₀, castNonnegDivNonneg⟩ := ncardBound_4 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  refine ⟨Finset.univ.sup fun β => s₀ β + c * p ^ j β, fun M w => ?_⟩
  have ht : ∀ β, s₀ β + c * p ^ j β ≤ Finset.univ.sup fun β => s₀ β + c * p ^ j β :=
    fun β => Finset.le_sup (f := fun β => s₀ β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (submoduleInProof_39 p j s₀) := by exact_mod_cast cardPos_11 j s₀
  obtain ⟨C⟩ := algebraicNumbersEqConj w s₀
  obtain ⟨Z⟩ := ProbabilityTheoryRepMemTheory.tendstoDistinctRep C.𝕄 (Fintype.card (submoduleInProof_39 p j s₀) : ℝ≥0)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos_11 j s₀).ne'))
  obtain ⟨a, ha⟩ := ProbabilityTheoryRepMemTheory.existsRepIdentitySubmoduleIdentity C Z
  have hr : (((Fintype.card (submoduleInProof_39 p j s₀) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) =
      (Fintype.card (submoduleInProof_39 p j s₀) : ℝ)⁻¹ := by simp
  refine ⟨{
    N := Z.N
    a := a
    lift := Z.lift
    lift_inf := Z.infinitePlaceEqFinrank
    lift_top := Z.liftEqCastSucc
    hLiftBound := fun S => ?_
    logLePow := fun S => ?_
    liftBound := ha.liftBound ht
    liftLePow := ha.liftLePow ht
    move := ha.move }⟩
  · have := Z.depLeLift (ι := submoduleInProof_39 p j s₀) (NNReal.coe_nonneg _)
      (f := fun I => ⟨I.1, fun β => (I.2 β).trans (Nat.le_add_right _ _)⟩)
      (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (by rw [← e]; exact I'.2)) S
    refine le_of_eq_of_le ?_ this
    rw [hr, ← mul_assoc, inv_mul_cancel₀ pos.ne', one_mul]
  · have := Z.liftLeDep (NNReal.coe_nonneg _) S
    refine this.trans ?_
    rw [hr, ← mul_assoc, ← div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [div_le_iff₀ pos, cardEqNcard, cardEqNcard]
    exact castNonnegDivNonneg

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry

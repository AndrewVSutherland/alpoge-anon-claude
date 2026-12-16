import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace SubmoduleLocCondition

private theorem submoduleGtMul {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → submoduleInProof_16) (p : ℝ) :
    subalgebraMvPolynomial (submoduleInProof_21 1 (Z ∘ Prod.map f id)) (eNNRealIdentity (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, submoduleInProof_21 1 (Z ∘ Prod.map f id) x ω ≠ eNNRealIdentity (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [submoduleInProof_21, eNNRealIdentity, ResidueGeometry.setoidIff_2.mpr (one_mem _)]
    rfl
  simp only [subalgebraMvPolynomial, Nat.cast_zero, zero_mul]
  exact (ResidueGeometry.ExportDependsOnTheory.valueEqZero_26 h).le

end SubmoduleLocCondition

theorem hzeroHrows : DepConditionCondition_27 := by
  intro finishInProof finishInProof_4 liouvilleInProof_2 liouvilleInProof_6 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hZImpl hf hint hab
    hzeroImpl hrep
  have hrows := (liouvilleInProof_6 K).1 σ
  have hsub : K.subsemiringMvPolynomial Z (K.mvPolynomialIffEval σ ∘ f) b y e i c := by
    have h := (liouvilleInProof_2 K hK (Z ∘ Prod.map f id) (K.mvPolynomialIffEval τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.mvPolynomialIffEval σ ∘ f) 1 b y e i 0 c (fun _ => hZImpl _) (SubmoduleLocCondition.submoduleGtMul f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (finishInProof K.S).mono hsub.2 le_rfl fun P hP hunitInProof_4 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((finishInProof_4 K.S P (K.mvPolynomialIffEval σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hzeroImpl).2]
  exact hunitInProof_4.2 E hE

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (depInProof_3 eNNRealIdentity)
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

private theorem arithmeticAllDegreesForm_14 {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) : subalgebraMvPolynomial Z Z 0 := by
  simp [subalgebraMvPolynomial, ResidueGeometry.eventProbability]

private theorem locInProof_34 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → submoduleInProof_16)
    (hZImpl : ∀ α, ResidueGeometry.Loc (Z α)) (β : τ) : ResidueGeometry.Loc (eNNRealIdentity φ Z β) :=
  (ResidueGeometry.Loc.productSubmodules hZImpl).comp fun v => φ v β

theorem varArithmeticHComp : HeightTransferCondition_6 := by
  intro X _ _ _ σ _ Z pt hZImpl
  obtain ⟨-, -, -, -, hzInProof_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCondition_216, dvdTrans_2,
    -, -, -, -, -⟩ := E.RuleSystemTransfer.varArithmetic.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact arithmeticAllDegreesForm_14 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : subalgebraMvPolynomial (submoduleInProof_21 g (submoduleInProof_21 g' Z)) (submoduleInProof_21 g (eNNRealIdentity φ' Z)) p' :=
        hHComp_2 _ _ _ g (fun α => (hZImpl α).locInProof g') (locInProof_34 φ' Z hZImpl) hg'
      have h2 : subalgebraMvPolynomial (eNNRealIdentity φ' (submoduleInProof_21 g Z)) (eNNRealIdentity φ' (eNNRealIdentity φ Z)) p :=
        hzInProof_2 (submoduleInProof_21 g Z) (eNNRealIdentity φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact dvdTrans_2 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [_root_.dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ pt' ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + (dist (g • pt) pt + dist pt pt') :=
          (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist pt' pt + (dist (g • pt) pt + dist pt pt') := by rw [_root_.dist_smul]
      _ ≤ δ + 2 * dist pt pt' := by rw [dist_comm pt' pt]; linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

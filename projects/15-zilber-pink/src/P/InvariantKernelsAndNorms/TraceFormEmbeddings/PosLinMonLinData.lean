import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.AevalEqPolynomial
import P.PureShimuraBounds.ZariskiClosureBounds.DenPosTransposeAdd
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.W.OfNatLeRelIndexTheory
open Matrix PureShimura PureShimura.L PureShimura.FixedLocusForms.subInProof_13 Submodule PureShimuraBounds.SizeBounds
open PureShimura.W (TrdegOverCondition_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition)
abbrev PosLinMonLinData (D H : Dt) (t : FlipCondition D.n ℚ) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) : EncArrTopEncData := (subringInProof_5 D).depGt ((subringInProof_5 t).depGt ((subringInProof_5 H).depGt (subringInProof_5 φ)))
variable [Sc] {D H : Dt} {t : FlipCondition D.n ℚ} {φ ψ} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℚ}
theorem numMemSpan (Y : MulNeZeroMapMulCondition D H t φ ψ z q) (tt : t * t = 1) (s₀ : IsStarProjectionCondition D) : (RelativeInequalityAt (PosLinMonLinData D H t φ) (subringInProof_5 q) 1 ∧ RelativeInequalityAt (PosLinMonLinData D H t φ) (subringInProof_5 q⁻¹) 1) ∧
    (matrixInProof_7 (PosLinMonLinData D H t φ) 2 subringInProof_5 fun M : ℕ => DenMatrixCondition M φ) ∧ (matrixInProof_7 (PosLinMonLinData D H t φ) 7 subringInProof_5 fun R : ℕ => z ∈ span ℝ (FixedLocusForms.subInProof_13.ZsImpl D t R)) ∧
    ∀ u, u = t ∨ u = φ * ψ → (∀ ω ∈ TrdegOverCondition_2 D, ω * u = u * ω) → matrixInProof_7 (PosLinMonLinData D H t φ) 12 subringInProof_5 fun c : ℕ => ∀ D' ι N X, PrimeMatrixCondition D D' ι N X →
      ∃ t', t' * ι = ι * u ∧ (∀ ω ∈ TrdegOverCondition_2 D', ω * t' = t' * ω) ∧ DenMatrixCondition ((N + 2) ^ c) t' := by
  have k := fun R (s : (PosLinMonLinData D H t φ).p R) => idealMvPowerSeries.numMemSpan (submoduleIff_6.1 s.1).1 K.ForAllDataInProof.denIsIntegral K.ForAllDataInProof.intermediateFieldSubalgebraGt_2 Y tt (submoduleIff_6.1 s.1).2.1 (submoduleIff_6.1 s.2.2.1).2.1
    (subringIffSubalgebra.1 s.2.1) (subringIffSubalgebra.1 s.2.2.2)
  refine ⟨⟨⟨fun R s => ⟨(k R s).1.2.1.trans (SizeBounds.powBoundInProof_5 1 R), (k R s).1.2.2.1.trans (SizeBounds.powBoundInProof_5 1 R)⟩⟩, 
    ⟨fun R s => (subringInProof_5 q⁻¹).mono (denLeNum (AckLeAckLtAckRightTheory.subringFderivIdentity (k R s).1.1)) (SizeBounds.powBoundInProof_5 1 R)⟩⟩,
    .subringLinearMap (cardIdentityEqSingle φ) fun R s => ⟨_, SizeBounds.powBoundInProof_5 2 R, (k R s).2.2.1.2.1⟩, .subringLinearMap Y.logDetEqMax fun R s => ⟨_, SizeBounds.powBoundInProof_5 7 R, (k R s).2.2.2⟩,
    fun u e c => .subringLinearMap (FixedLocusForms.Bc.ext s₀ c) fun R s => (idealMvPowerSeries.baseCondition (submoduleIff_6.1 s.1).1 s₀ (submoduleIff_6.1 s.1).2.1 c ?_).imp fun _ h => ⟨h.1.trans (SizeBounds.powBoundInProof_5 12 R), h.2⟩⟩
  rcases e with rfl | rfl
  exacts [(k R s).2.2.1.1, (k R s).2.2.1.2.2]
end PureShimuraBounds.W.OfNatLeRelIndexTheory

import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.GrpOver
import P.EffectiveAbelianVarieties.EtaleCoordinates.QuotientAddGroupRightInverseSurjInv

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace ThetaConstants.repEqZero

variable {K F M M' : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ EncArrTopEncData A e}
  {j' : V (Fin g') →+ EncArrTopEncData B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {π' : ZmultiplesCarrier (Fin g') →+ AllData.MatrixMvPolynomialMatrixZeroLocus B}

theorem KerIsOfFinAddOrderRangeKerData.vanishingIdealIff (h : KerIsOfFinAddOrderRangeKerData A X π) (h' : KerIsOfFinAddOrderRangeKerData B Y π') {ψ : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin g')}
    (l : MatrixCondition_7 X.Ω Y.Ω ψ) (k : ∀ a, π a = 0 → π' (ψ a) = 0) :
    ∃ φ : AllData.MatrixMvPolynomialMatrixZeroLocus A →+ AllData.MatrixMvPolynomialMatrixZeroLocus B, CommuteSubmoduleCompletionData φ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, t, p⟩ := h.analyticAtGtPolynomial
  obtain ⟨j', t', p'⟩ := h'.analyticAtGtPolynomial
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := t.sg.algebraMapEqAeval
  obtain ⟨P', hP'⟩ := t'.sg.algebraMapEqAeval
  have e1 : ∀ a, P'.symm (N *ᵥ P (existsEncArr a)) = existsEncArr (ψ a) := fun a => by
    rw [hP, ← hN, ← hP', P'.symm_apply_apply]
  obtain ⟨f, hf⟩ : ∃ f : EncArrTopEncData A e →+ EncArrTopEncData B e, ∀ a, f (j a) = j' (P'.symm (N *ᵥ P a)) :=
    ⟨_, j.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv t.gEqInl)
      ⟨j'.comp (P'.symm.toLinearEquiv.toAddMonoidHom.comp (N.mulVecLin.toAddMonoidHom.comp
        P.toLinearEquiv.toAddMonoidHom)), fun a ha => by
          obtain ⟨b, rfl⟩ := xIdentity_17 one_ne_zero (x := a) (by simpa using t.ker.1 ha)
          refine (congrArg j' (e1 b)).trans ?_
          rw [← p', k b (injectiveInProof_3 A e rfl (((p b).trans ha).trans (map_zero _).symm)), map_zero]⟩⟩
  obtain ⟨φ, a, b⟩ := isAlgebraicAdjoin_2 f fun σ s => t.comapAlgebraMap_2 t' Y.minpolyIdentity (N := N) (fun a a' q => by
    rw [hf, hP, ← q, ← hP', P'.symm_apply_apply]) s
  exact ⟨φ, a, fun x => injectiveInProof_3 B e rfl (by rw [b, p, hf, e1, p'])⟩

end ThetaConstants.repEqZero

end

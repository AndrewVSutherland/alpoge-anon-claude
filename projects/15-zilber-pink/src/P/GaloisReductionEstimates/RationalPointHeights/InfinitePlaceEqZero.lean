module
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.GaloisReductionEstimates.LiftingModels.Height
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem haveIIsDense_2 {p : h.W.M.F} (hp : IsRenamingInvariant p) (I : Finset MixedAlphabetIndex) : (FamElimInrDepNilData.cardLeMul I).subalgebraMvPolynomial h.W p := by
  haveI := h.isDense
  have h0 : RenamingDisjointCondition (∅ : Finset MixedAlphabetIndex) p := fun g _ _ _ => hp g
  have := h0.existsMvPolynomialAeval (W := h.W) (Finset.disjoint_empty_right I)
  simpa [FamElimInrDepNilData.subalgebraMvPolynomial, FamElimInrDepNilData.cardLeMul] using this

theorem haveIIsDense {I J : Finset MixedAlphabetIndex} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : RenamingDisjointCondition J u) :
    (FamElimInrDepNilData.cardLeMul I).subalgebraMvPolynomial h.W u := by
  haveI := h.isDense
  have := hu.existsMvPolynomialAeval (W := h.W) hIJ
  simpa [FamElimInrDepNilData.subalgebraMvPolynomial, FamElimInrDepNilData.cardLeMul] using this

theorem subringInProof_244 {I : Finset MixedAlphabetIndex} {u : h.W.M.F} (hu : RenamingDisjointCondition I u) : (FamElimInrDepNilData.cardLeMul I).subringInProof_3 u := by
  simpa [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.cardLeMul] using hu

theorem matrixConditionSubring (I : Finset MixedAlphabetIndex) :
    SmulBoxSpanDisjointUnionRightData {y : h.W.M.F | IsPolarToInvariants y ∧ (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y} := by
  have hc := (subringIsClosed (X := h.W.M.F) (FamElimInrDepNilData.cardLeMul I)).1
  obtain ⟨_, hb, hs⟩ := h.isClosedMatrixCondition
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem isClosedSmul : SmulBoxMatrixInfixlData {y : h.W.M.F | IsRenamingInvariant y} := by
  have hc := (isClosedInProof_2 (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [matrixIdentity, (h.matrixIdentity_144 z hz x y).1, matrixIdentity x z, matrixIdentity y z]

theorem matrixIdentity_827 {I : Finset MixedAlphabetIndex} {x : h.W.M.F} (hx : RenamingDisjointCondition I x) :
    h.matrixInProof_12 x ∈ {y : h.W.M.F | IsPolarToInvariants y ∧ (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y} ∧ IsRenamingInvariant (polynomialIff x) ∧ x = h.matrixInProof_12 x ⊞₂ polynomialIff x :=
  ⟨⟨(h.matrixConditionEqMatrix x).1, h.subringInProof_244 ((h.matrixSubmoduleMatrix x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.polynomialIffIdentity_3 x x 0 1).1, (h.matrixConditionEqMatrix x).2.1⟩

theorem infinitePlaceEqZero (I J : Finset MixedAlphabetIndex) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : RenamingDisjointCondition I x)
    (hx' : RenamingDisjointCondition I x') (hu : RenamingDisjointCondition J u) (hu' : RenamingDisjointCondition J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ conePairing x u = conePairing (polynomialIff x) (polynomialIff u) ∧
      conePairing (x ⊞₂ u) (x' ⊞₂ u') = conePairing x x' + conePairing u u' + conePairing (polynomialIff x) (polynomialIff u') + conePairing (polynomialIff x') (polynomialIff u) := by
  haveI := h.isDense
  have hJI : Disjoint J I := hIJ.symm
  set iccEval_2 := {y : h.W.M.F | IsPolarToInvariants y ∧ (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y}
  set hMulNonnegIdentity_4 := {y : h.W.M.F | IsPolarToInvariants y ∧ (FamElimInrDepNilData.cardLeMul J).subringInProof_3 y}
  have spanBoundSubmodule : SmulBoxSpanDisjointUnionRightData iccEval_2 := h.matrixConditionSubring I
  have subringInProof_20 : SmulBoxSpanDisjointUnionRightData hMulNonnegIdentity_4 := h.matrixConditionSubring J
  have memOfValuationLeOne_2 : ∀ y ∈ iccEval_2, IsPolarToInvariants y ∧ (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y := fun y hy => hy
  have boundRangeBound : ∀ y ∈ hMulNonnegIdentity_4, IsPolarToInvariants y ∧ (FamElimInrDepNilData.cardLeMul J).subringInProof_3 y := fun y hy => hy
  obtain ⟨hMatrixIdentity_248, hMatrixIdentity_247, ex⟩ := h.matrixIdentity_827 hx
  obtain ⟨hExMatrixIdentity_2, hExMatrixIdentity, ex'⟩ := h.matrixIdentity_827 hx'
  obtain ⟨hMatrixIdentity_245, hMatrixIdentity_242, euImpl⟩ := h.matrixIdentity_827 hu
  obtain ⟨hMatrixIdentityHu, hMatrixIdentityHu_2, hHyIdentity⟩ := h.matrixIdentity_827 hu'
  set submatrixInProof := h.matrixInProof_12 x
  set matrixInProof_995 := h.matrixInProof_12 x'
  set powIdentity_6 := h.matrixInProof_12 u
  set maInProof := h.matrixInProof_12 u'
  set pxImpl := polynomialIff x
  set hUnitsIdentity_3 := polynomialIff x'
  set pu := polynomialIff u
  set pu' := polynomialIff u'
  have hSubringEqSubtype := fun {p : h.W.M.F} (hp : IsRenamingInvariant p) => h.haveIIsDense_2 hp I
  have resInProof_5 := fun {p : h.W.M.F} (hp : IsRenamingInvariant p) => h.haveIIsDense_2 hp J
  have hIsClosedIdentity_2 := (isClosedInProof_5 (W := h.W) (FamElimInrDepNilData.cardLeMul I).I).1
  have hIsClosedIdentity_3 := (isClosedInProof_5 (W := h.W) (FamElimInrDepNilData.cardLeMul J).I).1
  have hPuInProof_3 : ∀ y y' : h.W.M.F, (FamElimInrDepNilData.cardLeMul I).subalgebraMvPolynomial h.W y → (FamElimInrDepNilData.cardLeMul I).subalgebraMvPolynomial h.W y' →
      (FamElimInrDepNilData.cardLeMul I).subalgebraMvPolynomial h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [FamElimInrDepNilData.subalgebraMvPolynomial, FamElimInrDepNilData.cardLeMul, inv_one, one_smul] at hy hy' ⊢
    exact hIsClosedIdentity_2.box y hy y' hy'
  have hPuInProof : ∀ y y' : h.W.M.F, (FamElimInrDepNilData.cardLeMul J).subalgebraMvPolynomial h.W y → (FamElimInrDepNilData.cardLeMul J).subalgebraMvPolynomial h.W y' →
      (FamElimInrDepNilData.cardLeMul J).subalgebraMvPolynomial h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [FamElimInrDepNilData.subalgebraMvPolynomial, FamElimInrDepNilData.cardLeMul, inv_one, one_smul] at hy hy' ⊢
    exact hIsClosedIdentity_3.box y hy y' hy'
  have hIntegralClosureEqAddMem := h.haveIIsDense hIJ hu
  have hHuIdentity_3 := h.haveIIsDense hIJ hu'
  have F := h.isClosedSmul
  have hPuInProof_2 : ∀ a b : h.W.M.F, IsRenamingInvariant a → IsRenamingInvariant b → IsRenamingInvariant (a ⊞₂ b) := fun a b ha hb =>
    (isClosedInProof_2 (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = submatrixInProof ⊞₂ (pxImpl ⊞₂ u) := by
    rw [(distIdentity_21 hMatrixIdentity_248.1 hMatrixIdentity_248.2 (hSubringEqSubtype hMatrixIdentity_247) hIntegralClosureEqAddMem).2, ← ex]
  have A2 : x' ⊞₂ u' = matrixInProof_995 ⊞₂ (hUnitsIdentity_3 ⊞₂ u') := by
    rw [(distIdentity_21 hExMatrixIdentity_2.1 hExMatrixIdentity_2.2 (hSubringEqSubtype hExMatrixIdentity) hHuIdentity_3).2, ← ex']
  have B := distIdentity_23 spanBoundSubmodule memOfValuationLeOne_2 hMatrixIdentity_248 hExMatrixIdentity_2 (hPuInProof_3 _ _ (hSubringEqSubtype hMatrixIdentity_247) hIntegralClosureEqAddMem) (hPuInProof_3 _ _ (hSubringEqSubtype hExMatrixIdentity) hHuIdentity_3)
  rw [← A1, ← A2] at B
  have C := distIdentity_23 spanBoundSubmodule memOfValuationLeOne_2 hMatrixIdentity_248 hExMatrixIdentity_2 (hSubringEqSubtype hMatrixIdentity_247) (hSubringEqSubtype hExMatrixIdentity)
  rw [← ex, ← ex'] at C
  have D1 : pxImpl ⊞₂ u = powIdentity_6 ⊞₂ (pu ⊞₂ pxImpl) := by
    rw [(distIdentity_21 hMatrixIdentity_245.1 hMatrixIdentity_245.2 (resInProof_5 hMatrixIdentity_242) (resInProof_5 hMatrixIdentity_247)).2, ← euImpl, boxMidIdentityEq]
  have D2 : hUnitsIdentity_3 ⊞₂ u' = maInProof ⊞₂ (pu' ⊞₂ hUnitsIdentity_3) := by
    rw [(distIdentity_21 hMatrixIdentityHu.1 hMatrixIdentityHu.2 (resInProof_5 hMatrixIdentityHu_2) (resInProof_5 hExMatrixIdentity)).2, ← hHyIdentity, boxMidIdentityEq]
  have D := distIdentity_23 subringInProof_20 boundRangeBound hMatrixIdentity_245 hMatrixIdentityHu (resInProof_5 (hPuInProof_2 _ _ hMatrixIdentity_242 hMatrixIdentity_247)) (resInProof_5 (hPuInProof_2 _ _ hMatrixIdentityHu_2 hExMatrixIdentity))
  rw [← D1, ← D2] at D
  have E := distIdentity_23 subringInProof_20 boundRangeBound hMatrixIdentity_245 hMatrixIdentityHu (resInProof_5 hMatrixIdentity_242) (resInProof_5 hMatrixIdentityHu_2)
  rw [← euImpl, ← hHyIdentity] at E
  have hMatrixIdentity_69 : conePairing (pu ⊞₂ pxImpl) (pu' ⊞₂ hUnitsIdentity_3) = conePairing pu pu' + conePairing pu hUnitsIdentity_3 + (conePairing pxImpl pu' + conePairing pxImpl hUnitsIdentity_3) := by
    rw [F.add _ hMatrixIdentityHu_2 _ hExMatrixIdentity _ (hPuInProof_2 _ _ hMatrixIdentity_242 hMatrixIdentity_247), matrixIdentity (pu ⊞₂ pxImpl) pu', matrixIdentity (pu ⊞₂ pxImpl) hUnitsIdentity_3,
      F.add _ hMatrixIdentity_242 _ hMatrixIdentity_247 _ hMatrixIdentityHu_2, F.add _ hMatrixIdentity_242 _ hMatrixIdentity_247 _ hExMatrixIdentity, matrixIdentity pu' pu, matrixIdentity pu' pxImpl,
      matrixIdentity hUnitsIdentity_3 pu, matrixIdentity hUnitsIdentity_3 pxImpl]
    ring
  have hPuIdentity : (pu ⊞₂ pxImpl) ⊞₂ (pu' ⊞₂ hUnitsIdentity_3) = (pu ⊞₂ pu') ⊞₂ (pxImpl ⊞₂ hUnitsIdentity_3) := by
    rw [SmulBoxMatrixInfixlData.elimInProof F hMatrixIdentity_242 hMatrixIdentity_247 (hPuInProof_2 _ _ hMatrixIdentityHu_2 hExMatrixIdentity), ← SmulBoxMatrixInfixlData.elimInProof F hMatrixIdentity_247 hMatrixIdentityHu_2 hExMatrixIdentity,
      boxMidIdentityEq pxImpl pu', SmulBoxMatrixInfixlData.elimInProof F hMatrixIdentityHu_2 hMatrixIdentity_247 hExMatrixIdentity, ← SmulBoxMatrixInfixlData.elimInProof F hMatrixIdentity_242 hMatrixIdentityHu_2 (hPuInProof_2 _ _ hMatrixIdentity_247 hExMatrixIdentity)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have hBoxIdentity_9 := spanBoundSubmodule.box _ hMatrixIdentity_248 _ hExMatrixIdentity_2
    have hSubringIdentity_26 := subringInProof_20.box _ hMatrixIdentity_245 _ hMatrixIdentityHu
    rw [B.2.2, C.2.2, (distIdentity_21 hBoxIdentity_9.1 hBoxIdentity_9.2 (hSubringEqSubtype (hPuInProof_2 _ _ hMatrixIdentity_247 hExMatrixIdentity))
        (hPuInProof_3 _ _ hIntegralClosureEqAddMem hHuIdentity_3)).2.symm]
    congr 1
    rw [D.2.2, hPuIdentity, boxMidIdentityEq (pxImpl ⊞₂ hUnitsIdentity_3), E.2.2,
      (distIdentity_21 hSubringIdentity_26.1 hSubringIdentity_26.2 (resInProof_5 (hPuInProof_2 _ _ hMatrixIdentity_242 hMatrixIdentityHu_2)) (resInProof_5 (hPuInProof_2 _ _ hMatrixIdentity_247 hExMatrixIdentity))).2]
  ·
    have b1Impl := (distIdentity_23 spanBoundSubmodule memOfValuationLeOne_2 hMatrixIdentity_248 spanBoundSubmodule.zero (hSubringEqSubtype hMatrixIdentity_247) hIntegralClosureEqAddMem).2.1
    rw [← ex, xIdentity, matrixEqZero, zero_add] at b1Impl
    have b2Impl := (distIdentity_23 subringInProof_20 boundRangeBound hMatrixIdentity_245 subringInProof_20.zero (resInProof_5 hMatrixIdentity_242) (resInProof_5 hMatrixIdentity_247)).2.1
    rw [← euImpl, xIdentity, matrixEqZero, zero_add] at b2Impl
    rw [b1Impl, matrixIdentity pxImpl u, b2Impl, matrixIdentity pu pxImpl]
  ·
    rw [B.2.1, D.2.1, hMatrixIdentity_69, C.2.1, E.2.1, matrixIdentity hUnitsIdentity_3 pu]
    ring

end Ext

end ZeroFreeHalfPlane.Field

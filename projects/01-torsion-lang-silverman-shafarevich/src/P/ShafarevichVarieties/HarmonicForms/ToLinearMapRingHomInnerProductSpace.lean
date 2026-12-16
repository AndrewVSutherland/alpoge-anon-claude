import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion
import P.ShafarevichVarieties.HarmonicForms.LeibnizLieSmulLie

set_option autoImplicit false
noncomputable section
open Complex Polynomial
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
namespace B1Impl

def endInProof_17 (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S :=
  AlgHom.mk' ContinuousLinearMap.toLinearMapRingHom fun _ _ => rfl

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem mapSumMapSmulEq (n : ℕ) (T : S →L[ℂ] S) : mvPolynomialPolynomial_3 n (padicIntIffValuation T) = padicIntIffValuation (mvPolynomialPolynomial_3 n T) := by
  show mvPolynomialPolynomial_3 n (endInProof_17 S T) = endInProof_17 S (mvPolynomialPolynomial_3 n T)
  simp only [mvPolynomialPolynomial_3, degreeOfEqMinpoly, map_sum, map_smul, aeval_algHom_apply]
theorem aevalAlgHomApplyMapZero {n : ℕ} {T : S →L[ℂ] S} (h : AevalLagrangeCondition n T) : AevalLagrangeCondition n (padicIntIffValuation T) :=
  (aeval_algHom_apply (endInProof_17 S) T _).trans ((congrArg (endInProof_17 S) h).trans (map_zero _))
theorem submoduleInProof_523 {T X : S →L[ℂ] S} {c : ℂ} (h : submoduleInProof_3 T X c) : submoduleInProof_3 (padicIntIffValuation T) (padicIntIffValuation X) c := by
  have a : endInProof_17 S (T * X - X * T) = endInProof_17 S (c • X) := congrArg (endInProof_17 S) h
  rw [map_sub, map_mul, map_mul, map_smul] at a
  exact a
theorem mapSubMapMul {L Λ h : S →L[ℂ] S} (s : SubmoduleNilIsNilpotentPeriodData L Λ h) : SubmoduleNilIsNilpotentPeriodData (padicIntIffValuation L) (padicIntIffValuation Λ) (padicIntIffValuation h) := by
  have a := congrArg (endInProof_17 S) s.hMulEqH
  rw [map_sub, map_mul, map_mul] at a
  exact ⟨a, submoduleInProof_523 s.hL, submoduleInProof_523 s.hΛ, s.nil.map (endInProof_17 S)⟩
theorem addIdentity_1216 (P : NormedAddCommGroupInnerProductData S) : padicIntIffValuation P.T = padicIntIffValuation P.N + I • (padicIntIffValuation P.L - padicIntIffValuation P.Λ) := by
  show endInProof_17 S (P.N + I • (P.L - P.Λ)) = endInProof_17 S P.N + I • (endInProof_17 S P.L - endInProof_17 S P.Λ)
  rw [map_add, map_smul, map_sub]
theorem toLinearMapRingHomInProof {x x' y y' : S →L[ℂ] S} (a : InrInlCondition_2 (padicIntIffValuation x) (padicIntIffValuation x')) (b : InrInlCondition_2 (padicIntIffValuation y) (padicIntIffValuation y')) :
    InrInlCondition_2 (padicIntIffValuation (x + y)) (padicIntIffValuation (x' + y')) := fun u v => linearMapAddApply_2 a b u v
theorem toLinearMapRingHomInProof_2 {x x' y y' : S →L[ℂ] S} (a : InrInlCondition_2 (padicIntIffValuation x) (padicIntIffValuation x')) (b : InrInlCondition_2 (padicIntIffValuation y) (padicIntIffValuation y')) :
    InrInlCondition_2 (padicIntIffValuation (x * y)) (padicIntIffValuation (y' * x')) := fun u v => endMulApply a b u v

end B1Impl

open B1Impl in
theorem subsetAdjoinMatrixMap : ProjectiveVarietiesCondition_7 → CommuteSubmoduleCondition → GrpOverSubmoduleCondition := by
  intro A1 A2 S _ _ P h
  have subsetAdjoinInlMem : P.N ∈ P.vanishingIdealIff := Algebra.subset_adjoin (by simp)
  have matrixInProof_89 : P.L ∈ P.vanishingIdealIff := Algebra.subset_adjoin (by simp)
  have hSubsetAdjoinIdentity_3 : P.Λ ∈ P.vanishingIdealIff := Algebra.subset_adjoin (by simp)
  have addMembership : P.T ∈ P.vanishingIdealIff := add_mem subsetAdjoinInlMem (P.vanishingIdealIff.smul_mem (sub_mem matrixInProof_89 hSubsetAdjoinIdentity_3) I)
  have heightLeExp : P.h ∈ P.vanishingIdealIff := h.sl.hMulEqH ▸ sub_mem (mul_mem matrixInProof_89 hSubsetAdjoinIdentity_3) (mul_mem hSubsetAdjoinIdentity_3 matrixInProof_89)
  have tMembership : InrInlCondition_2 (padicIntIffValuation P.T) (padicIntIffValuation P.T) := by
    rw [addIdentity_1216]; exact conjINegSmul h.completionInProof_2 h.completionInProof
  obtain ⟨hMem_34, -, hAevalTowerC⟩ := ((A1 (S →L[ℂ] S) P.n P.T).2.1 (fun x x' => x ∈ P.vanishingIdealIff ∧ x' ∈ P.vanishingIdealIff ∧ InrInlCondition_2 (padicIntIffValuation x) (padicIntIffValuation x')) P.T
    ⟨one_mem _, one_mem _, fun _ _ => rfl⟩ ⟨addMembership, addMembership, tMembership⟩
    (fun x x' y y' a b => ⟨⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, toLinearMapRingHomInProof a.2.2 b.2.2⟩,
      ⟨mul_mem a.1 b.1, mul_mem b.2.1 a.2.1, toLinearMapRingHomInProof_2 a.2.2 b.2.2⟩⟩)
    fun c x x' a => ⟨P.vanishingIdealIff.smul_mem a.1 _, P.vanishingIdealIff.smul_mem a.2.1 _, fun u v => conjOfRealEnd c a.2.2 u v⟩).2
  have ssImpl : P.σ * P.σ = 1 := ((A1 (S →L[ℂ] S) P.n P.T).2.2.1 h.grImpl).2.2.2.2.1
  obtain ⟨E1Impl, -, E2, -⟩ := A1 (Module.End ℂ S) P.n (padicIntIffValuation P.T)
  obtain ⟨-, -, -, -, s, -, s2, s1, -⟩ := E2 (aevalAlgHomApplyMapZero h.grImpl)
  have s0 := fun X c => (E1Impl (padicIntIffValuation P.T) X c).2
  have hEquiv : mvPolynomialPolynomial_3 P.n (padicIntIffValuation P.T) = padicIntIffValuation P.σ := mapSumMapSmulEq _ _
  rw [hEquiv] at s s2 s1 s0
  have sl := mapSubMapMul h.sl
  obtain ⟨⟨r1, r2, addBound⟩, ⟨w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax, mvPolynomialEval⟩, zMod_4, hboundaryEq, hideal⟩ := rangeEqIdeal (c := P.supportEqUpdate) (p := P.endInProof_2) (q := P.grpOver) (d' := P.d')
    (p' := P.endInProof_11) (q' := P.endInProof_8) sl.hMulEqH sl.hΛ (h.commuteInProof_2.map (endInProof_17 S)) (h.commuteInProof_12.map (endInProof_17 S)) h.sq h.subInProof_13 h.hd rfl h.argInProof_2 rfl rfl (addIdentity_1216 P)
    rfl rfl rfl (fun Z c w => A2 _ _ _ _ Z 2 sl c (w.trans (congrArg (fun t : ℂ => t • Z) (by norm_num)))) s s0
    (fun X w => (s1 X w).2.2) (fun X w => (s2 X w).2.2) h.completionInProof_2 h.hEqInProof_9
  refine ⟨r1, r2, addBound, hAevalTowerC, ssImpl, hMem_34, heightLeExp, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax, mvPolynomialEval, zMod_4, hboundaryEq, fun y hy => ?_, hideal⟩
  refine Algebra.adjoin_induction (p := fun y _ => ∃ y' ∈ P.vanishingIdealIff, InrInlCondition_2 (padicIntIffValuation y) (padicIntIffValuation y')) (fun x hx => ?_) (fun r => ?_)
    (fun x y _ _ a b => ?_) (fun x y _ _ a b => ?_) hy
  · rcases hx with rfl | rfl | rfl
    exacts [⟨_, subsetAdjoinInlMem, h.completionInProof_2⟩, ⟨_, hSubsetAdjoinIdentity_3, h.completionInProof⟩, ⟨_, matrixInProof_89, h.completionInProof.symm⟩]
  · rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨(starRingEnd ℂ r) • 1, P.vanishingIdealIff.smul_mem (one_mem _) _, fun u v => starRingEndInProof_4 r endInProof_12 u v⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨x' + y', add_mem m m', toLinearMapRingHomInProof a b⟩
  · obtain ⟨x', m, a⟩ := a
    obtain ⟨y', m', b⟩ := b
    exact ⟨y' * x', mul_mem m' m, toLinearMapRingHomInProof_2 a b⟩

end ProjectiveVarieties.Hodge

import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.AckCondition
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.StatementEqProofType
set_option autoImplicit false

open Matrix CanonicalHeights.P.subsemiringDep in
theorem CanonicalHeights.P.topEqAlg (hk : CanonicalHeights.YPairCondition) (minpolyIdentity : CanonicalHeights.CharZeroCardCondition) (cn : CanonicalHeights.NumberFieldValuationSubringCondition) (grImpl : CanonicalHeights.AddSubgroupMatrixCondition_2) (subIsSymm : CanonicalHeights.MatrixCondition_26) (ringHomEqMatrix : CanonicalHeights.AddSubgroupSubmoduleCondition_4) (oneLtValuation : CanonicalHeights.AddSubgroupMatrixCondition_8) : CanonicalHeights.ContainsSpecialLinearCardCondition_2 := by
  intro ι T D _ _ _ k R β x ξ τ m e g Λ u H ϑ W ρ J Γ s F powBoundCastInjective cp j1Impl j2Impl pMemIdeal de st mulLeCast
  obtain ⟨L, G, eq, -⟩ := minpolyIdentity ι T D k R β x ξ τ m
  obtain ⟨g', Λ', u', H', sumSubtypeAddSumSubtype, F₀⟩ := cn ι T D k R β x ξ τ m (e.comp s.toRingHom)
  have F' : BaseBaseInjAckData e Λ' u' H' sumSubtypeAddSumSubtype fun a => s ∘ x a := ⟨F₀.base, F₀.aevalMemSubmodule_2, F₀.ne, F₀.val, F₀.inj, fun z c η o => F₀.all z c (s.symm ∘ η)
    (o.trans (congrArg (c • ·) (funext fun i => congrArg e (s.apply_symm_apply (η i)).symm)))⟩
  obtain ⟨N, n1, n2Impl⟩ := grImpl g ι T e Λ u H ϑ x F L s g' Λ' u' H' sumSubtypeAddSumSubtype Γ eq.expIdentity F' de mulLeCast
  obtain ⟨f, f1, f2⟩ := subIsSymm.1 g ι T e Λ u H ϑ x F g' ι T e Λ' u' H' sumSubtypeAddSumSubtype _ F' rfl N n1
  have f3Impl : ∀ a ∈ Γ, f a = a := fun a o => (F.base.gEqInl a).elim fun z p => statement_eq_proof_type F'.base (f1 z a p) (n2Impl z a o p)
  have e1 : Nᴴ * H' * N = H := ringHomEqMatrix g ι T e Λ u H ϑ x F W ρ ι _ _ Γ powBoundCastInjective f2 de st
    ((oneLtValuation ι T D k R β x ξ τ m).subset fun a o => ⟨pMemIdeal a o.1, o.2⟩)
    (nsmulMemMem Γ fun a o => ((hk ι ι (x (f a)) (x a)).2.2.1 s.toRingHom).trans (congrArg (fun b => ht (x b)) (f3Impl a o)))
  have c1 := aevalIdentity_3 F₀.base F₀.aevalMemSubmodule_2 F₀.ne F₀.val J j1Impl j2Impl
  have d1 := aevalDistinct N F₀.aevalMemSubmodule_2.diff
  choose M hM using fun i => cp (fun z => sumSubtypeAddSumSubtype (N *ᵥ z) i) (differentiable_pi.1 d1 i) fun l o z => by
    rw [← e1, vEqZero, vEqZero]
    exact (congrArg (fun w => sumSubtypeAddSumSubtype w i) (mulVec_add N z l)).trans (congrFun (c1 _ (n1 l o) _) i)
  obtain ⟨P, hP⟩ := natDegreeNeEval F.base F.aevalMemSubmodule_2 F.ne F.val (y := fun a => s ∘ x (f a)) d1 (fun z => F₀.ne _) (fun z a p => F'.val _ _ (f1 z a p)) (Matrix.of M)
    fun z => funext fun i => hM i z
  refine ⟨P, fun a o => ?_⟩
  have := hP a
  rwa [f3Impl a o] at this

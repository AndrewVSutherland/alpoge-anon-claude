import P.IntegralShimuraModels.AutomorphicGradedModel.SMemEval

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open Matrix Module PureShimura.L PureShimura.Dt

theorem existsDetNatAbs (m0 : modelInProof_2) (traceDivisibility_2 : RankMulVecLinCondition) (sp : MvPolynomialSubgroupCondition) (hx : SubalgebraSubmoduleSubmodule) (grImpl : PairSubalgebraCondition) (comm : SubsemiringDepMatrixCondition_4) : YPairCondition := by
  intro D D' T T' σ α y y' y'' u v pa h m m'
  obtain ⟨U, c, c', t⟩ := (sp D).1
  have hd : ∀ a ∈ D.cenImpl U, ∀ x ∈ D'.X, HdImpl D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := (bijectiveSubsetMatrix h).2 q
    exact matrixInProof_395 h.2.2.1 ((c' a).1 p z s)
  obtain ⟨β, varLocalHeight, rk, li, -, z, r⟩ := sMemEval m0 traceDivisibility_2 hx grImpl pa h.2.2 m m' c c' t fun a p => ⟨_, mulVecSmulSmulZero m' (hd a p)⟩
  obtain ⟨-, a', -, isUnitComap, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, comapIffValuation, -⟩ := T'.wf _ _ _ _ m'
  obtain ⟨β', i, -⟩ := subsemiringDepEqMul (rk.trans h.1) h.2.1
  have e : y'' = matrixInProof_4 β *ᵥ y' := sub_eq_zero.1 (xEqZero_2 D'.mem (mvPolynomialIdentity_4 fun s x => by
    rw [show _ *ᵥ x = 0 from wMembership (W := ⊥) (fun x _ => ?_) x yMemSubmodule, zero_mulVec]
    obtain ⟨a, p, b, q, f⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := β' *ᵥ x)))
    have g : α *ᵥ b = β *ᵥ b := matrixIdentity_52 (by
      rw [← (matrixIff_6 comapIffValuation).1 (mulVecSmulSmulZero m' (hd b q)), ← idealSpanEqMatrix, mulVec_mulVec, (idealSpanIff isUnitComap comapIffValuation).1 li, ← mulVec_mulVec,
        (matrixIff_6 isUnitComap).1 (mulVecSmulSmulZero m ((c' b).1 q)), idealSpanEqMatrix])
    rw [← one_mulVec x, ← i, ← mulVec_mulVec, ← f, mulVec_add, addIdentity_26, mulVec_add, show _ *ᵥ isAdicCompleteIdeal _ = 0 from z a p, subIdentity,
      sub_mulVec, show _ *ᵥ isAdicCompleteIdeal _ = 0 from matrixInProof_395 varLocalHeight ((c' b).1 q y' a'), ← g, show _ *ᵥ isAdicCompleteIdeal _ = 0 from hd b q y'' b', sub_zero,
      add_zero]
    exact zero_mem _))
  obtain ⟨hb, r⟩ := r e
  have iso : D.subsemiringDep D' β := ⟨rk.trans h.1, h.2.1, hb⟩
  refine ⟨β, iso, li, e, fun M p => ?_⟩
  obtain ⟨M', p', d, k⟩ := (comm D D' β iso).2 (3 * M) (by omega)
  have d3 : 3 ∣ M' := (Dvd.intro _ rfl).trans d
  refine ⟨M', p', fun x x' q => ?_⟩
  obtain ⟨x₁, q1Impl, q2Impl⟩ := r M' p' x (T.wf _ _ _ _ q.choose_spec.1).1
  obtain ⟨γ, g, _, rfl, rfl⟩ := (((m0 D T σ y y' u m).2.2.2 M' x x₁ p' d3 q1Impl).2 x x' q).1 (TorCondition.xInclusion _ _ rfl)
  obtain ⟨γ', g', f⟩ := k γ g
  obtain ⟨w, n, s⟩ := ((m0 D' T' σ _ _ v m').2.2.2 M' _ _ p' d3 q2Impl).1 M ((Dvd.intro_left _ rfl).trans d)
  obtain ⟨g1, g2⟩ := ((canonicalHeights D' _).1 γ').1 g'
  rw [← TorCondition.matrixEqArithmeticAction, mulVec_mulVec, ← mulIdentity_4, ← f, mulIdentity_4, ← mulVec_mulVec, TorCondition.matrixEqArithmeticAction]
  refine ⟨_, ((m0 D' T' σ _ _ w n).2.2.1 γ' (((canonicalHeights D' 3).1 γ').2 ⟨g1, expSym_4 (Dvd.intro _ rfl) g2⟩)).1, ?_⟩
  rw [← one_mul (v M)]
  exact expSym_5 (expSym_4 (Dvd.intro_left _ rfl) g2) s

end PureShimura.AdelicGaloisAction.ShimuraDatumOperations

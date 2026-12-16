import P.PureShimuraBounds.AlgebraicPointConditions.CenterInvariant
import P.MixedShimuraVarieties.DatumProducts.ProveClosedDistanceConstraints
import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition PureShimura.LinearIndependentEvalCondition Matrix

theorem elimBoundIdentity_27 {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) {α : Type} (x : Fin n → α) (y : Fin n' → α) :
    elimBound_2 ((Equiv.sumComm _ _).trans e) y x = elimBound_2 e x y :=
  uEqV_4 e (fun a => (elimBoundEqElim y x (.inr a)).trans (elimBoundEqElim x y (.inl a)).symm) fun a => (elimBoundEqElim y x (.inl a)).trans (elimBoundEqElim x y (.inr a)).symm
theorem equivSumComm {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) : SubgroupZModCondition_2 ((Equiv.sumComm _ _).trans e) :=
  ⟨fun R _ y x => ext_iff_mulVec.2 fun z => by
    obtain ⟨b, a, rfl⟩ := uEqElimBound ((Equiv.sumComm _ _).trans e) z
    rw [inlIdentity_3, elimBoundEq, elimBoundIdentity_3, elimBoundIdentity_27, elimBoundIdentity_27, elimBoundIdentity_27, elimBoundIdentity_2 h], fun y x => by rw [inlIdentity_3, elimBoundIdentity_27, elimBoundIff h, and_comm],
    (elimBoundIdentity_17 h).trans (elimBoundIdentity_27 e _ _).symm⟩
theorem low (v : padicAlgCl) : SubringSubCondition_3 := fun D E j e C h V p k w m l => by
  have a' := subringInProof_30 v (C.base 3 three_pos dvd_rfl).1
  induction j generalizing E with
  | zero => exact fun _ => (Nat.zero_mul k).trans_le (Nat.zero_le _)
  | succ j ih =>
    intro t
    obtain ⟨E₀, e₀, h₀⟩ := MapBindKerTheory.finrankEqSubmodule D j
    have s := equivSumComm (h₀.prodIdentity_2.2 h)
    have b := maxIdentity v (isIntegralDistinct v.lv ((v.ixImpl E).1 3 three_pos))
    have c : ∀ q : Fin (j + 1) → MatrixMvPolynomialCondition D.n ℝ, fromBlocksIdentity e q = elimBound_2 ((Equiv.sumComm _ _).trans ((MapBindKerTheory.integralBound e₀).trans e)) (fromBlocksIdentity e₀ (Fin.tail q)) (q 0) :=
      fun q => (MapBindKerTheory.elimBoundIdentity_15 e₀ e q).trans (elimBoundIdentity_27 _ _ _).symm
    have z := (h.2.1 p).2 fun i => SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wSubsetX w.1 (m i)
    simp only [c] at t z ⊢
    have f := L.subDep_2 z
    obtain ⟨G, g1, g2, continuousLinearMapInProof⟩ := centerInvariant s v (subMembership_8 s v) a' b (haveIConn f) w
      (fun y u => t (Fin.cons y (Fin.tail p)) (Fin.cases u fun i => m i.succ)) (m 0)
    have k1Impl : E.sd _ = _ := (b.natDegreeEqQ _ _ (L.submoduleSpanInduction f)).2.symm.trans ((congrArg _ g2).trans ((b.natDegreeEqQ _ _ (L.submoduleSpanInduction g1)).2.trans (minpolyIdentityIdentity_4 s g1)))
    have k2Impl : E₀.sd _ ≤ _ := minpolyIdentityLeFinrank (subDepLeU (iffElimElimBound s g1))
    have k3 := l _ _ (idealEqSubmoduleSubmodule s g1).1 continuousLinearMapInProof
    obtain ⟨x1, x2Impl⟩ := (elimBoundIff s _ _).1 z
    have k4 := subDepLeU (U := ((E₀.subDep (fromBlocksIdentity e₀ (Fin.tail p))).prod ⊤).map (toFunElimBound ℚ _)) ⟨z, by
      rintro _ ⟨a, u, rfl⟩ _ ⟨a', u', rfl⟩
      exact ⟨(_, _), ⟨(L.subDep_2 x1).2.1 _ u.1 _ u'.1, trivial⟩, (elimBoundIdentity_2 s _ _ _ _).symm⟩,
      L.toRMemSubmodule.2 fun φ => ⟨(_, _), ⟨L.toRMemSubmodule.1 (L.subDep_2 x1).2.2 φ, trivial⟩, (elimBoundIdentity_10 φ).symm⟩⟩
    have k5 := ih E₀ e₀ h₀ (Fin.tail p) (fun i => m i.succ) fun q u => by
      obtain ⟨γ, i, y, o, r⟩ := t (Fin.cons (p 0) q) (Fin.cases (m 0) u)
      obtain ⟨α, i', β, -, rfl⟩ := (subMembership_8 s v γ).1 i
      obtain ⟨y, y', rfl⟩ := uEqElimBound ((Equiv.sumComm _ _).trans ((MapBindKerTheory.integralBound e₀).trans e)) y
      rw [arithmeticActionEqElimBound] at r
      exact ⟨α, i', y, ⟨((elimBoundIff s _ _).1 o.1).1, L.submoduleIff_2.2 (fun a u => (iffElim.1 u).elim fun _ u => (k4 u).elim fun _ u =>
        ((elimBoundIff_2 _ _ _ _).1 u.2).1 ▸ u.1.1) (submoduleIffElimBound.2 ⟨_, (congrArg (· ∈ submoduleInProof_2 _) (elimBoundIdentity_4 _ _ _ _)).mp o.2⟩)⟩, ((elimBoundIff_2 _ _ _ _).1 r).1⟩
    exact (add_one_mul j k).trans_le ((add_le_add (k5.trans k2Impl) k3).trans k1Impl.ge)

end PureShimuraBounds.U

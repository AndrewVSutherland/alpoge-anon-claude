import P.PureShimuraVarieties.RootsAndWeights.MapLieIsSimple

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT
open Matrix PureShimura.Lie LieAlgebra LieModule LieSubalgebra Finset
open PureShimura.E (commuteCast valuationBound_9)

theorem mulEqPow_2 (matrixEqAeval : MatrixCondition_9) (minpolyIdentity : CharZeroCardCondition) : E.SubalgebraEndCondition_2 := by
  intro 𝔤 _ _ _ _ H r b 𝔰 _ _ _ _ H' r' b' f 𝓜 pairIdentity frameIsForm hM ⟨x₀, m₀, c₀⟩ matrixMulVec
  classical
  have singleMembership := injectiveInProof_90 pairIdentity
  replace frameIsForm : ∀ z ∈ H', f z ∈ H := fun z m => frameIsForm ⟨z, m, rfl⟩
  have := b.isLieAbelian_cartan
  have differentiableOnIdentity : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨I, _, B, w, W⟩ := existsBasisSubmodule b
  obtain ⟨J, _, B', w', W'⟩ := existsBasisSubmodule b'
  choose z a using fun x : 𝓜 => existsAdjoinCast (b' := b') singleMembership (hM _ x.2).2.2 fun z m => differentiableOnIdentity _ (hM _ x.2).1 _ (frameIsForm z m)
  choose q q1Impl q2Impl using fun x => (a x).min (b' := b') singleMembership (hM _ x.2).2.1
  choose p p1 p2 using fun x : 𝓜 => castInProof_2.min (b' := b) (f := LieHom.id) (z := ⟨x, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2.1
  replace matrixMulVec : ¬ Ab b'.A (Set.range q) := fun ⟨ϖ, m, t⟩ => matrixMulVec ⟨ϖ, m, fun μ ⟨x, k, l⟩ => t μ ⟨⟨x, k⟩, funext fun i =>
    Int.cast_injective (smul_left_injective ℂ ((map_ne_zero_iff f singleMembership).2 (b'.sl2 i).e_ne_zero) ((q1Impl ⟨x, k⟩ i ▸ ((a ⟨x, k⟩).efImpl i).1
      :).symm.trans ((l i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)))⟩⟩
  have q0 : q ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ (cenIff.2 fun y => (a ⟨x₀, m₀⟩ y).trans (by
    simp [W'.toPIdentity (x := z ⟨x₀, m₀⟩) fun i => by simp [q1Impl _ i, e]]))
  have p0 : p ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ ((show x₀ = 0 from congrArg Subtype.val (W.toPIdentity (x := ⟨x₀, (hM _ m₀).1⟩) fun i =>
    (p1 ⟨x₀, m₀⟩ i).trans (by simp [e]))) ▸ zero_mem _)
  have T' := idealSpan_4 ((matrixEqAeval _ _ _ (isCartanSubalgebraIsAddTorsionFree b') (Set.forall_mem_range.2 q2Impl) ⟨_, ⟨_, rfl⟩, q0⟩).resolve_left matrixMulVec)
  obtain ⟨N', h'⟩ := existsPosNeIff (isCartanSubalgebraIsAddTorsionFree b') T'.1
  have key : ∀ ϖ, TwoNegCondition_3 b.A ϖ → ∃ x, q x ≠ 0 ∧ ¬ KeepKeepData b.A ϖ (p x) := fun ϖ m => by_contra fun n => by
    obtain ⟨formsInProof_11, l, k⟩ := finrankBound (b' := b') singleMembership minpolyIdentity frameIsForm (T'.2.1.choose 0) m
    have : ∀ x, KeepKeepData b'.A formsInProof_11 (q x) := fun x => (em (q x = 0)).elim (fun e _ _ _ _ => by simp [e]) fun e =>
      k _ _ _ _ (a x) (p1 x) (q1Impl x) (by_contra fun t => n ⟨x, e, t⟩)
    exact matrixMulVec ⟨formsInProof_11, ⟨l, h'.neIffSubIdentity (this _) q0⟩, Set.forall_mem_range.2 this⟩
  have sumLeMul : ¬ Ab b.A (Set.range p) := fun ⟨ϖ, m, t⟩ => (key ϖ m).elim fun x k => k.2 (t _ ⟨x, rfl⟩)
  have T := idealSpan_4 ((matrixEqAeval _ _ _ (isCartanSubalgebraIsAddTorsionFree b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left sumLeMul)
  obtain ⟨N, h⟩ := existsPosNeIff (isCartanSubalgebraIsAddTorsionFree b) T.1
  obtain ⟨x, n, o⟩ : ∃ x, q x ≠ 0 ∧ (N (p x) (p x) = 1 ∨ (N (p x) (p x) ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) ∧
      Fintype.card (Fin r) ≤ 7 ∧ (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) := by
    obtain ⟨y, ϖ, e, e'⟩ | ⟨l, t, k⟩ := T.2.2.2
    · have u := h.rtImpl y ϖ
      rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
      replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
      exact (key ϖ ⟨fun z => by simp [z] at u, T.1.symm ▸ h.pderivGtComapIdentity (u.trans_lt one_lt_two)⟩).imp fun x k =>
        ⟨k.1, .inl (h.primeWittVector u (p2 x) k.2)⟩
    · refine ⟨_, q0, .inr ⟨⟨(h.trdegEqCardinal t (p2 _)).elim (fun e => by linarith) fun e => ?_, fun v u => h.aevalIff
        ((h.trdegEqCardinal t (h.pderivGtComapIdentity (u.trans_lt one_lt_two))).elim Eq.le fun e => ?_)⟩, l, k⟩⟩ <;> push_cast at e <;> linarith [e.1, e.2]
  obtain ⟨⟨S, s1, s2⟩, y, y1Impl, y2⟩ := h'.neIffFinrankIdentityMem T' (q2Impl x) n
  obtain ⟨F, E, e⟩ := supIdentity singleMembership h h' frameIsForm W (a x) (p1 x) (q1Impl x) y1Impl y2 (o.imp_right And.left)
  have powEqDet : 6 ≤ Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) := by
    refine (s1.trans (card_le_card_of_surjOn (s := {j | w' j ⬝ᵥ q x = 1}) w' fun v m => (W'.ex (s2 v m).1).elim fun j e =>
      ⟨j, mem_filter.2 ⟨mem_univ j, e ▸ (s2 v m).2⟩, e⟩)).trans ?_
    rw [← Fintype.card_subtype, ← finrank_span_eq_card ((B'.linearIndependent.comp _ Subtype.val_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.2 singleMembership))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨f.mem_range_self _,
      Module.End.mem_eigenspace_iff.2 ((a x _).trans ((congrArg f (W'.mulEqDiagonal_2 _ j)).trans (by
        rw [(q1Impl x).mprInProof, j.2, map_smul, Int.cast_one]; rfl)))⟩))
  refine ⟨T.1, (h'.cardInProof_98 T').1.trans (finrankEqCard_4 b').ge, fun y m => (finrankEqProd singleMembership h h' W E fun i => differentiableOnIdentity _ (frameIsForm _ (b'.h' i).2) _ m).1,
    fun y k => (finrankEqProd singleMembership h h' W E fun i => k _ (b'.h' i).2).2, x, x.2, ?_⟩
  rcases o with o | o
  · obtain ⟨⟨t, k⟩, ν, m, l, l'⟩ := rangeIdentity_4 singleMembership h h' W E (p1 x) o (fun z => n (funext fun i => Int.cast_injective (α := ℂ)
      ((q1Impl x i).symm.trans (z ▸ E.ac _ _ _ (a x) (p1 x) i)))) (e o)
    refine ⟨ν, m, l, (Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun y u => ?_)).trans_lt (powEqDet.trans_lt' (by omega)), .inl ⟨⟨t, k⟩, l'⟩⟩
    exact (one_smul ℂ y).symm.trans ((Module.End.mem_eigenspace_iff.1 u.2).symm.trans (k ▸ (Submodule.mem_iInf _).1 u.1 t :))
  · obtain ⟨k, ν, m, l, l'⟩ := finrankEqLinearMap singleMembership h h' W E T' o.2.1 o.1.2 o.2.2 (p1 x)
    exact ⟨ν, m, l, k.trans_le powEqDet, .inr ⟨l', (finrankEqCard_4 b).trans_le o.2.1⟩⟩

end PureShimura.LT

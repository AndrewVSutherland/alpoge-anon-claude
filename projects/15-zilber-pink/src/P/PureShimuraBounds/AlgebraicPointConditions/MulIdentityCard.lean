import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition2
import P.PureShimuraBounds.AlgebraicPointConditions.OfDivisionRingHomogeneousComponentIsHomogeneous
import P.PureShimuraBounds.AlgebraicPointConditions.Index
import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SubgroupEqDivIffTheory.MvPolynomialContainsSpecialLinear
open PureShimura PureShimura.Dt MvPolynomial PureShimuraBounds.AlgebraicNumbersMatrixIntermediate NeIffEvalMvPolynomialTheory NeIffEvalMvPolynomialTheory.RelrankRelrankEqRankOfLeTheory
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
section
variable {B κ μ : Type} {X V : Set B} {θ : B → κ → ℂ}
theorem valuationBound_5 [Fintype κ] (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) {K : Subfield ℂ} {δ : ℕ} (n : Countable K) (c : MvPolynomialEvalCondition_5 X θ Set.univ δ V)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, IdealIndRenameBindData (σ ∘ θ y) (θ y')) : MvPolynomialEvalCondition_5 X θ K δ V := by
  have d := dq B κ V θ K n fun σ s y m => (h σ s y m).imp fun _ u => ⟨m, u.1, u.2⟩
  obtain ⟨𝒢, g, e⟩ := c
  refine ⟨{Q | SubfieldWittVectorCondition K δ Q ∧ ∀ y ∈ V, eval (θ y) Q = 0}, fun _ q => q.1, Set.ext fun y =>
    ⟨fun m => ⟨(e.le m).1, fun Q q => q.2 y m⟩, fun m => e.ge ⟨m.1, fun P p => ?_⟩⟩⟩
  obtain ⟨⟨k, l, v⟩, -⟩ := g P p
  refine Submodule.span_induction (p := fun Q _ => eval (θ y) Q = 0) (fun Q q => m.2 Q ⟨⟨⟨k, l, q.1⟩, q.2.1⟩, q.2.2⟩) (map_zero _)
    (fun _ _ _ _ a b => ?_) (fun _ _ _ a => ?_) (d k P v fun x u => (e.le u).2 P p)
  · rw [map_add, a, b, add_zero]
  · rw [smul_eval, a, mul_zero]
theorem divNeZeroRightNeZeroOfMul {p : B → μ → ℂ} (h : IsAlgebraicInlIdentityCondition X θ p) {x y : B} (u : x ∈ X) (v : y ∈ X) {τ : ℂ} (e : p x = τ • p y) : IdealIndRenameBindData (θ x) (θ y) := by
  obtain ⟨-, t, n, P, p1, p2, p3Impl⟩ := h x u
  have a := (p3Impl x u).2 p2
  have b := (p3Impl x u).1
  simp only [e, fun i => OptimalSubvarieties.mvPolynomialIdentity_2 (p1 i) τ (p y)] at p2 b
  refine ⟨θ y t / θ x t, div_ne_zero ((p3Impl y v).2 (right_ne_zero_of_mul p2)) a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a]
  exact mul_right_cancel₀ p2 (by linear_combination τ ^ n * θ x t * (p3Impl y v).1 i - θ y t * b i)
theorem evalIdentity_44 (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : ∀ m, σ (P.coeff m) = P.coeff m) (x : κ → ℂ) : eval (σ ∘ x) P = σ (eval x P) := by
  have := map_eval σ.toRingHom x P
  rw [show map σ.toRingHom P = P from MvPolynomial.ext _ _ fun n => (coeff_map _ _ _).trans (h n)] at this
  exact this.symm
end
theorem countableToSubfield {d : ℕ} {K : IntermediateField ℚ ℂ} (h : FinitelyGeneratedOfDegree d K) : Countable K.toSubfield := by
  obtain ⟨m, t, L, -, h1, -, rfl⟩ := h
  have : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max
    (IntermediateField.adjoin ℚ (Set.range t)) L).trans (max_le ((IntermediateField.cardinalMk_adjoin_le _ _).trans
      (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)) le_rfl))
  exact this
theorem valuationIdentity_10 {D : Dt} {κ : Type} {r k l : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {θ' : Fin r → FrameMatrix D.L D.y₀ → ℂ} {Θ a} (ch : MatrixIsOpenConvexIsConnectedData D θ θ' Θ k l a)
    {σ : ℂ ≃+* ℂ} (s : ∀ m i, σ ((a m).coeff i) = (a m).coeff i) {x y y'} (u : x ∈ D.X) (v : y ∈ D.X) (v' : y' ∈ D.X)
    (p : IdealIndRenameBindData (σ ∘ θ y) (θ x)) (e : (σ ∘ ·) '' cone D.L D.y₀ θ' {y} = cone D.L D.y₀ θ' {y'}) : IdealIndRenameBindData (σ ∘ θ y) (θ y') := by
  rw [ch.cone y v, ch.cone y' v'] at e
  obtain ⟨_, rfl, t, -, e : σ ∘ Θ y = _⟩ := e.le ⟨Θ y, ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩, rfl⟩
  obtain ⟨⟨c, c0, p⟩, ⟨s₁, -, e₁⟩, s₂, s0, e₂⟩ := And.intro p (And.intro (ch.par y v) (ch.par x u))
  obtain ⟨j, z : Θ x j ≠ 0⟩ := Function.ne_iff.1 (ch.inv x u).1
  obtain ⟨c', c1, p'⟩ := divNeZeroRightNeZeroOfMul ch.inv u v' (τ := c ^ k * (σ s₁ * σ (Θ y j) ^ l) / (s₂ * Θ x j ^ l) * t) (by
    rw [mul_smul, ← e]
    refine funext fun i => ?_
    have a1 : eval (θ y) (a (i, j)) = s₁ * (Θ y i * Θ y j ^ l) := congrFun e₁ (i, j)
    have a2 : eval (θ x) (a (i, j)) = s₂ * (Θ x i * Θ x j ^ l) := congrFun e₂ (i, j)
    rw [p, OptimalSubvarieties.mvPolynomialIdentity_2 (ch.hom.2 _), evalIdentity_44 σ (s _), a1, map_mul, map_mul, map_pow] at a2
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero s0 (pow_ne_zero l z)), Function.comp_apply]
    linear_combination -a2)
  exact ⟨c' * c, mul_ne_zero c1 c0, by rw [p', p, smul_smul]⟩

theorem mulIdentityCard (dq : SiegelModularVarieties.GaloisOrbitLemmas.SubfieldCountableCondition_3) (lv : PureShimura.F.CanonicalHeightsImpl) (fr : mvPolynomialInProof_2.SubringAddSubgroupCondition) (ho : mvPolynomialInProof_2.CastGtContinuousOnCondition) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) (hilImpl : EvalMvPolynomialCondition_2) (dim : LieCardCondition) : SubringComapIdentityCondition :=
    fun D M κ _ θ 𝒯 _ _ B r θ' Θ k l a ζ b C infinitePlaceInProof ch b1Impl b2Impl b3Impl b4Impl al co cjImpl h Λ u g V δ d e K e0 f ⟨T, t1, t2⟩ st => by
  obtain ⟨-, h⟩ := h Λ u g V ⟨T, fun f m => (t1 f m).imp fun _ => And.right, t2⟩
  have valuationLtOne_9 : V ⊆ D.X := fun y m => (t2.le m).1
  obtain ⟨d0, K', f', z', kkImpl, rk⟩ := relrankPos f al
  have pMemIdeal : ∀ m i, (a m).coeff i ∈ K' := fun m i => IntermediateField.adjoin_simple_le_iff.2 z' (co m i)
  have b0Impl : 0 < b := by omega
  obtain ⟨singleMembership, ω, o, n, h⟩ := h δ _ (b * e) K' (Nat.mul_pos b0Impl e0) f' z' (valuationBound_5 dq (K := K'.toSubfield) (countableToSubfield f') (F.univInProof_6 lv fr ho psImpl B
    ⟨T, fun f m => (t1 f m).imp fun _ z => ⟨z.1, z.2.1, z.2.2, fun γ i => z.2.3 γ (u i), z.2.4⟩, t2⟩) fun σ s y m =>
      let ⟨y', m', q⟩ := st σ (fun z i => s z (kkImpl i)) y m
      let ⟨_, valuationBound, p⟩ := cjImpl σ (s ζ z') y (valuationLtOne_9 m)
      ⟨y', m', valuationIdentity_10 ch (fun j i => s _ (pMemIdeal j i)) valuationBound (valuationLtOne_9 m) (valuationLtOne_9 m') p q⟩)
  have o' := ackBound (c' := iteratedTower 3 b * (C δ (b * e) + C δ 1 + 1) ^ b) d0 b0Impl e0 o (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
  refine ⟨singleMembership, (Nat.cast_le.2 (n.trans ((ω.le_succ.trans (Nat.le_self_pow b0Impl.ne' _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))))).trans o', fun W m => ?_⟩
  obtain ⟨⟨w, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩, S, s, A, s1, s2⟩ := h W m
  choose P p0 p1 p2 using fun c : Fin (w + 2) → Fin r => hilImpl _ κ (Fin r) θ K K' w ω k b W (fun j i => a (c i, j)) kkImpl rk b2Impl
    ((Fintype.card_fin r).trans_le b3Impl) (w1Impl.trans b2Impl) b4Impl b1Impl submoduleExpSym fun j i => ⟨ch.hom.2 _, pMemIdeal _⟩
  refine ⟨⟨_, elimCastLe ch ⟨Set.range fun c => rename c (P c), Set.forall_mem_range.2 fun c => F.renameInProof_4 (K := K.toSubfield) (p1 c) c, rfl⟩ o',
    submoduleInProof_20 _ (fun y m => ⟨w2Impl m, Set.forall_mem_range.2 fun c => (eval_rename _ _ _).trans
      ((p1 c).1.elim fun n v => (c3Impl ch (w2Impl m) c v.2).1 (p2 c y m))⟩) fun Y y1Impl y2 => dim D κ r θ θ' Θ k l a ch Y w _ y2 fun c =>
        ⟨P c, p0 c, ⟨(p1 c).1, fun _ => trivial⟩, fun y m => (eval_rename _ _ _).symm.trans ((y1Impl m).2 _ ⟨c, rfl⟩)⟩⟩,
    S, s, A, fun x m i => (s1 x m i).trans ?_, s2⟩
  have : C δ 1 * (d * b) ≤ iteratedTower 3 b * (C δ (b * 1) + C δ 1 + 1) ^ b * d := by
    rw [mul_comm d, ← mul_assoc, mul_comm _ b]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (mvPolynomialPadicAlgCl_2 b))
      (le_trans (by omega) (Nat.le_self_pow b0Impl.ne' _)))
  exact_mod_cast Nat.pow_le_pow_left this infinitePlaceInProof

end PureShimuraBounds.SubgroupEqDivIffTheory.MvPolynomialContainsSpecialLinear

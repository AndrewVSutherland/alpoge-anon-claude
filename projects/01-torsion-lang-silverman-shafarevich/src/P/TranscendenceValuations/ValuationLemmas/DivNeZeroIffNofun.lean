import P.TranscendenceValuations.ValuationLemmas.VEqZero

set_option autoImplicit false
namespace SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights Matrix UniformBoundedness EffectiveElimination EffectiveElimination.C.SumAlgEquivSumAssocTheory Arithmetic.V.EffectiveForm NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] EffectiveElimination.iteratedTower

theorem ht (al : CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (lo : IsCompactSpanBoundCondition) (sp : SubringCharZeroCondition_3) (algebraMapIdentity_5 : NumberFieldMvPolynomialCondition_31) (ms : NumberFieldInfinitePlaceCondition_22) : AffineHeightInlIdentityCondition := by
  intro L κ Λ ι 𝒜 _ _ _ _ _ _ _ n g e D w S lam F r l p q s c h k e0 bindEqAlgebraMap mulSumProdUnivTwo bp f q0 coeffIffRange
  classical
  simp only [optionEquivLeftEqAeval] at f q0 coeffIffRange
  have g1 : 1 ≤ g := by omega
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  obtain ⟨U, Λ', _, _, mu, u, j, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩ := vEqZero al subringInProof_18 lo (I := Σ a, Fin (r a) ⊕ Fin (l a)) lam (fun i => i.2.elim
    (fun t => ev w (fun l => (lam l : L)) (p i.1 t) / ev w (fun l => (lam l : L)) q) fun k => aeval w (s i.1 k)) c h
    (by simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]; omega) (by
      rintro ⟨a, i | i⟩
      · exact lamGt_7 al h g1 lam ((bp a).1 i) mulSumProdUnivTwo q0
      simpa only [renameEqAeval, map_one, div_one, elim_inr] using lamGt_7 al h g1 lam (boundedDegreeRename_4 ((bp a).2 i) inl) (boundedDegree_14 g.zero_le boundedDegreeMvPolynomial_10) (by simp))
  choose k₀ ofNatCond_2 using fun i : {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} =>
    ofNatCond_2 ⟨i.1.1, inl i.1.2⟩ e _ (fun k => ⟨_, inr k⟩) e0 (div_ne_zero i.2 q0) (coeffIffRange _ _)
  have wl : T 163 (T 6 (T (50 * T 8 g) (T 8 g))) ≤ W g := (sumIffAeval le_rfl).trans (finsuppLeN g)
  have subgroupNormSq : g ≤ T 6 (T (50 * T 8 g) (T 8 g)) := (xBound_2 8 g).trans ((xBound_2 _ _).trans (xBound_2 _ _))
  generalize T 6 (T (50 * T 8 g) (T 8 g)) = G at c1 c2 wl subgroupNormSq
  have a0 : ∀ j {a}, a ≤ G → Le j (T 0 G) a := fun j _ b => Le.subInProof_2 (b.trans (xBound_2 0 G))
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ : MvPolynomial (κ ⊕ Λ) ℤ → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ {P}, Bounded g P → Bounded (T 3 G) (ρ P)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m P, ev x m (ρ P) = ev x (m ∘ inl) P :=
    ⟨rename (Sum.map id inl), fun b => boundedDegree_14 (subgroupNormSq.trans (xBound_2 _ _)) (boundedDegreeRename_4 b _), fun x m P => aevalIdentity_137 x m _ _ P⟩
  obtain ⟨RelationTransGenCondition, JdImpl, j1Impl, j2Impl⟩ : ∃ RelationTransGenCondition JdImpl : Option U → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, (∀ β, Bounded (T 3 G) (RelationTransGenCondition β) ∧ Bounded (T 3 G) (JdImpl β)) ∧
      ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m β, ev x m (RelationTransGenCondition β) = ev (x ∘ S) m (of fun a i => pderiv (inl a) (u β i)).det ∧
        ev x m (JdImpl β) = ev (x ∘ S) m (∏ i, u β i) := by
    have t := (Fintype.card_fin _).trans_le (n1.trans subgroupNormSq)
    exact ⟨fun β => rename (Sum.map S id) _, fun β => rename (Sum.map S id) _, fun β => ⟨boundedDegreeRename_4 (boundedDegree_14 (cMFieldProperties 3 0 ((a0 _ t).mul
      ((Le.mul (Le.ackBound (a := 2)) (a0 _ le_rfl)).add (a0 _ t)))) (boundedDegreeCard_4 fun a i => (fromBlocksIdentity _ Unit G G _ 0).2.2.2.2.2.2.2.2.1 (c2 β i) _)) _,
      boundedDegreeRename_4 (boundedDegree_14 (cMFieldProperties 1 0 ((a0 _ t).mul (a0 _ le_rfl))) (boundedDegreeCard_2 (c2 β)).2) _⟩, fun x m β => ⟨aevalIdentity_137 x m _ _ _, aevalIdentity_137 x m _ _ _⟩⟩
  have a3 : ∀ j {a}, a ≤ G → Le j (T 3 G) a := fun j _ b => Le.subInProof_2 (b.trans (xBound_2 3 G))
  have t3Impl : ∀ j, Le j (T 3 G) (T 3 G) := fun j => Le.subInProof_2 le_rfl
  have e3Impl := (a3 0 (show e ≤ G by omega)).mul (t3Impl 0)
  obtain ⟨matrixInProof_26, aevalLeMul, t1, t2, univPiFinset⟩ : ∃ (matrixInProof_26 : ∀ a, Option U → Fin (l a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ)
      (aevalLeMul : ∀ a, Option U → Fin (r a) → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ), (∀ a β k, Bounded (T 8 G) (matrixInProof_26 a β k)) ∧
      (∀ a β i, Bounded (T 8 G) (aevalLeMul a β i)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m a β i,
        (ev x m (JdImpl β) ≠ 0 → ev x (m ∘ inl) (p a i) ≠ 0 → ev x m (aevalLeMul a β i) ≠ 0) ∧ ∀ k, ev x m (matrixInProof_26 a β k) / ev x m (aevalLeMul a β i) =
          (ev x m (RelationTransGenCondition β) / ev x m (JdImpl β)) ^ e * aeval x (s a k) / (ev x (m ∘ inl) (p a i) / ev x (m ∘ inl) q) ^ e :=
    ⟨fun a β k => RelationTransGenCondition β ^ e * rename inl (s a k) * ρ q ^ e, fun a β i => JdImpl β ^ e * ρ (p a i) ^ e, fun a β k =>
      boundedDegree_14 (cMFieldProperties 3 3 ((e3Impl.add (a3 _ subgroupNormSq)).add e3Impl.mono)) (boundedDegree_19 (boundedDegree_19 (boundedDegree_20 (j1Impl β).1 e) (boundedDegreeRename_4 ((bp a).2 k) _)) (boundedDegree_20 (r1 mulSumProdUnivTwo) e)),
      fun a β i => boundedDegree_14 (cMFieldProperties 2 3 (e3Impl.add e3Impl)) (boundedDegree_19 (boundedDegree_20 (j1Impl β).2 e) (boundedDegree_20 (r1 ((bp a).1 i)) e)), fun x m a β i => by
        simp only [map_mul, map_pow, r2, renameEqAeval, div_pow]
        exact ⟨fun y z => mul_ne_zero (pow_ne_zero _ y) (pow_ne_zero _ z), fun k => natDegreeBound _ _ _ _ _⟩⟩
  have mvPowerSeriesDegree := fun β => (ofNatCond β).2.trans (congrArg₂ (· / ·) (j2Impl w _ β).1 (j2Impl w _ β).2).symm
  have j0Impl := fun β => div_ne_zero_iff.1 ((mvPowerSeriesDegree β).symm.trans_ne (ofNatCond β).1)
  obtain ⟨dimForAllData, hMvPolynomial_36, y1Impl, y2⟩ : ∃ dimForAllData hMvPolynomial_36 : Fin (n + 1) × Bool → MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ,
      (∀ b, Bounded (T 8 G) (dimForAllData b) ∧ Bounded (T 8 G) (hMvPolynomial_36 b)) ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m b,
        (x (S b.1) ≠ 0 → ev x m (hMvPolynomial_36 b) ≠ 0) ∧ ev x m (dimForAllData b) / ev x m (hMvPolynomial_36 b) = cond b.2 (x (S b.1)) (x (S b.1))⁻¹ := by
    have a := fun i : κ ⊕ Λ ⊕ Λ' => boundedDegree_14 (g1.trans (subgroupNormSq.trans (xBound_2 8 _))) (boundedDegreeMvPolynomial_9 i)
    have b := boundedDegree_14 (T 8 G).zero_le (boundedDegreeMvPolynomial_10 (σ := κ ⊕ Λ ⊕ Λ'))
    refine ⟨fun b => cond b.2 (X (inl (S b.1))) 1, fun b => cond b.2 1 (X (inl (S b.1))), ?_, fun x m => ?_⟩ <;>
      rintro ⟨i, _ | _⟩ <;> simp [a, b, evalIdentity_93]
  have cUImpl : card (Option U) ≤ G := le_of_add_le_left c1
  obtain ⟨subfieldInProof_4, f1, f2⟩ : ∃ subfieldInProof_4 : MvPolynomial (κ ⊕ Λ ⊕ Λ') ℤ, Bounded (T 8 G) subfieldInProof_4 ∧ ∀ {Ω : Type} [Field Ω] (x : κ → Ω) m, ev x m subfieldInProof_4 ≠ 0 ↔
      (ev x (m ∘ inl) (F none) ≠ 0 ∧ ev x (m ∘ inl) q ≠ 0) ∧ ∀ β, ev x m (RelationTransGenCondition β) ≠ 0 ∧ ev x m (JdImpl β) ≠ 0 :=
    ⟨_, boundedDegree_14 (cMFieldProperties 3 3 (((t3Impl _).add (t3Impl _)).add ((a3 _ cUImpl).mul ((t3Impl _).add (t3Impl _)))))
      (boundedDegree_19 (boundedDegree_19 (r1 (bindEqAlgebraMap none)) (r1 mulSumProdUnivTwo)) (boundedDegreeCard_2 fun β => boundedDegree_19 (j1Impl β).1 (j1Impl β).2).2), fun x m => by
        simp only [map_mul, map_prod, r2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff]⟩
  obtain ⟨P0, p1, p2⟩ : ∃ P0 : (Σ a, Fin (r a)) → MvPolynomial (κ ⊕ Λ) ℤ, (∀ i, Bounded g (P0 i) ∧
      ev w (fun l => (lam l : L)) (P0 i) = 0) ∧ ∀ a i, ev w (fun l => (lam l : L)) (p a i) = 0 → P0 ⟨a, i⟩ = p a i := by
    refine ⟨fun i => if ev w (fun l => (lam l : L)) (p i.1 i.2) = 0 then p i.1 i.2 else 0, fun i => ?_, fun a i z => ite_eq_left z⟩
    beta_reduce
    split_ifs with z
    exacts [⟨(bp _).1 _, z⟩, ⟨boundedDegreeMvPolynomial_7, map_zero _⟩]
  have hContinuousAtEqCompContinuousOn : card (Λ ⊕ Λ') ≤ G + G := by rw [Fintype.card_sum]; omega
  obtain ⟨E, _, _, m, N, s1, inlInr_2, submoduleMatrix, s2, s3Impl⟩ := existsNumberFieldSpecialises al subringInProof_18 sp (g := T 8 G) (ι := ι ⊕ Σ a, Fin (r a))
    (C := {i : Σ a, Fin (r a) // ev w (fun l => (lam l : L)) (p i.1 i.2) ≠ 0} × Option (Fin (n + 1) × Bool))
    (Z := fun c => Option (Option U × Fin (l c.1.1.1))) S (Sum.elim lam mu) (fun a => a.elim subfieldInProof_4 fun a =>
      ρ (a.elim (fun a => F (some a)) P0)) (fun _ => none) (fun c z => z.elim (c.2.elim (matrixInProof_26 _ none (k₀ c.1)) dimForAllData) fun z => matrixInProof_26 _ z.1 z.2)
    (fun c z => z.elim (c.2.elim (aevalLeMul _ none c.1.1.2) hMvPolynomial_36) fun z => aevalLeMul _ z.1 c.1.1.2)
    (famInProof_27 h (subgroupNormSq.trans (xBound_2 _ _))) (g1.trans (subgroupNormSq.trans (xBound_2 _ _))) (hContinuousAtEqCompContinuousOn.trans (cMFieldProperties 1 0 ((a0 _ le_rfl).add (a0 _ le_rfl)))) (by
      rw [Fintype.card_prod, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      refine cMFieldProperties 3 0 ((a0 _ ((Fintype.card_subtype_le _).trans ?_)).mul (((a0 _ (n1.trans subgroupNormSq)).mul Le.ackBound).add Le.ackBound))
      simp only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib] at k ⊢
      omega) (fun c => by
      have := Finset.single_le_sum (f := fun a => r a + l a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c.1.1.1)
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
      exact cMFieldProperties 2 0 (((a0 _ cUImpl).mul (a0 _ (by omega))).add Le.ackBound)) (by
      rintro (_ | a | i)
      exacts [f1, boundedDegree_14 (boxInProof le_rfl) (r1 (bindEqAlgebraMap (some a))), boundedDegree_14 (boxInProof le_rfl) (r1 (p1 i).1)]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim, t1, t2, y1Impl, and_self]) (by
      rintro (_ | a | i) <;> simp only [Option.elim, elim_inl, elim_inr, r2]
      exacts [iff_of_false ((f2 _ _).2 ⟨⟨fun z => (f none).1 z rfl, q0⟩, j0Impl⟩) (· rfl), iff_of_true ((f (some a)).2 nofun) nofun,
        iff_of_true (p1 i).2 nofun]) (by
      rintro ⟨i, _ | b⟩ (_ | z) <;> simp only [Option.elim]
      exacts [(univPiFinset _ _ _ _ _).1 (j0Impl _).2 i.2, (univPiFinset _ _ _ _ _).1 (j0Impl _).2 i.2, (y2 _ _ b).1 (h.1.ne_zero b.1),
        (univPiFinset _ _ _ _ _).1 (j0Impl _).2 i.2]) (by
      rintro ⟨i, b⟩ O o z
      have := ofNatCond_2 i O o fun β k => by
        have := z (some (β, k))
        simp only [Option.elim, (univPiFinset w _ _ _ _).2, ← mvPowerSeriesDegree] at this
        exact this
      rcases b with _ | ⟨b, _ | _⟩ <;> simp only [Option.elim, (univPiFinset w _ _ _ _).2, ← mvPowerSeriesDegree, (y2 w _ _).2, cond, map_inv₀, this.2, inv_one]
      exact this.1)
  clear ofNatCond ofNatCond_2 mvPowerSeriesDegree j0Impl t1 t2 j1Impl r1
  have σ : E →+* AlgebraicClosureCarrier := (IsAlgClosed.lift : E →ₐ[ℚ] AlgebraicClosureCarrier)
  refine ⟨σ ∘ m ∘ inl, fun x y a => (r2 x (σ ∘ m) _).symm.trans (s2 _ σ x y (inl a)), fun x H y z hx => ?_⟩
  obtain ⟨ξ, x1, x2Impl⟩ : ∃ ξ : κ → E, (∀ i, (x i : E) = ξ i) ∧ ∀ P : MvPolynomial κ ℤ, ((aeval x P : ℚ) : E) = aeval ξ P :=
    ⟨_, fun _ => rfl, aevalIdentity_41 (Rat.castHom E) x⟩
  have powBoundInProof_2 : ∀ P, aeval (Sum.elim (fun i => (x i : AlgebraicClosureCarrier)) (σ ∘ m ∘ inl)) P = σ (ev ξ (m ∘ inl) P) := fun P => ((aevalIdentity_181 σ _ _ P).trans
    (by rw [show σ ∘ ξ = fun i => (x i : AlgebraicClosureCarrier) from _root_.funext fun i => (congrArg σ (x1 i)).symm.trans (map_ratCast σ _)]; rfl)).symm
  have powBoundInProof_8 : ∀ i, ProjectiveDynamics.varLocalHeight ![1, ξ i] ≤ H := fun i => ((congrArg ProjectiveDynamics.varLocalHeight (_root_.funext (Fin.forall_fin_two.2
    ⟨(map_one _).symm, (x1 i).symm⟩))).trans (ProjectiveDynamics.divEqDivIffNeEq (Rat.castHom E) ![1, x i])).trans_le (hx i)
  have H0 := (ProjectiveDynamics.valueNonneg_7 _).trans (hx (S 0))
  replace y : Specialises w ξ := fun P v => by rw [← x2Impl, y P v, Rat.cast_zero]
  replace z : ¬Exceptional (W g) (ξ ∘ S) := fun ⟨P, a, b, v⟩ => z ⟨P, a, b, by
    rwa [← aeval_rename, ← x2Impl, Rat.cast_eq_zero, aeval_rename] at v⟩
  have l1 : T 120 (T 8 G) ≤ T 129 G := sumIffAeval le_rfl
  obtain ⟨v0, v1⟩ := s3Impl ξ y fun v => z (exceptionalInProof_6 v ((boxInProof l1).trans wl))
  replace v0 := (f2 ξ m).1 v0
  refine ⟨by rw [powBoundInProof_2]; exact (map_ne_zero σ).2 v0.1.1, fun a β hβ => ?_⟩
  rw [_root_.funext fun i => powBoundInProof_2 (p a i), show affineHeightImpl (fun i => σ (ev ξ (m ∘ inl) (p a i))) = ProjectiveDynamics.varLocalHeight fun i =>
    ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q from (EffectiveElimination.C.ImpHidingTheory.affineHeightEqLogHeight_2 σ fun i => ev ξ (m ∘ inl) (p a i)).trans
      ((ProjectiveDynamics.logHeightSmulEqLogHeightLogHeightEq _ (inv_ne_zero v0.1.2)).symm.trans (congrArg _ (_root_.funext fun i => (div_eq_inv_mul _ _).symm))),
    show ProjectiveDynamics.varLocalHeight (fun k => aeval x (s a k)) = ProjectiveDynamics.varLocalHeight fun k => aeval ξ (s a k) from
      (ProjectiveDynamics.divEqDivIffNeEq (Rat.castHom E) _).symm.trans (congrArg _ (_root_.funext fun k => x2Impl (s a k)))]
  have u0 : ∀ β i, ev (ξ ∘ S) m (u β i) ≠ 0 := fun β i => Finset.prod_ne_zero_iff.1
    (((j2Impl ξ m β).2.trans (map_prod _ _ _)).symm.trans_ne (v0.2 β).2) i (Finset.mem_univ i)
  have u1 : ∀ i, ev (ξ ∘ S) m (u none i) = ξ (S i) := fun i => by rw [c3Impl]; exact evalIdentity_93 _ _ _
  replace v1 := fun i (γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q ≠ 0) b => v1 (⟨⟨a, i⟩, fun t => (div_ne_zero_iff.1 γ).1 (by
      rw [← p2 a i t, ← r2]; exact s2 E (.id E) ξ y (inr ⟨a, i⟩))⟩, b) (by
    have := fun β => (univPiFinset ξ m a β i).1 (v0.2 β).2 (div_ne_zero_iff.1 γ).1
    rcases b with _ | b <;> rintro (_ | z)
    exacts [this none, this z.1, (y2 ξ m b).1 ((u1 _).symm.trans_ne (u0 _ _)), this z.1])
  simp only [Option.forall, Prod.forall, Bool.forall_bool, Option.elim, cond, (univPiFinset ξ m a _ _).2, (y2 ξ m _).2, ← u1] at v1
  have ci := fun i γ (P : InfinitePlace E) => powBoundInProof_411 γ P inlInr_2 (j := fun β => ev ξ m (RelationTransGenCondition β) / ev ξ m (JdImpl β))
    (s := fun k => aeval ξ (s a k)) fun t => (v1 i γ).1.1 P ⟨t _ _, t _, fun _ => t _⟩
  by_cases γ : (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) = 0
  · rw [γ, ProjectiveDynamics.valueEqZero_33, mul_zero]
    exact add_nonneg (ProjectiveDynamics.valueNonneg_7 _) (by positivity)
  obtain ⟨k, mvPolynomialInProof⟩ : ∃ k, aeval ξ (s a k) ≠ 0 := by
    obtain ⟨i, γ⟩ := Function.ne_iff.1 γ
    obtain ⟨_, k, t⟩ := ci i γ (Classical.arbitrary _)
    exact ⟨k, fun z => (pow_pos (InfinitePlace.pos_iff.2 γ) e).not_ge (by rwa [z, map_zero, mul_zero, mul_zero] at t)⟩
  have J := fun β => div_ne_zero (v0.2 β).1 (v0.2 β).2
  refine (ms E _ _ β _ _ (fun i => ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q) (fun k => aeval ξ (s a k)) (fun i => ξ i)
    (fun β => ev ξ m (RelationTransGenCondition β) / ev ξ m (JdImpl β)) (fun β i => ev (ξ ∘ S) m (u β i)) e N _ e0 inlInr_2 (Function.ne_iff.2 ⟨k, mvPolynomialInProof⟩)
    (fun β => ⟨J β, u0 β⟩) (fun P i => ?_) (fun P i => ?_) (fun P t => ?_) (algebraMapIdentity_5 E _ _ _ _ m (ξ ∘ S) u H
      (le_trans (b := G + G + (G + G)) (by omega) ((cMFieldProperties 2 0 (((a0 _ le_rfl).add (a0 _ le_rfl)).add
        ((a0 _ le_rfl).add (a0 _ le_rfl)))).trans (xBound_2 120 (T 8 G)))) s1 (fun β i => boundedDegree_14 ((xBound_2 _ _).trans (xBound_2 _ _)) (c2 β i)) H0
      (fun i => powBoundInProof_8 _) (fun v => z (exceptionalInProof_6 v ((sumIffAeval l1).trans wl))) _ _ (fun _ _ => rfl) fun β =>
        ⟨J β, (congrArg₂ (· / ·) (j2Impl ξ m β).1 (j2Impl ξ m β).2).trans (detIdentity_22 (ev (ξ ∘ S) m) _ _).symm⟩)).trans ?_
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne']; positivity⟩
    exact ci i γ P
  · by_cases γ : ev ξ (m ∘ inl) (p a i) / ev ξ (m ∘ inl) q = 0
    · have := mul_pos (pow_pos (FinitePlace.pos_iff (w := P).2 (J none)) e) (FinitePlace.pos_iff (w := P).2 mvPolynomialInProof)
      exact ⟨none, k, by rw [γ, map_zero, zero_pow e0.ne', mul_zero]; exact ⟨this.le, fun _ => .inr this⟩⟩
    exact algebraicClosureInProof_6 γ P fun t => ⟨(v1 i γ).1.2 P ⟨t _ _, t _, fun _ => t _⟩, fun b => ⟨fun z => ((v1 i γ).2 b).2.2 P ⟨z, t _, fun _ => t _⟩,
      fun z => ((v1 i γ).2 b).1.2 P ⟨z, t _, fun _ => t _⟩⟩⟩
  · have : Nonempty (Fin (l a)) := ⟨k⟩
    obtain ⟨η, b⟩ := hβ ((subringMvPolynomial_3 P).comap (Rat.castHom E)) fun i b => (congrArg P (x1 i)).trans_le (t ⟨i, b⟩)
    exact ⟨η, by simpa only [x2Impl] using powIdentity_19 P (fun _ => Iff.rfl) b⟩
  have b1Impl := Finset.sum_le_card_nsmul Finset.univ _ H fun (i : β) _ => powBoundInProof_8 i
  have b2Impl : T 30 (T 120 (T 8 G)) + 3 * N ≤ W g := (cMFieldProperties 2 160 ((Le.subInProof_2 (sumIffAeval l1)).add
    (Le.mul Le.ackBound (Le.subInProof_2 (boxInProof (submoduleMatrix.trans l1)))))).trans wl
  rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at b1Impl
  rw [max_eq_left (by positivity)]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ e.cast_nonneg) _
  have b3Impl := (Nat.cast_le (α := ℝ)).2 b2Impl
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at b3Impl
  linarith only [b1Impl, b3Impl]

end
end SmallPointsDescent.LeOfAddLeLeftIffOfFalseTheory

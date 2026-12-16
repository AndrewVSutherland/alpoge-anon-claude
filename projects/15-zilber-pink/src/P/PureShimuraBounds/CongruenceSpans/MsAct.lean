import P.PureShimuraBounds.CongruenceSpans.VanishingIdealTransNe
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraBounds.EffectiveWitnesses.DynamicalSetting

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.AndMaxSizeTheory
open MvPolynomial PureShimuraBounds.K AckLeAckLtAckRightTheory PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.HeckeFrobenius PureShimuraBounds.ValInvImpTheory
open PureShimura.GradedRingModels.subgroupInProof hiding X ext
open PureShimura.AutomorphicModel.B (aevalEqDiagonal stepMembershipMem)
variable {T T' : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {m' : T'.AlgebraicNumbersMatrixIntermediate} {R R' : ℕ} {F : ℕ → ℕ}
theorem matrixRename {σ τ K : Type} [CommRing K] (e : σ ≃ τ) {P : MvPolynomial σ K} (h : matrixInProof_9 R P) : matrixInProof_9 R (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective e.surjective μ
    rw [coeff_rename_mapDomain _ e.injective]; exact h.2 d⟩
theorem modelInProof_7 (h : modelInProof_2 m R) (l : R ≤ R') : modelInProof_2 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, P.eqvAddSubmonoid h.2.2.2.2.2 l⟩
theorem impImpLeft {f} (h : SubringMonoCondition m R f) (l : R ≤ R') : SubringMonoCondition m R' f :=
  h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => (q.2.2.1 i).imp fun _ => And.imp_left (matrixInProof_46 · l), q.2.2.2⟩
theorem minpolyIdentityActEq (e : Ext m m') (y i) : inlEqPow m' y i = inlEqPow m (e.x y) (e.κ i) := (congrArg _ (e.minpolyIdentity.1 i)).trans ((e.act y).2.2 _)
theorem notForallPts (e : Ext m m') (h : ModelElimCondition m R) : ModelElimCondition m' R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6Impl⟩, h7⟩ := h
  obtain ⟨x, -⟩ := not_forall.1 (mt gEqZero_2 T'.hNeInProof_2.1)
  obtain ⟨c, k, -⟩ := ((m'.pts _).1 ⟨x, rfl⟩).1
  obtain ⟨I, n, -⟩ := m'.imm x
  have j := aevalEqDiagonal (IntegralExpansions.P.matrixInProof_181 I) (.mk0 2 two_ne_zero) x
  rw [map_mul] at n
  nth_rw 1 [e.minpolyIdentity.2.2.2] at j
  rw [(e.act _).2.2, (e.act x).1, aevalEqDiagonal (IntegralExpansions.P.matrixInProof_181 _), ← (e.act x).2.2, ← e.minpolyIdentity.2.2.2, mul_left_inj' (right_ne_zero_of_mul n), e.n] at j
  replace j := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) ((Nat.cast_pow _ _).trans (j.trans (Nat.cast_pow 2 _).symm)))
  refine ⟨⟨h1, (Fintype.card_congr e.κ).trans_le h2, le_trans (ge_of_eq ((m.hDegreeEqE.2 _ ((e.minpolyIdentity.2.2.1 c).1 k)).symm.trans (Eq.trans
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl) (m'.hDegreeEqE.2 c k)))) h3, e.n.trans_le h4,
    (Nat.eq_of_mul_eq_mul_right T.n.succ_pos (Nat.succ_injective j)).ge.trans h5, ?_⟩, fun I => ?_⟩
  · rintro _ _ _ b q ⟨y, rfl⟩
    obtain ⟨y', z⟩ := h6Impl () (inlEqPow m' y ∘ e.κ.symm) () (b ∘ e.κ.symm) (fun P Q p p' => by
      have := q _ _ (matrixRename (e.κ.symm.prodCongr (.refl _)) p) (matrixRename (e.κ.symm.prodCongr (.refl _)) p')
      simp only [PureShimuraBounds.ev, eval_rename] at this
      exact this)
      ⟨e.x y, _root_.funext fun i => by simp [minpolyIdentityActEq e]⟩
    exact ⟨e.x.symm y', _root_.funext fun i => by simp [minpolyIdentityActEq e, z]⟩
  · obtain ⟨P, p, q⟩ := h7 fun b => e.κ (I (b.cast (congrArg (· + 1) e.n.symm)))
    refine ⟨_, matrixRename e.κ.symm p, ?_⟩
    rw [e.minpolyIdentity.2.2.2, q, comp_aeval_apply, aeval_rename]
    exact congrArg (aeval · P) (_root_.funext fun i => by simp [e.minpolyIdentity.1])
theorem inrGt_3 {D : Dt} {o : SubgroupMatRangeMatData T D} {C : D.BaseBaseIsAlgebraicYData} {M} (h : Is o 1 C M m) (c : Fintype.card m.κ ≤ R) : C.r M ≤ R ∧ ∃ a ≤ R,
    ∃ f : m.κ → Fin a → Fin (C.r M), ∀ x, ∃ s ≠ 0, ∀ i, inlEqPow m x i = s * ∏ k, C.θ M (o.pr x) (f i k) := by
  obtain ⟨a, e, v, -⟩ := h.aevalIdentity_18
  have k : Fintype.card m.κ = C.r M ^ (a + 1) := by simpa using Fintype.card_congr e
  refine ⟨(Nat.le_self_pow a.succ_ne_zero _).trans (k ▸ c), (le_or_gt (C.r M) 1).elim (fun l => ⟨0, R.zero_le, fun _ => Fin.elim0, fun x => ?_⟩)
    fun l => ⟨_, (Nat.lt_pow_self l).le.trans (k ▸ c), e, fun x => (v x).imp fun s q => ?_⟩⟩
  · obtain ⟨j, n⟩ := m.valueNeZero_12 x
    exact ⟨_, n, fun i => by rw [Fintype.card_le_one_iff.1 (k.trans_le (pow_le_one' l _)) i j, Fin.prod_univ_zero, mul_one]; rfl⟩
  · rw [MBImpl.adjoinIff] at q
    exact ⟨fun z => let ⟨i, n⟩ := m.valueNeZero_12 x; n (by rw [q, z, zero_mul]), q⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem matrixGt_84 (B : ContainsSpecialLinearImpl R) (L : matrixInProof_25 T T') {e : m.κ → ℕ} {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ}
    {f : m.κ → Fin a → Fin r} {f' : m'.κ → Fin a' → Fin r'} {π : T'.X → Y} (p : ∀ x, π x ∈ U) (injectiveIdentity : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y)
    (v : ∀ x, ∃ s ≠ 0, ∀ i, inlEqPow m (L.l x) i = s * ∏ k, θ (π x) (f i k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, inlEqPow m' x i = s * ∏ k, θ' (π x) (f' i k))
    (g : ElimCardValuationSubringCondition R (MatrixCardCondition U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R ∧ Fintype.card m'.κ ≤ R ∧ ∀ i, e i ≤ R) :
    ElimCardValuationSubringCondition (A 1 R) fun u : Unit × _ => u.2 ∈ matrixInProof_121 m m' L e := by
  have k : ∀ x t (s : ℂ), s ≠ 0 → ((idealSpan e (inlEqPow m (L.l x))).eval t = 0 ↔ ∑ i, (∏ k, (s • θ (π x)) (f i k)) * t ^ e i = 0) := fun x t s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [idealSpan, Polynomial.eval_finset_sum, q, Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum, c0, n]
  rw [show (fun u : Unit × _ => u.2 ∈ matrixInProof_121 m m' L e) = fun u => ∃ p q s, MatrixCardCondition U θ' θ (p, q) ∧ ¬ s = 0 ∧ (∀ i, u.2 (.inl i) = s * ∏ k, p (f' i k)) ∧
      ∑ i, (∏ k, q (f i k)) * u.2 (.inr ()) ^ e i = 0 from _root_.funext fun u => propext ⟨?_, ?_⟩]
  · generalize MatrixCardCondition U θ' θ = G at g
    have : mulIdentity (cardGt B) r 0 := ⟨l.1⟩
    have : mulIdentity (cardGt B) r' 0 := ⟨l.2.1⟩
    have : mulIdentity (cardGt B) a 0 := ⟨l.2.2.1⟩
    have : mulIdentity (cardGt B) a' 0 := ⟨l.2.2.2.1⟩
    have : mulIdentity (cardGt B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2.1⟩
    have : mulIdentity (cardGt B) (Fintype.card m'.κ) 0 := ⟨l.2.2.2.2.2.1⟩
    have : ∀ i, mulIdentity (cardGt B) (e i) 0 := fun i => ⟨l.2.2.2.2.2.2 i⟩
    have := (logDet.subringLinearMap (s := cardGt B) g).comp
    exact addSubmonoidImp B
  · rintro ⟨x, q, z⟩
    obtain ⟨s, n, w⟩ := v' x
    exact ⟨_, _, s, ⟨_, p x, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (congrFun q i).trans (by rw [w, one_smul]), (k x _ 1 one_ne_zero).1 z⟩
  · rintro ⟨_, _, s, ⟨y, b, t', t, n', n, ⟨⟩⟩, s0, q, z⟩
    obtain ⟨x, w⟩ := injectiveIdentity y b
    obtain ⟨c, c0, w'⟩ := v' x
    refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0) • x, _root_.funext fun i => (q i).trans (Eq.trans ?_ (renameEqAeval _ x i).symm),
      (k _ _ t n).2 (by rwa [w])⟩
    rw [show T'.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
    simp [Finset.prod_mul_distrib, mul_assoc]
theorem finiteDimensionalEqFinrank (colLeSpan : ContainsSpecialLinearCardCondition) (g : submoduleCompletion F) (mvPolynomialMemP : CardAlgebraicIndependentCondition F) (existsNeZeroInjective : GeneralPositionMatrixCondition F) (L : matrixInProof_25 T T') (h : modelInProof_2 m' R) (c : Fintype.card m.κ ≤ R)
    (c' : Fintype.card (m'.κ ⊕ Unit) ≤ R) (d : ElimCardValuationSubringCondition R fun u : Unit × _ => u.2 ∈ matrixInProof_121 m m' L fun i => Fintype.equivFin m.κ i) :
    ∃ L' : matrixInProof_25 T T', L'.l = L.l ∧ L'.b ≤ A 2 (A 9 R) ∧ Ls m' (F (A 2 (A 1 (A 1 (A 9 R))))) m L' := by
  obtain ⟨ξ, mvPolynomialInProof_10⟩ := (mvPolynomialMemP T' m' R h).2.1
  have B := factorialBound (j := 9) h.1
  have comapIffValuation := evalEqFderiv m m' L (Fin.val_injective.comp (Fintype.equivFin m.κ).injective) mvPolynomialInProof_10 (fun i => (Fin.is_lt _).le) (powIdentity_2 c) (powIdentity_2 c') (D := A 1 (A 9 R))
    (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (monotoneInProof.iterate 24 ((Nat.le_mul_self _).trans (idealLeValuationBound _))).trans (powBoundUnfold B (k := 25)))
    (((colLeSpan Unit _ R _ () h.1 (P.starIdentity h.1 (k := 0)) c' d).2 _ (Set.mem_insert _ _)).2 (·.elim)).le
  have wt := fun z (q : submonoidAbsoluteValue (A 1 (A 9 R)) (inlEqPow m' ξ, z)) => (ForAllDataInProof.intermediateFieldInProof_10 (m'.κ → ℂ) ℂ _ (factorialBound (factorialBound B)) (powIdentity_2 (powIdentity_2 (powIdentity_2 (by simpa [contDiffAtEqFderiv, LstSubgroupCondition.ι] using h.2.1))))
    (P.starIdentity (factorialBound (factorialBound B)) (k := 1)) _ (mvPolynomialEval_30 (factorialBound B) (powIdentity_2 (powIdentity_2 h.2.1))) () _ _ q).2 (haveIToSubtype _).countable
  haveI := (haveIToSubtype (R := A 1 (A 9 R)) (inlEqPow m' ξ)).to_subtype
  obtain ⟨N, W, e⟩ := (Set.Finite.of_injOn (f := fun (W : m.κ → T'.R) i => T'.ev ξ (W i))
    (t := {u | ∀ i, u i ∈ {c | submonoidAbsoluteValue (A 1 (A 9 R)) (inlEqPow m' ξ, c)}}) (s := {W | ∃ s, ∀ i, T'.matrixInProof_16 ((A 9 R + 1) * Fintype.card m.κ) (W i) ∧
    T'.ev ξ (W i) = s * inlEqPow m (L.l ξ) i ∧ submonoidAbsoluteValue (A 1 (A 9 R)) (inlEqPow m' ξ, T'.ev ξ (W i))}) (fun _ ⟨_, q⟩ i => (q i).2.2)
    (fun _ _ _ _ q => _root_.funext fun i => mvPolynomialInProof_10 (congrFun q i)) (Set.Finite.pi' fun _ => haveIToSubtype _)).fin_embedding
  choose s w using fun a => e.le ⟨a, rfl⟩
  obtain ⟨_, ⟨i, -⟩, _, q⟩ := comapIffValuation ξ
  obtain ⟨L', l1, analyticAtInProof, l2Impl, expLeNorm⟩ := mk m L mvPolynomialInProof_10 (Nat.mul_pos (Nat.succ_pos _) (Fintype.card_pos_iff.2 ⟨i⟩)) W (fun a => ⟨s a, fun i => ⟨(w a i).1, (w a i).2.1⟩⟩)
    fun y => let ⟨_, n, q⟩ := comapIffValuation y; let ⟨a, z⟩ := e.ge q; ⟨a, by rwa [z]⟩
  refine ⟨L', l1, analyticAtInProof.trans_le (evalGtIdentity B (ad (j := 0) B le_rfl (P.starIdentity B (k := 1))) (powIdentity_2 (powIdentity_2 c))), l2Impl.trans_le (le_trans ?_ ((finrankEqSubmodule (j := 0) (factorialBound (factorialBound (factorialBound B))) (wt _ (q i).2.2).2 (powIdentity_2 (powIdentity_2 (powIdentity_2 (powIdentity_2 (powIdentity_2 c)))))).trans
    ((monotoneIterateOfIdLeLtAckRightLe (by omega)).trans (g.le _)))), fun a i => (expLeNorm a i).elim fun b z => z ▸ (existsNeZeroInjective T' m' _ (modelInProof_7 h (powIdentity_2 (powIdentity_2 (powIdentity_2 (powIdentity_2 le_rfl))))) _).1 ξ mvPolynomialInProof_10
      (wt _ (w b i).2.2).1⟩
  have := Nat.card_le_card_of_injective (fun a i => (⟨_, (w a i).2.2⟩ : {c | submonoidAbsoluteValue (A 1 (A 9 R)) (inlEqPow m' ξ, c)}))
    fun a b z => W.injective (_root_.funext fun i => mvPolynomialInProof_10 (congrArg Subtype.val (congrFun z i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := m.κ), Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
  exact this
theorem canPowIdentity (toLexIdentity : HeckeFrobenius.SubalgebraTopCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (g : submoduleCompletion F) {S : EvenAevalIdentityValuationData} (nm : ExplicitInequalitiesImpl F S) (mvPolynomialMemP : CardAlgebraicIndependentCondition F) (existsNeZeroInjective : GeneralPositionMatrixCondition F) : SubalgebraTopCondition_2 (casesZero F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 natDegreeEqQ
  obtain ⟨⟨B, -, ⟨p, t, l⟩, ms, -⟩, B₁, -, ⟨p₁, t₁, l₁⟩, ms₁, -⟩ := And.intro I.sz I₁.sz
  obtain ⟨T', m', e, L, can, pr, differentiableAtGtTop⟩ := toLexIdentity D _ M T o m p t I.is D₁ _ M₁ T₁ o₁ m₁ p₁ t₁ I₁.is α z natDegreeEqQ
  have u : ∀ R, R ≤ F R := fun R => (powIdentity_2 le_rfl).trans (g.le R)
  have ms' := notForallPts e ms₁
  obtain ⟨⟨r1, a, a1, f, v⟩, r2, a', a2, f', v'⟩ := And.intro (inrGt_3 I.is (ms.1.2.1.trans (u R))) (inrGt_3 I₁.is (ms₁.1.2.1.trans (u R)))
  obtain ⟨L', l1, analyticAtInProof, l2Impl, expLeNorm⟩ := finiteDimensionalEqFinrank colLeSpan g mvPolynomialMemP existsNeZeroInjective L (modelInProof_7 ms'.1 (powIdentity_2 (u R))) (powIdentity_2 (ms.1.2.1.trans (u R))) (Fintype.card_sum.trans_le
    (ad (j := 0) (B.1.trans (u R)) (ms'.1.2.1.trans (u R)) (P.starIdentity (B.1.trans (u R)) (k := 1)))) (matrixGt_84 (B.1.trans (u R)) L (π := fun x => o₁.pr (e.x x))
      (f' := fun i => f' (e.κ i)) (fun _ => stepMembershipMem _) (fun y k => ⟨e.x.symm (o₁.sec y), fun u => by
        rw [(e.act _).1, e.x.apply_symm_apply]; exact ((o₁.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o₁.sc y k).1⟩) (fun x => by simpa only [pr] using v (L.l x))
      (fun x => (v' (e.x x)).imp fun _ => And.imp_right fun q i => (minpolyIdentityActEq e x i).trans (q _)) (nm.grImpl _ _ α z _ _ R B₁ B ⟨p₁, t₁, l₁⟩ ⟨p, t, l⟩ s1 s2 ⟨natDegreeEqQ.lie, natDegreeEqQ.cenImpl, natDegreeEqQ.mem⟩)
      ⟨r1, r2, a1, a2, ms.1.2.1.trans (u R), ms'.1.2.1.trans (u R), fun i => (Fin.is_lt _).le.trans (ms.1.2.1.trans (u R))⟩)
  have k : F (A 2 (A 1 (A 1 (A 9 (A 1 (F R)))))) ≤ casesZero F R := by
    rw [addIdentity_4, addIdentity_4, addIdentity_4, addIdentity_4]
    exact (g.mono (powBoundInProof_5 g (n := 2) (by omega) _)).trans (Function.monotone_iterate_of_id_le u (show 4 ≤ 99 by omega) R)
  exact ⟨T', m', e, L', can, ms', ⟨l2Impl.trans k, fun a i => impImpLeft (expLeNorm a i) k⟩, analyticAtInProof.trans (by rw [addIdentity_4, addIdentity_4]; exact leRflSuccLe g (by omega)), l1 ▸ pr, differentiableAtGtTop⟩
theorem msInProof {S : EvenAevalIdentityValuationData} (h : SubalgebraTopCondition_2 F S) : M.SubalgebraTopCondition F S := fun D M T o m R I D₁ M₁ T₁ o₁ m₁ α z I₁ s1 s2 natDegreeEqQ _ =>
  let ⟨T', m', e, L, a, b, c, _, d⟩ := h D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 natDegreeEqQ; ⟨T', m', e, L, a, b, c, d⟩
end PureShimuraBounds.M.AndMaxSizeTheory

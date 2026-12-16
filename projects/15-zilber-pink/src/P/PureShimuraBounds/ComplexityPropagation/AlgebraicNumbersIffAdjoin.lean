import P.IntegralShimuraModels.MaximalSpecialFiniteness.ToBilinApplyToBilin

set_option autoImplicit false
noncomputable section
namespace PureShimura.matrixInProof_3.TopAdjoinIUnionTheory
open Matrix PureShimura.LT PureShimura.LT.A PureShimura.Lie PureShimura.L Complex Submodule
open Top (dualNumber submoduleInProof_22)
variable {D : Dt} {E : dualNumber} {p : submoduleInProof_22 D E} {x : MatrixMvPolynomialCondition D.n ℂ} {𝔱 : CoeffConstantZeroCondition D.n}

theorem aIdentity_16 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (K : Subfield ℂ) (k : Countable K) {c : ℂ} (h : ∀ σ : valuationSubringArithmeticAction, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K k
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, s, rfl⟩; exact h σ s))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s, -, ⟨L, _, l1, l2Impl⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s _)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (l2Impl 0 1)
  exact (e.trans (div_one c) : q.1 = c) ▸ q.2
theorem starStarMulEq (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (cm : FiniteDimensionalStarCondition E) {K : dualNumber} (l : K ≤ E) {c : ℂ} (h : ∀ σ : valuationSubringArithmeticAction, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K :=
  have := cm.1
  aIdentity_16 a2 K.toSubfield ((Module.finBasis ℚ E).equivFun.injective.comp (IntermediateField.inclusion_injective l)).countable h
theorem intermediateFieldAdjoin_34 (i : IsIntegral ℚ I) : FiniteDimensionalStarCondition (IntermediateField.adjoin ℚ {I}) := by
  have m := IntermediateField.mem_adjoin_simple_self ℚ I
  refine ⟨IntermediateField.adjoin.finiteDimensional i, ⟨I, m, by simp⟩, fun σ a k => ?_⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    obtain rfl : a = I := k
    obtain e | e : σ I = I ∨ σ I = -I := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, I_sq, map_neg, map_one])
    exacts [⟨e.symm ▸ m, by simp [e]⟩, ⟨e.symm ▸ neg_mem m, by simp [e]⟩]
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem valueEqZero_1057 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (Fin r → ℤ)} {v : Fin r → ℤ} (c : TwoNegPosLieSubalgebraData A) (subIsSymm : Aᵀ = A)
    (ne : ∃ μ ∈ 𝓜, μ ≠ 0) (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (z : ∀ μ ∈ 𝓜, v ⬝ᵥ μ = 0) (l) : (v ᵥ* A) l = 0 := by
  have u := c.con {l | ∃ μ ∈ 𝓜, μ l ≠ 0} (let ⟨μ, a, b⟩ := ne; let ⟨l, d⟩ := Function.ne_iff.1 b; ⟨l, μ, a, d⟩)
    fun i ⟨μ, a, b⟩ j d => (eq_or_ne (μ j) 0).elim (fun e => ⟨_, h μ a i, by
      show μ j - A j ⬝ᵥ Pi.single i (μ i) ≠ 0
      rw [dotProduct_single, e, zero_sub, neg_ne_zero, show A j i = A i j from congrFun₂ subIsSymm i j]
      exact mul_ne_zero d b⟩) fun e => ⟨μ, a, e⟩
  obtain ⟨μ, a, b⟩ := u.ge (Set.mem_univ l)
  have := z _ (h μ a l)
  rw [dotProduct_sub, z μ a, zero_sub, neg_eq_zero, dotProduct_mulVec, dotProduct_single] at this
  exact (mul_eq_zero.1 this).resolve_right b
theorem comapIdentityIff (al : p.ForAllDataInProof) : x ∈ T p ↔ ∀ σ, B D.L (S σ (comapIdentity D.y₀)) x = 0 := by
  refine ⟨fun h σ => valueEqZero_345 (coeffIffXIdentity p σ _ (comapIdentityMembership_3 p)) h, fun h => xMembership_34 fun t a => ?_⟩
  let V := LinearMap.ker (dotProductEquiv ℂ _ (isKillingDistinct D.L ℂ *ᵥ B D.L t x))
  refine eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (dotProduct_eq_zero_iff.1 (all p (V := V) fun j σ y m => ?_))
  obtain ⟨q, R⟩ := cardEqNatDegree D.mem (eqOrNeExactsMem p j)
  refine mem_comap.1 (R.span.trans ((span_le (p := V.comap (S σ))).2 fun y c => ?_) m)
  show (isKillingDistinct D.L ℂ *ᵥ B D.L t x) ⬝ᵥ S σ y = 0
  rw [dotProduct_comm]
  obtain ⟨i, rfl⟩ | ⟨-, v, v0, -, w⟩ := c
  · have := vecMulTransposeDotProductMulVecEq (L := D.L) t (S σ (differentiableAtGtIntegral (p.P j) i)) x
    rw [← fderivIdentityEvalEq, valueEqZero_345 a (coeffIffXIdentity p σ _ (coeffIffSubmoduleMembershipMem p j i)), zero_dotProduct, eq_comm, neg_eq_zero] at this
    exact this
  obtain ⟨τ, d⟩ : ∃ τ, v ⬝ᵥ (p.P j).μ τ ≠ 0 := by_contra fun z => by
    obtain ⟨l, analyticAtInProof⟩ := valueNeZero_143 (p.P j) v0
    exact analyticAtInProof (Int.cast_eq_zero.2 (valueEqZero_1057 (𝓜 := Set.range (p.P j).μ) (p.P j).aevalIff_3.1 (p.mulEqPow_2 j).2.1
      (Set.exists_range_iff.2 (p.mulEqPow_2 j).2.2.2) (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩)
      (Set.forall_mem_range.2 fun τ => by_contra fun d => z ⟨τ, d⟩) l))
  have e := congrArg (fun u => S σ (S τ.symm u)) (w.torsionPoints p.cm τ)
  simp only [mulVecDotProductEq_2, mapMulMulVecEq, xIdentity_12] at e
  refine detPos_2 (b := 0) e ?_ ((add_zero _).trans_ne ((map_ne_zero σ).2 ((map_ne_zero τ.symm).2
    (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)))))
  rw [evalInProof, valueEqZero_345 (coeffIffXIdentity p σ _ (coeffIffXIdentity p _ _ (comapIdentityMembership_3 p))) a, symmApplyApplyApplySymmApplyEq, h]
  simp
theorem aevalIffIdentity_16 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (al : p.ForAllDataInProof) (b : ContainsSpecialLinearImpl D D.y₀ 𝔱) : 𝔱 = aevalIff_2 (T p) :=
  have le : 𝔱 ≤ aevalIff_2 (T p) := fun _ m => (comapIdentityIff al).2 fun σ => valueEqZero_49 (V := ⊥) (fun u c w d => by
    rw [← mulVecDotProductEq_4, (b.2.1 u).1 c w d]; exact valueEqZero_245) (integralBoundMembership_3 σ _ (comapIdentityIffSubmodule.2 b.1.2.2)) (integralBoundIff.2 m)
  le.antisymm fun a m => (b.2.1 a).2 fun c d => (containsSpecialLinear_4 a2 a).1 m c (le d)
theorem cenIdentity_2 {c} (b : ContainsSpecialLinearImpl D c 𝔱) : D.cenImpl 𝔱 = 𝔱 := Submodule.ext fun a =>
  cenIff.trans ((b.2.1 a).trans (forall₂_congr fun x _ => by rw [mulVecDotProductEq, neg_eq_zero])).symm
theorem existsCoeffIffRefl (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {a} (m : a ∈ aevalIff_2 (T p)) (j i) : ∃ l ∈ E, B D.L (A.idealEqFinrank a) ((p.P j).e i) = l • (p.P j).e i := by
  obtain ⟨l, e⟩ := (coeffIff p).1 m j (.refl ℂ) i
  replace e : B D.L (A.idealEqFinrank a) ((p.P j).e i) = l • (p.P j).e i := e.symm
  refine ⟨l, starStarMulEq a2 p.cm le_rfl fun σ s => ?_, e⟩
  have := congrArg (S σ) e
  rw [mulVecDotProductEq_2, mapRatCastMatrixEq, mapMulMulVecEq, show S σ ((p.P j).e i) = (p.P j).e i from funext fun k => s _ ((triImpl _).toSubmoduleInProof_2 i k), e] at this
  exact (smul_left_injective ℂ ((triImpl _).e0 i) this).symm
theorem eLeK (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) {K : dualNumber} (le : K ≤ E) (j i) {Γ : Set (MatrixMvPolynomialCondition D.n ℚ)} (g : aevalIff_2 (T p) ≤ span ℚ Γ) (g' : ∀ a ∈ Γ, a ∈ aevalIff_2 (T p))
    (h : ∀ a ∈ Γ, ∀ l ∈ E, B D.L (A.idealEqFinrank a) ((p.P j).e i) = l • (p.P j).e i → l ∈ K) : E ≤ K := fun z hEMembership_4 => starStarMulEq a2 p.cm le fun σ s => by
  have t := triImpl (p.P j)
  have h2 : B D.L (differentiableAtGtIntegral (p.P j) i) ((p.P j).e i) ≠ 0 := (t.evalIdentity_22 i).trans_ne (smul_ne_zero two_ne_zero (t.e0 i))
  have ind : ∀ V : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ), (∀ a ∈ Γ, A.idealEqFinrank a ∈ V) → differentiableAtGtIntegral (p.P j) i ∈ V := fun V h =>
    integralBoundLeLinearMap.2 (fun u c => (span_le (p := aevalIff_2 V)).2 h (g c)) ((integralBoundEqV a2 (coeffIffXIdentity p)).ge (coeffIffSubmoduleMembershipMem p j i))
  obtain ⟨a, m, l, lE, analyticAtInProof, e⟩ : ∃ a ∈ Γ, ∃ l ∈ E, l ≠ 0 ∧ B D.L (A.idealEqFinrank a) ((p.P j).e i) = l • (p.P j).e i := by_contra fun z =>
    h2 (ind (LinearMap.ker ((B D.L).flip ((p.P j).e i))) fun a m => let ⟨l, lE, e⟩ := existsCoeffIffRefl a2 (g' a m) j i
      e.trans (smul_eq_zero_of_left (by_contra fun d => z ⟨a, m, l, lE, d, e⟩) _))
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (mem_comap.1 (ind ((ℂ ∙ ((p.P j).e i, S σ ((p.P j).e i))).comap
    (((B D.L).flip ((p.P j).e i)).prod ((B D.L).flip (S σ ((p.P j).e i))))) fun a m => by
      obtain ⟨l, lE, e⟩ := existsCoeffIffRefl a2 (g' a m) j i
      have := congrArg (S σ) e
      rw [mulVecDotProductEq_2, mapRatCastMatrixEq, mapMulMulVecEq, s l (h a m l lE e)] at this
      exact mem_comap.2 (mem_span_singleton.2 ⟨l, Prod.ext e.symm this.symm⟩)))
  have c1 : c • (p.P j).e i = B D.L (differentiableAtGtIntegral (p.P j) i) ((p.P j).e i) := congrArg Prod.fst hc
  have c2 : c • S σ ((p.P j).e i) = B D.L (differentiableAtGtIntegral (p.P j) i) (S σ ((p.P j).e i)) := congrArg Prod.snd hc
  have pl := ((p.mulEqPow_2 j).1 σ).resolve_right fun z => smul_ne_zero (left_ne_zero_of_smul (c1.trans_ne h2)) (valueNeZero_22 (t.e0 i)) (c2.trans (by
    rw [evalEqCoeff_2, evalInProof, show B D.L (S σ ((p.P j).e i)) ((p.P j).e i) = 0 from (z i i).1,
      show B D.L (S σ ((p.P j).e i)) ((p.P j).f i) = 0 from (z i i).2]
    simp))
  have sk : star l = -l := (equivPerm_3 D.mem (t := isAdicCompleteIdeal a) (injectiveComapIdentity ((comapIdentityIdentity_3 _ _).trans ((valueEqZero_345 (comapIdentityMembership_3 p) (g' a m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 (t.e0 i) e
  have subringInProof_19 : star z ∈ E := (p.cm.2.2 cjImpl z hEMembership_4).1
  have e1 := pl _ (add_mem hEMembership_4 subringInProof_19) (by rw [star_add, star_star, add_comm])
  have e2 := pl _ (div_mem (sub_mem hEMembership_4 subringInProof_19) lE) (by rw [star_div₀, star_sub, star_star, sk, div_neg, ← neg_div, neg_sub])
  rw [map_div₀, s l (h a m l lE e), div_left_inj' analyticAtInProof, map_sub] at e2
  rw [map_add] at e1
  linear_combination (e1 + e2) / 2
theorem algebraicNumbersIffAdjoin {n r : ℕ} {L : LieLattice n} {J U} {A : Matrix (Fin r) (Fin r) ℤ} {P P' : IntermediateFieldMatrixSubmoduleData L J E A U} (F : P.FullImpl)
    (h : ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i) : P'.FullImpl := fun σ => (F σ).imp_right fun z i j => by
  obtain ⟨l, a, -⟩ := h i
  obtain ⟨m, b, c⟩ := h j
  have z1Impl : B L (S σ (P.e i)) (P.e j) = 0 := (z i j).1
  have z2Impl : B L (S σ (P.e i)) (P.f j) = 0 := (z i j).2
  rw [c, map_smul, smul_eq_zero_iff_right (left_ne_zero_of_smul (b.symm.trans_ne (P'.mem j).1))] at z2Impl
  show B L (S σ (P'.e i)) (P'.e j) = 0 ∧ B L (S σ (P'.e i)) (P'.f j) = 0
  rw [a, b, mapMulMulVecEq, map_smul (B L), LinearMap.smul_apply, LinearMap.smul_apply, map_smul, z1Impl, z2Impl, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end PureShimura.matrixInProof_3.TopAdjoinIUnionTheory

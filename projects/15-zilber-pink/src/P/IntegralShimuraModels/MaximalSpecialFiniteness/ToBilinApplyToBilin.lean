import P.PureShimuraVarieties.AdelicGaloisAction.InclTop
import P.PureShimuraVarieties.LieLattices.ContainsSpecialLinear
import P.PureShimuraVarieties.AdelicGaloisAction.DiagonalConstMulVecMemRootSetOfNe
import P.PureShimuraVarieties.AdelicGaloisAction.OneLtLog

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.matrixInProof_3.TopAdjoinIUnionTheory
open Matrix PureShimura.LT PureShimura.LT.A PureShimura.Lie PureShimura.L Complex Submodule
open Module (finrank)
open Top (dualNumber submoduleInProof_22)
variable {D : Dt} {E : dualNumber} (p : submoduleInProof_22 D E) {V : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)} {t x y : MatrixMvPolynomialCondition D.n ℂ} {i j : Fin p.m} {σ : valuationSubringArithmeticAction}

theorem fderivEqZero (d : i ≠ j) (a : x ∈ integralBound (p.U i)) (b : y ∈ integralBound (p.U j)) : B D.L x y = 0 := valueEqZero_49 (V := ⊥) (fun u c w e => by
  rw [← mulVecDotProductEq_4, cenIff.1 (p.sum.2 j i d.symm e) u c]; exact funext fun _ => Rat.cast_zero) a b
theorem topLePow (h : ∀ j, integralBound (p.U j) ≤ V) (x) : x ∈ V :=
  integralBoundLeLinearMap.2 (fun _ m => iSup_le (a := aevalIff_2 V) (fun j _ c => h j (integralBoundIff.2 c)) (p.sum.1.ge m)) (Top.U.integralBoundEqTop x)
theorem eqOrNeExactsMem (j) (x) : ∀ y ∈ W (p.P j), B D.L x y ∈ W (p.P j) := iffSubmoduleMemIInf_3.1 (topLePow p (fun i u a => iffSubmoduleMemIInf_3.2 fun y b => by
  obtain rfl | d := eq_or_ne i j
  exacts [colLeSpan _ a b, mvPolynomialEqSum (fderivEqZero p d a (submoduleLeIntegralBound _ b))]) x)
theorem toFunFinsupp (j σ i) : S σ ((p.P j).e i) ∈ integralBound (p.U j) := (p.P j).gen.1.2 σ i
theorem xEqZero_4 (h : ∀ j σ i, B D.L x (S σ ((p.P j).e i)) = 0) : x = 0 := xEqZero_2 D.mem (ext_iff_mulVec.2 fun y =>
  (LinearMap.mem_ker.1 (topLePow p (V := LinearMap.ker (B D.L x)) (fun j => A.gen _ (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (evalInProof x u v).trans (by rw [a, b]; simp)) (h j)) y)).trans (zero_mulVec _).symm)
theorem all (h : ∀ j σ, ∀ x ∈ W (p.P j), S σ x ∈ V) (x) : x ∈ V := topLePow p (fun j => by
  have k : ∀ u, rangeLeStar (W (p.P j)) ≤ (rangeLeStar (W (p.P j))).comap (B D.L u) := fun u => subgroupSubfieldSubset fun σ y c => by
    rw [mem_comap, evenRankSingleEq]; exact submoduleSubsetSpanMem_5 σ (eqOrNeExactsMem p j _ y c)
  exact (A.gen (p.P j) (W := rangeLeStar (W (p.P j))) (fun u _ y b => show B D.L u y ∈ _ from k u b) fun σ i => submoduleSubsetSpanMem_5 σ (submoduleMembership_5 i)).trans
    (subgroupSubfieldSubset (h j))) x
def T : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) := ⨅ (j) (σ) (i), (ℂ ∙ S σ ((p.P j).e i)).comap ((B D.L).flip (S σ ((p.P j).e i)))
theorem coeffIff : t ∈ T p ↔ ∀ j σ i, ∃ a : ℂ, a • S σ ((p.P j).e i) = B D.L t (S σ ((p.P j).e i)) := by
  simp [T, mem_iInf, mem_span_singleton]
theorem coeffIffXIdentity : SubalgebraInsertCondition (T p) := fun ρ t h => (coeffIff p).2 fun j σ i =>
  let ⟨a, e⟩ := (coeffIff p).1 h j (σ.trans ρ.symm) i
  ⟨ρ a, by rw [← xIdentity_8 ρ (S σ _), ← mulVecDotProductEq_2, ← mapMulMulVecEq, symmApplyApplyApplySymmApplyEq ρ.symm, e]⟩
theorem comapIdentityMembership_3 : comapIdentity D.y₀ ∈ T p := (coeffIff p).2 fun _ σ i => ⟨_, (torsionPoints _ σ i).symm⟩
theorem coeffIffSubmoduleMembershipMem (j k) : differentiableAtGtIntegral (p.P j) k ∈ T p := (coeffIff p).2 fun i σ l => by
  have m : differentiableAtGtIntegral (p.P j) k ∈ W (p.P j) := submoduleMembership_11 (submoduleMembership_5 k) (submoduleMembership_9 k)
  obtain rfl | d := eq_or_ne j i
  · by_cases q : A.valuationSubringInProof E σ (.refl ℂ)
    · exact (triToSubmoduleMap p.cm q).elim (fun h => ⟨_, ((h _ _ (singleInProof_14 _ l)).2 k).symm⟩) fun h => ⟨_, ((h _ _ (singleInProof_14 _ l)).2 k).symm⟩
    · exact ⟨0, (zero_smul _ _).trans ((triImpl _).mvPolynomialNeAeval (p.mulEqPow_2 j).1 (fun z => q z.symm) m (submoduleMembership_5 l)).symm⟩
  · exact ⟨0, (zero_smul _ _).trans (fderivEqZero p d (submoduleLeIntegralBound _ m) (toFunFinsupp p i σ l)).symm⟩
variable {p}
theorem valueEqZero_345 (a : t ∈ T p) (b : x ∈ T p) : B D.L t x = 0 := xEqZero_4 p fun j σ i => by
  obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro ((coeffIff p).1 a j σ i) ((coeffIff p).1 b j σ i)
  have := evalInProof (L := D.L) t x (S σ ((p.P j).e i))
  rw [← e, ← e', map_smul, map_smul, ← e, ← e', smul_comm] at this
  exact (add_eq_right.1 this.symm)
theorem xMembership_34 (h : ∀ t ∈ T p, B D.L t x = 0) : x ∈ T p := (coeffIff p).2 fun j σ i => by
  obtain ⟨q, R⟩ := cardEqNatDegree D.mem (eqOrNeExactsMem p j)
  obtain ⟨c, e⟩ := R.line _ _ (B D.L (S σ.symm x) ((p.P j).e i)) (by simp) (singleInProof_14 _ i) ((triImpl _).e0 i)
    ⟨eqOrNeExactsMem p j _ _ (submoduleMembership_5 i), fun k => by
      rw [evalInProof, (singleInProof_14 _ i).2, map_smul, evenRankSingleEq, h _ (coeffIffXIdentity p _ _ (coeffIffSubmoduleMembershipMem p j k)), map_zero, map_zero, LinearMap.zero_apply, zero_add]⟩
  exact ⟨σ c, by rw [evenRankSingleEq, ← e, mapMulMulVecEq]⟩
theorem sumIdentity_313 (a : t ∈ T p) (j) : ∃ c : Fin (p.r j) → ℂ, ∀ v x, arithmeticRoth (p.P j) v x → B D.L t x = (∑ k, v k * c k) • x := by
  choose c e using (coeffIff p).1 a j
  exact ⟨_, fun v x h => h.tor (fun i => (e (.refl ℂ) i).symm) fun i => ⟨c (cjImpl.trans (.refl ℂ)) i, by
    rw [show (p.P j).f i = _ from (triImpl _).SubringMonoCondition i (.refl ℂ), map_smul, ← e, smul_comm]⟩⟩
theorem detPos_2 {a b : ℂ} (h : B D.L t x = a • x) (h' : B D.L t y = b • y) (d : a + b ≠ 0) : x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ y = 0 := by
  have := vecMulTransposeDotProductMulVecEq (L := D.L) t x y
  rw [← fderivIdentityEvalEq, ← fderivIdentityEvalEq, h, h', smul_dotProduct, mulVec_smul, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left d

def univIdentity_2 (x : MatrixMvPolynomialCondition D.n ℂ) : Fin 2 → MatrixMvPolynomialCondition D.n ℂ := ![x, S cjImpl x]
def cartanMatrixIdentity (x : MatrixMvPolynomialCondition D.n ℂ) (_ : Fin 1) : MatrixMvPolynomialCondition D.n ℂ := B D.L x (S cjImpl x)
abbrev logLeSubmodule (x : MatrixMvPolynomialCondition D.n ℂ) := rangeLeStar (Set.range (univIdentity_2 x))
abbrev injectiveNeSubmatrix (x : MatrixMvPolynomialCondition D.n ℂ) := rangeLeStar (Set.range (cartanMatrixIdentity x))
theorem germFilter {a b} (c : a ∈ span ℂ (Set.range (univIdentity_2 x))) (e : b ∈ span ℂ (Set.range (univIdentity_2 x))) : B D.L a b ∈ span ℂ (Set.range (cartanMatrixIdentity x)) := by
  have t : B D.L x (S cjImpl x) ∈ span ℂ (Set.range (cartanMatrixIdentity x)) := subset_span ⟨0, rfl⟩
  obtain ⟨⟨r, rfl⟩, s, rfl⟩ := And.intro ((mem_span_range_iff_exists_fun ℂ).1 c) ((mem_span_range_iff_exists_fun ℂ).1 e)
  simp only [Fin.sum_univ_two, show univIdentity_2 x 0 = x from rfl, show univIdentity_2 x 1 = S cjImpl x from rfl, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, fderivIdentity_5, evalEqCoeff_2 (S cjImpl x) x, smul_zero, zero_add, add_zero]
  exact add_mem (smul_mem _ _ (smul_mem _ _ (neg_mem t))) (smul_mem _ _ (smul_mem _ _ t))
theorem mvPolynomialInProof_380 (s : SubalgebraInsertCondition V) (a : x ∈ V) (b : B D.L x (S cjImpl x) ∈ V) : logLeSubmodule x ⊔ injectiveNeSubmatrix x ≤ V :=
  sup_le (fun _ => nMembership_9 .id fun σ => Fin.forall_fin_two.2 ⟨s σ _ a, s σ _ (s cjImpl _ a)⟩) fun _ => nMembership_9 .id fun σ _ => s σ _ b
theorem memSupMapAdd : SubalgebraInsertCondition (logLeSubmodule x ⊔ injectiveNeSubmatrix x) := fun σ w a => by
  obtain ⟨u, b, c, d, rfl⟩ := mem_sup.1 a
  rw [map_add]
  exact add_mem_sup (comapSubmodule_16 σ u b) (comapSubmodule_16 σ c d)
section
variable {v : Fin (p.r j) → ℤ} (h : arithmeticRoth (p.P j) v x)
include h
theorem subInProof_6 : ∀ i, ∃ u, (u = v ∨ u = -v) ∧ arithmeticRoth (p.P j) u (univIdentity_2 x i) := Fin.forall_fin_two.2 ⟨⟨_, .inl rfl, h⟩, _, .inr rfl, h.cjImpl⟩
theorem idealIdentity (i) : univIdentity_2 x i ∈ W (p.P j) := (subInProof_6 h i).choose_spec.2.1
theorem mapMulVecEq (i) : cartanMatrixIdentity x i ∈ W (p.P j) := submoduleMembership_11 h.1 h.cjImpl.1
theorem degreeEqValuation (a : t ∈ T p) (σ i) : ∃ c : ℂ, B D.L t (S σ (univIdentity_2 x i)) = c • S σ (univIdentity_2 x i) :=
  let ⟨_, e⟩ := sumIdentity_313 (coeffIffXIdentity p σ.symm t a) j
  ⟨_, by rw [evenRankSingleEq, e _ _ (subInProof_6 h i).choose_spec.2, mapMulMulVecEq]⟩
theorem traceEqMul_2 : injectiveNeSubmatrix x ≤ T p := fun _ => nMembership_9 .id fun σ _ => coeffIffXIdentity p σ _ (xMembership_34 fun t a => by
  obtain ⟨c, e⟩ := sumIdentity_313 a j
  rw [cartanMatrixIdentity, evalInProof, e _ _ h, e _ _ h.cjImpl]; simp)
theorem memSupMapAddMem (t) (a : t ∈ T p) : ∀ w ∈ logLeSubmodule x ⊔ injectiveNeSubmatrix x, B D.L t w ∈ logLeSubmodule x ⊔ injectiveNeSubmatrix x := fun w b => by
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 b
  rw [map_add, valueEqZero_345 a (traceEqMul_2 h e), add_zero]
  refine mem_sup_left (nMembership_9 (B D.L t) (fun σ i => ?_) c)
  obtain ⟨c, e⟩ := degreeEqValuation h a σ i
  rw [e]
  exact smul_mem _ c (submoduleSubsetSpanMem_5 σ ⟨i, rfl⟩)
variable (v0 : v ≠ 0)
include v0
theorem disjointCen : logLeSubmodule x ⊓ T p = ⊥ := eq_bot_iff.2 fun w a => mulEqZero D.mem (coeffIffXIdentity p cjImpl) (fun w b => mvPolynomialEqSum (valueEqZero_345 (comapIdentityMembership_3 p) b)) w a.2 fun t b => by
  obtain ⟨l, analyticAtInProof⟩ := valueNeZero_143 (p.P j) v0
  rw [← toBilin'_apply']
  refine nMembership_9 ((toBilin' (isKillingDistinct D.L ℂ)).flip t) (N := ⊥) (fun σ i => ?_) a.1
  obtain ⟨u, c, e⟩ := subInProof_6 h i
  show toBilin' (isKillingDistinct D.L ℂ) (S σ (univIdentity_2 x i)) t = 0
  rw [toBilin'_apply']
  refine detPos_2 (t := S σ (differentiableAtGtIntegral (p.P j) l)) (by rw [← mulVecDotProductEq_2, e.2, mapMulMulVecEq]) ((valueEqZero_345 (coeffIffXIdentity p σ _ (coeffIffSubmoduleMembershipMem p j l)) b).trans (zero_smul ℂ t).symm) ?_
  rcases c with rfl | rfl <;> simpa [neg_vecMul] using analyticAtInProof
variable (x0 : x ≠ 0)
include x0
theorem univIdentityMemSpan (σ) (a : A.valuationSubringInProof E σ (.refl ℂ)) (i) : S σ (univIdentity_2 x i) ∈ span ℂ (Set.range (univIdentity_2 x)) := by
  obtain ⟨q, R⟩ := cardEqNatDegree D.mem (eqOrNeExactsMem p j)
  have matrixInProof_104 : ∀ u y, u = v ∨ u = -v → arithmeticRoth (p.P j) u y → y ∈ span ℂ (Set.range (univIdentity_2 x)) := by
    rintro _ y (rfl | rfl) a
    · obtain ⟨c, rfl⟩ := R.line _ _ _ v0 h x0 a
      exact smul_mem _ c (subset_span ⟨0, rfl⟩)
    · obtain ⟨c, rfl⟩ := R.line _ _ _ (neg_ne_zero.2 v0) h.cjImpl (valueNeZero_22 x0) a
      exact smul_mem _ c (subset_span ⟨1, rfl⟩)
  obtain ⟨u, b, c⟩ := subInProof_6 h i
  exact (triToSubmoduleMap p.cm a).elim (fun e => matrixInProof_104 _ _ b (e _ _ c)) fun e => matrixInProof_104 _ _ (b.symm.imp neg_eq_iff_eq_neg.2 (congrArg _)) (e _ _ c)
theorem addSubgroupInProof_5 : ∀ t ∈ logLeSubmodule x ⊔ injectiveNeSubmatrix x, ∀ w ∈ logLeSubmodule x ⊔ injectiveNeSubmatrix x, B D.L t w ∈ logLeSubmodule x ⊔ injectiveNeSubmatrix x := fun t a w b => by
  obtain ⟨u, c, t, e, rfl⟩ := mem_sup.1 a
  rw [map_add, LinearMap.add_apply]
  refine add_mem ?_ (memSupMapAddMem h t (traceEqMul_2 h e) w b)
  obtain ⟨u', c', w, e', rfl⟩ := mem_sup.1 b
  rw [map_add, evalEqCoeff_2 u w]
  refine add_mem (mem_sup_right (nMembership_9 (B D.L u) (fun ρ k => nMembership_9 ((B D.L).flip (S ρ (univIdentity_2 x k))) (fun σ i => ?_) c) c'))
    (neg_mem (memSupMapAddMem h w (traceEqMul_2 h e') u (mem_sup_left c)))
  rw [LinearMap.flip_apply, evenRankSingleEq, symmApplyApplyApplySymmApplyEq]
  by_cases c : A.valuationSubringInProof E (σ.trans ρ.symm) (.refl ℂ)
  · exact comapSubmoduleSubmoduleMem ρ (germFilter (univIdentityMemSpan h v0 x0 _ c i) (subset_span ⟨k, rfl⟩))
  · exact mvPolynomialEqSum ((congrArg (S ρ) ((triImpl _).mvPolynomialNeAeval (p.mulEqPow_2 j).1 c (idealIdentity h i) (idealIdentity h k))).trans (map_zero _))
theorem mvPolynomialInProof : B D.L x (S cjImpl x) ≠ 0 := fun z => by
  obtain ⟨l, analyticAtInProof⟩ := valueNeZero_143 (p.P j) v0
  refine x0 (mulEqZero D.mem (W := span ℂ (Set.range (univIdentity_2 x))) (fun w => nMembership_8 (S cjImpl) (univIdentityMemSpan h v0 x0 cjImpl fun _ _ => id))
    (fun w => nMembership_8 (B D.L (comapIdentity D.y₀)) fun i => ?_) x (subset_span ⟨0, rfl⟩) fun w a => ?_)
  · obtain ⟨c, e : B D.L _ (univIdentity_2 x i) = c • univIdentity_2 x i⟩ := degreeEqValuation h (comapIdentityMembership_3 p) (.refl ℂ) i
    rw [e]
    exact smul_mem _ c (subset_span ⟨i, rfl⟩)
  rw [← toBilin'_apply']
  refine nMembership_8 (toBilin' (isKillingDistinct D.L ℂ) x) (N := ⊥) (Fin.forall_fin_two.2 ⟨?_, ?_⟩) a <;> rw [mem_bot, toBilin'_apply']
  · exact detPos_2 (h.2 l) (h.2 l) (add_self_eq_zero.not.2 analyticAtInProof)
  · have := vecMulTransposeDotProductMulVecEq (L := D.L) x (differentiableAtGtIntegral (p.P j) l) (S cjImpl x)
    rw [← fderivIdentityEvalEq, ← fderivIdentityEvalEq, evalEqCoeff_2, h.2, z, mulVec_zero, dotProduct_zero, neg_dotProduct, neg_inj, smul_dotProduct] at this
    exact (smul_eq_zero.1 this).resolve_left analyticAtInProof
theorem finrankDim_2 : finrank ℂ ↥(logLeSubmodule x ⊔ injectiveNeSubmatrix x) = 3 * finrank ℂ ↥((logLeSubmodule x ⊔ injectiveNeSubmatrix x) ⊓ T p) := by
  obtain ⟨q, R⟩ := cardEqNatDegree D.mem (eqOrNeExactsMem p j)
  obtain ⟨d, zilberPinkConjectureEqToL⟩ := R.dim D.mem (p.mulEqPow_2 j).1 p.cm
  obtain ⟨l, analyticAtInProof⟩ := valueNeZero_143 (p.P j) v0
  have d2 := zilberPinkConjectureEqToL 2 (univIdentity_2 x) (LinearIndependent.pair_iff.2 fun a b e => by
    have := congrArg (B D.L (differentiableAtGtIntegral (p.P j) l)) e
    rw [map_add, map_smul, map_smul, h.2, h.cjImpl.2, map_zero, smul_comm a, smul_comm b, eq_neg_of_add_eq_zero_right e, smul_neg,
      ← neg_smul, ← add_smul, smul_smul, smul_eq_zero_iff_left x0, mul_eq_zero] at this
    obtain rfl := this.resolve_left (by simpa [neg_vecMul] using analyticAtInProof)
    exact ⟨rfl, Or.resolve_right (by simpa using e) (valueNeZero_22 (σ := cjImpl) x0)⟩) (idealIdentity h) (univIdentityMemSpan h v0 x0)
  have d1 := zilberPinkConjectureEqToL 1 (cartanMatrixIdentity x) (linearIndependent_unique_iff.2 (mvPolynomialInProof h v0 x0)) (mapMulVecEq h) fun σ a _ => by
    rw [cartanMatrixIdentity, mulVecDotProductEq_2]; exact germFilter (univIdentityMemSpan h v0 x0 σ a 0) (univIdentityMemSpan h v0 x0 σ a 1)
  have := finrank_sup_add_finrank_inf_eq (logLeSubmodule x) (injectiveNeSubmatrix x)
  rw [eq_bot_iff.2 ((inf_le_inf_left _ (traceEqMul_2 h)).trans (disjointCen h v0).le), finrank_bot, d1, d2] at this
  rw [sup_comm, sup_inf_assoc_of_le _ (traceEqMul_2 h), disjointCen h v0, sup_bot_eq, sup_comm, d1]
  omega
theorem addSubgroupInProof_12 {q} (R : MemLineSpanInclData (p.P j) q) (z : v ⬝ᵥ (p.P j).μ σ = 0) (a : y ∈ logLeSubmodule x ⊔ injectiveNeSubmatrix x) : B D.L (S σ.symm (comapIdentity D.y₀)) (q *ᵥ y) = 0 := by
  have o : ∀ {ι : Type} {g : ι → _} {y}, (∀ i, g i ∈ W (p.P j)) → (∀ ρ, A.valuationSubringInProof E ρ (.refl ℂ) → ∀ i,
      B D.L (S σ.symm (comapIdentity D.y₀)) (S ρ (g i)) = 0) → y ∈ rangeLeStar (Set.range g) → B D.L (S σ.symm (comapIdentity D.y₀)) (q *ᵥ y) = 0 := fun a b =>
    nMembership_9 (B D.L (S σ.symm (comapIdentity D.y₀)) ∘ₗ q.mulVecLin) (N := ⊥) fun ρ i => by
      rw [mem_bot, LinearMap.comp_apply, mulVecLin_apply]
      by_cases e : A.valuationSubringInProof E ρ (.refl ℂ)
      · rw [R.id _ ((triImpl _).submoduleMembership_20 p.cm e (a i)), b ρ e]
      · rw [R.existsMvPolynomialAeval D.mem (p.mulEqPow_2 j).1 e (a i), map_zero]
  obtain ⟨u, c, w, e, rfl⟩ := mem_sup.1 a
  rw [mulVec_add, map_add, o (mapMulVecEq h) (fun ρ _ i => valueEqZero_345 (coeffIffXIdentity p _ _ (comapIdentityMembership_3 p)) (traceEqMul_2 h (submoduleSubsetSpanMem_5 ρ ⟨i, rfl⟩))) e, add_zero]
  refine o (idealIdentity h) (fun ρ e i => nMembership_8 (B D.L _) (N := ⊥) (fun i => ?_) (univIdentityMemSpan h v0 x0 ρ e i)) c
  obtain ⟨u, b, c⟩ := subInProof_6 h i
  rw [mem_bot, ← xIdentity_12 σ (univIdentity_2 x i), ← mulVecDotProductEq_2, c.torsionPoints p.cm, show u ⬝ᵥ (p.P j).μ σ = 0 by rcases b with rfl | rfl <;> simp [z], Int.cast_zero,
    mul_zero, zero_smul, map_zero]
omit v0 in
theorem existsValuationSubringAlgebraMap (al : p.ForAllDataInProof) (rtImpl : SubmonoidMatrixSubmoduleIdealData (p.A j) v) : ∃ τ, v ⬝ᵥ (p.P j).μ τ = 0 := by
  obtain ⟨_, ⟨τ, rfl⟩, c, e⟩ := evenRank (𝓜 := Set.range (p.P j).μ) (p.P j).aevalIff_3.1 (p.mulEqPow_2 j).2.1 (p.mulEqPow_2 j).2.2.1 ⟨_, cjImpl, rfl⟩
    (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩) rtImpl
  obtain ⟨m, m1, prodEqMul⟩ := mulEqDiagonal_2 D.mem (valueNeZero_22 x0) (h.torsionPoints p.cm τ)
  have := Int.cast_injective (mul_left_cancel₀ I_ne_zero prodEqMul)
  have := abs_le.1 m1
  exact ⟨τ, by omega⟩
end
theorem uEqZero_15 {q u} (R : MemLineSpanInclData (p.P j) q) (z : B D.L (S σ.symm (comapIdentity D.y₀)) (q *ᵥ A.idealEqFinrank u) = 0) (a : u ∈ p.U j)
    (nlImpl : IsNilpotent (ad D.L ℚ u)) : u = 0 := by
  have z1Impl : ∀ w ∈ W (p.P j), B D.L (A.idealEqFinrank u - q *ᵥ A.idealEqFinrank u) w = 0 := fun w b => by
    rw [evalEqCoeff_2, map_sub, ← R.mvPolynomialNeAeval, R.id _ (by rw [evalEqCoeff_2]; exact neg_mem (eqOrNeExactsMem p j _ w b)), sub_self, neg_zero]
  have pl : A.valuationSubringInProof E ((σ.trans cjImpl).trans σ.symm) (.refl ℂ) := fun c d e => σ.symm_apply_eq.2
    (((p.cm.2.2 σ c d).2.symm.trans (congrArg σ e) :))
  obtain ⟨w, hw⟩ := isNonarchimedeanIff (x := S σ (q *ᵥ A.idealEqFinrank u)) (by
    have := R.aevalElim D.mem (x := S ((σ.trans cjImpl).trans σ.symm) (A.idealEqFinrank u - q *ᵥ A.idealEqFinrank u)) fun w b => by
      rw [← xIdentity_8 ((σ.trans cjImpl).trans σ.symm) w, ← mulVecDotProductEq_2, z1Impl _ ((triImpl _).submoduleMembership_20 p.cm (σ := ((σ.trans cjImpl).trans σ.symm).symm)
        (fun c d e => (RingEquiv.symm_apply_eq _).2 (pl c d e).symm) b), map_zero]
    rw [map_sub, mapRatCastMatrixEq, mulVec_sub, R.id _ ((triImpl _).submoduleMembership_20 p.cm pl (R.mem _)), sub_eq_zero, ← symmApplyApplyApplySymmApplyEq, ← symmApplyApplyApplySymmApplyEq] at this
    exact ((congrArg (S σ) this).trans (xIdentity_8 _ _)).symm)
  have aMembership : ad D.L ℂ (q *ᵥ A.idealEqFinrank u) = q * ad D.L ℂ (A.idealEqFinrank u) := ext_iff_mulVec.2 fun w => by
    rw [← mulVec_mulVec, ← fderivIdentityEvalEq, ← fderivIdentityEvalEq, evalEqCoeff_2, ← R.mvPolynomialNeAeval, evalEqCoeff_2 (A.idealEqFinrank u), mulVec_neg]
  have n0 : IsNilpotent (ad D.L ℂ (A.idealEqFinrank u)) := (congrArg IsNilpotent (algebraMapIdentity_14 u)).mpr (nlImpl.map (algebraMap ℚ ℂ).mapMatrix)
  have n1 : IsNilpotent (ad D.L ℂ (q *ᵥ A.idealEqFinrank u)) := by
    rw [aMembership]
    exact Commute.isNilpotent_mul_left (ext_iff_mulVec.2 fun w => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact R.mvPolynomialNeAeval _ w) n0
  have w1Impl : ad D.L ℝ D.y₀ *ᵥ w = 0 := injectiveComapIdentity (by rw [comapIdentityIdentity_3, hw, evenRankSingleEq, z, map_zero]; exact funext fun _ => rfl)
  have w2Impl : w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w = 0 := ofReal_eq_zero.1 (by
    rw [comapIdentityIdentity_13, hw, mulVecDotProductEq_14, traceIdentity, (isNilpotent_trace_of_isNilpotent ((Commute.refl _).isNilpotent_mul_left n1)).eq_zero, map_zero])
  obtain rfl := AdelicGaloisAction.hMulEqZero_9.zEqZero_4 (mem_connectedComponentIn D.mem) w1Impl w2Impl.ge
  rw [show q *ᵥ A.idealEqFinrank u = 0 from by_contra fun z => valueNeZero_22 z (hw.symm.trans (funext fun _ => rfl)), sub_zero] at z1Impl
  refine injectiveInProof_12 ((xEqZero_4 p fun i ρ c => ?_).trans valueEqZero_245.symm)
  obtain rfl | e := eq_or_ne j i
  · rw [evenRankSingleEq, mapRatCastMatrixEq, z1Impl _ (submoduleMembership_5 c), map_zero]
  · exact fderivEqZero p e (integralBoundIff.2 a) (toFunFinsupp p i ρ c)
theorem rNeDistBound (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (al : p.ForAllDataInProof) {v} (v0 : v ≠ 0) (rtImpl : SubmonoidMatrixSubmoduleIdealData (p.A j) v) (h : arithmeticRoth (p.P j) v x) (x0 : x ≠ 0)
    (m0 : v ⬝ᵥ (p.P j).μ σ ≠ 0) : ∃ U, ValuationPrimesFinrankCondition D.y₀ (aevalIff_2 (T p)) U ∧ S σ x ∈ integralBound U := by
  have e1 := integralBoundEqV a2 (memSupMapAdd (x := x))
  have mvPolynomialBound_2 : S σ x ∈ integralBound (aevalIff_2 (logLeSubmodule x ⊔ injectiveNeSubmatrix x)) := e1.ge (mem_sup_left (submoduleSubsetSpanMem_5 σ ⟨0, rfl⟩))
  have unitGt : ∀ u ∈ aevalIff_2 (logLeSubmodule x ⊔ injectiveNeSubmatrix x), ad D.L ℝ D.y₀ *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 (aevalIff_2 (logLeSubmodule x ⊔ injectiveNeSubmatrix x)) := fun u a => by
    rw [← comapIdentityIffSubmodule, e1, comapIdentityIdentity_3]; exact memSupMapAddMem h _ (comapIdentityMembership_3 p) _ a
  refine ⟨_, ⟨⟨⟨mem_connectedComponentIn D.mem, aevalIffMembership_3 (addSubgroupInProof_5 h v0 x0), unitGt⟩, fun U s le u a => ?_⟩, aevalIffMembership_3 (memSupMapAddMem h), ?_, fun u a nlImpl => ?_⟩, mvPolynomialBound_2⟩
  · have := vMembership_24 (B D.L (comapIdentity D.y₀)) (V := integralBound U) (fun u a =>
      (congrArg (· ∈ integralBound U) (comapIdentityIdentity_3 D.y₀ (isAdicCompleteIdeal u))).mp (comapIdentityIffSubmodule.2 (le ⟨unitGt u a, _, rfl⟩))) mvPolynomialBound_2
    rw [h.torsionPoints p.cm, smul_mem_iff _ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0))] at this
    have xU := integralBoundMembership_3 σ.symm _ this
    rw [xIdentity_12] at xU
    exact integralBoundIff.1 (mvPolynomialInProof_380 integralBoundMembership_3 xU (valueEqZero_49 (fun u a w b => by rw [← mulVecDotProductEq_4]; exact integralBoundIff.2 (s u a w b)) xU (integralBoundMembership_3 cjImpl x xU)) a)
  · rw [← finrankIdentity_49, ← finrankIdentity_49, integralBoundIdentity, e1, integralBoundEqV a2 (coeffIffXIdentity p), finrankDim_2 h v0 x0]
  · obtain ⟨q, R⟩ := cardEqNatDegree D.mem (eqOrNeExactsMem p j)
    obtain ⟨τ, z⟩ := existsValuationSubringAlgebraMap h x0 al rtImpl
    exact uEqZero_15 R (addSubgroupInProof_12 h v0 x0 R z a) (integralBoundIff.1 (mvPolynomialInProof_380 integralBoundMembership_3 (submoduleLeIntegralBound _ h.1) (submoduleLeIntegralBound _ (mapMulVecEq h 0)) a)) nlImpl
theorem submoduleBound_114 {n : ℕ} {Q : CoeffConstantZeroCondition n → Prop} : submoduleInProof_2 (⨆ U, ⨆ _ : Q U, U) ≤ ⨆ U, ⨆ _ : Q U, submoduleInProof_2 U := by
  have : (⨆ U, ⨆ _ : Q U, U) ≤ ((⨆ U, ⨆ _ : Q U, submoduleInProof_2 U).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin n)) :=
    iSup₂_le fun U b u c => show isAdicCompleteIdeal u ∈ (⨆ U, ⨆ _ : Q U, submoduleInProof_2 U) from mem_iSup_of_mem U (mem_iSup_of_mem b (submoduleMembership c))
  exact submoduleIff.2 this
theorem containsSpecialLinear_4 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (a) : a ∈ aevalIff_2 (T p) ↔ ∀ b ∈ aevalIff_2 (T p), ad D.L ℚ a *ᵥ b = 0 := by
  refine ⟨fun c b d => injectiveInProof_12 ?_, fun h => aevalIffIff.2 (xMembership_34 fun t c => ?_)⟩
  · rw [mulVecDotProductEq_4, valueEqZero_245, valueEqZero_345 (aevalIffIff.1 c) (aevalIffIff.1 d)]
  · rw [← integralBoundEqV a2 (coeffIffXIdentity p)] at c
    rw [evalEqCoeff_2, neg_eq_zero, ← mem_bot ℂ]
    exact vMembership_24 (B D.L (A.idealEqFinrank a)) (fun b d => mvPolynomialEqSum (by rw [← mulVecDotProductEq_4, h b d, valueEqZero_245])) c
theorem xMemIntegralBound (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (al : p.ForAllDataInProof) {U₀} (h₀ : ∀ U, ValuationPrimesFinrankCondition D.y₀ (aevalIff_2 (T p)) U → U ≤ U₀) (m : x ∈ W (p.P j)) :
    x ∈ ((integralBound U₀).comap (B D.L (comapIdentity D.y₀))).comap (S σ) := by
  obtain ⟨q, R⟩ := cardEqNatDegree D.mem (eqOrNeExactsMem p j)
  refine R.span.trans (span_le.2 fun x a => ?_) m
  rw [SetLike.mem_coe, mem_comap, mem_comap]
  obtain ⟨i, rfl⟩ | ⟨x0, v, v0, rtImpl, h⟩ := a
  · exact mvPolynomialEqSum (valueEqZero_345 (comapIdentityMembership_3 p) (coeffIffXIdentity p σ _ (coeffIffSubmoduleMembershipMem p j i)))
  rw [h.torsionPoints p.cm]
  by_cases z : v ⬝ᵥ (p.P j).μ σ = 0
  · exact mvPolynomialEqSum (by rw [z, Int.cast_zero, mul_zero, zero_smul])
  obtain ⟨U, a, b⟩ := rNeDistBound a2 al v0 rtImpl h x0 z
  exact smul_mem _ _ (vMembership_24 .id (fun u c => integralBoundIff.2 (h₀ U a c)) b)
theorem factorialBound (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) : NumberFieldFinrankCondition_2 := fun D ⟨E, p, al⟩ => by
  refine ⟨aevalIff_2 (T p), ⟨mem_connectedComponentIn D.mem, fun a c b d => ?_, ?_⟩, containsSpecialLinear_4 a2, le_trans ?_ submoduleBound_114⟩
  · rw [(containsSpecialLinear_4 a2 a).1 c b d]; exact zero_mem _
  · rw [← comapIdentityIffSubmodule, integralBoundEqV a2 (coeffIffXIdentity p)]; exact comapIdentityMembership_3 p
  rintro _ ⟨w, rfl⟩
  rw [← comapIdentityIffSubmodule, mulVecLin_apply, comapIdentityIdentity_3, ← mem_comap]
  exact all p (fun j σ x m => mem_comap.1 (xMemIntegralBound a2 al (fun U a => le_iSup₂_of_le U a le_rfl) m)) _
end PureShimura.matrixInProof_3.TopAdjoinIUnionTheory

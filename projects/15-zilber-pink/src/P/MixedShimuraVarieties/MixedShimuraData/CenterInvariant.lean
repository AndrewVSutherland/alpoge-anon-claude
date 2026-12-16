import P.MixedShimuraVarieties.MixedShimuraData.SumMulVecDotProductNeg
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set Filter Topology
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl)
open OptimalSubvarieties (analyticAtIdentity bkImpl SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition matrixInProof_12 rankLeMinpoly morGt ssImpl detEqUniv)
variable {n m g r : ℕ} {D : Datum n} {y y₀ v v₀ : MatrixMvPolynomialCondition n ℝ} {s s₀ μ : MatrixMvPolynomialCondition n ℂ}

theorem valueEqZero_1238 (h : SubRelCondition D y) : mapDomainEqDegree D ℝ y = 0 := by_contra fun c => by
  have a : ∀ s ∈ G D ℝ 2, s = 0 := fun s q =>
    (smul_eq_zero.1 ((mulIdentity_77 (minAnalyticAt h) y q).symm.trans (h.2.2.2 s q))).resolve_left (mul_ne_zero two_ne_zero c)
  have b : ∀ v ∈ G D ℝ 1, v = 0 := fun v q => by_contra fun z => by
    simpa [a _ (addMembership_2 q (addMembership_2 (j := 0) h.1 q)), -mulVec_mulVec] using (h.2.2.1.choose_spec v q).2 z
  have e : W D ℝ = 0 := aEqB_2 fun u => by rw [← mulEqSubring (D := D) u, a _ (prodEqMul u), b _ (matrixEqOne_4 u), add_zero, add_zero, iffSubmoduleMemIInf.1 (matrixEqZero_4 u)]; simp
  exact c (by rw [tailIdentity, traceIdentity y, ← W, e]; simp)
theorem comapIdentityEqZero_2 (h : SubRelCondition D y) : mapDomainEqDegree D ℂ (comapIdentity y) = 0 := (mapDotProductMvPolynomialEq ofRealHom y).symm.trans (by rw [valueEqZero_1238 h, map_zero])
theorem mvPolynomialDistBound {k : ℕ} (h : v ∈ G D ℝ k) : comapIdentity v ∈ G D ℂ k := generalLinearGroupMembership ofRealHom h
theorem addSubmonoidInProof_5 (h : addSubmonoidInProof D y v) : ∀ᶠ χ in 𝓝 v, addSubmonoidInProof D y χ := by
  have := ((isCompact_sphere (0 : MatrixMvPolynomialCondition n ℝ) 1).inter_right (G D ℝ 1).closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    (x₀ := v) (P := fun χ u => 0 < χ ⬝ᵥ ad D.L ℝ u *ᵥ ad D.L ℝ y *ᵥ u) fun u q => continuous_const.continuousAt.eventually_lt
      (continuous_fst.dotProduct (((matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).matrix_mulVec
        (continuous_const.matrix_mulVec continuous_snd))).continuousAt (h u q.2 (by rintro rfl; simpa using q.1))
  refine this.mono fun χ a u q z => ?_
  have p := norm_pos_iff.2 z
  have := a (‖u‖⁻¹ • u) ⟨by simp [norm_smul, p.ne'], (G D ℝ 1).smul_mem _ q⟩
  rw [matrixMapSmulEq, smul_mulVec, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
def SubmoduleLiftCondition (D : Datum n) (χ : Fin r → MatrixMvPolynomialCondition n ℚ) : Prop := (r = 0 ∧ D.w = 0) ∨ (r ≠ 0 ∧ mapDomainEqDegree D ℚ D.w = 1 ∧
  ∃ N : ℕ, ∀ i, ∃ j j', ∀ x : MatrixMvPolynomialCondition n ℚ, x i = N * (2 * (2 * χ j ⬝ᵥ x) - 2 * (2 * χ j' ⬝ᵥ x)))
theorem aevalIdentity_3 (h : SubRelCondition D y) : ∃ (r : ℕ) (χ : Fin r → MatrixMvPolynomialCondition n ℚ), (∀ j, addSubmonoidInProof D y (ofRealIdentity_3 ℝ (χ j))) ∧ SubmoduleLiftCondition D χ := by
  obtain w | w := minAnalyticAt h
  · exact ⟨0, isEmptyElim, isEmptyElim, .inl ⟨rfl, w⟩⟩
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (addSubmonoidInProof_5 (D := D) (y := y) fun u q => (h.2.2.1.choose_spec u q).2)
  obtain ⟨N, q⟩ := (eventually_all.2 fun i : Fin n => (show Tendsto (fun N : ℕ => ofRealIdentity_3 ℝ χ + (1 / ((N : ℝ) + 1)) • Pi.single i 4⁻¹)
    atTop (𝓝 (ofRealIdentity_3 ℝ χ)) by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (Pi.single i 4⁻¹ : MatrixMvPolynomialCondition n ℝ)).const_add (ofRealIdentity_3 ℝ χ)).eventually
      (addSubmonoidInProof_5 p)).exists
  refine ⟨n + 1, Fin.cons χ fun i => χ + (1 / ((N : ℚ) + 1)) • Pi.single i 4⁻¹, Fin.cases p fun i => ?_,
    .inr ⟨n.succ_ne_zero, w, N + 1, fun i => ⟨i.succ, 0, fun x => ?_⟩⟩⟩
  · convert q i using 1
    funext j
    by_cases e : j = i <;> simp [ofRealIdentity_3, e]
  · simp only [Fin.cons_succ, Fin.cons_zero, add_dotProduct, smul_dotProduct, single_dotProduct, smul_eq_mul]
    push_cast; field_simp; ring

def matrixMvPolynomial_3 (D : Datum n) (y v : MatrixMvPolynomialCondition n ℝ) (s : MatrixMvPolynomialCondition n ℂ) : MatrixMvPolynomialCondition n ℂ :=
  ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ fun i => -I * y i - D.w i / 2
theorem subgroupEquivEqComapIdentity (h : SubRelCondition D y) (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) :
    subgroupEquiv_4 D ℂ *ᵥ matrixMvPolynomial_3 D y v s = -I • comapIdentity y - (2 : ℂ)⁻¹ • ofRealIdentity_3 ℂ D.w ∧
    colIdentityMemValuationSubring D ℂ *ᵥ matrixMvPolynomial_3 D y v s = I • ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity v + (2 : ℂ)⁻¹ • comapIdentity v ∧
    BinaryPolynomialImpl D ℂ *ᵥ matrixMvPolynomial_3 D y v s = (I / 2) • ad D.L ℂ (comapIdentity v) *ᵥ ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity v + s := by
  have a := mvPolynomialDistBound (k := 0) h.1
  have b := mvPolynomialDistBound hvImpl
  have c : _ ∈ G D ℂ 1 := addMembership_2 (j := 0) (k := 1) a b
  have d : _ ∈ G D ℂ 2 := addMembership_2 (j := 1) (k := 1) b c
  have := toPIdentity (sub_mem (Submodule.smul_mem _ (-I) a) (Submodule.smul_mem _ (2 : ℂ)⁻¹ finsuppStrictBound)) (add_mem (Submodule.smul_mem _ I c)
    (Submodule.smul_mem _ (2 : ℂ)⁻¹ b)) (add_mem (Submodule.smul_mem _ (I / 2) d) hs)
  refine (congrArg (fun z => subgroupEquiv_4 D ℂ *ᵥ z = _ ∧ colIdentityMemValuationSubring D ℂ *ᵥ z = _ ∧ BinaryPolynomialImpl D ℂ *ᵥ z = _) ?_).mp this
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal = 1 + ad D.L ℂ (comapIdentity v) + (2 : ℂ)⁻¹ • ad D.L ℂ (comapIdentity v) ^ 2 := by
    change ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, mapMatrixIdentity_17, map_pow, comapIdentityEqOfRealHom]; rfl
  rw [matrixMvPolynomial_3, e, show (fun i => -I * y i - D.w i / 2) = -I • comapIdentity y - (2 : ℂ)⁻¹ • ofRealIdentity_3 ℂ D.w from
    funext fun i => by simp [comapIdentity, ofRealIdentity_3, div_eq_inv_mul]]
  simp only [← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, toPIdentitySubgroupEquivEq b,
    toPIdentitySubgroupEquivEq hs, mulVecDotProductEq (comapIdentity v) (comapIdentity y), mulVecDotProductEq s (comapIdentity y), valueEqZero_5, valueEqZero_108 hs b, valueEqZero_108 hs c, valueEqZero_90 hs d,
    mulIdentity_77 (minAnalyticAt h) _ hs, comapIdentityEqZero_2 h, mulVec_zero]
  module
theorem normLeExp (h : SubRelCondition D y₀) (hvImpl : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀) ↔ ∃ y ∈ affineHeightIdeal D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = matrixMvPolynomial_3 D y v s := by
  have p : ∀ {y v s}, SubRelCondition D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → (fun i => -((subgroupEquiv_4 D ℂ *ᵥ matrixMvPolynomial_3 D y v s) i).im) = y := fun a b c => by
    rw [(subgroupEquivEqComapIdentity a b c).1]; funext i; simp [comapIdentity, ofRealIdentity_3]
  refine ⟨fun q => ?_, ?_⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    refine ⟨y, (isPreconnected_connectedComponentIn.image (fun μ i => -((subgroupEquiv_4 D ℂ *ᵥ μ) i).im) (by fun_prop)).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn (F := pts D) ⟨_, _, _, h, hvImpl, hs, rfl⟩, p h hvImpl hs⟩ ?_ ⟨_, q, p a b c⟩, v, b, s, c, rfl⟩
    rintro _ ⟨_, q, rfl⟩
    obtain ⟨y, v, s, a, b, c, rfl⟩ := connectedComponentIn_subset _ _ q
    exact (congrArg (SubRelCondition D) (p a b c)).mpr a
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    refine ((isPreconnected_connectedComponentIn.prod ((G D ℝ 1).convex.isPreconnected.prod
      ((G D ℂ 2).restrictScalars ℝ).convex.isPreconnected)).image (fun t => matrixMvPolynomial_3 D t.1 t.2.1 t.2.2)
      (Continuous.continuousOn ?_)).subset_connectedComponentIn ⟨(y₀, v₀, s₀), ⟨mem_connectedComponentIn h, hvImpl, hs⟩, rfl⟩ ?_
        ⟨(y, v, s), ⟨a, b, c⟩, rfl⟩
    · unfold matrixMvPolynomial_3 ad; fun_prop
    · rintro _ ⟨t, q, rfl⟩
      exact ⟨_, _, _, affineHeightIdeal.appIdentity_4 q.1, q.2.1, q.2.2, rfl⟩
theorem xIdentity_62 {X : matrixSymplecticGroup g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ pNeEval g, ofRealIdentity τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have e3Impl : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : SiegelModularVarieties.Pt g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at e3Impl; exact congrFun (congrFun e3Impl k) l
  rw [ofRealIdentity, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp
theorem subEqZeroIsUnitEq (l : coefficientNormImpl) {τ τ' : SiegelModularVarieties.Pt g} (h : τ ∈ pNeEval g) (h' : τ' ∈ pNeEval g) (c : ofRealIdentity τ * ofRealIdentity τ' = ofRealIdentity τ' * ofRealIdentity τ) : τ = τ' := by
  obtain ⟨a, -, b, -⟩ := (l g).1 τ h
  obtain ⟨a', -, b', -⟩ := (l g).1 τ' h'
  refine (l g).2.1 h h' (sub_eq_zero.1 ((b.add b').isUnit.mul_right_eq_zero.1 ?_))
  simp only [SiegelModularVarieties.matrixInProof_17]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (c - a + a')
theorem injectiveMatrix_5 {a b : Type} : Function.Injective (matrixInProof_12 : Matrix a b ℝ → _) := map_injective ofReal_injective
theorem matrixIdentity_25 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) : matrixInProof_12 (A * B) = matrixInProof_12 A * matrixInProof_12 B :=
  Matrix.map_mul (f := ofRealHom)
theorem injectiveLeCard (l : coefficientNormImpl) (M : SubringSubalgebraCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) : InjOn OptimalSubvarieties.grImpl (detEqUniv g r) := fun T h T' h' e => by
  rw [(NumberFieldValuationCondition g r T h).2.2.1, (NumberFieldValuationCondition g r T' h').2.2.1, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
  have a : rankLeMinpoly T = rankLeMinpoly T' := (l g).2.1 h.2 h'.2 (injectiveMatrix_5 e.2.1)
  have b : morGt T = morGt T' := Matrix.ext fun i j => by simpa [matrixInProof_12] using congrArg im (congrFun (congrFun e.2.2.1 i) j)
  have c := e.2.2.2
  rw [a, b, sub_left_inj] at c
  rw [← ((M3Impl g r).1 T h).1, ← ((M3Impl g r).1 T' h').1, a, b, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) c]

namespace IsSymmSubCondition
variable (k : IsSymmSubCondition D g r)
theorem existsMvPolynomialZeroSmul (h : SubRelCondition D y) (p : ∀ j, addSubmonoidInProof D y (ofRealIdentity_3 ℝ (k.χ j))) : ∃ τ ∈ pNeEval g, ofRealIdentity τ = (2 : ℝ) • k.a ℝ y := by
  have e : ∀ j, ∀ u ∈ G D ℝ 1, k.a ℝ y *ᵥ mvPolynomialInProof_5 ℝ (k.E j) *ᵥ u = mvPolynomialInProof_5 ℝ (k.E j) *ᵥ ad D.L ℝ y *ᵥ u := fun j u q => by
    rw [k.aE _ q, valueEqZero_1238 h, (subgroupEquivEqBinaryPolynomial_2 h.1).1, zero_smul, sub_zero]
  refine xIdentity_62 (k.ext1 fun j u q => ?_) (PosDef.of_dotProduct_mulVec_pos ?_ fun u z => ?_)
  · have := congrArg (mvPolynomialInProof_5 ℝ (k.E j) *ᵥ ·) (h.2.2.1.choose_spec u q).1
    simp only [← mulVec_mulVec, smul_mulVec, mulVec_smul, pow_two, e j _ q, e j _ (addMembership_2 (j := 0) h.1 q), neg_mulVec, one_mulVec,
      mulVec_neg] at this ⊢
    linear_combination (norm := module) this
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    have := k.dotProductEqDotProductSum (minAnalyticAt h) y
    simp only [SubringIsHomogeneousOneData, two_smul, transpose_neg, transpose_mul, transpose_add, J_transpose] at this ⊢
    linear_combination (norm := noncomm_ring) this + this
  · obtain ⟨j, c⟩ : ∃ j, mvPolynomialInProof_5 ℝ (k.F j) *ᵥ u ≠ 0 := by_contra fun c => z (by
      rw [← k.isUnitGtElim u]; exact Finset.sum_eq_zero fun j _ => by rw [not_not.1 fun q => c ⟨j, q⟩, mulVec_zero])
    rw [star_trivial, ← k.isUnitGtElim u, sum_dotProduct]
    simp only [neg_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, e _ _ (k.morGt_2 u), dotProduct_neg, dotProduct_smul,
      dotProduct_sum, k.mvPolynomialIdentity_311, smul_ite, smul_zero, neg_ite, neg_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_neg, neg_neg, (subgroupEquivEqBinaryPolynomial (k.morGt_2 u)).2.1,
      (subgroupEquivEqBinaryPolynomial (addMembership_2 (j := 0) h.1 (k.morGt_2 u))).2.1]
    refine Finset.sum_pos' (fun i _ => mul_nonneg two_pos.le ?_) ⟨j, Finset.mem_univ j, mul_pos two_pos (p j _ (k.morGt_2 u) c)⟩
    by_cases c : mvPolynomialInProof_5 ℝ (k.F i) *ᵥ u = 0
    exacts [by simp [c, -mulVec_mulVec], (p i _ (k.morGt_2 u) c).le]
variable {R : Type} [Field R] [CharZero R] (S : SubmoduleLiftCondition D k.χ) (M : SubringSubalgebraCondition)
theorem subgroupEquivIdentity_8 (x : MatrixMvPolynomialCondition n R) : k.ρ R M x = analyticAtIdentity (-mapDomainEqDegree D R (subgroupEquiv_4 D R *ᵥ x)) (k.a R (subgroupEquiv_4 D R *ᵥ x)) (k.v R (colIdentityMemValuationSubring D R *ᵥ x)) (k.s R (BinaryPolynomialImpl D R *ᵥ x)) := by
  rw [existsEndIsPrimitiveRoot, aevalEqCoeff, valuationEqOne_9, valuationBound_18]; rfl
theorem iffOfRealHom {c : R} {a v S x} : analyticAtIdentity c a v S = k.ρ R M x ↔ (r = 0 ∨ c = -mapDomainEqDegree D R x) ∧ a = k.a R x ∧ v = k.v R x ∧ S = k.s R x :=
  ((M g r).1 R _ _ 0 _ _ _ _ _ _).2.1
theorem iffImpCastHom {x y : MatrixMvPolynomialCondition n R} : k.ρ R M y = k.ρ R M x ↔ (r = 0 ∨ -mapDomainEqDegree D R y = -mapDomainEqDegree D R x) ∧ k.a R y = k.a R x ∧ k.v R y = k.v R x ∧
    k.s R y = k.s R x := k.iffOfRealHom M
theorem impCastHomEq {x : MatrixMvPolynomialCondition n R} (h : x ∈ G D R 2) : k.ρ R M x = analyticAtIdentity 0 0 0 (k.s R x) := by simp [k.subgroupEquivIdentity_8, mulEqE h, mapDomainEqDegree]
include S
theorem rIdentity_14 : r = 0 ∨ mapDomainEqDegree D R (ofRealIdentity_3 R D.w) = 1 :=
  S.imp And.left fun q => (mapDotProductMvPolynomialEq (Rat.castHom R) _).symm.trans (by rw [q.2.1, map_one])
theorem subringInProof_25 : k.a R (ofRealIdentity_3 R D.w) = 0 := k.ext1 fun j u q => by
  rw [k.aE _ q, (k.rIdentity_14 S).resolve_left j.pos.ne', (subgroupEquivEqBinaryPolynomial_2 finsuppStrictBound).1, ← W, iffSubmoduleMemIInf.1 q]; simp
theorem centerInvariant (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) (h : SubRelCondition D y) (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) {τ : SiegelModularVarieties.Pt g} (t : τ ∈ pNeEval g)
    (e : ofRealIdentity τ = (2 : ℝ) • k.a ℝ y) : ∃ T ∈ detEqUniv g r, rankLeMinpoly T = τ ∧ morGt T = k.v ℝ v ∧ OptimalSubvarieties.grImpl T = (2 * I) • k.ρ ℂ M (matrixMvPolynomial_3 D y v s) := by
  obtain ⟨a, b, c, d, -⟩ := (M3Impl g r).2.1 τ t (k.v ℝ v) (k.s ℂ s) (isSymm_diagonal _)
  obtain ⟨pairIdentity, f1, f2⟩ := subgroupEquivEqComapIdentity h hvImpl hs
  have y0Impl := mvPolynomialDistBound (k := 0) h.1
  have v1 := mvPolynomialDistBound hvImpl
  have e1 : matrixInProof_12 (ofRealIdentity τ) = (2 : ℂ) • k.a ℂ (comapIdentity y) := by rw [e, two_smul, two_smul, ← map_add, ← map_add]; exact (k.mapMatrixInProof_5 ofRealHom _).trans (congrArg _ (funext fun _ => ofReal_add _ _))
  have e2 : matrixInProof_12 (k.v ℝ v) = k.v ℂ (comapIdentity v) := k.matrixMapMulVecEq ofRealHom v
  have e3Impl : k.v ℂ (ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity v) = k.a ℂ (comapIdentity y) * k.v ℂ (comapIdentity v) := by
    rw [k.addIdentity_437, ← k.valuationEqOne_9 (comapIdentity y), (subgroupEquivEqBinaryPolynomial_2 y0Impl).2.1, comapIdentityEqZero_2 h]; simp
  refine ⟨_, a, b, c, ?_⟩
  rw [(NumberFieldValuationCondition g r _ a).2.2.1, b, c, d, ← map_smul (k.ρ ℂ M), k.subgroupEquivIdentity_8, mulVec_smul, mulVec_smul, mulVec_smul, pairIdentity, f1, f2,
    ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1, matrixIdentity_25, show matrixInProof_12 (bkImpl _ _) = bkImpl (matrixInProof_12 _) (matrixInProof_12 _) from matrixMapSubEq ofRealHom _ _, matrixIdentity_25, e1, e2]
  simp only [map_smul, map_sub, map_add, k.subringInProof_25 S, e3Impl, k.submoduleInProof_258 (minAnalyticAt h) (comapIdentity v), valueEqZero_154, valueEqZero_193 v1, bkImpl, Matrix.smul_mul, Matrix.mul_smul,
    transpose_smul]
  refine ⟨(k.rIdentity_14 (R := ℂ) S).imp_right fun q => ?_, ?_, ?_, ?_⟩
  · rw [mapDomainEqDegree, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, ← mapDomainEqDegree, ← mapDomainEqDegree, q, comapIdentityEqZero_2 h]; simp only [smul_eq_mul]; ring
  all_goals match_scalars <;> ring_nf <;> simp
variable {L' : LieLattice m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : InrInlCondition_2 D L' α β) (h : SubRelCondition D y₀)
include A h
theorem inj (x : MatrixMvPolynomialCondition n ℚ) (e : k.ρ ℚ M x = 0) (q : α *ᵥ x = 0) : x = 0 := by
  suffices t : x ∈ G D ℚ 0 ∧ ad D.L ℚ x = 0 by
    have z : ad D.L ℝ (ofRealIdentity_3 ℝ x) = 0 := (algebraMapIdentity_2 (Rat.castHom ℝ) x).symm.trans (by rw [t.2, Matrix.map_zero _ (map_zero _)])
    exact funext fun i => Rat.cast_eq_zero.1 (congrFun (A.zeroLocusGt (d := ofRealIdentity_3 ℝ x) h (generalLinearGroupMembership (Rat.castHom ℝ) t.1)
      (A.yEqToCols.2 (by rw [z, mul_zero])) (by simp [traceIdentity, z]) (by simp [traceIdentity, z])) i)
  obtain ⟨-, w⟩ | ⟨tendstoGtAtTop, -, N, p⟩ := S
  · exact ⟨mvPolynomialInProof_113 w x, aEqB_2 fun u => ((A.existsMemPtsSubMembership (mvPolynomialInProof_113 w x)).1 q u (mvPolynomialInProof_113 w u)).trans (zero_mulVec u).symm⟩
  obtain ⟨c, e0, e1, e2⟩ := (k.iffImpCastHom M).1 (e.trans (map_zero (k.ρ ℚ M)).symm)
  rw [map_zero] at e0 e1 e2
  have c : mapDomainEqDegree D ℚ x = 0 := by simpa [mapDomainEqDegree] using c.resolve_left tendstoGtAtTop
  obtain ⟨j⟩ := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero tendstoGtAtTop)
  have u : ∀ z, mvPolynomialInProof_5 ℚ (k.E j) *ᵥ z = 0 → colIdentityMemValuationSubring D ℚ *ᵥ z = 0 := fun z a => by
    simpa [a, -mulVec_mulVec] using (k.mvPolynomialIdentity_168 (i := j) (j := j) z).symm
  have x2Impl : BinaryPolynomialImpl D ℚ *ᵥ x = 0 := funext fun i => by
    obtain ⟨j, j', p⟩ := p i
    have := fun j => (diagonal_apply_eq _ j).symm.trans (congrFun (congrFun e2 j) j)
    rw [p (BinaryPolynomialImpl D ℚ *ᵥ x), ← xIdentity_38 (k.χ j), ← xIdentity_38 (k.χ j'), this, this]; simp
  have x0 : x ∈ G D ℚ 0 := by
    rw [← mulEqSubring (D := D) x, x2Impl, u x (funext fun i => congrFun (congrFun e1 i) j), add_zero, add_zero]; exact matrixEqZero_4 x
  refine ⟨x0, aEqB_2 fun z => ?_⟩
  have := k.aE (j := j) x (matrixEqOne_4 z)
  rw [e0, c, (subgroupEquivEqBinaryPolynomial_2 x0).1, zero_smul, sub_zero, zero_mulVec] at this
  rw [← mulEqSubring (D := D) z, mulVec_add, mulVec_add, (A.existsMemPtsSubMembership x0).1 q _ (matrixEqZero_4 z), mulIdentity_77 (minAnalyticAt h) _ (prodEqMul z), c, ← (subgroupEquivEqBinaryPolynomial (addMembership_2 x0 (matrixEqOne_4 z))).2.1,
    u _ this.symm]
  simp
theorem xIdentity_148 {x x' : MatrixMvPolynomialCondition n R} (e : k.ρ R M x = k.ρ R M x') (q : mvPolynomialInProof_5 R α *ᵥ x = mvPolynomialInProof_5 R α *ᵥ x') : x = x' :=
  sub_eq_zero.1 (xEqZero_5 fun φ => k.inj S M A h _ (by
    rw [← sub_eq_zero, ← map_sub, ← k.mvPolynomialIdentity_164] at e
    rw [← k.mvPolynomialIdentity_164, ← Matrix.map_zero φ φ.map_zero, ← e]
    exact (Finset.sum_congr rfl fun i _ => (mvPolynomialIdentity_39 φ _ _).symm).trans (map_sum φ.mapMatrix _ _).symm)
    (by rw [← castHomIdentity_2, mulVec_sub, q, sub_self]; exact funext fun _ => φ.map_zero))
theorem rel (l : coefficientNormImpl) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) (p : ∀ j, addSubmonoidInProof D y₀ (ofRealIdentity_3 ℝ (k.χ j))) (hvImpl : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2) :
    μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀) ↔ ∃ x ∈ detEqUniv g r ×ˢ PureShimura.hermitianDomain L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀), comapIdentity x.2 = I • mvPolynomialInProof_5 ℂ α *ᵥ μ ∧
      OptimalSubvarieties.grImpl x.1 = (2 * I) • k.ρ ℂ M μ := by
  have c : ∀ y, comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ y) = mvPolynomialInProof_5 ℂ α *ᵥ comapIdentity y := fun y => by rw [comapIdentityEqOfReal, ← mapMatrixEqMvPolynomial ofRealHom]; rfl
  have f : ∀ {y v s}, SubRelCondition D y → v ∈ G D ℝ 1 → s ∈ G D ℂ 2 → comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ y) = I • mvPolynomialInProof_5 ℂ α *ᵥ matrixMvPolynomial_3 D y v s := fun a b d => by
    rw [← A.mvPolynomialIdentity_75 (R := ℂ), ← mulVec_mulVec, (subgroupEquivEqComapIdentity a b d).1, mulVec_sub, mulVec_smul, mulVec_smul, A.subringInProof_25, c]; simp [smul_smul]
  rw [normLeExp h hvImpl hs]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, a, v, b, s, d, rfl⟩
    obtain ⟨τ, t, e⟩ := k.existsMvPolynomialZeroSmul (affineHeightIdeal.appIdentity_4 a) fun j => (A.prodEqZero h a).1 _ (p j)
    obtain ⟨T, q, -, -, u⟩ := k.centerInvariant S M M3Impl NumberFieldValuationCondition (affineHeightIdeal.appIdentity_4 a) b d t e
    exact ⟨(T, _), ⟨q, A.algebraMapIdentity_18 h a⟩, f (affineHeightIdeal.appIdentity_4 a) b d, u⟩
  rintro ⟨⟨T, z⟩, ⟨q, o⟩, e1, e2⟩
  obtain ⟨y, a, rfl, u⟩ := A.gEqInl h o
  have hy := affineHeightIdeal.appIdentity_4 a
  have y0Impl := mvPolynomialDistBound (k := 0) hy.1
  obtain ⟨τ, t, e⟩ := k.existsMvPolynomialZeroSmul hy fun j => u.1 _ (p j)
  obtain ⟨v, b, b'⟩ : ∃ v ∈ G D ℝ 1, k.v ℝ v = k.v ℝ fun i => (((2 * I) • μ) i).im := ⟨_, matrixEqOne_4 _, k.valuationEqOne_9 _⟩
  obtain ⟨s, d, d'⟩ : ∃ s ∈ G D ℂ 2, (I / 2) • ad D.L ℂ (comapIdentity v) *ᵥ ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity v + s = BinaryPolynomialImpl D ℂ *ᵥ μ :=
    ⟨_, sub_mem (prodEqMul μ) (Submodule.smul_mem _ _ (addMembership_2 (j := 1) (k := 1) (mvPolynomialDistBound b) (addMembership_2 (j := 0) (k := 1) y0Impl (mvPolynomialDistBound b)))), add_sub_cancel _ _⟩
  obtain ⟨T', q', t1, t2, e3Impl⟩ := k.centerInvariant S M M3Impl NumberFieldValuationCondition hy b d t e
  refine ⟨y, a, _, b, _, d, smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) 
    (k.xIdentity_148 (x := (2 * I) • μ) (x' := (2 * I) • matrixMvPolynomial_3 D y v s) S M A h ?_ ?_)⟩
  swap
  · rw [mulVec_smul, mulVec_smul, mul_smul, mul_smul, ← e1, ← f hy b d]
  rw [← map_smul] at e2 e3Impl
  obtain ⟨a0, a1, a2, -⟩ := (k.iffOfRealHom M).1 ((NumberFieldValuationCondition g r T q).2.2.1.symm.trans e2)
  obtain ⟨b0Impl, b1Impl, b2Impl, -⟩ := (k.iffOfRealHom M).1 ((NumberFieldValuationCondition g r T' q').2.2.1.symm.trans e3Impl)
  have g1 : rankLeMinpoly T = τ := subEqZeroIsUnitEq l q.2 t (injectiveMatrix_5 (by
    have := k.mulIdentity_591 (subgroupEquiv_4 D ℂ *ᵥ (2 * I) • μ - (2 : ℂ) • comapIdentity y) (comapIdentity y)
    rw [(A.existsMemPtsSubMembership (sub_mem (matrixEqZero_4 _) (Submodule.smul_mem _ _ y0Impl))).1 (by
      rw [mulVec_sub, mulVec_mulVec, A.mvPolynomialIdentity_75, mulVec_smul, mulVec_smul, mul_smul, ← e1, c, sub_self]) _ y0Impl, map_zero, map_sub, k.aevalEqCoeff,
      two_smul ℂ (comapIdentity y), map_add, ← show matrixInProof_12 (k.a ℝ y) = k.a ℂ (comapIdentity y) from k.mapMatrixInProof_5 ofRealHom y] at this
    rw [matrixIdentity_25, matrixIdentity_25, a1, e, two_smul ℝ, show matrixInProof_12 (k.a ℝ y + k.a ℝ y) = matrixInProof_12 _ + matrixInProof_12 _ from Matrix.map_add _ ofReal_add _ _]
    linear_combination (norm := noncomm_ring) -this - this))
  have g2 : morGt T = morGt T' := by
    rw [t2, b']
    ext i j
    have := congrArg im (congrFun (congrFun a2 i) j)
    generalize (2 * I) • μ = ν at this ⊢
    simpa [matrixInProof_12, IsSymmSubCondition.v, mvPolynomialInProof_5, mulVec, dotProduct] using this
  refine (k.iffImpCastHom M).2 ⟨a0.elim .inl fun a0 => b0Impl.imp_right a0.symm.trans, by rw [← a1, ← b1Impl, g1, t1],
    by rw [← a2, ← b2Impl, g1, g2, t1], ?_⟩
  rw [map_smul, map_smul, ← k.valuationBound_18, ← k.valuationBound_18 (matrixMvPolynomial_3 _ _ _ _), (subgroupEquivEqComapIdentity hy b d).2.2, d']
end IsSymmSubCondition

theorem aevalIdentityPts (l : coefficientNormImpl) (M : SubringSubalgebraCondition) (M3Impl : MorGtIsSymmCondition) (NumberFieldValuationCondition : DetMatrixCondition) (sp : AdelicGaloisAction.DerivationCondition_3) (pd : AdelicGaloisAction.divisorsImageImage) : MinpolyIdentityFinrankCondition := by
  rintro n D _ ⟨y₀, v₀, s₀, h, hvImpl, hs, rfl⟩
  obtain ⟨m, L', α, β, A⟩ := countableLeIntermediateField D
  obtain ⟨r, _, p, S⟩ := aevalIdentity_3 h
  obtain ⟨g, k, rfl⟩ := existsMatrixToLinearMap h _ p
  obtain ⟨DsImpl, ρ, π, sg⟩ := sp g
  obtain ⟨E, e, pr⟩ := pd DsImpl ⟨m, L', _, A.pts h⟩
  have c : ∀ x i j, k.ρ ℚ M x (OptimalSubvarieties.e3Impl g r (.inl i)) (OptimalSubvarieties.e3Impl g r (.inr (.inr j))) = (mvPolynomialInProof_5 ℚ (k.E j) *ᵥ x) i := fun x i j => by
    simp [IsSymmSubCondition.ρ, IsSymmSubCondition.ρ₀, analyticAtIdentity, OptimalSubvarieties.detEqFromCols, IsSymmSubCondition.v]
  have c' : ∀ (v : Fin r → MatrixMvPolynomialCondition n ℚ), (fun i => ∑ j, k.ρ ℚ M (v j) (OptimalSubvarieties.e3Impl g r (.inl i)) (OptimalSubvarieties.e3Impl g r (.inr (.inr j)))) =
      ∑ j, mvPolynomialInProof_5 ℚ (k.E j) *ᵥ v j := fun v => funext fun i => by simp only [c, Finset.sum_apply]
  refine ⟨g, r, ⟨_, DsImpl, E, ρ, π, e, sg, pr⟩, D.u.map (k.s ℚ), ⟨⟨k.ρ ℚ M, α, fun μ => Classical.epsilon fun x =>
    x ∈ detEqUniv g r ×ˢ PureShimura.hermitianDomain L' (mvPolynomialInProof_5 ℝ α *ᵥ y₀) ∧ comapIdentity x.2 = I • mvPolynomialInProof_5 ℂ α *ᵥ μ ∧ OptimalSubvarieties.grImpl x.1 = (2 * I) • k.ρ ℂ M μ, ⟨?_, fun B => ?_⟩,
    fun x => ⟨?_, A.hom x, k.mulIdentity_216 M (minAnalyticAt h) x⟩, ⟨A.uNeFinrank, k.inj S M A h, ?_, fun x q => (A.existsMemPtsSubMembership (R := ℚ) q).1⟩, fun μ x => ?_,
    ⟨mapsTo_univ _ _, fun u a v b q => funext fun j => ?_, fun u _ => ⟨_, fun j => k.morGt_2 u, (c' _).trans (k.isUnitGtElim u)⟩⟩, fun s q d i => ?_⟩⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact isSymm_diagonal _
  · rw [(M g r).2.2.1]
    exact ⟨fun ⟨_, ⟨x, a, b⟩, d⟩ => ⟨x, a, by rw [d, ← b, k.impCastHomEq M (D.low a)]⟩, fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, b.trans (k.impCastHomEq M (D.low a))⟩⟩
  · exact (((M g r).2.1 ℚ _ _).2 ⟨_, _, _, k.dotProductEqDotProductSum (minAnalyticAt h) x, isSymm_diagonal _, rfl⟩).imp_right fun q => ⟨_, q⟩
  · rw [eq_neg_iff_add_eq_zero, ← map_zero (k.ρ ℚ M), ← one_smul ℚ (OptimalSubvarieties.submatrixIdentity_2 g r), ← xIdentity_38 D.w, k.subgroupEquivIdentity_8, OptimalSubvarieties.submatrixIdentity_2,
      ((M g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    refine (k.iffOfRealHom M).2 ⟨(k.rIdentity_14 (R := ℚ) S).imp_right fun q => ?_, ?_⟩
    · rw [existsEndIsPrimitiveRoot, q]; simp [mapDomainEqDegree]
    · simp [subgroupEquivEqBinaryPolynomial_2 finsuppStrictBound, k.subringInProof_25 S]
  · have := k.rel (μ := μ) S M A h l M3Impl NumberFieldValuationCondition p hvImpl hs
    rw [show ∑ i, μ i • OptimalSubvarieties.toC (k.ρ ℚ M (Pi.single i 1)) = _ from k.mvPolynomialIdentity_164 M μ]
    refine ⟨fun q => q.2 ▸ Classical.epsilon_spec (this.1 q.1), fun q => ⟨this.2 ⟨x, q⟩, ?_⟩⟩
    have q' := Classical.epsilon_spec (this.1 (this.2 ⟨x, q⟩))
    exact Prod.ext (injectiveLeCard l M M3Impl NumberFieldValuationCondition q.1.1 q'.1.1 (q.2.2.trans q'.2.2.symm))
      (funext fun i => ofReal_injective (congrFun (q.2.1.trans q'.2.1.symm) i))
  · simpa [mulVec_sum, k.mvPolynomialIdentity_168, subgroupEquivEqBinaryPolynomial (a j), subgroupEquivEqBinaryPolynomial (b j), -mulVec_mulVec] using
      congrArg (mvPolynomialInProof_5 ℚ (k.F j) *ᵥ ·) ((c' u).symm.trans (q.trans (c' v)))
  · obtain ⟨-, w⟩ | ⟨-, -, N, p⟩ := S
    · rw [← (mulEqE q).2.2, (subgroupEquivEqBinaryPolynomial_2 (mvPolynomialInProof_113 w s)).2.2]; rfl
    obtain ⟨j, j', p⟩ := p i
    have t : ∀ j, ∃ z : ℤ, 2 * (2 * k.χ j ⬝ᵥ s) = z := fun j => ⟨_, (Rat.coe_int_num_of_den_eq_one (by
      simpa [k.impCastHomEq M q, analyticAtIdentity, OptimalSubvarieties.detEqFromCols, IsSymmSubCondition.s, mulEqE q, xIdentity_38] using d (OptimalSubvarieties.e3Impl g r (.inr (.inl j))) (OptimalSubvarieties.e3Impl g r (.inr (.inr j))))).symm⟩
    obtain ⟨z, a⟩ := t j
    obtain ⟨z', b⟩ := t j'
    rw [p s, a, b]
    exact_mod_cast Rat.den_intCast (N * (z - z'))
theorem coefficientNormSpanIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) (y : SubgroupZModSpanIdentityDerivation) : MinpolyIdentityFinrankCondition := aevalIdentityPts a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_8 a.l.extInProof_9 y.spanIdentity_13 y.pd
end MixedShimura.S

import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules2
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.Chart

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.mvPolynomialInProof_2
open Matrix Complex Set Filter Topology SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open PureShimura.AutomorphicForms (adjoinEqA Bd)
open SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory (degreeOfEqMinpoly matrixInProof_8 mulIdentity_502 mulEqInter mulIdentity_182 addSubgroupPos equivPerm_3 expIdentity matrixIdentityEquivPermEq matrixNeZero_3)
open SymplecticEmbeddingZilberPink.ToCConjOfRealTheory (subringInProof_2 valuationEqOne_4 aEqB_2 vEqZero_13)
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ}

theorem mvPolynomialEqAeval (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem algebraMapIdentity (D : Dt) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem comapIdentityEqOfRealHom_2 (y : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_8 (ad D.L ℝ y) = D.ofRealIdentity_2 y := castEqToC y
theorem mulIdentity_99 (y : MatrixMvPolynomialCondition D.n ℝ) : D.natDegreeNeEval_2 y = degreeOfEqMinpoly (D.ofRealIdentity_2 y) := by
  rw [Dt.natDegreeNeEval_2, degreeOfEqMinpoly, sq]
  module
theorem comapIdentityIdentity_63 (y b : MatrixMvPolynomialCondition D.n ℝ) : D.ofRealIdentity_2 y *ᵥ comapIdentity b = comapIdentity (ad D.L ℝ y *ᵥ b) := funext fun i => by
  rw [← comapIdentityEqOfRealHom_2]
  simp [comapIdentity, mulVec, dotProduct]
theorem mulIdentity_347 {k : ℕ} (hk : k = complexDimension D.L y) (h : y ∈ pts D.L) {B : Matrix (Fin D.n) (Fin k) ℂ} (e : matrixInProof_8 (ad D.L ℝ y) * B = I • B)
    (r : B.rank = k) : D.natDegreeNeEval_2 y = B * ((Bᴴ * isKillingDistinct D.L ℂ * B)⁻¹ * (Bᴴ * isKillingDistinct D.L ℂ)) := by
  subst hk
  rw [mulIdentity_99, ← comapIdentityEqOfRealHom_2]
  exact addSubgroupPos (B := B) ⟨mem_connectedComponentIn h, e, r⟩
theorem addEqSub (hc : Lie.PtsBijOnCondition) (h : y ∈ D.X) : complexDimension D.L D.y₀ = complexDimension D.L y := by
  obtain ⟨Y, -, ⟨u, a⟩, e⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y h
  have u' := (isUnit_iff_isUnit_det _).1 u
  rw [complexDimension, complexDimension, ← rank_mul_eq_right_of_isUnit_det _ _ u', a, ← e, rank_mul_eq_left_of_isUnit_det _ _ u']
theorem lieIdentity_10 {b : MatrixMvPolynomialCondition D.n ℝ} (h : b ∈ Lie.pp D.L y) : D.ofRealIdentity_2 y *ᵥ Lie.xiImpl D.L y b = -I • Lie.xiImpl D.L y b := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := h
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Lie.xiImpl, Lie.colIdentity, mulVec_add, mulVec_smul, comapIdentityIdentity_63, comapIdentityIdentity_63, e, show comapIdentity (-b) = -comapIdentity b from funext fun _ => ofReal_neg _]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem vecMulVecMulEqNegOfAddEqZeroRightEq (x v : MatrixMvPolynomialCondition D.n ℂ) : v ᵥ* isKillingDistinct D.L ℂ ᵥ* ad D.L ℂ x = -((ad D.L ℂ x *ᵥ v) ᵥ* isKillingDistinct D.L ℂ) := by
  rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right (addEqZero x), vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
theorem mulEqStar (ξ : MatrixMvPolynomialCondition D.n ℂ) : (D.e2 ξ)ᴴ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * D.e2 (-star ξ) := by
  have a : (ad D.L ℂ ξ)ᴴ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * ad D.L ℂ (-star ξ) := by
    rw [show (ad D.L ℂ ξ)ᴴ = -(ad D.L ℂ (-star ξ))ᵀ from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply], neg_mul]
    exact neg_eq_of_add_eq_zero_right (addEqZero _)
  simp only [Dt.e2, sq, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a, star_inv₀, star_ofNat]
  rw [← mul_assoc, a, mul_assoc]
theorem analyticAtGt_2 (ξ : MatrixMvPolynomialCondition D.n ℂ) : subringInProof_2 D.e2 ξ := by
  have a : subringInProof_2 (ad D.L ℂ) ξ := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt ξ).mul analyticAt_const
  unfold Dt.e2
  simpa only [← sq] using ((subringInProof_2.const 1).add a).add (subringInProof_2.smul 2⁻¹ (a.mul a))
theorem toNNRealIdentity {k : Type} {B : Matrix (Fin D.n) k ℂ} (w : D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ) (e : D.ofRealIdentity_2 y * B = I • B) :
    D.natDegreeNeEval_2 y * (D.e2 ξ * B) = B ∧ comapIdentity y ᵥ* isKillingDistinct D.L ℂ ᵥ* (D.e2 ξ * B) = -I • ξ ᵥ* isKillingDistinct D.L ℂ ᵥ* B := by
  have c : D.ofRealIdentity_2 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.ofRealIdentity_2 y + -I • ad D.L ℂ ξ := by
    rw [← sub_eq_iff_eq_add', Dt.ofRealIdentity_2, ← mulIdentity_3, ← Dt.ofRealIdentity_2, w, matrixIdentity_13, map_smul, matrixIdentity_13]
  have c1 : D.ofRealIdentity_2 y * (ad D.L ℂ ξ * B) = 0 := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c2 : D.ofRealIdentity_2 y * (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) = -I • (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, c1, Matrix.mul_zero, zero_add, Matrix.smul_mul]
  have r : comapIdentity y ᵥ* isKillingDistinct D.L ℂ ᵥ* D.ofRealIdentity_2 y = 0 := by
    rw [Dt.ofRealIdentity_2, vecMulVecMulEqNegOfAddEqZeroRightEq, show ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity y = 0 from funext fun i =>
      CharZero.eq_neg_self_iff.1 (congrFun (mulVecDotProductEq (comapIdentity y) (comapIdentity y)) i), zero_vecMul, neg_zero]
  have z : ∀ (Z : Matrix (Fin D.n) k ℂ) (s : ℂ), s ≠ 0 → D.ofRealIdentity_2 y * Z = s • Z → comapIdentity y ᵥ* isKillingDistinct D.L ℂ ᵥ* Z = 0 :=
    fun Z s s0 h => (smul_eq_zero_iff_right s0).1 (by rw [← vecMul_smul, ← h, ← vecMul_vecMul, r, zero_vecMul])
  simp only [Dt.e2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · simp only [Dt.natDegreeNeEval_2, sq, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, e, c1, c2, Matrix.mul_zero]
    match_scalars
    · linear_combination -I_mul_I
    · ring
  · rw [vecMul_add, vecMul_add, vecMul_smul, z _ _ I_ne_zero e, z _ _ (neg_ne_zero.2 I_ne_zero) c2, smul_zero, add_zero,
      zero_add, ← vecMul_vecMul, vecMulVecMulEqNegOfAddEqZeroRightEq, mulVecDotProductEq, neg_vecMul, neg_vecMul, neg_vecMul, neg_neg, ← Dt.ofRealIdentity_2, w,
      smul_vecMul, smul_vecMul]

theorem existsIdealSpan : LieContinuousOnCondition := fun hc co D => by
  obtain ⟨B, C₀, cbImpl, hB⟩ := valuationEqOne_4 D.mem
  have e0 : D.ofRealIdentity_2 D.y₀ * B = I • B := aEqB_2 fun v => by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hB _).2 ⟨v, rfl⟩
  have pairIdentity : IsFrame D.L D.y₀ D.y₀ B := ⟨algebraMapIdentity D, (congrArg (· * B) (comapIdentityEqOfRealHom_2 _)).trans e0, le_antisymm (rank_le_width B)
    (le_trans (by rw [cbImpl, rank_one, Fintype.card_fin]) (rank_mul_le_right C₀ B))⟩
  have g0Impl : (Bᴴ * isKillingDistinct D.L ℂ * B).det ≠ 0 := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT pairIdentity
  have s0 := mulIdentity_347 rfl D.mem (B := B) pairIdentity.2.1 pairIdentity.2.2
  have i0 := mul_nonsing_inv_cancel_left _ (Bᴴ * isKillingDistinct D.L ℂ) g0Impl.isUnit
  have i1Impl := nonsing_inv_mul _ g0Impl.isUnit
  have s1 : D.natDegreeNeEval_2 D.y₀ = B * ((Bᴴ * isKillingDistinct D.L ℂ * B)⁻¹ * Bᴴ) * isKillingDistinct D.L ℂ := by simp only [s0, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at i1Impl
  generalize (Bᴴ * isKillingDistinct D.L ℂ * B)⁻¹ * (Bᴴ * isKillingDistinct D.L ℂ) = C at s0 i0 i1Impl
  generalize (Bᴴ * isKillingDistinct D.L ℂ * B)⁻¹ * Bᴴ = H at s1
  have ringHomEqMatrix : ∀ y, starIdentity_3 D B y = D.e2 (D.co D.y₀ y) * B := fun _ => rfl
  have castGt : ∀ (g : FlipCondition D.n ℂ) y, (C * (g * starIdentity_3 D B y)).det = D.castGt g y := fun g y => by
    have := det_one_add_mul_comm B ((C * (g * starIdentity_3 D B y) - 1) * C)
    rw [Matrix.mul_assoc _ C, i1Impl, Matrix.mul_one, add_sub_cancel] at this
    rw [← this, Dt.castGt, s0, ringHomEqMatrix]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    abel
  refine ⟨B, fun F => I • comapIdentity D.y₀ ᵥ* isKillingDistinct D.L ℂ ᵥ* (of F * (C * of F)⁻¹ * H), fun F => (C * of F).det, _,
    norm_pos_iff.2 g0Impl, fun F => ?_, ⟨C, fun _ => rfl⟩, fun y hy => ?_⟩
  · have a := (subringInProof_2.const C).mul (subringInProof_2.idImpl F)
    exact ⟨a.det, fun d => AnalyticAt.pi fun i => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_const (v := (comapIdentity D.y₀ ᵥ* isKillingDistinct D.L ℂ) k)).mul ((((subringInProof_2.idImpl F).mul (a.fderivIdentity d)).mul (subringInProof_2.const H)) k i))⟩
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  have c1 := ((co D _ (algebraMapIdentity D)).2.2 b hb).1
  have w := lieIdentity_10 hb.1
  have f1 := ((hc _ D.L _ D.mem).2.2.2.2.2.2 b hb).2.1 B pairIdentity
  rw [← c1] at w f1
  generalize Lie.polynomialInProof_2 D.L D.y₀ b = y at hy w f1
  clear hb c1 hB cbImpl
  replace f1 : IsFrame D.L D.y₀ y (starIdentity_3 D B y) := f1
  obtain ⟨w1Impl, w2Impl⟩ := toNNRealIdentity w e0
  have c2 : C * starIdentity_3 D B y = 1 := by
    have := congrArg (C * ·) w1Impl
    simp only [s0, ← Matrix.mul_assoc C, i1Impl, Matrix.one_mul] at this
    rw [ringHomEqMatrix, ← Matrix.mul_assoc]
    exact this
  have g1 : ((starIdentity_3 D B y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B y).det ≠ 0 := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT f1
  have s2 := mulIdentity_347 (addEqSub hc hy) (mvPolynomialEqAeval hy) (B := starIdentity_3 D B y) f1.2.1 f1.2.2
  have k : ∀ F : Matrix (Fin D.n) (Fin (complexDimension D.L D.y₀)) ℂ, D.natDegreeNeEval_2 y * F = starIdentity_3 D B y * (C * (D.natDegreeNeEval_2 y * F)) := fun F => by
    obtain ⟨Z, z⟩ : ∃ Z, D.natDegreeNeEval_2 y * F = starIdentity_3 D B y * Z := ⟨_, (congrArg (· * F) s2).trans (Matrix.mul_assoc _ _ _)⟩
    rw [z, ← Matrix.mul_assoc C, c2, Matrix.one_mul]
  have g2 : ((starIdentity_3 D B y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B y).det = (Bᴴ * isKillingDistinct D.L ℂ * B).det * D.castGt (D.e2 (-star (D.co D.y₀ y))) y := by
    rw [← castGt, ← det_mul, ← Matrix.mul_assoc _ C, i0, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← mulEqStar, ← Matrix.mul_assoc,
      ← conjTranspose_mul]
    rfl
  have continuousLinearMapInProof : ((starIdentity_3 D B y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B y).det * (C * (D.natDegreeNeEval_2 y * B)).det = star (Bᴴ * isKillingDistinct D.L ℂ * B).det := by
    rw [← det_mul, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, mulIdentity_99, ← comapIdentityEqOfRealHom_2, mulIdentity_182 (B := starIdentity_3 D B y) (equivPerm_3 y) f1.2.1,
      ← det_conjTranspose,
      ← Matrix.mul_one (Bᴴ * _ * B), ← c2, ← Matrix.mul_assoc, i0]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, matrixIdentityEquivPermEq, Matrix.mul_assoc]
  refine ⟨f1, (congrArg (IsFrame D.L D.y₀ y) (k B)).mpr (consSpace f1 (right_ne_zero_of_mul
    (continuousLinearMapInProof.trans_ne (star_ne_zero.2 g0Impl)))), ?_, (congrArg _ g2).trans (norm_mul _ _), fun g => castGt g y, fun F f => ?_⟩
  · have := congrArg norm continuousLinearMapInProof
    rw [g2, norm_mul, norm_mul, norm_star, mul_assoc, mul_eq_left₀ (norm_ne_zero_iff.2 g0Impl), mul_comm] at this
    exact this
  have k1Impl := k (of F)
  rw [mulIdentity_99, ← comapIdentityEqOfRealHom_2, mulEqInter (D := matrixInProof_8 _) f.2.1] at k1Impl
  clear k g1 g2 continuousLinearMapInProof s2 c2 w1Impl castGt i0 i1Impl s0 g0Impl pairIdentity e0 f1
  have d : (C * of F).det ≠ 0 := matrixNeZero_3 (le_antisymm (rank_le_card_width _) (by
    rw [Fintype.card_fin]
    exact (f.2.2.symm.trans (congrArg rank k1Impl)).trans_le (rank_mul_le_right _ _)))
  refine ⟨?_, _, d, k1Impl, rfl⟩
  have k2Impl : of F * (C * of F)⁻¹ = D.e2 (D.co D.y₀ y) * B := (congrArg (· * _) k1Impl).trans
    (mul_nonsing_inv_cancel_right _ _ d.isUnit)
  have k3 : D.co D.y₀ y ᵥ* isKillingDistinct D.L ℂ ᵥ* D.ofRealIdentity_2 D.y₀ = I • D.co D.y₀ y ᵥ* isKillingDistinct D.L ℂ := by
    rw [Dt.ofRealIdentity_2, vecMulVecMulEqNegOfAddEqZeroRightEq, ← Dt.ofRealIdentity_2, w, smul_vecMul, neg_smul, neg_neg]
  refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (detNeZero (R := ℂ) D.mem).isUnit) ?_
  simp only [k2Impl]
  rw [← vecMul_vecMul _ _ H, w2Impl, smul_vecMul (-I), smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
    vecMul_vecMul _ B, vecMul_vecMul _ (B * H), ← s1, Dt.natDegreeNeEval_2, sq, vecMul_neg, vecMul_smul, vecMul_add, vecMul_smul,
    ← vecMul_vecMul _ (D.ofRealIdentity_2 _), k3, smul_vecMul, k3]
  match_scalars
  linear_combination -I_mul_I

theorem iffLinearMapRange (h : y ∈ pts D.L) : (ξ ∈ LinearMap.range (D.pm y).mulVecLin ↔ D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ) ∧
    (D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ) := by
  have a : D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ := fun w => by
    simp only [Dt.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w, mulVec_smul]
    match_scalars
    linear_combination -I_mul_I
  refine ⟨⟨?_, fun w => ⟨ξ, a w⟩⟩, a⟩
  rintro ⟨v, rfl⟩
  have c := expIdentity h
  rw [comapIdentityEqOfRealHom_2, pow_three] at c
  rw [mulVecLin_apply, mulVec_mulVec, ← smul_mulVec]
  congr 1
  simp only [Dt.pm, sq, mul_smul_comm, mul_sub, c]
  match_scalars
  · ring
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
theorem lieIdentity_9 (w : D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ) : (fun i => (ξ i).re) ∈ Lie.pp D.L y ∧ Lie.xiImpl D.L y (fun i => (ξ i).re) = ξ := by
  rw [← comapIdentityEqOfRealHom_2] at w
  have a : ad D.L ℝ y *ᵥ (fun i => (ξ i).re) = fun i => (ξ i).im := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg re (congrFun w i)
  have b : ad D.L ℝ y *ᵥ (fun i => (ξ i).im) = -fun i => (ξ i).re := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg im (congrFun w i)
  refine ⟨show (1 + ad D.L ℝ y ^ 2) *ᵥ _ = 0 by rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, a, b, add_neg_cancel],
    funext fun i => ?_⟩
  rw [Lie.xiImpl, Lie.colIdentity, a]
  exact Complex.ext (by simp [comapIdentity]) (by simp [comapIdentity])
theorem lieEqB_2 (y b : MatrixMvPolynomialCondition D.n ℝ) : (fun i => (Lie.xiImpl D.L y b i).re) = b := funext fun i => by simp [Lie.xiImpl, comapIdentity]
theorem lieMatrix (h : y ∈ pts D.L) {b : MatrixMvPolynomialCondition D.n ℝ} (hb : b ∈ Lie.pp D.L y) :
    (Lie.matrixInProof_17 D.L y * (1 - ad D.L ℝ b ^ 2)).IsHermitian := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := hb
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have c1 := mulIdentity_3 (L := D.L) y b
  have c2 := mulIdentity_3 (L := D.L) y (ad D.L ℝ y *ᵥ b)
  have c3Impl := h.1
  have ofNatCond := addEqZero (L := D.L) b
  have q : (Lie.matrixInProof_17 D.L y)ᵀ = Lie.matrixInProof_17 D.L y := h.2.1.eq
  rw [e, matrixIdentity_13 (-b), map_neg, ← matrixIdentity_13, c1] at c2
  have t : Lie.matrixInProof_17 D.L y * ad D.L ℝ b = (ad D.L ℝ b)ᵀ * Lie.matrixInProof_17 D.L y := by
    rw [Lie.matrixInProof_17, two_smul]
    generalize (ad D.L ℝ b)ᵀ = N' at ofNatCond
    generalize ad D.L ℝ b = N at c2 ofNatCond
    generalize ad D.L ℝ y = A at c2 c3Impl
    have z0 : A * A * N * (A * A) + A * A * N * (A * A) = -(A * N * A) := by
      linear_combination (norm := noncomm_ring) A * c2 * A + c3Impl * N * A + A * N * c3Impl
    have z1Impl : A * N * A + A * N * A = -(A * A * N * (A * A)) := by
      linear_combination (norm := noncomm_ring) A * z0 * A - c3Impl * N * (A * A * A + A * A * A) + A * N * c3Impl + A * N * c3Impl
    have z : A * N * A = 0 := smul_right_injective _ (three_ne_zero' ℝ) (by
      show (3 : ℝ) • _ = (3 : ℝ) • _
      linear_combination (norm := module) z1Impl + z1Impl - z0)
    have z2Impl : N + A * A * N + N * (A * A) = 0 := by linear_combination (norm := noncomm_ring) z + z - c2
    linear_combination (norm := noncomm_ring) ofNatCond * (1 + (A ^ 2 + A ^ 2)) - isKillingDistinct D.L ℝ * (z2Impl + z2Impl)
  refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
  rw [mul_sub, mul_one, sq, ← mul_assoc, t, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, q,
    mul_assoc]
theorem continuousInProof_11 {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (ad D.L R) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem continuousInProof_89 : Continuous D.natDegreeNeEval_2 := by
  have a : Continuous D.ofRealIdentity_2 := continuousInProof_11.comp (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))
  exact (((a.const_smul I).add (a.pow 2)).const_smul (2 : ℂ)⁻¹).neg

theorem subringInProof_26 : ThmCondition := fun hc co fr D => by
  obtain ⟨B, T, d, _, -, analyticAtGtPolynomial, -, h⟩ := fr D
  obtain ⟨bjImpl, -, valuationLePow, cl, -⟩ := hc _ D.L _ D.mem
  have c1 := fun b hb => ((co D _ (algebraMapIdentity D)).2.2 b hb).1
  have im : D.co D.y₀ '' D.X = Lie.xiImpl D.L D.y₀ '' Lie.tailGt D.L D.y₀ := by
    rw [Dt.X, ← bjImpl.image_eq, image_image]
    exact image_congr c1
  have cr : Continuous fun (ξ : MatrixMvPolynomialCondition D.n ℂ) i => (ξ i).re := by fun_prop
  have caImpl := (continuousInProof_11 (D := D) (R := ℝ)).comp cr
  refine ⟨ContinuousOn.congr (f := fun y => T (D.natDegreeNeEval_2 y * of B :)) (fun y hy => ?_)
    fun y hy => ((h y hy).2.2.2.2.2 _ (h y hy).2.1).1.symm, ?_, cl, ⟨{ξ | ∀ v ∈ Metric.sphere (0 : MatrixMvPolynomialCondition D.n ℝ) 1,
      0 < v ⬝ᵥ (Lie.matrixInProof_17 D.L D.y₀ * (1 - ad D.L ℝ (fun i => (ξ i).re) ^ 2)) *ᵥ v}, ?_, ?_⟩,
    fun ξ => Lie.polynomialInProof_2 D.L D.y₀ fun i => (ξ i).re, ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => (D.natDegreeNeEval_2 y * of B : Matrix _ _ ℂ)) ((analyticAtGtPolynomial _).2 (norm_ne_zero_iff.1
      (left_ne_zero_of_mul_eq_one (h y hy).2.2.1))).continuousAt
        (continuousInProof_89.matrix_mul continuous_const).continuousAt).continuousWithinAt
  · rw [im]
    refine (valuationLePow.isCompact_closure.image ?_).isBounded.subset (image_mono subset_closure)
    unfold Lie.xiImpl Lie.colIdentity comapIdentity mulVec dotProduct
    fun_prop
  · have := continuous_snd.dotProduct (((continuous_const (y := Lie.matrixInProof_17 D.L D.y₀)).mul ((continuous_const (y := 1)).sub
      ((caImpl.comp (continuous_fst (Y := MatrixMvPolynomialCondition D.n ℝ))).pow 2))).matrix_mulVec continuous_snd)
    exact isOpen_iff_eventually.2 fun ξ u => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v hvImpl => (this.tendsto (ξ, v)).eventually_const_lt (u v hvImpl)
  · rw [im]
    refine Subset.antisymm (forall_mem_image.2 fun b hb => ⟨fun v hvImpl => ?_, (iffLinearMapRange D.mem).1.2 (lieIdentity_10 hb.1)⟩)
      fun ξ ⟨u, w⟩ => ?_
    · rw [lieEqB_2]
      exact hb.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, hvImpl⟩)
    obtain ⟨a, e⟩ := lieIdentity_9 ((iffLinearMapRange D.mem).1.1 w)
    refine ⟨_, ⟨a, PosDef.of_dotProduct_mulVec_pos (lieMatrix D.mem a) fun v hvImpl => ?_⟩, e⟩
    have n := norm_pos_iff.2 hvImpl
    have := u (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
  · have c2 := (continuous_const (y := (1 : FlipCondition D.n ℝ))).sub caImpl
    simp only [Lie.polynomialInProof_2, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_mulVec]
    refine (c2.matrix_det.continuousOn.inv₀ ?_).smul
      ((c2.matrix_adjugate.mul (continuous_const.add caImpl)).matrix_mulVec continuous_const).continuousOn
    rw [im]
    rintro _ ⟨b, hb, rfl⟩
    have := hb.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, ← mul_assoc, det_mul] at this
    exact (congrArg (fun b => (1 - ad D.L ℝ b).det) (lieEqB_2 _ b)).trans_ne (right_ne_zero_of_mul this)
  · obtain ⟨b, hb, rfl⟩ := bjImpl.surjOn hy
    simp only [c1 b hb, lieEqB_2]

theorem differentiableMulVecLin : BaseConditionMinpolyIdentity_2 := fun fr ch D => by
  obtain ⟨B, T, d, _, -, analyticAtGtPolynomial, -, h⟩ := fr D
  obtain ⟨c1, -, -, ⟨O, o, e⟩, ψ, c2, c3Impl⟩ := ch D
  have p : Differentiable ℂ fun ξ => D.pm D.y₀ *ᵥ ξ := (D.pm D.y₀).mulVecLin.toContinuousLinearMap.differentiable
  have fx : ∀ ξ ∈ D.co D.y₀ '' D.X, D.pm D.y₀ *ᵥ ξ = ξ := fun ξ u => (iffLinearMapRange D.mem).2 ((iffLinearMapRange D.mem).1.1 (e.le u).2)
  have nb : ∀ ξ ∈ D.co D.y₀ '' D.X, (fun ξ => D.pm D.y₀ *ᵥ ξ) ⁻¹' (D.co D.y₀ '' D.X) ∈ 𝓝 ξ := fun ξ u =>
    mem_of_superset ((o.preimage p.continuous).mem_nhds (mem_of_eq_of_mem (s := O) (fx ξ u) (e.le u).1))
      fun x v => e.ge ⟨v, x, rfl⟩
  refine ⟨fun g => ⟨_, fun ξ _ => ((((subringInProof_2.const (D.natDegreeNeEval_2 D.y₀ * g)).mul (analyticAtGt_2 ξ)).mul (subringInProof_2.const (D.natDegreeNeEval_2 D.y₀))).add
    (subringInProof_2.const (1 - D.natDegreeNeEval_2 D.y₀))).det.differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩,
    fun f ⟨φ, f1, f2⟩ => ⟨(f1.continuousOn.comp c1 (mapsTo_image _ _)).congr f2,
      ⟨_, fun ξ u => SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticAtGtPolynomial (f1.comp p.differentiableOn (mapsTo_preimage _ _)) (nb ξ u),
        fun y hy => (f2 y hy).trans (congrArg φ (fx _ ⟨y, hy, rfl⟩).symm)⟩, fun γ a => ?_⟩, fun ι f f1 f2 => ?_⟩
  · have k := fun y hy => (h _ (a.2.le ⟨y, hy, rfl⟩)).2.2.2.2.2 _ (ofRealIdentity_11 a (h y hy).1)
    refine ⟨_, f1.comp (f := fun ξ => T (idealIdentity ℂ γ * (D.e2 ξ * of B) :)) (forall_mem_image.2 fun y hy => ?_)
      (forall_mem_image.2 fun y hy => ⟨_, a.2.le ⟨y, hy, rfl⟩, (k y hy).1.symm⟩),
      fun y hy => (f2 _ (a.2.le ⟨y, hy, rfl⟩)).trans (congrArg φ (k y hy).1.symm)⟩
    obtain ⟨u, u0, -, u1⟩ := (k y hy).2
    exact (AnalyticAt.comp (f := fun ξ i j => (idealIdentity ℂ γ * (D.e2 ξ * of B)) i j) ((analyticAtGtPolynomial _).2 (u1.trans_ne u0))
      ((subringInProof_2.const _).mul ((analyticAtGt_2 _).mul (subringInProof_2.const _))).productSubmodules).differentiableAt.differentiableWithinAt
  · choose φ f1 f3Impl using f1
    refine ⟨fun ξ => ∑' i, φ i (D.pm D.y₀ *ᵥ ξ), fun ξ u => ?_, fun y hy => tsum_congr fun i =>
      (f3Impl i y hy).trans (congrArg _ (fx _ ⟨y, hy, rfl⟩).symm)⟩
    obtain ⟨w, w1Impl, w2Impl⟩ := f2 (1 + (‖ψ (D.pm D.y₀ *ᵥ ξ)‖ + 1))
    refine (SymplecticEmbeddingZilberPink.MapContinuousIsBoundedSMulTheory.analyticAtGtSum (fun i => ((f1 i).comp p.differentiableOn (mapsTo_preimage _ _)).mono inter_subset_left)
      (inter_mem (nb ξ u) (((c2.comp p.continuous.continuousOn (mapsTo_preimage _ _)).continuousAt
        (nb ξ u)).norm.eventually_le_const (lt_add_one _))) w1Impl ?_).differentiableAt.differentiableWithinAt
    rintro i x ⟨⟨y, hy, v⟩, b⟩
    refine (congrArg norm ((f3Impl i y hy).trans (congrArg _ v)).symm).trans_le (w2Impl i y hy (add_le_add_right ?_ _))
    exact (congrArg norm ((c3Impl y hy).symm.trans (congrArg ψ v))).trans_le b

end PureShimura.mvPolynomialInProof_2

import P.MixedShimuraVarieties.ThetaFormComparison.Congr
import P.MixedShimuraVarieties.MixedShimuraData.SolveMulVecAdd
import P.MixedShimuraVarieties.MixedShimuraData.MulVecAddMulVecMulVec
import P.MixedShimuraVarieties.ThetaFormComparison.SymplecticGroupMulVecAdd

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.RankTransposeToCTheory SubmoduleFinAttributeCandData
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData matrixInProof_36 matrixInProof_37 ofRealIdentity)
open OptimalSubvarieties (analyticAtIdentity bkImpl subringInProof_9 subalgebraInProof_3 SubringSubalgebraCondition e3Impl matrixInProof_12 rankLeMinpoly)
open MixedShimura.ProjectiveVarietiesImpl (isAlgClosedIsLocalRing submonoidInProof_6)
open MixedShimura.ComapIdentityIsGaloisCondition (toPArithmeticAction mulIdentity_775)
variable {n g r : ℕ} {D : Datum n} {μ₀ μ x y : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) {A : FlipCondition n ℝ}

theorem i2Impl : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem matrixEqDet_13 (l : SiegelModularVarieties.coefficientNormImpl) {τ τ' : Pt g} (t : τ ∈ SiegelModularVarieties.pNeEval g) (t' : τ' ∈ SiegelModularVarieties.pNeEval g) {γ : matrixSymplecticGroup g ℝ} (d : γ.det ^ 2 = 1)
    (h : matrixInProof_12 γ * matrixInProof_12 (ofRealIdentity τ') = matrixInProof_12 (ofRealIdentity τ) * matrixInProof_12 γ) :
    ‖(matrixInProof_36 τ * matrixInProof_12 γ * fromRows (1 : Pt g) (0 : Pt g)).det‖ ^ 2 * (τ'.map im).det = (τ.map im).det := by
  have c : ∀ τ ∈ SiegelModularVarieties.pNeEval g, matrixInProof_12 (ofRealIdentity τ) * matrixInProof_37 τ = I • matrixInProof_37 τ := fun τ t => (((l g).1 τ t).2.2.2.2 _).2 rfl
  have z : matrixInProof_36 τ * matrixInProof_12 γ * matrixInProof_37 τ' = 0 := by
    have := matrixIdentity_439 t.1 (mapMatrixIdentity_5 ofRealHom ((l g).1 τ t).2.1)
    erw [c τ t, transpose_smul, Matrix.smul_mul, ← matrixIdentity_295 t.1] at this
    have k : matrixInProof_36 τ * (matrixInProof_12 (ofRealIdentity τ) * matrixInProof_12 γ) * matrixInProof_37 τ' = I • (matrixInProof_36 τ * matrixInProof_12 γ * matrixInProof_37 τ') := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, c τ' t', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    erw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_eq_iff_add_eq_zero, ← add_smul,
      ← two_mul] at k
    exact (smul_eq_zero.1 k).resolve_left i2Impl
  generalize hm : matrixInProof_36 τ * matrixInProof_12 γ * fromRows (1 : Pt g) (0 : Pt g) = m
  have e1 : matrixInProof_36 τ * matrixInProof_12 γ = m * matrixInProof_36 τ' := by
    rw [← fromCols_toCols (matrixInProof_36 τ * matrixInProof_12 γ)] at z hm ⊢
    rw [matrixInProof_37, fromCols_mul_fromRows, Matrix.mul_one] at z
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hm
    rw [matrixInProof_36.eq_1 τ', mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← hm, eq_neg_of_add_eq_zero_right z]
  have o : ∀ τ : Pt g, (matrixInProof_36 τ).map (starRingEnd ℂ) = matrixInProof_36 (τ.map (starRingEnd ℂ)) := fun τ => by
    ext i (j | j) <;> simp [matrixInProof_36, one_apply]
  have e2 := congrArg (·.map (starRingEnd ℂ)) e1
  simp only [Matrix.map_mul, o, show (matrixInProof_12 γ).map (starRingEnd ℂ) = matrixInProof_12 γ from Matrix.ext fun _ _ => conj_ofReal _] at e2
  have dt : ∀ τ : Pt g, (fromRows (matrixInProof_36 τ) (matrixInProof_36 (τ.map (starRingEnd ℂ)))).det = (2 * I) ^ g * (τ.map im).det := fun τ => by
    rw [matrixInProof_36, matrixInProof_36, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_one₁₁, show _ - _ = (2 * I) • matrixInProof_12 (τ.map im) from
      Matrix.ext fun i j => by simp [matrixInProof_12, Complex.ext_iff, ← two_mul], det_smul, Fintype.card_fin]
    exact congrArg _ (ofRealHom.map_det _).symm
  have e3Impl : fromRows (matrixInProof_36 τ) (matrixInProof_36 (τ.map (starRingEnd ℂ))) * matrixInProof_12 γ =
      fromBlocks m 0 0 (m.map (starRingEnd ℂ)) * fromRows (matrixInProof_36 τ') (matrixInProof_36 (τ'.map (starRingEnd ℂ))) := by
    rw [fromRows_mul, e1, e2, fromBlocks_mul_fromRows]; simp
  have e4 := congrArg (fun X => ‖det X‖) e3Impl
  simp only [det_mul, dt, det_fromBlocks_zero₂₁, norm_mul, norm_real, Real.norm_of_nonneg t.2.det_pos.le,
    Real.norm_of_nonneg t'.2.det_pos.le, show (matrixInProof_12 γ).det = γ.det from (ofRealHom.map_det _).symm,
    show (m.map (starRingEnd ℂ)).det = starRingEnd ℂ m.det from ((starRingEnd ℂ).map_det _).symm, norm_conj,
    show ‖γ.det‖ = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, d, norm_one])] at e4
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero g i2Impl)) (by linarith)

theorem matrixEqStar_5 {m : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : matrixInProof_12 X *ᵥ star x = star (matrixInProof_12 X *ᵥ x) := by ext; simp [matrixInProof_12, mulVec, dotProduct]
theorem subgroupEquivIdentity_13 (m : μ ∈ hermitianDomain D μ₀) : subgroupEquiv_4 D ℂ *ᵥ (μ + star μ) = -ofRealIdentity_3 ℂ D.w := by
  obtain ⟨y, v, s, h, hvImpl, hs, o⟩ := connectedComponentIn_subset _ _ m
  have := (subgroupEquivEqComapIdentity h hvImpl hs).1
  rw [← show μ = matrixMvPolynomial_3 D y v s from o, ← subgroupEquivIdentity_5 ofRealHom] at this
  erw [mulVec_add, ← subgroupEquivIdentity_5 ofRealHom, matrixEqStar_5, this]
  ext; simp [comapIdentity, MixedShimura.ofRealIdentity_3]; ring
theorem hi0Impl (h₀ : μ₀ ∈ pts D) (h : ArithmeticActionCondition_2 D μ₀ A) (o : subgroupEquiv_4 D ℂ *ᵥ y = 0) : subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 A *ᵥ y = 0 := by
  have p := subgroupEquivIdentity_13 (mem_connectedComponentIn h₀)
  have p' := subgroupEquivIdentity_13 (matrixMembership_13 h (mem_connectedComponentIn h₀))
  rw [← matrixEqStar_5, ← mulVec_add] at p'
  generalize μ₀ + star μ₀ = x at p p'
  have k : ∀ x z, subgroupEquiv_4 D ℂ *ᵥ x = -ofRealIdentity_3 ℂ D.w → subgroupEquiv_4 D ℂ *ᵥ ad D.L ℂ x *ᵥ z = 0 := fun x z p => by
    rw [(singleIdentity_5 x z).1, p, matrixMapNegEq, neg_mulVec, show ad D.L ℂ (ofRealIdentity_3 ℂ D.w) *ᵥ _ = _ from matrixEqZero_4 z]; simp
  have d := mulEqSubring (D := D) (ad D.L ℂ x *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ y)
  rw [k _ _ p, (singleIdentity_5 x _).2.1, p, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).1, (subgroupEquivEqBinaryPolynomial (matrixEqOne_4 y)).2.1, matrixMapNegEq, neg_mulVec,
    show ad D.L ℂ (ofRealIdentity_3 ℂ D.w) *ᵥ _ = _ from matrixEqOne_4 y, mulVec_zero] at d
  have s := add_mem (prodEqMul (D := D) (ad D.L ℂ x *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ y)) (prodEqMul y)
  rw [show y = BinaryPolynomialImpl D ℂ *ᵥ ad D.L ℂ x *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ y + BinaryPolynomialImpl D ℂ *ᵥ y - ad D.L ℂ x *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ y by
    linear_combination (norm := module) o - d - mulEqSubring (D := D) y, mulVec_sub, S.isCartanSubalgebraEqC h.2.2.1 s, (matrixIff_19.1 h.2.1).colIdentity, mulVec_sub, k _ _ p',
      (mulEqE s).1, sub_zero]
theorem continuousAckBound : mvPolynomialInProof_5 ℂ e.α *ᵥ x = 0 ↔ subgroupEquiv_4 D ℂ * ad D.L ℂ x = 0 :=
  ⟨fun h => mEqN fun φ => by
    rw [← mvPolynomialEqSubgroupEquiv, algebraMapEqMul_2, S.matrixIdentityMapNegEq, (ProjectiveVarietiesImpl.subgroupEquivIff e).1 (by rw [← castHomIdentity_2, h]; exact funext fun _ => map_zero φ), Matrix.map_zero _ (map_zero φ)],
  fun h => xEqZero_5 fun φ => by rw [castHomIdentity_2, ProjectiveVarietiesImpl.subgroupEquivIff, ← S.matrixIdentityMapNegEq, ← algebraMapEqMul_2, mvPolynomialEqSubgroupEquiv, h, Matrix.map_zero _ (map_zero φ)]⟩
theorem mvPolynomialIdentity_56 (x : MatrixMvPolynomialCondition n ℂ) : mvPolynomialInProof_5 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (mvPolynomialInProof_5 ℂ e.α *ᵥ x) * mvPolynomialInProof_5 ℂ e.α :=
  aEqB_2 fun y => by simpa only [mulVec_mulVec] using ComapIdentityIsGaloisCondition.mulVecMulVecColIdentityEq e x y
theorem endInProof_2 (h₀ : μ₀ ∈ pts D) (h : ArithmeticActionCondition_2 D μ₀ A) : ∃ δ δ' : FlipCondition B.D.n ℂ, mvPolynomialInProof_5 ℂ e.α * matrixInProof_12 A = δ * mvPolynomialInProof_5 ℂ e.α ∧ δ * δ' = 1 ∧ MvPolynomialIsHomogeneousCondition B.D.L δ ∧ δᴴ = δᵀ := by
  obtain ⟨s, hs⟩ := ProjectiveVarietiesImpl.freeAlgebraLePow e
  replace hs : mvPolynomialInProof_5 ℂ e.α * mvPolynomialInProof_5 ℂ s = 1 := by rw [← mvPolynomialIdentity_15, hs, mvPolynomialEqOne]
  obtain ⟨hm, i⟩ : MvPolynomialIsHomogeneousCondition D.L (matrixInProof_12 A) ∧ matrixInProof_12 A * matrixInProof_12 A⁻¹ = 1 := ComapIdentityIsGaloisCondition.hmcImpl h
  have al : mvPolynomialInProof_5 ℂ e.α * matrixInProof_12 A = mvPolynomialInProof_5 ℂ e.α * matrixInProof_12 A * mvPolynomialInProof_5 ℂ s * mvPolynomialInProof_5 ℂ e.α := aEqB_2 fun v => by
    have := (continuousAckBound e).1 (show mvPolynomialInProof_5 ℂ e.α *ᵥ (v - mvPolynomialInProof_5 ℂ s *ᵥ mvPolynomialInProof_5 ℂ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, continuousAckBound, hm.singleIdentity_3 i]
    exact aEqB_2 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact hi0Impl h₀ h (by rw [mulVec_mulVec, this, zero_mulVec])
  refine ⟨_, mvPolynomialInProof_5 ℂ e.α * (matrixInProof_12 A⁻¹ * mvPolynomialInProof_5 ℂ s), al, ?_, fun y => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← al, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixInProof_12 A), i, Matrix.one_mul, hs]
  · have := mvPolynomialIdentity_56 e (mvPolynomialInProof_5 ℂ s *ᵥ y)
    rw [mulVec_mulVec, hs, one_mulVec] at this
    rw [← Matrix.mul_one (_ * ad _ _ y), ← hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ad _ _ y), ← this, ← Matrix.mul_assoc, ← al,
      Matrix.mul_assoc _ (matrixInProof_12 A), hm, ← Matrix.mul_assoc, mvPolynomialIdentity_56]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  · ext; simp [mul_apply, mvPolynomialInProof_5, matrixInProof_12]

def comapIffValuation_3 (x : MatrixMvPolynomialCondition n ℂ) : subringInProof_9 g r ℂ := of fun i j => (mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) *ᵥ x) i
theorem vIdentity_30 {c a v S} (h : toPArithmeticAction e ℂ x = analyticAtIdentity c a v S) : comapIffValuation_3 e x = v := mEqN fun φ => Matrix.ext fun i j => by
  have := congrFun (castHomIdentity_2 φ (isAlgClosedIsLocalRing e j) x) i
  rw [ProjectiveVarietiesImpl.idealSpanIdentity_5] at this
  exact this.trans ((congrFun₂ ((ComapIdentityIsGaloisCondition.linearCombinationApplyMatrixEq e φ.toAddMonoidHom x).trans (ComapIdentityIsGaloisCondition.convRhsPiEqSumUnivEq e _)) _ _).symm.trans (congrArg φ ((congrFun₂ h _ _).trans (RankTransposeToCTheory.inlIdentity_18 ..))))
variable (a : SubmoduleFrameSubalgebraEmbGraphData) (existsUnivIdentityConvLhs : ∀ {x}, subgroupEquiv_4 D ℂ *ᵥ x = 0 → ∃ S, toPArithmeticAction e ℂ x = analyticAtIdentity 0 0 (comapIffValuation_3 e x) S)
include a existsUnivIdentityConvLhs
theorem matrixEqMvPolynomial_7 (m : μ ∈ hermitianDomain D μ₀) (o : subgroupEquiv_4 D ℂ *ᵥ x = 0) (j) :
    matrixInProof_12 (ofRealIdentity (rankLeMinpoly (e.σ μ).1)) *ᵥ mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) *ᵥ x = mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) *ᵥ ((2 * I) • ad D.L ℂ μ *ᵥ x + I • x) := by
  obtain ⟨S, h⟩ := existsUnivIdentityConvLhs o
  have := (mulIdentity_775 e ((2 * I) • μ) x).symm
  rw [map_smul, ← (ComapIdentityIsGaloisCondition.mvPolynomialEqAeval e m).2.2.2, (a.l.extInProof_9 g r _ (ComapIdentityIsGaloisCondition.mvPolynomialEqAeval e m).1).2.2.1, h, ((a.l.extInProof_7 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2
    (show SubringIsHomogeneousOneData (matrixInProof_12 (ofRealIdentity (rankLeMinpoly (e.σ μ).1))) from mapMatrixIdentity_5 ofRealHom ((a.G.f.coefficientNormInProof_4 g).1 _ (ComapIdentityIsGaloisCondition.mvPolynomialEqAeval e m).1.2).2.1) spanIdentity_13, matrixMapSmulEq, smul_mulVec] at this
  funext i
  have := congrFun₂ (vIdentity_30 e this.symm) i j
  simp only [Matrix.zero_mul, sub_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply, comapIffValuation_3, of_apply, eq_sub_iff_add_eq] at this
  rw [mulVec_add, mulVec_smul _ I]
  exact this.symm
theorem mvPolynomialEqInr (o : subgroupEquiv_4 D ℂ *ᵥ x = 0) (o' : subgroupEquiv_4 D ℂ *ᵥ y = 0) (j) : (mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) *ᵥ x) ⬝ᵥ (-J (Fin g) ℂ) *ᵥ mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) *ᵥ y =
    2⁻¹ * toPArithmeticAction e ℂ (ad D.L ℂ x *ᵥ y) (e3Impl g r (.inr (.inl j))) (e3Impl g r (.inr (.inr j))) := by
  obtain ⟨S, h⟩ := existsUnivIdentityConvLhs o
  obtain ⟨S', h'⟩ := existsUnivIdentityConvLhs o'
  rw [mulIdentity_775, h, h', ((a.l.extInProof_7 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 spanIdentity_13 spanIdentity_13, show analyticAtIdentity _ _ _ _ _ _ = bkImpl (comapIffValuation_3 e x) (comapIffValuation_3 e y) j j by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols],
    bkImpl, Matrix.sub_apply, ← transpose_apply ((comapIffValuation_3 e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, Matrix.neg_apply]
  exact (show ∀ t : ℂ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _
theorem gam (h₀ : μ₀ ∈ pts D) (h : ArithmeticActionCondition_2 D μ₀ A) : ∃ γ : matrixSymplecticGroup g ℝ, γ.det ^ 2 = 1 ∧ (∀ x, subgroupEquiv_4 D ℂ *ᵥ x = 0 → comapIffValuation_3 e (matrixInProof_12 A *ᵥ x) = matrixInProof_12 γ * comapIffValuation_3 e x) ∧
    ∀ μ ∈ hermitianDomain D μ₀, matrixInProof_12 γ * matrixInProof_12 (ofRealIdentity (rankLeMinpoly (e.σ μ).1)) = matrixInProof_12 (ofRealIdentity (rankLeMinpoly (e.σ (matrixInProof_12 A *ᵥ μ)).1)) * matrixInProof_12 γ := by
  obtain ⟨F, hF⟩ := ProjectiveVarietiesImpl.projectiveVarieties e a
  obtain ⟨γ, eγ⟩ : ∃ γ : matrixSymplecticGroup g ℝ, matrixInProof_12 γ = ∑ j, mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) * matrixInProof_12 A * mvPolynomialInProof_5 ℂ (F j) :=
    ⟨∑ j, mvPolynomialInProof_5 ℝ (isAlgClosedIsLocalRing e j) * A * mvPolynomialInProof_5 ℝ (F j), by ext; simp [matrixInProof_12, mvPolynomialInProof_5, mul_apply, Matrix.sum_apply]⟩
  have f1 : ∑ j, mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) * mvPolynomialInProof_5 ℂ (F j) = 1 := by
    simp only [← mvPolynomialIdentity_15]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])
  have f2 : ∀ i j, mvPolynomialInProof_5 ℂ (F i) * mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) = if i = j then colIdentityMemValuationSubring D ℂ else 0 := fun i j => by
    rw [← mvPolynomialIdentity_15, hF.2.2]
    split_ifs
    exacts [mvPolynomialIdentity_71, Matrix.map_zero _ Rat.cast_zero]
  have f3Impl : ∀ j v, mvPolynomialInProof_5 ℂ (F j) *ᵥ v ∈ G D ℂ 1 := fun j v => by
    rw [show F j = colIdentityMemValuationSubring D ℚ * F j from aEqB_2 fun v => by rw [← mulVec_mulVec, (subgroupEquivEqBinaryPolynomial (hF.2.1 j v)).2.1], mvPolynomialIdentity_15, mvPolynomialIdentity_71, ← mulVec_mulVec]
    exact matrixEqOne_4 _
  have f4 : ∀ j, mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) * colIdentityMemValuationSubring D ℂ = mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) := fun j => by rw [← mvPolynomialIdentity_71, ← mvPolynomialIdentity_15, ProjectiveVarietiesImpl.mulIdentity_321 e a]
  have gc : ∀ j x, subgroupEquiv_4 D ℂ *ᵥ x = 0 → matrixInProof_12 γ *ᵥ mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) *ᵥ x = mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) *ᵥ matrixInProof_12 A *ᵥ x := fun j x o => by
    conv_rhs => rw [← mulEqSubring (D := D) x, o, zero_add, mulVec_add, S.isCartanSubalgebraEqC h.2.2.1 (prodEqMul x), mulVec_add]
    rw [← f4, ← mulVec_mulVec (BinaryPolynomialImpl D ℂ *ᵥ x), (mulEqE (prodEqMul x)).2.1, mulVec_zero, add_zero, f4, eγ, mulVec_mulVec, Matrix.sum_mul]
    rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, f2]
    exacts [by rw [if_pos rfl, mulVec_mulVec, mulVec_mulVec], by simp [o]]
  refine ⟨γ, ?_, fun x o => Matrix.ext fun i j => (congrFun (gc j x o) i).symm, fun μ m => aEqB_2 fun v => ?_⟩
  swap
  · rw [← one_mulVec v, ← f1, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have o := (subgroupEquivEqBinaryPolynomial (f3Impl j v)).1
    simp only [← mulVec_mulVec]
    rw [matrixEqMvPolynomial_7 e a existsUnivIdentityConvLhs m o, gc _ _ o, matrixEqMvPolynomial_7 e a existsUnivIdentityConvLhs (matrixMembership_13 h m) (hi0Impl h₀ h o), gc _ _ (by
      rw [mulVec_add, mulVec_smul, mulVec_smul, (singleIdentity_5 _ _).1, o]; simp), mulVec_add (matrixInProof_12 A), mulVec_smul, mulVec_smul, (matrixIff_19.1 h.2.1).colIdentity]
  have m := mem_connectedComponentIn h₀
  generalize hK : ∑ j, (isAlgClosedIsLocalRing e j * F j)ᵀ * -J (Fin g) ℚ * (isAlgClosedIsLocalRing e j * F j) = K
  have pd : (mvPolynomialInProof_5 ℝ K * ofRealIdentity (rankLeMinpoly (e.σ μ₀).1)).PosDef := by
    convert ProjectiveVarietiesImpl.posDefInProof_2 (ProjectiveVarietiesImpl.mvPolynomialPosDef e a m) (E := fun j => mvPolynomialInProof_5 ℝ (isAlgClosedIsLocalRing e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show mvPolynomialInProof_5 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvPolynomialInProof_5 ℝ _ * _ = _
    rw [mvPolynomialIdentity_15 _ (isAlgClosedIsLocalRing e j * F j), mvPolynomialIdentity_15 _ (-J _ ℚ), ProjectiveVarietiesImpl.mvPolynomialIdentity_111, mul_assoc, hF.mvPolynomialIdentity_103 a h₀ m]
    simp only [mul_assoc]
  have mvPolynomialInProof : (mvPolynomialInProof_5 ℂ K).det ≠ 0 := by
    rw [← mapMatrixEqMvPolynomial ofRealHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ofReal_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ _).symm.trans_ne pd.det_pos.ne'))
  have k1Impl : (matrixInProof_12 γ)ᵀ * mvPolynomialInProof_5 ℂ K * matrixInProof_12 γ = mvPolynomialInProof_5 ℂ K := by
    rw [← hK, show mvPolynomialInProof_5 ℂ _ = _ from map_sum (Rat.castHom ℂ).mapMatrix _ _, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => mvPolynomialIdentity_4 fun x y => ?_
    have o := fun x => (subgroupEquivEqBinaryPolynomial (f3Impl j x)).1
    have u : mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) * mvPolynomialInProof_5 ℂ (F j) * matrixInProof_12 γ = mvPolynomialInProof_5 ℂ (isAlgClosedIsLocalRing e j) * matrixInProof_12 A * mvPolynomialInProof_5 ℂ (F j) := by
      rw [eγ, Matrix.mul_assoc, Matrix.mul_sum]
      rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> simp only [← Matrix.mul_assoc (mvPolynomialInProof_5 ℂ (F j)), f2]
      exacts [by rw [if_pos trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, f4], by simp [o.symm]]
    change _ ⬝ᵥ (_ * mvPolynomialInProof_5 ℂ _ * _) *ᵥ _ = _ ⬝ᵥ mvPolynomialInProof_5 ℂ _ *ᵥ _
    rw [mvPolynomialIdentity_15 _ (isAlgClosedIsLocalRing e j * F j), mvPolynomialIdentity_15 _ (-J _ ℚ), ProjectiveVarietiesImpl.mvPolynomialIdentity_111, show mvPolynomialInProof_5 ℂ (-J (Fin g) ℚ) = -mvPolynomialInProof_5 ℂ (J (Fin g) ℚ) from
      Matrix.ext fun _ _ => Rat.cast_neg _, ProjectiveVarietiesImpl.mvPolynomialIdentity_177, mvPolynomialIdentity_15, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (matrixInProof_12 γ), u]
    simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [mvPolynomialEqInr e a existsUnivIdentityConvLhs (o _) (o _), mvPolynomialEqInr e a existsUnivIdentityConvLhs (hi0Impl h₀ h (o _)) (hi0Impl h₀ h (o _)), ← (matrixIff_19.1 h.2.1).colIdentity, S.isCartanSubalgebraEqC h.2.2.1 (mulVecMulVecMulVecSmulMem_2 (f3Impl j x) (f3Impl j y))]
  replace k1Impl := congrArg det k1Impl
  rw [det_mul, det_mul, det_transpose, show (matrixInProof_12 γ).det = γ.det from (ofRealHom.map_det _).symm] at k1Impl
  exact_mod_cast mul_left_cancel₀ mvPolynomialInProof (show _ * (γ.det ^ 2 : ℂ) = _ * 1 by linear_combination k1Impl)
end MixedShimuraBounds.commuteInProof

import P.PureShimuraVarieties.GaloisActionOnPoints.Chart
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.SiegelSubdomainBounds.SubdomainZilberPink.EigenvectorUnitaryPosSemidef

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.P
open Matrix Complex Filter Topology SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition EqvSymCondition SubfieldCountableCondition)
open PureShimura.Lie (PtsBijOnCondition TailGtPolynomialCondition MatrixIsHomogeneousCondition PtsTailGtCondition)
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ}

theorem continuousInProof_18 : Continuous (ad D.L ℂ) := (matrixInProof_14 D.L ℂ).continuous_of_finiteDimensional
theorem continuousInProof_5 : Continuous D.e2 := (continuous_const.add continuousInProof_18).add ((continuousInProof_18.pow 2).const_smul (2 : ℂ)⁻¹)
theorem continuousComapIdentity {n : ℕ} : Continuous (comapIdentity (n := n)) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
theorem continuousInProof_10 : Continuous D.natDegreeNeEval_2 :=
  ((((continuousInProof_18.comp continuousComapIdentity).const_smul I).add ((continuousInProof_18.comp continuousComapIdentity).pow 2)).const_smul (2 : ℂ)⁻¹).neg
theorem continuousInProof_43 : Continuous (ringHomEqSupport D) :=
  continuous_const.matrix_mul (continuous_id.matrix_conjTranspose.matrix_mul continuous_const)
theorem continuousInProof_33 (P : FlipCondition D.n ℂ) : Continuous (renameEqCoeff P) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const

theorem size {ι : Type} {g : ι → FlipCondition D.n ℂ} {y : ι → MatrixMvPolynomialCondition D.n ℝ} (c : affineHeightIdeal g) (m : ∀ i, SubgroupEquivSubmoduleCondition (D.natDegreeNeEval_2 x) (D.natDegreeNeEval_2 (y i)) (g i)) :
    ∃ C, ∀ i, ‖y i‖ * ‖(renameEqCoeff (D.natDegreeNeEval_2 x) (ringHomEqSupport D (g i) * g i)).det‖ ≤ C := by
  have countablePolynomial := c.map (continuous_id'.matrix_mul (((continuousInProof_33 (D.natDegreeNeEval_2 x)).comp' (continuousInProof_43.matrix_mul
    continuous_id')).matrix_adjugate.matrix_mul (continuous_const.matrix_mul continuousInProof_43))) fun i => (m i).countableLeIntermediateField (m i).ringHomEqSupport
  have c1 := affineHeightIdeal.existsLeftInverseOfInjectiveLinear (matrixInProof_14 D.L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => xEqZero_2 D.mem)
    (f := fun i => ‖(renameEqCoeff (D.natDegreeNeEval_2 x) (ringHomEqSupport D (g i) * g i)).det‖ • y i) (affineHeightIdeal.productSubmodules fun p => affineHeightIdeal.productSubmodules fun q => by
      obtain ⟨C, e⟩ := (countablePolynomial.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine affineHeightIdeal.existsFilterSubmatrix fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm, mulIdentity_99 (y i), comapIdentityEqOfRealHom_2]
      exact mul_le_mul_of_nonneg_left (normLeMatrix_2 _ p q) (norm_nonneg _))
  exact (c1.map continuous_norm fun i => by rw [norm_smul, norm_norm, mul_comm]).le

theorem memIsCompactClosureGt (hc : PtsBijOnCondition) (co : TailGtPolynomialCondition) : affineHeightIdeal fun y : D.X => D.co D.y₀ y := by
  obtain ⟨b, -, o, -⟩ := hc _ D.L _ D.mem
  refine ⟨_, o.isCompact_closure.image (f := Lie.xiImpl D.L D.y₀) (continuousComapIdentity.add ((continuousComapIdentity.comp
    (continuous_const.matrix_mulVec continuous_id)).const_smul I)), fun y => ?_⟩
  obtain ⟨v, h, e⟩ := b.surjOn y.2
  exact ⟨v, subset_closure h, ((co D _ mvPolynomialEqSum).2.2 v h).1.symm.trans (congrArg _ e)⟩

theorem fieldIdentity : ∃ B, IsFrame D.L D.y₀ D.y₀ B := by
  have p := D.mem
  have t := finrankEqA_2 (e := -(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).rank = (ad D.L ℝ D.y₀).rank := le_antisymm
    (by rw [← mul_neg]; exact rank_mul_le_left _ _) (le_of_eq_of_le (by rw [mul_neg, ← pow_three, p.1, neg_neg])
      (rank_mul_le_right (ad D.L ℝ D.y₀) _))
  have u := congrArg re (finrankEqA_2 (interIdentity (mvPolynomialEqSum (D := D))))
  have evalEqSuccAbove : (D.natDegreeNeEval_2 D.y₀).trace.re = 2⁻¹ * (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).trace := by
    rw [mulIdentity_99, comapIdentityEqOfRealHom_2, degreeOfEqMinpoly, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  rw [evalEqSuccAbove, t, r, natCast_re] at u
  have v : (ad D.L ℝ D.y₀).rank = 2 * (D.natDegreeNeEval_2 D.y₀).rank := by
    have : ((ad D.L ℝ D.y₀).rank : ℝ) = 2 * (D.natDegreeNeEval_2 D.y₀).rank := by linarith
    exact_mod_cast this
  let b := Module.finBasisOfFinrankEq ℂ (D.natDegreeNeEval_2 D.y₀).mulVecLin.range (n := complexDimension D.L D.y₀)
    (show (D.natDegreeNeEval_2 D.y₀).rank = (ad D.L ℝ D.y₀).rank / 2 by omega)
  refine ⟨fun i j => (b j).1 i, mvPolynomialEqSum, Matrix.ext fun i j => ?_, ?_⟩
  · obtain ⟨w, e⟩ := (b j).2
    refine congrFun (?_ : matrixInProof_8 (ad D.L ℝ D.y₀) *ᵥ (b j).1 = I • (b j).1) i
    rw [← e, mulVecLin_apply, mulVec_mulVec, ← comapIdentityEqOfRealHom_2, mulIdentity_232 mvPolynomialEqSum, smul_mulVec]
  · rw [← rank_transpose]
    exact (LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _)

theorem detIdentity_9 {B : FrameMatrix D.L D.y₀} (h : IsFrame D.L D.y₀ D.y₀ B) (M : FlipCondition D.n ℂ) :
    (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) M).det * ((of B)ᴴ * isKillingDistinct D.L ℂ * of B).det = ((of B)ᴴ * isKillingDistinct D.L ℂ * (M * of B)).det := by
  have s := addSubgroupPos h
  have a := mulEqInter (D := matrixInProof_8 _) h.2.1
  rw [← comapIdentityEqOfRealHom_2, ← mulIdentity_99] at s a
  have e : renameEqCoeff (D.natDegreeNeEval_2 D.y₀) M = 1 + of B * (((of B)ᴴ * isKillingDistinct D.L ℂ * of B)⁻¹ * ((of B)ᴴ * isKillingDistinct D.L ℂ) * ((M - 1) * D.natDegreeNeEval_2 D.y₀)) := by
    rw [← Matrix.mul_assoc (of B), ← s, renameEqCoeff, sub_mul, mul_sub, one_mul, interIdentity mvPolynomialEqSum, mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹,
    Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT h).isUnit, Matrix.mul_one,
    Matrix.mul_assoc _ (_ * D.natDegreeNeEval_2 _), Matrix.mul_assoc (M - 1), a,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, add_sub_cancel]

theorem oneStrictBound_135 (hc : PtsBijOnCondition) (co : TailGtPolynomialCondition) (fr : MatrixIsHomogeneousCondition) (finrankEqProd : PtsTailGtCondition) (hy : y ∈ D.X) (ne : y ≠ D.y₀) : cardEqT D y < 1 := by
  obtain ⟨b, h, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  obtain ⟨s, t, c, f, ht, -⟩ := fr _ D.L _ D.mem b h.1
  obtain ⟨B, hB⟩ := fieldIdentity (D := D)
  have e := finrankEqProd _ D.L _ D.mem b h s t c f B hB
  have a := detIdentity_9 hB (ringHomEqSupport D (Lie.expBound_7 D.L (Lie.xiImpl D.L D.y₀ b)) * Lie.expBound_7 D.L (Lie.xiImpl D.L D.y₀ b))
  rw [Matrix.mul_assoc (ringHomEqSupport _ _), ← Matrix.mul_assoc _ (ringHomEqSupport _ _), Matrix.mul_assoc _ _ (ringHomEqSupport _ _),
    show ∀ M, isKillingDistinct D.L ℂ * ringHomEqSupport D M = Mᴴ * isKillingDistinct D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ isUnitDet_3,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 h i) two_ne_zero)
  rw [ofApplyEqRange, E, ((co D _ mvPolynomialEqSum).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT hB) a)).trans_lt ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (g := fun _ => 1) (fun i _ => Real.rpow_pos_of_pos (q i) _) (fun i _ =>
    Real.rpow_lt_one (q i).le (sub_lt_self _ (pow_pos (f.pos i).1 2)) ?_)
    (Finset.nonempty_iff_ne_empty.2 fun z => ne ?_)).trans_eq Finset.prod_const_one
  · have p := D.mem.2.dotProduct_mulVec_pos (f.pos i).2.1
    have k : (1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ c i = 0 := (f.pos i).2.2.1
    rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, two_smul, ← add_assoc, add_mulVec, k, zero_add,
      eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans k), one_mulVec, mulVec_neg, neg_neg] at p
  · rw [f.sum, z, Finset.sum_empty, Lie.polynomialInProof_2, matrixIdentity_13, map_zero]
    simp

abbrev normLeC (hx : x ∈ D.X) : Dt := ⟨D.n, D.L, x, mvPolynomialEqAeval hx⟩
theorem connectedComponentInEqCastGtEq (hx : x ∈ D.X) : (normLeC hx).X = D.X := (connectedComponentIn_eq hx).symm
theorem cardEqLinearMap (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    cardEqT (normLeC hx) y * ‖D.castGt (kroneckerMapEqTrace D x) y‖ ^ 2 = cardEqT D x * cardEqT D y := by
  obtain ⟨a, t, p⟩ := chartImpl (D := normLeC hx) ch auImpl ((connectedComponentInEqCastGtEq hx).ge hy)
  have m : ∀ M, ‖D.castGt (ringHomEqSupport D (E D x) * M) x‖ = cardEqT D x * ‖(renameEqCoeff (D.natDegreeNeEval_2 x) M).det‖ := fun M => by
    rw [castGtEqDet, (chartMulIdentity ch auImpl hx).det (chartMulIdentity ch auImpl hx).ringHomEqSupport, norm_mul, ofApplyEqRange]
  have e1 := m (E (normLeC hx) y)
  have e2 := m (ringHomEqSupport D (E (normLeC hx) y) * E (normLeC hx) y)
  rw [castGtIdentity ch auImpl hx a ⟨hy, t.2⟩, oneIdentity_57 ((congrArg (· * D.natDegreeNeEval_2 x) (show D.natDegreeNeEval_2 x * _ = D.natDegreeNeEval_2 x from p)).trans (interIdentity hx)), det_one, norm_one, mul_one, norm_mul,
    starIdentity_13] at e1
  rw [← mul_assoc, castGtIdentity_9 ch auImpl hx a ⟨hy, t.2⟩] at e2
  refine mul_left_cancel₀ (valuePos_30 ch auImpl hx).ne' ?_
  rw [← mul_assoc, (congrArg _ (ofApplyEqRange (D := normLeC hx) y)).trans e2.symm, ← e1, kroneckerMapEqTrace]
  ring

theorem mvPolynomialLePow_5 : affineHeightIdeal fun y : MatrixMvPolynomialCondition D.n ℝ => ((1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) :=
  have p : ∀ y : MatrixMvPolynomialCondition D.n ℝ, 0 < 1 + ‖y‖ := fun y => by positivity
  (affineHeightIdeal.existsFilterSubmatrix fun y => (Real.norm_of_nonneg (inv_pos.2 (p y)).le).trans_le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg y)))).inlMemInr (affineHeightIdeal.existsFilterSubmatrix (C := 1) fun y => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (p y)).le]
      exact (inv_mul_le_one₀ (p y)).2 (le_add_of_nonneg_left zero_le_one))

theorem low (P : FlipCondition D.n ℂ) : ∃ C, ∀ y : MatrixMvPolynomialCondition D.n ℝ, ‖(renameEqCoeff P (D.natDegreeNeEval_2 y)).det‖ ≤ C * (1 + ‖y‖) ^ (2 * D.n) := by
  have caImpl := (continuousInProof_18 (D := D)).comp (continuousComapIdentity.comp (continuous_snd (X := ℝ)))
  have cr := continuous_ofReal.comp (continuous_fst (Y := MatrixMvPolynomialCondition D.n ℝ))
  obtain ⟨C, h⟩ := (mvPolynomialLePow_5.map (φ := fun p => ‖(P * -((2 : ℂ)⁻¹ • (((p.1 : ℂ) * I) • D.ofRealIdentity_2 p.2 + D.ofRealIdentity_2 p.2 ^ 2)) * P +
      (p.1 : ℂ) ^ 2 • (1 - P)).det‖) (((continuous_const.matrix_mul ((((cr.mul continuous_const).smul caImpl).add
        (caImpl.pow 2)).const_smul (2 : ℂ)⁻¹).neg).matrix_mul continuous_const).add
          ((cr.pow 2).smul continuous_const)).matrix_det.norm
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ (2 * D.n) * ‖(renameEqCoeff P (D.natDegreeNeEval_2 y)).det‖) fun y => by
      dsimp only
      generalize (1 + ‖y‖)⁻¹ = s
      rw [show D.ofRealIdentity_2 (s • y) = (s : ℂ) • D.ofRealIdentity_2 y from (congrArg (ad D.L ℂ) (funext fun _ => ofReal_mul _ _)).trans
        (L.matrixMapSmulEq (s : ℂ) (comapIdentity y)), pow_mul, ← sq_abs, ← Real.norm_eq_abs, ← norm_real, ← norm_pow, ← norm_pow, ← norm_mul]
      refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg _ ?_))
      simp only [renameEqCoeff, Dt.natDegreeNeEval_2, smul_pow, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      module).le
  exact ⟨C, fun y => by rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]; exact h y⟩

theorem existsNeZeroInjective {ι κ : Type} [Fintype κ] {A : ι → Matrix κ κ ℝ} (h : affineHeightIdeal A) : ∃ C, ∀ i p q, |A i p q| ≤ C :=
  let ⟨C, e⟩ := (h.map (continuous_norm (E := κ → κ → ℝ)) fun _ => rfl).le
  ⟨C, fun i p q => ((norm_le_pi_norm (A i p) q).trans (norm_le_pi_norm (G := fun _ => κ → ℝ) (A i) p)).trans (e i)⟩

theorem matrixIdentity_77 {g : FlipCondition D.n ℝ} (a : IsUnitCondition D g) (y : MatrixMvPolynomialCondition D.n ℝ) : D.summableGtExp (g *ᵥ y) = g⁻¹ᵀ * (D.summableGtExp y * g⁻¹) := by
  have e := mul_nonsing_inv g a.1
  have k := (L.MvPolynomialIsHomogeneousCondition.fderivIdentity a.2 e).isKillingDistinct (nonsing_inv_mul g a.1)
  refine (congrArg (fun M => -(isKillingDistinct D.L ℝ * M)) (L.MvPolynomialIsHomogeneousCondition.matrixInProof_21 (y := y) a.2 e)).trans ?_
  rw [Dt.summableGtExp, neg_mul, mul_neg, ← L.matrixInProof_21]
  nth_rw 1 [← k]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ a.1]

theorem sqrtBound : ∃ C, ∀ g, IsUnitCondition D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) := by
  obtain ⟨C, h⟩ := existsNeZeroInjective (mvPolynomialLePow_5.map (φ := fun p => -(isKillingDistinct D.L ℝ * (p.1 ^ 2 • 1 + (2 : ℝ) • ad D.L ℝ p.2 ^ 2)))
    (continuous_const.matrix_mul (((continuous_fst.pow 2).smul continuous_const).add
      ((((matrixInProof_14 D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).pow 2).const_smul (2 : ℝ)))).neg
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ 2 • D.summableGtExp y) fun y => by
      simp only [Dt.summableGtExp, L.matrixMapSmulEq, smul_pow, mul_add, Matrix.mul_smul]
      module)
  have c1 : affineHeightIdeal fun g : {g : FlipCondition D.n ℝ // IsUnitCondition D g} => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹ :=
    affineHeightIdeal.productSubmodules fun p => affineHeightIdeal.productSubmodules fun q => affineHeightIdeal.existsFilterSubmatrix fun g => by
      have := h (g.1 *ᵥ D.y₀) q q
      rw [matrixIdentity_77 g.2, sq, ← smul_mul_smul_comm, ← Matrix.mul_smul, ← transpose_smul] at this
      exact (SubdomainZilberPink.submoduleInProof_10.sumBound_7 D.mem.2 (fun k => ((1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹) k q) p).trans
        (add_le_add le_rfl (le_of_abs_le this))
  obtain ⟨C₁, h₁⟩ := existsNeZeroInjective c1
  obtain ⟨C₂, h₂⟩ := existsNeZeroInjective (c1.map (φ := fun M => (isKillingDistinct D.L ℝ)⁻¹ * (Mᵀ * isKillingDistinct D.L ℝ)) (continuous_const.matrix_mul
    (continuous_id.matrix_transpose.matrix_mul continuous_const)) (f' := fun g => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1) fun g => by
      have k := congrArg (· * g.1) ((L.MvPolynomialIsHomogeneousCondition.fderivIdentity g.2.2 (mul_nonsing_inv _ g.2.1)).isKillingDistinct (nonsing_inv_mul _ g.2.1))
      simp only [nonsing_inv_mul_cancel_right _ _ g.2.1] at k
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k,
        nonsing_inv_mul_cancel_left _ _ (detNeZero (R := ℝ) D.mem).isUnit])
  have u : ∀ s a : ℝ, 0 < s → |s⁻¹ * a| ≤ max C₂ C₁ → |a| ≤ max C₂ C₁ * s := fun s a p e => by
    rwa [abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀' p] at e
  exact ⟨_, fun g a i j => ⟨u _ _ (by positivity) (le_max_of_le_left (h₂ ⟨g, a⟩ i j)),
    u _ _ (by positivity) (le_max_of_le_right (h₁ ⟨g, a⟩ i j))⟩⟩

theorem fderivIdentityMulNonsingInv {g : FlipCondition D.n ℝ} (a : StarCastGtCondition D g) : StarCastGtCondition D g⁻¹ := by
  have i := L.MvPolynomialIsHomogeneousCondition.fderivIdentity a.1.2 (mul_nonsing_inv g a.1.1)
  refine ⟨⟨isUnit_nonsing_inv_det _ a.1.1, i⟩, fun y hy => ?_⟩
  exact (isPreconnected_connectedComponentIn.image (g⁻¹ *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨_, a.2 _ mvPolynomialEqSum, by simp only [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
      (by rintro _ ⟨w, h, rfl⟩; exact i.pts (nonsing_inv_mul g a.1.1) (mvPolynomialEqAeval h)) ⟨y, hy, rfl⟩

theorem coneEqZero_2 (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (hc : PtsBijOnCondition) (co : TailGtPolynomialCondition) (fr : MatrixIsHomogeneousCondition) (finrankEqProd : PtsTailGtCondition) : BasisAevalIdentityCondition := fun D => by
  refine ⟨fun g a x hx y t => ⟨fun z => ?_, castGtIdentity ch auImpl hx a t, ?_⟩,
    fun g a => ⟨fderivIdentityMulNonsingInv a, fun y hy => ⟨a.2 y hy, by rw [L.comapIdentityEqOfReal, sub_self, mulVec_zero]⟩⟩,
    fun γ h => ⟨⟨isUnit_det_of_right_inverse (idealIdentityIdentity γ).1, idealIdentityIdentity_3 h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩,
    fun x hx y hy ne => ?_, ?_⟩
  · have := castGtIdentity ch auImpl hx a t g⁻¹
    rw [z, mul_zero, nonsing_inv_mul _ a.1, castGtEqDet, one_mul, oneIdentity_57 (by rw [(chartImpl ch auImpl hx).2.2, interIdentity mvPolynomialEqSum]), det_one] at this
    exact one_ne_zero this
  · have k := congrArg conjTranspose (congrArg transpose (congrArg transpose
      (L.MvPolynomialIsHomogeneousCondition.isKillingDistinct a.2 (mul_nonsing_inv g a.1))))
    rw [transpose_transpose, transpose_transpose, conjTranspose_mul, conjTranspose_mul, matrixIdentityEquivPermEq] at k
    rw [← castGtIdentity_9 ch auImpl hx a t, starIdentity_13, kroneckerMapEqTrace, inv_eq_left_inv (B := ringHomEqSupport D g) (by
      rw [ringHomEqSupport, mul_assoc, mul_assoc]
      exact (congrArg _ k).trans (nonsing_inv_mul _ isUnitDet_3))]
  · have k := cardEqLinearMap ch auImpl hx hy
    have p := mul_pos (valuePos_30 ch auImpl hx) (valuePos_30 ch auImpl hy)
    rw [← k] at p ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right p (norm_nonneg _))
      (oneStrictBound_135 (D := normLeC hx) hc co fr finrankEqProd ((connectedComponentInEqCastGtEq hx).ge hy) ne.symm)
  obtain ⟨C₁, h₁⟩ := size ((memIsCompactClosureGt (D := D) hc co).map continuousInProof_5 fun _ => rfl) fun y => chartMulIdentity ch auImpl y.2
  obtain ⟨C₂, h₂⟩ := low (D.natDegreeNeEval_2 D.y₀)
  obtain ⟨C₃, h₃⟩ := ((memIsCompactClosureGt (D := D) hc co).map continuous_norm fun _ => rfl).le
  obtain ⟨C₄, h₄⟩ := sqrtBound (D := D)
  obtain ⟨C, b₁, b₂, b₃, b₄⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C := ⟨max (max C₁ C₂) (max C₃ C₄), by simp⟩
  refine ⟨C, 2 * D.n, fun y hy => ⟨valuePos_30 ch auImpl hy, ?_, (ofApplyEqRange y ▸ h₁ ⟨y, hy⟩ :).trans b₁, ?_, (h₃ ⟨y, hy⟩).trans b₃⟩,
    fun g a i j => (h₄ g a.1 i j).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩
  · rcases eq_or_ne y D.y₀ with rfl | ne
    · have := detEqOne_5 (D := D) ch auImpl mvPolynomialEqSum
      rw [oneIdentity_57 (by rw [interIdentity mvPolynomialEqSum, interIdentity mvPolynomialEqSum]), det_one, norm_one, mul_one] at this
      exact this.le
    · exact (oneStrictBound_135 hc co fr finrankEqProd hy ne).le
  · refine ((detEqOne_5 ch auImpl hy).symm.trans (mul_comm _ _)).trans_le
      (mul_le_mul_of_nonneg_right ((h₂ y).trans (by gcongr)) (norm_nonneg _))

end PureShimura.AutomorphicForms.P

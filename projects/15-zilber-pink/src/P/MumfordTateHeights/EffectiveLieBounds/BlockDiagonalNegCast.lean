import P.MumfordTateHeights.EffectiveLieBounds.AevalIdentity
import P.MumfordTateHeights.ThetaFunctions.TsumMulTsumOfSummableNormSumArrowEquivProdArrow

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.hPowIdentity_8
open Matrix SiegelModularVarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.ThetaValueBounds.I
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast sInfAlg AlgImpl rtImpl submoduleField)
open OptimalSubvarieties.EffectiveLieBounds (comapIffValuation_3)
open ThetaFunctions (finrankIdentity toSubmoduleInProof subringInProof_7 isAlgebraicIff)
variable {g r : ℕ}

lemma mulIdentity_131 {R : Type} [CommRing R] (A : matrixSymplecticGroup g R) (y : OptimalSubvarieties.subringInProof_9 g r R) : valuationLePow (Fin r) A *ᵥ comapIffValuation_3 y = comapIffValuation_3 (A * y) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, valuationLePow, blockDiagonal_apply, comapIffValuation_3, mul_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma traceIdentity_9 {R : Type} [CommRing R] (u y : OptimalSubvarieties.subringInProof_9 g r R) : comapIffValuation_3 u ⬝ᵥ comapIffValuation_3 y = (uᵀ * y).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, comapIffValuation_3, trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_comm
lemma traceIdentity_50 {χ : subalgebraInProof_3 r ℚ} (subIsSymm : χᵀ = χ) (w u : OptimalSubvarieties.subringInProof_9 g r ℚ) :
    (χ * bkImpl w u).trace = 2 * (uᵀ * (J (Fin g) ℚ * (w * χ))).trace := by
  rw [bkImpl, mul_sub, trace_sub, trace_mul_comm, ← trace_transpose (χ * (wᵀ * _ * _)), transpose_mul, transpose_mul,
    transpose_mul, transpose_transpose, subIsSymm, J_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, trace_neg,
    Matrix.mul_assoc uᵀ _ w, Matrix.mul_assoc uᵀ _ χ, Matrix.mul_assoc _ w χ]
  ring
lemma valueEqZero_826 {τ : Pt g} {D : ℕ} {P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ} (h : EffectiveLieBounds.SubalgebraEndMatrixCondition τ D P)
    {U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} (hU : ∀ w, w ∈ U ↔ EffectiveLieBounds.subgroupRingAut D P w) {χ : subalgebraInProof_3 r ℤ} (hχ : NegZeroBoxCondition χ U) {w : OptimalSubvarieties.subringInProof_9 g r ℚ}
    (hw : w ∈ U) : isAlgebraicIff P *ᵥ comapIffValuation_3 (w * χ.map (Int.cast : ℤ → ℚ)) = 0 := by
  have logBound_4 : ∀ X : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ, isAlgebraicIff X = (Int.castRingHom ℚ).mapMatrix X := fun _ => rfl
  have finValuation : isAlgebraicIff (valuationLePow (Fin r) (J (Fin g) ℤ)) = valuationLePow (Fin r) (J (Fin g) ℚ) := by
    rw [← derivationIdentity_37]; exact blockDiagonal_map _ _ Int.cast_zero
  have p1 : isAlgebraicIff P * isAlgebraicIff P = (D : ℚ) • isAlgebraicIff P := by
    rw [logBound_4, ← map_mul, h.2.1, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]
  have p2 : (isAlgebraicIff P)ᵀ * valuationLePow (Fin r) (J (Fin g) ℚ) = valuationLePow (Fin r) (J (Fin g) ℚ) * isAlgebraicIff P := by
    have := congrArg isAlgebraicIff h.2.2.1
    rwa [logBound_4, logBound_4, map_mul, map_mul, ← logBound_4 (valuationLePow _ _), finValuation] at this
  have subIsSymm : (χ.map (Int.cast : ℤ → ℚ))ᵀ = χ.map Int.cast := hχ.1.map _
  have z : valuationLePow (Fin r) (J (Fin g) ℚ) *ᵥ (isAlgebraicIff P *ᵥ comapIffValuation_3 (w * χ.map (Int.cast : ℤ → ℚ))) = 0 := dotProduct_eq_zero _ fun x => by
    have m := (hU (of fun i j => (isAlgebraicIff P *ᵥ x) (i, j))).2 (by
      change isAlgebraicIff P *ᵥ (isAlgebraicIff P *ᵥ x) = (D : ℚ) • isAlgebraicIff P *ᵥ x
      rw [mulVec_mulVec, p1, smul_mulVec])
    have t := hχ.2 w hw _ m
    rw [dotProduct_comm, mulVec_mulVec, ← p2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulIdentity_131]
    refine (traceIdentity_9 (of fun i j => (isAlgebraicIff P *ᵥ x) (i, j)) _).trans ?_
    exact (mul_eq_zero.1 ((traceIdentity_50 subIsSymm _ _).symm.trans t)).resolve_left two_ne_zero
  have := congrArg (valuationLePow (Fin r) (J (Fin g) ℚ) *ᵥ ·) z
  simp only [mulVec_zero] at this
  rw [mulVec_mulVec, valuationLePow, ← blockDiagonal_mul] at this
  simp only [J_squared] at this
  rwa [show (blockDiagonal fun _ : Fin r => (-1 : matrixSymplecticGroup g ℚ)) = -1 from
    (blockDiagonal_neg (1 : Fin r → matrixSymplecticGroup g ℚ)).trans (by rw [blockDiagonal_one]), neg_mulVec, one_mulVec,
    neg_eq_zero] at this
lemma valueEqZero_578 {τ : Pt g} {D : ℕ} {P : Matrix (idealMvPowerSeries_2 g × Fin r) (idealMvPowerSeries_2 g × Fin r) ℤ} (h : EffectiveLieBounds.SubalgebraEndMatrixCondition τ D P)
    {U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)} (hU : ∀ w, w ∈ U ↔ EffectiveLieBounds.subgroupRingAut D P w) {χ : subalgebraInProof_3 r ℤ} (hχ : NegZeroBoxCondition χ U) {w : OptimalSubvarieties.subringInProof_9 g r ℝ}
    (hw : w ∈ submoduleMatrix_6 ℝ U) : ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) *ᵥ comapIffValuation_3 w = (D : ℝ) • comapIffValuation_3 w ∧ 
      ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) *ᵥ comapIffValuation_3 (w * χ.map (Int.cast : ℤ → ℝ)) = 0 := by
  have va : ∀ a b : OptimalSubvarieties.subringInProof_9 g r ℝ, comapIffValuation_3 (a + b) = comapIffValuation_3 a + comapIffValuation_3 b := fun _ _ => rfl
  have sumLeIsNonarchimedean : ∀ (t : ℝ) (a : OptimalSubvarieties.subringInProof_9 g r ℝ), comapIffValuation_3 (t • a) = t • comapIffValuation_3 a := fun _ _ => rfl
  have v0 : comapIffValuation_3 (0 : OptimalSubvarieties.subringInProof_9 g r ℝ) = 0 := rfl
  induction hw using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨w, hw, rfl⟩ := m
    constructor <;> ext p
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun ((hU w).1 hw) p)
      simpa only [mulVec, dotProduct, comapIffValuation_3, ThetaFunctions.matrixInProof_4, map_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_natCast] using this
    · have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (valueEqZero_826 h hU hχ hw) p)
      have e : w.map (Rat.cast : ℚ → ℝ) * χ.map (Int.cast : ℤ → ℝ) = (w * χ.map (Int.cast : ℤ → ℚ)).map Rat.cast := by
        rw [show χ.map (Int.cast : ℤ → ℝ) = (χ.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℝ) by ext; simp]
        exact (Matrix.map_mul (f := Rat.castHom ℝ)).symm
      simpa only [e, mulVec, dotProduct, comapIffValuation_3, ThetaFunctions.matrixInProof_4, map_apply, Rat.cast_sum, Rat.cast_mul,
        Pi.zero_apply, Rat.cast_zero] using this
  | zero => simp only [Matrix.zero_mul, v0, mulVec_zero, smul_zero, and_self]
  | add a b _ _ h1 h2 => simp only [Matrix.add_mul, va, mulVec_add, h1.1, h1.2, h2.1, h2.2, smul_add, add_zero, and_self]
  | smul t a _ h1 =>
    simp only [Matrix.smul_mul, sumLeIsNonarchimedean, mulVec_smul, h1.1, h1.2, smul_zero, and_true]; exact smul_comm _ _ _
lemma valueNeZero_240 (a : ℂ) : ex a ≠ 0 := Complex.exp_ne_zero _
lemma hasSumGtFactorial {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl
lemma castIdentityCast (s : Pt r) (A : subalgebraInProof_3 r ℤ) : ∑ j, castIdentity s (fun i => A i j) =
    ((A.map (Int.cast : ℤ → ℂ))ᵀ * (s * A.map (Int.cast : ℤ → ℂ))).trace := rfl

theorem beta (nz : MatrixIntermediateFieldCondition_7) : EffectiveLieBounds.ExtSubmoduleFieldCondition := by
  intro E h0 h1 grpOverEqSpan continuousLinearMapProj addLePow smImpl dg g
  refine EffectiveLieBounds.supportedBound (valuationBound_9 E h0 h1 addLePow smImpl dg g) fun M M0 V' r => ?_
  obtain ⟨ne, c, C, V⟩ := V'.2 r
  obtain ⟨e, continuousLinearMapProj⟩ := continuousLinearMapProj g r
  obtain ⟨c₁, b₁⟩ := (EffectiveLieBounds.PrImpl.starIdentity.add (((((EffectiveLieBounds.PrImpl.const 4).mul ((EffectiveLieBounds.PrImpl.idImpl.pow e).pow 2)).mul EffectiveLieBounds.PrImpl.idImpl).add EffectiveLieBounds.PrImpl.starIdentity).pow c)).add
    ((((EffectiveLieBounds.PrImpl.const (2 * r * c)).mul ((((EffectiveLieBounds.PrImpl.const r).mul EffectiveLieBounds.PrImpl.idImpl).pow 2).add EffectiveLieBounds.PrImpl.ackMembership)).mul (EffectiveLieBounds.PrImpl.const (C + 2))).add
      ((EffectiveLieBounds.PrImpl.starIdentity.mul (EffectiveLieBounds.PrImpl.idImpl.pow e)).pow (Fintype.card (idealMvPowerSeries_2 g × Fin r))))
  refine ⟨c₁, fun T k X Y q v₀ U pt q0 qYImpl sp st mem => ?_⟩
  have hT := pt.1
  have hτ : rankLeMinpoly T ∈ pNeEval g := hT.2
  have ContainsSpecialLinearPtsCondition : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have sumGtNorm := (b₁ (Y + 2) (by linarith)).2
  beta_reduce at sumGtNorm
  obtain ⟨D, P, hD, pj, hU⟩ := continuousLinearMapProj _ hτ U Y sp st
  have hD' : (D : ℝ) ≤ (Y + 2) ^ e := by exact_mod_cast hD
  have D0Impl := pj.1
  have hNeDistinct_5 : (D : ℝ) ≠ 0 := by exact_mod_cast D0Impl.ne'
  have q3Impl : (0 : ℝ) ≤ (2 * (Y + 2) ^ e) ^ Fintype.card (idealMvPowerSeries_2 g × Fin r) := by positivity
  have q4Impl : (0 : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by positivity
  have q5 : (0 : ℝ) ≤ (2 * r * c : ℕ) * ((r * (Y + 2)) ^ 2 + 1) * (C + 2 : ℕ) := by positivity
  refine ⟨2, two_pos, by exact_mod_cast (by linarith : (2 : ℝ) ≤ (Y + 2) ^ c₁), fun χ hχ twoPos_5 => ?_⟩
  have a1 : ThetaFunctions.matrixInProof_4 (isAlgebraicIff ((2 : ℤ) • P - (D : ℤ) • 1)) = (2 : ℝ) • ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) - (D : ℝ) • 1 := by
    ext i j
    simp only [ThetaFunctions.matrixInProof_4, isAlgebraicIff, map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply]
    split_ifs <;> simp
  have normIff : ∀ {R : Type} [CommRing R] (A : matrixSymplecticGroup g R), valuationLePow (Fin r) (-A) = -valuationLePow (Fin r) A := fun A =>
    blockDiagonal_neg fun _ => A
  obtain ⟨σ, hValueNonneg_29, key⟩ := grpOverEqSpan.2 g _ hτ (Fin r) ((2 : ℤ) • P - (D : ℤ) • 1) D ⟨D0Impl, by
    have p3Impl : Pᵀ * valuationLePow (Fin r) (J (Fin g) ℤ) * P = (D : ℤ) • (valuationLePow (Fin r) (J (Fin g) ℤ) * P) := by
      rw [pj.2.2.1, mul_assoc, pj.2.1, mul_smul_comm]
    simp only [normIff, transpose_sub, transpose_smul, transpose_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_neg, neg_mul, p3Impl]
    rw [pj.2.2.1]; module, by
    have : valuationLePow (Fin r) (ofRealIdentity (rankLeMinpoly T)) * ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) = ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) * valuationLePow (Fin r) (ofRealIdentity (rankLeMinpoly T)) := pj.2.2.2
    change _ * ThetaFunctions.matrixInProof_4 _ = ThetaFunctions.matrixInProof_4 _ * _
    rw [a1, normIff]
    exact ((Commute.smul_right this (2 : ℝ)).sub_right ((Commute.one_right _).smul_right (D : ℝ))).neg_left⟩
  rw [show OptimalSubvarieties.matrixInProof_4 (isAlgebraicIff ((2 : ℤ) • P - (D : ℤ) • 1)) = _ from a1] at key
  have inlInr_2 : 2 * D ^ 2 * 2 * q ≠ 0 := by positivity
  have N2 : 2 * (2 * D ^ 2 * 2 * q) ^ 2 ≠ 0 := by positivity
  obtain ⟨k', κ, _, Z, ϑ, hAevalIdentityMulIdentity, fd, le, derivationMvPolynomial, aevalIdentity_14, posOfNeZero, hZImpl, ok⟩ := V T k ⟨hT, pt.2.1, pt.2.2.1, pt.2.2.2.1⟩
    (2 * D ^ 2 * 2 * q) (r * (Y + 2)) (Fintype.piFinset fun _ => Finset.Icc (-(Y + 2)) (Y + 2)) (Nat.pos_of_ne_zero inlInr_2)
    fun m hm => (Finset.sum_le_card_nsmul _ _ (Y + 2 : ℤ) fun j _ =>
      abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hm j))).trans (by simp)
  generalize ha : c * ((r * (Y + 2)) ^ 2 + 1) = a at ok
  have b0Impl : ∀ i j, matrixInProof_4 (algebraMapIdentity_5 q v₀) i j = v₀ i j / q := fun i j => by simp [matrixInProof_4, algebraMapIdentity_5, div_eq_inv_mul]
  have prodIdentity_2 : ∀ (A : subalgebraInProof_3 r ℤ), (∀ i j, |A i j| ≤ Y + 2) → ∀ N', N' ∣ 2 * D ^ 2 * 2 * q → ∀ x : idealMvPowerSeries_2 g × Fin r → ℤ,
      SubringLamCondition k' Z (r * a) (r * a) ((∏ j, subringInProof_7 (-J (Fin g) ℤ) (finrankIdentity N' fun i => x (i, j)) (MumfordTateBounds.intermediateFieldInProof_9 (rankLeMinpoly T))
        fun i => comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * A.map (Int.cast : ℤ → ℝ)) (i, j)) *
          ex ((∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => A i j) / 2) / ϑ ^ r) := fun A hA N' d x => by
    have := SubringLamCondition.inlMemInr (k := k') (Z := Z) (a := a) (b := a) Finset.univ
      (f := fun j => valuationStrictBound_2 (rankLeMinpoly T) (finrankIdentity N' fun i => x (i, j)) ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) *ᵥ toSubmoduleInProof fun i => A i j) *
        ex (castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) (fun i => A i j) / 2) / ϑ) fun j => by
      obtain ⟨a₁, e1⟩ := finrankIdentityIdentity_12 d inlInr_2 fun i => x (i, j)
      obtain ⟨a₂, e2⟩ := finrankIdentityIdentity_12 (N := q * 1) ⟨4 * D ^ 2, by ring⟩ inlInr_2 (v₀ *ᵥ fun i => A i j)
      rw [← finrankIdentityEqMatrix v₀ b0Impl, finrankLeTotalDegree] at e2
      rw [intermediateFieldBound, toSubmoduleIdentity, e1, e2, ← finrankIdentityIdentity_3, mul_div_assoc]
      exact SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (finrankIdentityEqOne inlInr_2 _ _)
        (ok _ _ (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (hA i j))))
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← hasSumGtFactorial, ← Finset.sum_div] at this
    simp only [rangeLeCard_2]
    exact this
  have polynomialMvPolynomial := ((MumfordTateBounds.jSquaredOneApply E.fr.hL1Impl E.fr.frameInProof_26 (MumfordTateBounds.inrLeCard E.fr.hL1Impl) g).2 _ hτ).1
  have hSubIffIdentity := nz _ _ _ _ g polynomialMvPolynomial (MumfordTateBounds.hasDerivAtGtEval g _ hτ)
  have two : ∀ A B : subalgebraInProof_3 r ℤ, (∀ i j, |A i j| ≤ Y + 2) → (∀ i j, |B i j| ≤ Y + 2) →
      (D : ℝ)⁻¹ • ((2 : ℝ) • ThetaFunctions.matrixInProof_4 (isAlgebraicIff P) - (D : ℝ) • 1) *ᵥ comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * A.map (Int.cast : ℤ → ℝ)) =
        comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * B.map (Int.cast : ℤ → ℝ)) → ∃ F G : ℂ, F ≠ 0 ∧ SubringLamCondition k' Z (r * a) (r * a) F ∧
      SubringLamCondition k' Z (r * a + (Finset.univ : Finset (idealMvPowerSeries_2 g × Fin r → Fin (2 * D))).card) (r * a) G ∧
      σ * F * ex ((∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => A i j) / 2) =
        G * ex ((∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => B i j) / 2) := fun A B hA hB e => by
    choose η hη using fun j => hSubIffIdentity fun i => comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * B.map (Int.cast : ℤ → ℝ)) (i, j)
    obtain ⟨ζ, x, hζ, k1Impl⟩ := key 2 two_pos fun p => ((η p.2 p.1 : ℕ) : ℤ)
    have k2Impl := k1Impl (comapIffValuation_3 ((morGt T + matrixInProof_4 (algebraMapIdentity_5 q v₀)) * A.map (Int.cast : ℤ → ℝ)))
    rw [e] at k2Impl
    refine ⟨_, _, ?_, prodIdentity_2 B hB 2 ⟨D ^ 2 * 2 * q, by ring⟩ fun p => ((η p.2 p.1 : ℕ) : ℤ),
      SubringLamCondition.mprInProof _ fun m => SubringLamCondition.pNeNatDegree N2 aevalIdentity_14 (x := ζ m) (by
        rw [mul_pow _ q, ← mul_assoc, pow_mul, hζ, one_pow]) (prodIdentity_2 A hA _ (Dvd.intro _ rfl) (x m)), ?_⟩
    · refine div_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ?_) (valueNeZero_240 _)) (pow_ne_zero _ hAevalIdentityMulIdentity)
      have : finrankIdentity 2 (fun i => ((η j i : ℕ) : ℤ)) = ThetaFunctions.mulMemOfReal (η j) := by ext i; simp [finrankIdentity, ThetaFunctions.mulMemOfReal]
      rw [this]; exact mul_ne_zero (inrNeZero _) (hη j)
    · simp only [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div, ← Finset.sum_mul, ← k2Impl]
      ring
  obtain ⟨r1, r2⟩ := valueEqZero_578 pj hU hχ mem
  have va : ∀ a b : OptimalSubvarieties.subringInProof_9 g r ℝ, comapIffValuation_3 (a + b) = comapIffValuation_3 a + comapIffValuation_3 b := fun _ _ => rfl
  have sumLeIsNonarchimedean : ∀ a b : OptimalSubvarieties.subringInProof_9 g r ℝ, comapIffValuation_3 (a - b) = comapIffValuation_3 a - comapIffValuation_3 b := fun _ _ => rfl
  have zeroLocusGt : ∀ (R : Type) [CommRing R] (A : subalgebraInProof_3 r ℤ), A.map (Int.cast : ℤ → R) = (Int.castRingHom R).mapMatrix A :=
    fun _ _ _ => rfl
  have oneMemPow : ∀ i j, |(1 : subalgebraInProof_3 r ℤ) i j| ≤ 1 := fun i j => by rw [one_apply]; split_ifs <;> simp
  obtain ⟨F, G, subfieldInProof_4, bindInProof, hSubGt_2, e1⟩ := two (1 + χ) (1 - χ)
    (fun i j => (abs_add_le _ _).trans (by linarith [oneMemPow i j, twoPos_5 i j]))
    (fun i j => (abs_sub _ _).trans (by linarith [oneMemPow i j, twoPos_5 i j])) (by
      rw [zeroLocusGt, zeroLocusGt, map_add, map_sub, map_one, ← zeroLocusGt, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, va _ (_ * _), sumLeIsNonarchimedean,
        sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, mulVec_add, r1, r2, inv_smul_eq_iff₀ hNeDistinct_5]
      module)
  obtain ⟨F', G', hcoordEach, hHcoordEachTwo_2, hHcoordEachTwo, e2⟩ := two 0 0 (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (fun i j => by rw [Matrix.zero_apply, abs_zero]; positivity) (by
    rw [zeroLocusGt, map_zero, Matrix.mul_zero]
    exact (congrArg _ (mulVec_zero _)).trans (smul_zero _))
  rw [mul_left_inj' (valueNeZero_240 _)] at e2
  have subIsSymm : (χ.map (Int.cast : ℤ → ℂ))ᵀ = χ.map Int.cast := hχ.1.map _
  rw [show (∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => (1 + χ) i j) / 2 = 
      (2 : ℕ) * (χ.map (Int.cast : ℤ → ℂ) * intermediateFieldBound T (algebraMapIdentity_5 q v₀)).trace +
      (∑ j, castIdentity (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) fun i => (1 - χ) i j) / 2 by
    rw [castIdentityCast, castIdentityCast, zeroLocusGt, zeroLocusGt ℂ (1 - χ), map_add, map_sub, map_one, ← zeroLocusGt]
    simp only [transpose_add, transpose_sub, transpose_one, subIsSymm, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      trace_add, trace_sub, trace_mul_comm (intermediateFieldBound T (algebraMapIdentity_5 q v₀)) (χ.map (Int.cast : ℤ → ℂ))]
    push_cast; ring, SiegelModularVarieties.hPowIdentity_8.addEqMul, ← mul_assoc, mul_left_inj' (valueNeZero_240 _)] at e1
  intro β
  replace e1 : σ * F * β = G := e1
  clear_value β
  obtain ⟨valuePosCastPosEq, ht⟩ := addBound_220 (k := k') (x := ![1, β]) h1 posOfNeZero (mul_ne_zero (mul_ne_zero hValueNonneg_29 hcoordEach) subfieldInProof_4)
    (Function.ne_iff.2 ⟨0, by simp⟩) (Fin.forall_fin_two.2 ⟨by
      rw [cons_val_zero, mul_one, e2]; exact hHcoordEachTwo.mul bindInProof, by
      rw [show σ * F' * F * ![1, β] 1 = G * F' by rw [← e1]; simp only [cons_val_one, cons_val_zero]; ring]
      exact hSubGt_2.mul hHcoordEachTwo_2⟩)
  have := pt.2.1
  have p0 := valueNonneg_117 h0 (algInProof_2 h0 (ne T hT) pt.2.2.2.1).2
  have hAddEqLeAddRight : (q : ℝ) ≤ Y + 2 := by exact_mod_cast qYImpl.trans (Nat.le_add_right Y 2)
  refine ⟨k', fd, le, derivationMvPolynomial.trans (Nat.mul_le_mul_left _ ?_), by simpa using valuePosCastPosEq 1 0, ?_⟩
  · have : (((2 * D ^ 2 * 2 * q + 2) ^ c : ℕ) : ℝ) ≤ ((4 : ℕ) * ((Y + 2) ^ e) ^ 2 * (Y + 2) + 2) ^ c := by
      rw [show 2 * D ^ 2 * 2 = 4 * D ^ 2 by ring]; push_cast; gcongr
    exact_mod_cast this.trans (by linarith : _ ≤ ((Y : ℝ) + 2) ^ c₁)
  · have q2Impl : ((Finset.univ : Finset (idealMvPowerSeries_2 g × Fin r → Fin (2 * D))).card : ℝ) ≤
        (2 * (Y + 2) ^ e) ^ Fintype.card (idealMvPowerSeries_2 g × Fin r) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; gcongr
    have singleIdentity : ((2 * r * c : ℕ) : ℝ) * ((r * (Y + 2)) ^ 2 + 1) = 2 * (r * a : ℕ) := by rw [← ha]; push_cast; ring
    rw [singleIdentity, Nat.cast_add C] at sumGtNorm
    generalize r * a = b at ht sumGtNorm
    have e0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have c0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_right sumGtNorm (by linarith))
    have := mul_le_mul_of_nonneg_left hZImpl e0
    rw [show ((2 : ℕ) : ℝ) = 2 from rfl]
    nlinarith [mul_nonneg q3Impl p0, mul_nonneg q4Impl p0, mul_nonneg (mul_nonneg e0 c0) p0, mul_nonneg e0 p0]

end OptimalSubvarieties.hPowIdentity_8

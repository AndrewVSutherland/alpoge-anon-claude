import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.SndInvRelIndex

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 toRDerivation up)
open AutomorphicForms.P (mvPolynomialEqSum detIdentity_9 ringHomEqSupport E renameEqCoeff)
open mvPolynomialInProof_2 (starIdentity_3)
open W (submoduleAddSubmonoid)
open PureShimura.InvariantKernel.T (starRingEndEqPadicAlgCl)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y v : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ}
  {σ : Pt g} {T : ℝ} {B₀ : FrameMatrix D.L D.y₀}
abbrev matrixInProof_49 {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℂ := SiegelModularVarieties.ThetaGaloisAction.matrixInProof_8

theorem matrixIdentity_846 (δ : SiegelModularVarieties.submoduleAddSubmonoid g) (h : σ ∈ pNeEval g) : matrixInProof_49 δ.1 * matrixInProof_37 σ = matrixInProof_37 (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) * SiegelModularVarieties.den δ.1 σ := by
  rw [← fromBlocks_toBlocks (matrixInProof_49 δ.1), matrixInProof_37, matrixInProof_37, fromBlocks_mul_fromRows, fromRows_mul, SiegelModularVarieties.arithmeticActionImpl,
    nonsing_inv_mul_cancel_right _ _ (((zmultiplesInProof g).2.1 δ).2 σ h).1.isUnit, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem matrixIdentity_253 (h : σ ∈ pNeEval g) : noncommRing (I • matrixInProof_12 (ofRealIdentity σ)) = matrixInProof_37 σ * ((matrixInProof_36 (grpOver σ) * matrixInProof_37 σ)⁻¹ * matrixInProof_36 (grpOver σ)) := by
  obtain ⟨j, -, a, b⟩ := mulEqDiagonal_2 h
  have e : noncommRing (I • matrixInProof_12 (ofRealIdentity σ)) = (2 : ℂ)⁻¹ • (1 - I • matrixInProof_12 (ofRealIdentity σ)) := by rw [noncommRing, smul_mul_smul_comm, j, I_mul_I, neg_smul_neg, one_smul]
  have k := yEqMatrix (τ := σ) (Y := noncommRing (I • matrixInProof_12 (ofRealIdentity σ))) (by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, a, smul_smul, mul_neg, I_mul_I]; simp)
  have k' : matrixInProof_36 (grpOver σ) * noncommRing (I • matrixInProof_12 (ofRealIdentity σ)) = matrixInProof_36 (grpOver σ) := by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, b, smul_smul, I_mul_I, Matrix.mul_one]; module
  rw [k, ← Matrix.mul_assoc] at k'
  nth_rw 2 [← k']
  rwa [nonsing_inv_mul_cancel_left _ _ (matrixEqZero_34 (grpOver σ) σ ▸ grpOverNeZero_2 h).isUnit]
section
variable (hB : IsFrame D.L D.y₀ D.y₀ B₀)
include hB
theorem starIdentityIdentity_2 {M : FlipCondition D.n ℂ} (hx : x ∈ D.X) (a : N.IsUnitCondition D M) (t : N.ComapIdentitySubmoduleCondition D M x y) :
    ∃ u : Matrix (Fin (W.existsFderivContDiff D)) (Fin (W.existsFderivContDiff D)) ℂ, M * starIdentity_3 D B₀ x = starIdentity_3 D B₀ y * u ∧ u.det = D.castGt M x := by
  have s := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.addSubgroupPos hB
  have p := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.mulEqInter (D := SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.matrixInProof_8 _) hB.2.1
  rw [← AutomorphicForms.P.comapIdentityEqOfRealHom_2, ← AutomorphicForms.P.mulIdentity_99] at s p
  have e := congrArg (· * of B₀) (AutomorphicForms.P.famEqConstantCoeff continuousContinuous comapIdentityConnectedComponentIn hx a t)
  simp only [Matrix.mul_assoc, p] at e
  refine ⟨((of B₀)ᴴ * isKillingDistinct D.L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * isKillingDistinct D.L ℂ * (M * E D x * of B₀)), e.trans ?_, ?_⟩
  · rw [s]
    simp only [starIdentity_3, Matrix.mul_assoc]
  · rw [det_mul, ← detIdentity_9 hB, ← AutomorphicForms.P.castGtEqDet, mul_left_comm, det_nonsing_inv_mul_det _ (SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT hB).isUnit, mul_one]
theorem starIdentityDistinct (hy : y ∈ D.X) : ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ y).det ≠ 0 ∧
    D.natDegreeNeEval_2 y = starIdentity_3 D B₀ y * (((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ y)⁻¹ * ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ)) := by
  obtain ⟨b, m, e, e'⟩ := existsMatrixTrace mvPolynomialEqSum hy
  have f := ((lieInProof_3 _ D.L _ D.mem).2.2.2.2.2.2 b m).2.1 B₀ hB
  rw [e, ← e'] at f
  exact ⟨SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT f, mvPolynomialInProof_2.mulIdentity_347 (mvPolynomialInProof_2.addEqSub lieInProof_3 hy) (yMemPts hy) f.2.1 f.2.2⟩
theorem castGtEqStarIdentity (x y : MatrixMvPolynomialCondition D.n ℝ) :
    D.castGt (kroneckerMapEqTrace D y) x * ((of B₀)ᴴ * isKillingDistinct D.L ℂ * of B₀).det = ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ x).det := by
  rw [A.subringStarIdentityEq, AutomorphicForms.P.castGtEqDet, detIdentity_9 hB, starIdentity_3, starIdentity_3, conjTranspose_mul, Matrix.mul_assoc _ _ (isKillingDistinct D.L ℂ), ← mulIdentity_797]
  simp only [Matrix.mul_assoc]
end
variable (l τ B₀) in
def addSubmonoidInProof (p b : ℕ) (𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ) (C : ℂ) : Prop := C ≠ 0 ∧ ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), 𝒥 x ≠ 0 ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l),
  𝒥 x * star (𝒥 y) * ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ x).det ^ p = C * (matrixInProof_36 (grpOver (τ y)) * matrixInProof_37 (τ x)).det ^ b
section
variable (h : submonoidEnd_2 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ} {p b : ℕ}
include h hB
theorem existsAddSubmonoid (k : ModelClosedConditionCondition) {C : ℝ} (a : D.OpensDifferentiableAtToMulData 𝒥) (C0 : 0 < C) (e : ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ‖𝒥 y‖ ^ 2 * cardEqT D y ^ p = C * ((τ y).map im).det ^ b) :
    ∃ C, addSubmonoidInProof l τ B₀ p b 𝒥 C := by
  refine ⟨C * ((of B₀)ᴴ * isKillingDistinct D.L ℂ * of B₀).det ^ p / ((2 * I) ^ g) ^ b, by simp [C0.ne', SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory.cardEqT hB],
    fun x hx => ⟨valueNeZero_11 h C0 e hx, fun y hy => ?_⟩⟩
  rw [← castGtEqStarIdentity hB, matrixEqZero_34, div_mul_eq_mul_div, eq_div_iff (by simp)]
  linear_combination ((of B₀)ᴴ * isKillingDistinct D.L ℂ * of B₀).det ^ p * mNePolynomial h k a C0 e hx hy
theorem addSubmonoidInProof.ext {C : ℂ} (P : addSubmonoidInProof l τ B₀ p b 𝒥 C) (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (f : prodIdentity_3 l *ᵥ ξ = ξ) (m : D.pm x *ᵥ ξ = ξ) :
    𝒥 x * star (𝒥 y) * ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * (D.e2 ξ * starIdentity_3 D B₀ x)).det ^ p =
      C * (matrixInProof_36 (grpOver (τ y)) * ((1 + zMod_7 r ξ) * matrixInProof_37 (τ x))).det ^ b := by
  refine ext1 h hx f m (F := fun ξ => 𝒥 x * star (𝒥 y) * ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * (D.e2 ξ * starIdentity_3 D B₀ x)).det ^ p)
    (G := fun ξ => C * (matrixInProof_36 (grpOver (τ y)) * ((1 + zMod_7 r ξ) * matrixInProof_37 (τ x))).det ^ b)
    (((differentiableGtDet fun i j => ?_).pow p).const_mul _) (((differentiableGtDet fun i j => ?_).pow b).const_mul _) fun z hz => ?_
  · simp only [Dt.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  · simp only [zMod_7, Fintype.linearCombination_apply, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  obtain ⟨c1, c2, -⟩ := ((continuousContinuous D).1 x hx.1).2 z hz.1
  obtain ⟨u, u1, -⟩ := starIdentityIdentity_2 hB hx.1 ((comapIdentityConnectedComponentIn D).1 _ (((comapIdentityConnectedComponentIn D).2.2 x hx.1).2.1 _ c1)) c2
  obtain ⟨W, w1Impl, w2Impl⟩ := matrixEqExp h hz hx
  obtain ⟨g0Impl, g1⟩ := starIdentityDistinct hB hx.1
  have primrecGtUnpair : ((starIdentity_3 D B₀ x)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ z).det * u.det = ((starIdentity_3 D B₀ x)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ x).det := by
    rw [← det_mul, Matrix.mul_assoc, ← u1, ← detIdentity_34 g0Impl g1, AutomorphicForms.P.boundedDegreePolynomial hx.1 c1, AutomorphicForms.P.interIdentity hx.1, add_sub_cancel, det_one, one_mul]
  replace w2Impl := congrArg det w2Impl
  have a1 := (P.2 z hz).2 x hx
  have a2 := (P.2 x hx).2 x hx
  rw [det_mul, ← matrixEqZero_34, ← matrixEqZero_34] at w2Impl
  rw [← w2Impl, mul_pow, ← mul_assoc, ← a1, ← primrecGtUnpair, mul_pow] at a2
  simp only [u1, w1Impl, ← Matrix.mul_assoc, det_mul, mul_pow]
  refine mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 (P.2 x hx).1) (pow_ne_zero p (left_ne_zero_of_mul (primrecGtUnpair ▸ g0Impl)))) ?_
  linear_combination star (𝒥 y) * ((starIdentity_3 D B₀ y)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ z).det ^ p * a2 +
    star (𝒥 x) * ((starIdentity_3 D B₀ x)ᴴ * isKillingDistinct D.L ℂ * starIdentity_3 D B₀ z).det ^ p * W.det ^ b * (P.2 z hz).2 y hy
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem matrixInProof_284 (S : Subring ℂ) (A : Matrix ι ι ℤ) : ContinuousDifferentiableCondition S (matrixInProof_49 A) := fun _ _ => intCast_mem S _
def subringInProof_5 (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := ContinuousDifferentiableCondition comapIffValuation_2.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ ProjectiveVarietiesCondition_4 T 1 ((d : ℂ) • (matrixInProof_49 P' * H * matrixInProof_49 P))
end
theorem aMemSubmodule_4 (sp : PosDefSubmoduleCondition) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixInProof_33 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixInProof_33 u)ᵀ * Q = -(Q * matrixInProof_33 u)) →
    subringInProof_5 (T ^ c) P P' (I • matrixInProof_12 A) := by
  obtain ⟨c₀, sp⟩ := valuationIdentity_2 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : matrixInProof_33 P * matrixInProof_33 P' = 1 := by rw [← mulIdentity_21, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, matrixInProof_33 ((P' * u * P).submatrix ε ε) = (matrixInProof_33 P' * matrixInProof_33 u * matrixInProof_33 P).submatrix ε ε := fun u => by
    rw [← mulIdentity_21, ← mulIdentity_21]; rfl
  have valuationSubringInProof_2 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((matrixInProof_33 P)ᴴ * Q * matrixInProof_33 P).submatrix ε ε) ((matrixInProof_33 P' * A * matrixInProof_33 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine valuationSubringInProof_2 ?_
      linear_combination (norm := noncomm_ring) matrixInProof_33 P' * (hA + A * e' * A * matrixInProof_33 P * matrixInProof_33 P' * A + A * A * e' * A) * matrixInProof_33 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (matrixInProof_33 P) ∘ₗ
      LinearMap.mulLeft ℝ (matrixInProof_33 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine valuationSubringInProof_2 ?_
        linear_combination (norm := noncomm_ring) (matrixInProof_33 P)ᵀ * ((hU u m).2.2 + (matrixInProof_33 u)ᵀ * e2 * Q + Q * e' * matrixInProof_33 u) * matrixInProof_33 P)
  have k2Impl : ∀ i j, (matrixInProof_49 P' * I • matrixInProof_12 A * matrixInProof_49 P) i j = I * (matrixInProof_33 P' * A * matrixInProof_33 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (idealBound t (by omega))), fun i j => ?_⟩
  · convert ((matrixInProof_284 _ P).mul (show ContinuousDifferentiableCondition comapIffValuation_2.toSubring _ from fun i j => (k2Impl i j).symm ▸ zMembership_7 (d2 _ _).2)).mul (matrixInProof_284 _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (matrixInProof_49 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, k2Impl, pow_one]
    exact W.ConsInjectiveIffLinearIndependentTheory.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((starRingEndEqPadicAlgCl _ _ t).trans (idealBound t (by omega))))
theorem isTranscendenceBasisEqTrdeg (hy : y ∈ D.X) (cs : ∀ v w, (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w) ^ 2 ≤ instValuationSubringMax D y v * instValuationSubringMax D y w) {P : memPts D.n} (t : 2 ≤ T) (t1 : D.n ≤ T) {k : ℕ}
    (hP : ∀ i, instValuationSubringMax D y (cardIdentity_2 (P.1ᵀ i)) ≤ T ^ k) {w : MatrixMvPolynomialCondition D.n ℤ} (hw : instValuationSubringMax D y (cardIdentity_2 w) ≤ T ^ k) (i : Fin D.n) :
    |((P⁻¹.1 *ᵥ w) i : ℝ)| ≤ T ^ (D.n + k * D.n) := by
  have d0 : (P.1ᵀ * (isKillingDistinct D.L ℤ * P.1)).det ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 P.isUnit |>.ne_zero
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero this (mul_ne_zero (fun z => detNeZero (R := ℝ) D.mem (((Int.castRingHom ℝ).map_det (isKillingDistinct D.L ℤ)).symm.trans
      (by rw [z, map_zero]))) this)
  have e := congrFun (cramer_eq_adjugate_mulVec (P.1ᵀ * (isKillingDistinct D.L ℤ * P.1)) ((P.1ᵀ * (isKillingDistinct D.L ℤ * P.1)) *ᵥ P⁻¹.1 *ᵥ w)) i
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mulVec_mulVec, cramer_apply, Pi.smul_apply, smul_eq_mul] at e
  have b := det_le (abv := AbsoluteValue.abs) (x := T ^ k) (A := (((P.1ᵀ * (isKillingDistinct D.L ℤ * P.1)).updateCol i
    (P.1ᵀ *ᵥ isKillingDistinct D.L ℤ *ᵥ w)).map (Int.cast : ℤ → ℝ))) fun a b => by
      rw [map_apply, updateCol_apply]
      split_ifs
      exacts [powBoundInProof_85 t ((cardIdentityIdentity_3 (P.1ᵀ a) w ▸ cs _ _ :).trans (mulLePow_12 t (hP a) hw (submoduleCardGtLe hy _))),
        powBoundInProof_85 t ((cardIdentityIdentity_3 (P.1ᵀ a) (P.1ᵀ b) ▸ cs _ _ :).trans (mulLePow_12 t (hP a) (hP b) (submoduleCardGtLe hy _)))]
  rw [← Int.cast_det, e, AbsoluteValue.abs_apply, Int.cast_mul, abs_mul, Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs d0)).trans (b.trans (mulLePow_12 t (le_trans
    (by exact_mod_cast Nat.factorial_le_pow D.n) (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _)) le_rfl (by positivity)))
theorem NormedAddCommGroupNormedSpaceAddData.mono {P : memPts D.n} {δ : SiegelModularVarieties.submoduleAddSubmonoid g} (h : NormedAddCommGroupNormedSpaceAddData D τ y T P δ) (t : 0 < T) {T' : ℝ} (k : T ≤ T') : NormedAddCommGroupNormedSpaceAddData D τ y T' P δ :=
  ⟨fun i => (h.hP i).trans k, fun i j => (h.hJImpl i j).trans k, fun A s i j => (h.hA A s i j).trans
    (mul_le_mul_of_nonneg_right k (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.hA A s i j)) t))⟩
theorem mvPolynomialEqAeval_2 (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (nu : PrimrecPrimrecRelCondition_2) (morSubalgebraEndGt : MemPtsSubMembershipCondition) (mvPolynomialInProof_15 : ContainsSpecialLinearCardCondition_4) (sp : PosDefSubmoduleCondition) : ElimInrCondition_3 fun c q D _ l r τ B => ∃ m V R, Zd l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), submoduleAddSubmonoid D Z y → ∃ P δ, NormedAddCommGroupNormedSpaceAddData D τ y T P δ ∧
      subringInProof_5 T P.1 P⁻¹.1 (homogeneousComponentEqBind D.L (comapIdentity y)) ∧ subringInProof_5 T δ⁻¹.1 δ.1 (I • matrixInProof_12 (ofRealIdentity (τ y))) := fun n g q => by
  obtain ⟨c, idealInProof_2⟩ := idealInProof_2 fractionRingAlgebraMap morSubalgebraEndGt n g q
  obtain ⟨c', tr⟩ := tor nu mvPolynomialInProof_15 n
  obtain ⟨c₁, sp⟩ := aMemSubmodule_4 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 k1Impl h => ?_⟩
  obtain ⟨m, V, R, z, idealInProof_2⟩ := idealInProof_2 D l r τ B n1 s1 k1Impl h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, t3Impl, univPiFinset⟩, idealInProof_2⟩ := idealInProof_2 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have l2Impl := (pow_mul _ _ _).ge.trans ((idealBound t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have finsuppAntidiagIffDegree : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, subringInProof_5 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      subringInProof_5 T' P P' H := fun ⟨a, d, b1Impl, b2Impl, b3Impl⟩ => ⟨a, d, b1Impl, b2Impl.trans l2Impl, fun i j => W.ConsInjectiveIffLinearIndependentTheory.mono (b3Impl i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, univPiFinset.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, idealInProof_2⟩ := idealInProof_2 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 t3Impl idealInProof_2.hP
  obtain ⟨U', u1, primrecGtUnpair⟩ := submoduleEqMatrix_2 h z hy u t t2 univPiFinset
  obtain ⟨j1Impl, -, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, idealInProof_2.mono (by linarith) l1, ?_, finsuppAntidiagIffDegree (sp _ _ _ U' _ _ _ (by simp) t' (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) j2Impl
    (by rw [pow_three, j1Impl, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (primrecGtUnpair A a).2.2.2, ?_⟩)⟩
  · rw [homogeneousComponentEqBind, comapIdentityEqOfRealHom]
    refine finsuppAntidiagIffDegree (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (matrixPosDef (yMemPts hy.1)) (yMemPts hy.1).1
      (Submodule.mem_comap (f := matrixInProof_14 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (cardIdentityIdentity a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, a4Impl⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (isTranscendenceBasisEqTrdeg hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (idealInProof_2.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (idealBound t (by nlinarith))
      rw [cardIdentityCast, show (ad D.L ℤ a).map _ = _ from (cardIdentityIdentity a).symm]
      exact (cs _ _).1.trans (mulLePow_12 t a3 ((idealInProof_2.hP j).trans_eq (pow_one T).symm) (submoduleCardGtLe hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact aIdentity_20 (by rw [mulIdentity_21, mulIdentity_21, ← cardIdentityIdentity, ← cardIdentityIdentity, ← sub_eq_zero, ← mulIdentity_3, a4Impl a' m', valueEqZero])
    · have := mulIdentity_3 (L := D.L) y (cardIdentity_2 a)
      rw [a2, valueEqZero] at this
      rw [← cardIdentityIdentity, PureShimura.L.matrixInProof_17, matrixInProof_21]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (isKillingDistinct D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        mulIdentity_13 (L := D.L) (cardIdentity_2 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := idealInProof_2.hA _ (primrecGtUnpair A a).1 i j
    rw [← mulIdentity_21, ← mulIdentity_21, matrixIdentity_117 (mvPolynomialPolynomial_3 h hy) (primrecGtUnpair A a).1 (primrecGtUnpair A a).2.1] at this
    exact powBoundInProof_85 t (this.trans ((mul_le_mul_of_nonneg_left (primrecGtUnpair A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (idealBound t (by omega)))))
  · have : _ = _ := (primrecGtUnpair A a).1
    rw [SiegelModularVarieties.matrixInProof_17]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * ofRealIdentity (τ y) - J (Fin g) ℝ * (primrecGtUnpair A a).2.1
theorem commuteRefl (polynomialMvPolynomial : SubsemiringDepMatrixCondition) (topEquivFin : SubsemiringDepAevalIffCondition_2) : ElimInrCondition_3 fun c _ D _ l _ _ B => ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∃ x ∈ subgroupRingAut D (matrixInProof_6 l), ∃ Z ≤ (B + 2) ^ c, submoduleAddSubmonoid D Z x :=
  fun n g q => by
  obtain ⟨c, polynomialMvPolynomial⟩ := polynomialMvPolynomial n
  obtain ⟨c', topEquivFin⟩ := topEquivFin n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 k1Impl h y hy => ?_⟩
  obtain ⟨y, hy, hZImpl, -⟩ := polynomialMvPolynomial D B n1 s1 k1Impl B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := topEquivFin D B n1 s1 k1Impl ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨hZImpl.1, fun a n => (hZImpl.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (submoduleCardGtLe hZImpl.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]

end PureShimura.InvariantKernel.R

import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubmatrixMulEquivAddOneNeZero
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.InstHAddHAdd
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.MvPolynomialTop
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R.H
open Matrix Complex IntermediateField
open AevalIdentityDenseConditionCondition.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
variable (t : 2 ≤ T)
include t
end
end PureShimura.InvariantKernel.R.H
namespace PureShimura.InvariantKernel.R.H
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 toRDerivation up)
open AutomorphicForms.P (mvPolynomialEqSum detIdentity_9 ringHomEqSupport E renameEqCoeff)
open mvPolynomialInProof_2 (starIdentity_3)
open W (submoduleAddSubmonoid)
open PureShimura.InvariantKernel.T (starRingEndEqPadicAlgCl)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y v : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ}
  {σ : Pt g} {T : ℝ} {B₀ : FrameMatrix D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem aMemSubmodule_5 (sp : PureShimura.AevalIdentityDenseConditionCondition.MatrixSubringCondition_5) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 13) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixInProof_33 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixInProof_33 u)ᵀ * Q = -(Q * matrixInProof_33 u)) →
    subringInProof_5 (T ^ c) P P' (I • matrixInProof_12 A) := by
  obtain ⟨c₀, sp⟩ := PureShimuraBounds.SizeBounds.valuationBound_33 sp n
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
    exact AevalIdentityDenseConditionCondition.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((starRingEndEqPadicAlgCl _ _ t).trans (idealBound t (by omega))))
theorem matrixSubring_5 (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (nu : MvPolynomialTopCondition_10) (morSubalgebraEndGt : MvPolynomialTopCondition_8) (mvPolynomialInProof_15 : MatrixSubringCondition) (sp : PureShimura.AevalIdentityDenseConditionCondition.MatrixSubringCondition_5) : MatrixSubringCondition_15 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 14)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c q D _ l r τ B => ∃ m V R, Zd l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), submoduleAddSubmonoid D Z y → ∃ P δ, NormedAddCommGroupNormedSpaceAddData D τ y T P δ ∧
      subringInProof_5 T P.1 P⁻¹.1 (homogeneousComponentEqBind D.L (comapIdentity y)) ∧ subringInProof_5 T δ⁻¹.1 δ.1 (I • matrixInProof_12 (ofRealIdentity (τ y))) := fun n g q => by
  obtain ⟨c, mvPolynomialTop_3⟩ := mvPolynomialTop_3 fractionRingAlgebraMap morSubalgebraEndGt n g q
  obtain ⟨c', tr⟩ := matrixGtMemPts nu mvPolynomialInProof_15 n
  obtain ⟨c₁, sp⟩ := aMemSubmodule_5 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 k1Impl h => ?_⟩
  obtain ⟨m, V, R, z, mvPolynomialTop_3⟩ := mvPolynomialTop_3 D l r τ B n1 s1 k1Impl h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, t3Impl, univPiFinset⟩, mvPolynomialTop_3⟩ := mvPolynomialTop_3 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have l2Impl := (pow_mul _ _ _).ge.trans ((idealBound t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have finsuppAntidiagIffDegree : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, subringInProof_5 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      subringInProof_5 T' P P' H := fun ⟨a, d, b1Impl, b2Impl, b3Impl⟩ => ⟨a, d, b1Impl, b2Impl.trans l2Impl, fun i j => AevalIdentityDenseConditionCondition.P.mono (b3Impl i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, univPiFinset.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, mvPolynomialTop_3⟩ := mvPolynomialTop_3 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 t3Impl mvPolynomialTop_3.hP
  obtain ⟨U', u1, primrecGtUnpair⟩ := submoduleEqMatrix_2 h z hy u t t2 univPiFinset
  obtain ⟨j1Impl, -, j2Impl, -⟩ := (coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, mvPolynomialTop_3.mono (by linarith) l1, ?_, finsuppAntidiagIffDegree (sp _ _ _ U' _ _ _ (by simp) t' (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) j2Impl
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
      refine (isTranscendenceBasisEqTrdeg hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (mvPolynomialTop_3.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (idealBound t (by nlinarith))
      rw [cardIdentityCast, show (ad D.L ℤ a).map _ = _ from (cardIdentityIdentity a).symm]
      exact (cs _ _).1.trans (mulLePow_12 t a3 ((mvPolynomialTop_3.hP j).trans_eq (pow_one T).symm) (submoduleCardGtLe hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact aIdentity_20 (by rw [mulIdentity_21, mulIdentity_21, ← cardIdentityIdentity, ← cardIdentityIdentity, ← sub_eq_zero, ← mulIdentity_3, a4Impl a' m', valueEqZero])
    · have := mulIdentity_3 (L := D.L) y (cardIdentity_2 a)
      rw [a2, valueEqZero] at this
      rw [← cardIdentityIdentity, PureShimura.L.matrixInProof_17, matrixInProof_21]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (isKillingDistinct D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        mulIdentity_13 (L := D.L) (cardIdentity_2 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := mvPolynomialTop_3.hA _ (primrecGtUnpair A a).1 i j
    rw [← mulIdentity_21, ← mulIdentity_21, matrixIdentity_117 (mvPolynomialPolynomial_3 h hy) (primrecGtUnpair A a).1 (primrecGtUnpair A a).2.1] at this
    exact powBoundInProof_85 t (this.trans ((mul_le_mul_of_nonneg_left (primrecGtUnpair A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (idealBound t (by omega)))))
  · have : _ = _ := (primrecGtUnpair A a).1
    rw [SiegelModularVarieties.matrixInProof_17]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * ofRealIdentity (τ y) - J (Fin g) ℝ * (primrecGtUnpair A a).2.1
end PureShimura.InvariantKernel.R.H
namespace PureShimura.InvariantKernel.R.H
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
open W (submoduleAddSubmonoid)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {B₀ : FrameMatrix D.L D.y₀}
  {T : ℝ} {σ : Pt g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
end
theorem mvPolynomialMatrixSubringMap (k : ModelClosedConditionCondition) (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) : MvPolynomialTopCondition_10 → MvPolynomialTopCondition_8 → MatrixSubringCondition → MvPolynomialTopCondition_13 → MvPolynomialTopCondition_28 → PureShimura.AevalIdentityDenseConditionCondition.MatrixSubringCondition_5 → MvPolynomialTopCondition_166 → PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_13 := fun nu morSubalgebraEndGt mvPolynomialInProof_15 polynomialMvPolynomial topEquivFin sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := matrixSubring_5 fractionRingAlgebraMap nu morSubalgebraEndGt mvPolynomialInProof_15 sp n g q
  obtain ⟨c₂, st⟩ := mvPolynomialTop_11 polynomialMvPolynomial topEquivFin n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, e3Impl⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 <| show ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c from
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 k1Impl h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (subgroupRingAut D (matrixInProof_6 l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := existsAddSubmonoid h hB k a C0 e
  obtain ⟨x, hx, Z, SubmoduleMatrixCondition_2, mvPolynomialBound_2⟩ := st D l r τ B n1 s1 k1Impl h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 k1Impl h
  have g2 := fun y hy => matrixEqZero_34 (grpOver (τ y)) (τ y) ▸ grpOverNeZero_2 (mvPolynomialPolynomial_3 h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx mvPolynomialBound_2
  obtain ⟨U', hHuIdentity, ofRealInv_2, hDivisors⟩ := vEqZero (starIdentityDistinct hB hx.1).1 ((comapIdentityIdentity_2 D x).symm.trans (starIdentityDistinct hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', hNormIdentity_3, hSuccIdentity, hConstMulIdentity⟩ := vEqZero (g2 x hx) (matrixIdentity_253 (mvPolynomialPolynomial_3 h hx)) s2' (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ')
  have c0 : ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 finsuppStrictBound => by
    simp [(P.2 y hy).1, u0, finsuppStrictBound]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx hHuIdentity hNormIdentity_3), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ subgroupRingAut D (matrixInProof_6 l) := ⟨s.1.1, f⟩
  have l2Impl : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := SubmoduleMatrixCondition_2.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have expLeNorm : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, t3Impl⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, primrecGtUnpair⟩ := vEqZero (starIdentityDistinct hB hy.1).1 ((comapIdentityIdentity_2 D y).symm.trans (starIdentityDistinct hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, finsuppStrictBound, w1Impl, w2Impl⟩ := vEqZero (g2 y hy) (matrixIdentity_253 (mvPolynomialPolynomial_3 h hy)) s2 (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ)
  have d1 := expLeNorm (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := expLeNorm (Fintype.card (idealMvPowerSeries_2 g)) (by simp; omega)
  have d3 := expLeNorm (complexDimension D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have mulLePow := expLeNorm g (by omega)
  replace primrecGtUnpair := primrecGtUnpair _ le_rfl t d1
  replace hDivisors := hDivisors _ l2Impl t d1
  replace w2Impl := w2Impl _ le_rfl t d2
  replace hConstMulIdentity := hConstMulIdentity _ l2Impl t d2
  replace k' := k'.mono (by positivity) l2Impl
  obtain ⟨Ξ, x1, x2Impl, powBoundInProof_2⟩ := detNeEval h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨b1Impl, b2Impl, b3Impl⟩ => ⟨b1Impl, b2Impl.trans l2Impl, fun i j =>
    AevalIdentityDenseConditionCondition.P.mono (b3Impl i j) (by rwa [pow_one, pow_one])⟩⟩ t (expLeNorm _ (by omega)) t2 t3Impl
  have subringInProof_22 : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∀ ξ, prodIdentity_3 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : FlipCondition (complexDimension D.L D.y₀) ℂ) (W : Pt g)
      (U' : FlipCondition (complexDimension D.L D.y₀) ℂ) (W' : Pt g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((starIdentity_3 D B₀ y * U)ᴴ * matrixInProof_49 (isKillingDistinct D.L ℤ) * (D.e2 ξ * (starIdentity_3 D B₀ x * U'))).det ^ p =
      C * ((matrixInProof_37 (τ y) * W)ᴴ * matrixInProof_49 (J (Fin g) ℤ) * ((1 + zMod_7 r ξ) * (matrixInProof_37 (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [detEqStar, detEqStar, matrixIdentity_305, matrixIdentity_479, (inlInr_3 (mvPolynomialPolynomial_3 h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [Dt.e2, valueEqZero]
  have p0 := fun y hy => subringInProof_22 y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have zeroLeInr : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), ContinuousDifferentiableCondition comapIffValuation_2.toSubring G →
    ContinuousDifferentiableCondition comapIffValuation_2.toSubring G' → (Gᴴ * matrixInProof_49 K * G').det ∈ comapIffValuation_2 := fun K a b => ContinuousDifferentiableCondition.det ((ContinuousDifferentiableCondition.mul (fun i j => starMembership (a j i)) (matrixInProof_284 _ K)).mul b)
  have castAddNeNatAdd_2 : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := detEqStar F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have topEquivFin : ∀ x ∈ subgroupRingAut D (matrixInProof_6 l), ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ((matrixInProof_37 (τ y))ᴴ * matrixInProof_49 (J (Fin g) ℤ) * matrixInProof_37 (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [matrixIdentity_305, (inlInr_3 (mvPolynomialPolynomial_3 h hy).1).1, matrixEqZero_34]; exact grpOverNeZero h hx hy
  have cardFactorial : ∀ y ∈ D.X, ∀ u v, instValuationSubringMax D y (cardIdentity_2 u) ≤ T₁ → instValuationSubringMax D y (cardIdentity_2 v) ≤ T₁ → |((u ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    powBoundInProof_85 t ((cardIdentityIdentity_3 u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (mulLePow_12 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (submoduleCardGtLe hy _)))
  have finValuation : ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have singleIdentity : ∀ a, matrixInProof_49 δ'.1 * (matrixInProof_37 (τ x) * W') + ∑ k, a k • (matrixInProof_49 δ'.1 * zMod_7 r (Ξᵀ k) * matrixInProof_49 δ'⁻¹.1 * (matrixInProof_49 δ'.1 * (matrixInProof_37 (τ x) * W'))) =
      matrixInProof_49 δ'.1 * ((1 + zMod_7 r (Ξ *ᵥ a)) * (matrixInProof_37 (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, matrixEqM (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, valuationIdentity_8, valueEqZero_18⟩ := matrixIdentity_53 t (expLeNorm _ (by simp; omega)) (k := 15) (x := detLeVecCons (matrixInProof_49 δ'.1 * (matrixInProof_37 (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => detLeVecCons (matrixInProof_49 δ'.1 * ((1 + zMod_7 r (Ξ *ᵥ fun i => (a i : ℕ))) * (matrixInProof_37 (τ x) * W'))))
    (fun a I => ProjectiveVarietiesCondition_4.det t mulLePow fun i j => by
      rw [← singleIdentity, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact haddImpl t (hupImpl t (hConstMulIdentity _ _)) (scaleRootsIffEval t d1 fun k => houseBound_3 t (hupImpl t (hint (k := 1) (a k : ℕ) (by
        simpa using expLeNorm (a k) (by have := (a k).2; simp at this; omega)))) ((powBoundInProof_2 k).mul t d2 (hConstMulIdentity.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (rNeAlgebraMap h hy hx)
      obtain ⟨Y, y1Impl, y2⟩ := matrixEqExp h hy hx
      have y0Impl : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact grpOverNeZero_2 (mvPolynomialPolynomial_3 h hx))) hNormIdentity_3
      rw [← mul_nonsing_inv_cancel_left _ W y0Impl.isUnit, ← Matrix.mul_assoc (matrixInProof_37 _), ← Matrix.mul_assoc (matrixInProof_37 _), ← y1Impl, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (matrixInProof_49 _), mulEqDet_4]
      simp only [← singleIdentity]
      exact Submodule.smul_mem _ _ (normLePow _ _ _))
    fun I => ContinuousDifferentiableCondition.det (S := isIntegrallyClosedMvPolynomial) fun i j => (matrixInProof_284 _ _).mul (w2Impl.isIntegrallyClosedMvPolynomial (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ)) _ _
  obtain ⟨E, subalgebraInProof_4, E1Impl, E2⟩ := matrixIdentity_3 t (expLeNorm p (by omega)) (expLeNorm b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 finsuppStrictBound) (c0 x hx hHuIdentity hNormIdentity_3)
    ⟨rowIdentity t d1 d3 P₁.mul_inv primrecGtUnpair fun i j => cardFactorial y hy.1 _ _ (k₁.hP i) (k₁.hP j), castAddNeNatAdd_2 (starIdentityDistinct hB hy.1).1 u0 u0, zeroLeInr _ u1 u1⟩
    ⟨rowIdentity t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) w2Impl (finValuation _), zeroLeInr _ w1Impl w1Impl⟩
    (rowIdentity t d1 d3 P'.mul_inv hDivisors fun i j => cardFactorial x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨rowIdentity t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ') hConstMulIdentity (finValuation _), castAddNeNatAdd_2 (topEquivFin x hx x hx) hNormIdentity_3 hNormIdentity_3⟩ ⟨valuationIdentity_8, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' hHuIdentity hHuIdentity)
    (fun a => ⟨subringInProof_22 x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 hHuIdentity, ContinuousDifferentiableCondition.det (S := isIntegrallyClosedMvPolynomial) ((ContinuousDifferentiableCondition.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (primrecGtUnpair.isIntegrallyClosedMvPolynomial P₁.mul_inv j i)) (matrixInProof_284 _ _)).mul ((x2Impl _).mul (hDivisors.isIntegrallyClosedMvPolynomial P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨zeroLeInr _ u1 ofRealInv_2, zeroLeInr _ w1Impl hSuccIdentity, castAddNeNatAdd_2 (topEquivFin x hx y hy) finsuppStrictBound hNormIdentity_3, matrixExp_3 t d1 d3 P₁.mul_inv P'.mul_inv primrecGtUnpair hDivisors _,
        matrixExp_3 t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ') w2Impl hConstMulIdentity _⟩) fun s hs => by
      have := valueEqZero_18 (s • fun I => ∏ j, ((matrixInProof_37 (τ y) * W)ᴴ * matrixInProof_49 (J (Fin g) ℤ) * matrixInProof_49 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← prodGt_15, Matrix.mul_assoc _ (matrixInProof_49 δ'⁻¹.1), matrixEqM (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := submatrixNeZero_3 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (idealBound (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ k₁.hJImpl (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero subalgebraInProof_4 (pow_ne_zero _ finsuppStrictBound), ?_⟩
  rintro (S | S) <;> refine AevalIdentityDenseConditionCondition.P.mono ?_ fin
  · convert houseBound_3 t E2 (hupImpl t (hpowImpl t (expLeNorm p (by omega)) (evalEqZero t d1 d3 P₁.mul_inv primrecGtUnpair (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * isKillingDistinct D.L ℂ)
      fun i j => hupImpl t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, mulIdentity_5, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (cardFactorial y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, isKillingDistinct, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_70]
  · convert houseBound_3 t E1Impl (hupImpl t (hpowImpl t (expLeNorm b (by omega)) (evalEqZero t d2 mulLePow (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ) w2Impl
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => hupImpl t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, psImpl, ← Matrix.mul_assoc, det_mul _ W, ← (inlInr_3 (mvPolynomialPolynomial_3 h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ k₁.hJImpl j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, matrixInProof_33, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← matrixIdentity_305, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_70, -Fintype.sum_sum_type]
end PureShimura.InvariantKernel.R.H
namespace PureShimura.InvariantKernel.R.H
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 up toRDerivation)
open PureShimura.InvariantKernel.T (clear matrixIdentity_106 matrixIdentity_149)
variable {g : ℕ} {σ σ' : Pt g}
theorem dvdOfMulRightDvdDvdOfMulLeftDvdMap_2 : MvPolynomialTopCondition_8 → MvPolynomialTopCondition_166 → PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_18 → PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_15 → PureShimura.AevalIdentityDenseConditionCondition.MvPolynomialSubringCondition_11 := fun morSubalgebraEndGt comapIffValuation algebraMapIdentity_3 is g => by
  obtain ⟨M₀, m0, algebraMapIdentity_3⟩ := algebraMapIdentity_3 g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, algebraMapIdentity_3⟩ := algebraMapIdentity_3 M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, comapIffValuation⟩ := comapIffValuation n g q
  obtain ⟨diagonalInProof_6, morSubalgebraEndGt⟩ := morSubalgebraEndGt n
  obtain ⟨K, e1, e2, e3Impl⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 <| show ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * diagonalInProof_6 ≤ K from ⟨c₁ + (3 + 2 * c₄) + 2 * diagonalInProof_6, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, f3Impl⟩ := PureShimuraBounds.SizeBounds.matrixSubring_4 <| show ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L from
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 zetaInProof_4 γ φ y n1 s1 k1Impl hB h h' a f f' s i j0Impl hAlgebraMapNeMapNeZero_4 prodEvalIdentity => ?_⟩
  have hy : y ∈ subgroupRingAut D (matrixInProof_6 l) := ⟨s.1.1, f⟩
  have hy' : arithmeticAction γ y ∈ subgroupRingAut D (matrixInProof_6 l') := ⟨(arithmeticActionInProof_4 a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((comapIffValuation D l r τ B n1 s1 k1Impl h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, primrecGtUnpair⟩ := U s
  obtain ⟨P, hP⟩ := (morSubalgebraEndGt D B n1 s1 k1Impl 3 B y s.1).1
  obtain ⟨Λ, F, q₀, i1Impl, q0, q1Impl, hValueNonneg_39, i2Impl, i3Impl⟩ := matrixIdentity_177 (mvPolynomialPolynomial_3 h hy) (mvPolynomialPolynomial_3 h' hy') i
  have H := algebraMapIdentity_3 _ (mvPolynomialPolynomial_3 h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(primrecGtUnpair A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 ((primrecGtUnpair A' m').2.2 A m)).trans (mulIdentity_21 _ _))) _ u1).eq,
      by exact_mod_cast (primrecGtUnpair A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (mvPolynomialPolynomial_3 h hy) _ (mvPolynomialPolynomial_3 h' hy') φ B _ Λ (by positivity) i i1Impl H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, hZeroLtOneDistinct, ht'⟩ := prodEvalIdentity ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have x2Impl : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have powBoundInProof_2 : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have powBoundInProof_8 : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact idealBound x2Impl l
  obtain ⟨I, hI⟩ := submatrixNeZero_3 (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, mulIdentity_5 D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (starIdentityDistinct hB hy.1).1
    rw [Matrix.mul_assoc, ← matrixEqM (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := isKillingDistinct D.L ℂ * starIdentity_3 D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, prodGt_15] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [mulIdentity_5, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ hδ (I j)).1.trans (powBoundInProof_2 _)
  have w := fun j => (hP (I' j)).trans ((powBoundInProof_2 _).trans (powBoundInProof_8 _ e3Impl))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (powBoundInProof_8 _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (cardIdentityCast γ.1 (P.1ᵀ (I' j)))).trans (arithmeticActionIdentity_56 a y _)).trans_le (w j)⟩)
  have a4Impl := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (i3Impl _).trans ((mulLePow_12 x2Impl (pow_le_pow_left₀ constantZeroImpl (by linarith) 3) (v j) (abs_nonneg _)).trans (powBoundInProof_8 _ e2)) using 3 <;>
      simp only [matrixInProof_33, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have ackBound_2 : mulIdentity_5 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') * D.castGt (adjoinEqA D γ) y = mulIdentity_5 D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := matrixEqArithmeticAction_2 hB a hy.1
    rw [mulIdentity_5, mulIdentity_5, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, castMatrix_2,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (isKillingDistinct D.L ℂ),
      Matrix.mul_assoc _ _ (matrixInProof_49 γ.1), show (matrixInProof_49 γ.1)ᵀ * isKillingDistinct D.L ℂ * matrixInProof_49 γ.1 = _ from idealIdentityIdentity_4 (subgroupEquiv_2 a)]
  have castGt := castGtNeZero hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, i2Impl] at a1 a2 a3 a4Impl
  rw [← ackBound_2] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := x2Impl.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (powBoundInProof_239 x2Impl k).trans (idealBound x2Impl l)
  have m₁ : ∀ {z}, PowLePowRightOneLeTwoCondition ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → PowLePowRightOneLeTwoCondition (((B + 2) ^ L) ^ 1) z := fun z => AevalIdentityDenseConditionCondition.P.mono z
    ((up x2Impl (by positivity) (by push_cast; rfl) c₁).trans ((idealBound x2Impl f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => hpowImpl t (d b (by omega)) (AevalIdentityDenseConditionCondition.P.mono (hs i) ((up x2Impl (by positivity) ((add_le_add ((up x2Impl (by positivity)
    (by push_cast; exact powBoundInProof_2 _) c₂).trans (idealBound x2Impl (Nat.le_succ _))) (x1 _)).trans (subInProof_7 x2Impl _)) c₃).trans ((idealBound x2Impl f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ castGt) (mul_ne_zero j0Impl (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * mulIdentity_5 D B₀ (arithmeticAction γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * psImpl (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, hZeroLtOneDistinct, left_ne_zero_of_mul hI', hI, hValueNonneg_39, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert hupImpl t (houseBound_3 t (houseBound_3 t (houseBound_3 t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (hpowImpl t (d b (by omega)) (hpowImpl t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 q1Impl).trans ((x1 0).trans (idealBound x2Impl (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, fderivEqAdd, Int.cast_natCast]
    ring
  · convert hupImpl t (houseBound_3 t (houseBound_3 t (m₁ a1) (m₁ a4Impl)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, fderivEqAdd, Pi.smul_apply, smul_eq_mul]
    ring
end PureShimura.InvariantKernel.R.H

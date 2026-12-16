import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.SubmatrixMulEquivSubmatrix
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.MvPolynomialInj
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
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
section
variable (hB : IsFrame D.L D.y₀ D.y₀ B₀)
include hB
end
section
variable (h : submonoidEnd_2 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : MatrixMvPolynomialCondition D.n ℝ → ℂ} {p b : ℕ}
include h hB
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem aMemSubmodule_5 (sp : MatrixSubringCondition_5) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 (PureShimuraBounds.SizeBounds.subringInProof_5 n) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 9) PureShimuraBounds.SizeBounds.subringInProof_5 fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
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
    exact W.ConsInjectiveIffLinearIndependentTheory.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((starRingEndEqPadicAlgCl _ _ t).trans (idealBound t (by omega))))
theorem matrixSubring_5 (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (nu : MvPolynomialTopCondition_10) (morSubalgebraEndGt : MvPolynomialTopCondition_8) (mvPolynomialInProof_15 : MatrixSubringCondition) (sp : MatrixSubringCondition_5) : MatrixSubringCondition_15 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 14)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c q D _ l r τ B => ∃ m V R, Zd l r m V R ∧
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
      subringInProof_5 T' P P' H := fun ⟨a, d, b1Impl, b2Impl, b3Impl⟩ => ⟨a, d, b1Impl, b2Impl.trans l2Impl, fun i j => W.ConsInjectiveIffLinearIndependentTheory.mono (b3Impl i j) (by rwa [pow_one, pow_one])⟩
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
theorem mvPolynomialTop_11 (polynomialMvPolynomial : MvPolynomialTopCondition_13) (topEquivFin : MvPolynomialTopCondition_28) : MatrixSubringCondition_15 (naturalInProof_36 := (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 33)) (Sₜ := PureShimuraBounds.SizeBounds.EncArrTopEncData.top) fun c _ D _ l _ _ B => ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), ∃ x ∈ subgroupRingAut D (matrixInProof_6 l), ∃ Z ≤ (B + 2) ^ c, submoduleAddSubmonoid D Z x :=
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

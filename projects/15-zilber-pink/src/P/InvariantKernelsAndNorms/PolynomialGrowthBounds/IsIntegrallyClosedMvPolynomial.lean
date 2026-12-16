import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.OnePosOneMul

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open mvPolynomialInProof_2 (starIdentity_3)
open W (submoduleAddSubmonoid)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {B₀ : FrameMatrix D.L D.y₀}
  {T : ℝ} {σ : Pt g}

abbrev isIntegrallyClosedMvPolynomial : Subring ℂ := (integralClosure ℤ ℂ).toSubring
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
theorem powLeMul_8 {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) : (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ u ⬝ᵥ Q *ᵥ u * v ⬝ᵥ Q *ᵥ v := by
  have s : v ⬝ᵥ Q *ᵥ u = u ⬝ᵥ Q *ᵥ v := by rw [dotProduct_mulVec, ← mulVec_transpose, show Qᵀ = Q from h.1, dotProduct_comm]
  have := discrim_le_zero (a := u ⬝ᵥ Q *ᵥ u) (b := 2 * u ⬝ᵥ Q *ᵥ v) (c := v ⬝ᵥ Q *ᵥ v) fun t => by
    have := h.dotProduct_mulVec_nonneg (t • u + v)
    simp only [star_trivial, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      s] at this
    linarith
  rw [discrim] at this
  linarith
theorem detEqStar (F F' : Matrix ι d ℂ) (K M : Matrix ι ι ℂ) (U U' : Matrix d d ℂ) :
    ((F * U)ᴴ * K * (M * (F' * U'))).det = star U.det * (Fᴴ * K * (M * F')).det * U'.det := by
  rw [← det_conjTranspose, ← det_mul, ← det_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
theorem matrixEqM (e : P * P' = 1) {M : Matrix ι d ℂ} : matrixInProof_49 P * (matrixInProof_49 P' * M) = M := by
  rw [← Matrix.mul_assoc, ← map_mul, e, map_one, Matrix.one_mul]
theorem continuousLinearMapProj (s : subringInProof_5 T P P' H) (e : P * P' = 1) : ∃ d : ℕ, 0 < d ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
    ProjectiveVarietiesCondition_4 T' 4 ((2 * d ^ 2 : ℂ) • (matrixInProof_49 P' * noncommRing H * matrixInProof_49 P)) ∧ ProjectiveVarietiesCondition_4 T' 4 ((2 * d ^ 2 : ℂ) • (matrixInProof_49 P' * noncommRing_2 H * matrixInProof_49 P)) := by
  obtain ⟨-, d, d0, d1, d2⟩ := s
  refine ⟨d, d0, fun T' k t c => ?_⟩
  replace d2 : ProjectiveVarietiesCondition_4 T' 1 _ := fun i j => W.ConsInjectiveIffLinearIndependentTheory.mono (d2 i j) (by rwa [pow_one, pow_one])
  have e' : matrixInProof_49 P * matrixInProof_49 P' = 1 := by rw [← map_mul, e, map_one]
  have a : ∀ n : ℤ, |(n : ℝ)| ≤ T' ^ 1 → ProjectiveVarietiesCondition_4 T' 4 (_ * _ + (n : ℂ) • _) := fun n h i j =>
    haddImpl t (d2.mul t c d2 i j) (hupImpl t (houseBound_3 t (hint n h) (d2 i j)))
  rw [← mulIdentity_119 e', ← mulIdentity_148 e']
  generalize matrixInProof_49 P' * H * matrixInProof_49 P = X at a
  constructor
  · convert a (-d) (by simpa using d1.trans k) using 1
    rw [noncommRing]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
  · convert a d (by simpa using d1.trans k) using 1
    rw [noncommRing_2]; push_cast; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)
theorem vEqZero {F : Matrix ι d ℂ} {L : Matrix d ι ℂ} (h : (L * F).det ≠ 0) (p : noncommRing H = F * ((L * F)⁻¹ * L)) (s : subringInProof_5 T P P' H) (e : P * P' = 1) :
    ∃ U : Matrix d d ℂ, U.det ≠ 0 ∧ ContinuousDifferentiableCondition comapIffValuation_2.toSubring (F * U) ∧ ∀ T' : ℝ, T ≤ T' → 2 ≤ T' → Fintype.card ι ≤ T' →
      ProjectiveVarietiesCondition_4 T' 4 (matrixInProof_49 P' * (F * U)) := by
  obtain ⟨d, d0, k⟩ := continuousLinearMapProj s e
  obtain ⟨I, hI⟩ := detNeZero_2 (L := L * matrixInProof_49 P) (F := matrixInProof_49 P' * F) (by rwa [Matrix.mul_assoc, matrixEqM e])
  have a : F * ((2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * matrixInProof_49 P).submatrix id I)) = (2 * d ^ 2 : ℂ) • (noncommRing H * matrixInProof_49 P).submatrix id I := by
    rw [Matrix.mul_smul, p, Matrix.mul_assoc, Matrix.mul_assoc]; rfl
  refine ⟨(2 * d ^ 2 : ℂ) • ((L * F)⁻¹ * (L * matrixInProof_49 P).submatrix id I), by simp [hI, h, d0.ne'], ?_, fun T' k1Impl k2Impl k3 i j => ?_⟩ <;> rw [a]
  · exact fun i j => mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (natCast_mem _ d) 2)) ((toSubringInProof_6 s.1).mul (matrixInProof_284 _ P) _ _)
  rw [Matrix.mul_smul]
  exact (Matrix.mul_assoc (matrixInProof_49 P') (noncommRing H) (matrixInProof_49 P) ▸ (k T' k1Impl k2Impl k3).1 :) i (I j)
theorem ProjectiveVarietiesCondition_4.isIntegrallyClosedMvPolynomial {k : ℕ} {G : Matrix ι d ℂ} (h : ProjectiveVarietiesCondition_4 T k (matrixInProof_49 P' * G)) (e : P * P' = 1) : ContinuousDifferentiableCondition isIntegrallyClosedMvPolynomial G :=
  matrixEqM (M := G) e ▸ (matrixInProof_284 _ P).mul fun i j => (h i j).1
theorem evalEqZero {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : ProjectiveVarietiesCondition_4 T 4 (matrixInProof_49 P' * G)) {M : Matrix (Fin e) ι ℂ} (m : ProjectiveVarietiesCondition_4 T 6 (M * matrixInProof_49 P)) : PowLePowRightOneLeTwoCondition (T ^ 10) (M * G).det := by
  rw [← matrixEqM (M := G) p, ← Matrix.mul_assoc]
  exact (m.mul t c (h.up t)).det t c'
theorem rowIdentity {e : ℕ} (t : 2 ≤ T) (c : Fintype.card ι ≤ T) (c' : e ≤ T) (p : P * P' = 1) {G : Matrix ι (Fin e) ℂ}
    (h : ProjectiveVarietiesCondition_4 T 4 (matrixInProof_49 P' * G)) {K : Matrix ι ι ℤ} (k : ∀ i j, |((Pᵀ * (K * P)) i j : ℝ)| ≤ T ^ 1) : PowLePowRightOneLeTwoCondition (T ^ 19) (Gᴴ * matrixInProof_49 K * G).det :=
  hupImpl t (evalEqZero t c c' p h (by
    convert h.addBound_2.mul t c (ProjectiveVarietiesCondition_4.up t (M := matrixInProof_49 (Pᵀ * (K * P))) fun i j => hint _ (k i j)) using 1
    rw [map_mul, map_mul, ← Matrix.mul_assoc, SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_75, ← matrixIdentity_426, ← conjTranspose_mul, matrixEqM p, Matrix.mul_assoc]))
end
theorem matrixIdentity_479 : matrixInProof_49 (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℂ := rfl
theorem subInProof_38 (h : σ ∈ pNeEval g) (δ : SiegelModularVarieties.submoduleAddSubmonoid g) (b : ∀ i j, |ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) i j| ≤ T) (i : idealMvPowerSeries_2 g) :
    |(matrixInProof_33 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity σ) *ᵥ (matrixInProof_33 δ⁻¹.1)ᵀ i| ≤ T ∧ ∀ s, |s ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity σ) *ᵥ s| ≤ T →
      |s ⬝ᵥ J (Fin g) ℝ *ᵥ (matrixInProof_33 δ⁻¹.1)ᵀ i| ≤ T := by
  obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, -⟩ := (coefficientNormInProof_2 g).1 σ h
  replace j2Impl : _ = _ := j2Impl
  have e := congrArg matrixInProof_33 (SymplecticGroup.mem_iff'.1 δ⁻¹.2)
  rw [mulIdentity_21, mulIdentity_21, show matrixInProof_33 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ)] at e
  have a : |(matrixInProof_33 δ⁻¹.1)ᵀ i ⬝ᵥ (J (Fin g) ℝ * ofRealIdentity σ) *ᵥ (matrixInProof_33 δ⁻¹.1)ᵀ i| ≤ T := by
    change |(matrixInProof_33 δ⁻¹.1ᵀ * (J (Fin g) ℝ * ofRealIdentity σ * matrixInProof_33 δ⁻¹.1)) i i| ≤ T
    rw [show matrixInProof_33 δ⁻¹.1ᵀ * (J (Fin g) ℝ * ofRealIdentity σ * matrixInProof_33 δ⁻¹.1) = J (Fin g) ℝ * ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) by
      rw [SiegelModularVarieties.MumfordTateBounds.T.toRIdentity zmultiplesInProof δ h]
      linear_combination (norm := noncomm_ring) (e * matrixInProof_33 δ.1 - matrixInProof_33 δ⁻¹.1ᵀ * J (Fin g) ℝ * mulEqOne_13 δ) * ofRealIdentity σ * matrixInProof_33 δ⁻¹.1]
    rcases i with i | i <;> simpa [J, mul_apply, one_apply] using b _ _
  refine ⟨a, fun s k => abs_le_of_sq_le_sq ?_ ((abs_nonneg _).trans a)⟩
  have := powLeMul_8 hValuationSubringGtPowerSeries.posSemidef s (ofRealIdentity σ *ᵥ (matrixInProof_33 δ⁻¹.1)ᵀ i)
  rw [mulVec_mulVec, ← vecMul_transpose (ofRealIdentity σ), ← dotProduct_mulVec, mulVec_mulVec, SiegelModularVarieties.matrixInProof_17, neg_mul, mul_assoc, j1Impl, mul_neg_one, neg_neg,
    eq_neg_of_add_eq_zero_left j2Impl, neg_mulVec, neg_mulVec, dotProduct_neg, dotProduct_neg, neg_mul_neg] at this
  exact this.trans ((le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul k a (abs_nonneg _) ((abs_nonneg _).trans a)).trans_eq
    (sq T).symm)))
theorem submatrixNeZero_3 (σ : Pt g) (δ : SiegelModularVarieties.submoduleAddSubmonoid g) : ∃ I, psImpl σ (δ⁻¹.1.submatrix id I) ≠ 0 :=
  detNeZero_2 (L := matrixInProof_36 σ * matrixInProof_49 δ⁻¹.1) (F := matrixInProof_49 δ.1 * fromRows (1 : Pt g) (0 : Pt g)) (by
    rw [Matrix.mul_assoc, matrixEqM (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ), matrixInProof_36, fromCols_mul_fromRows]; simp)
theorem detNeEval (h : submonoidEnd_2 D l r τ B q) {m V R} (z : Zd l r m V R) (hx : x ∈ subgroupRingAut D (matrixInProof_6 l)) {P δ} (k : NormedAddCommGroupNormedSpaceAddData D τ x T P δ)
    (s : subringInProof_5 T P.1 P⁻¹.1 (homogeneousComponentEqBind D.L (comapIdentity x))) (t : 2 ≤ T) (t1 : D.n ≤ T) (t2 : m ≤ T) (t3Impl : B + q ≤ T) : ∃ Ξ : FlipCondition D.n ℂ,
      (∀ ξ, (prodIdentity_3 l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ) ↔ ∃ a, Ξ *ᵥ a = ξ) ∧ (∀ a : MatrixMvPolynomialCondition D.n ℕ, ContinuousDifferentiableCondition isIntegrallyClosedMvPolynomial (D.e2 (Ξ *ᵥ fun i => a i))) ∧
      ∀ i, ProjectiveVarietiesCondition_4 T 8 (matrixInProof_49 δ.1 * zMod_7 r (Ξᵀ i) * matrixInProof_49 δ⁻¹.1) := by
  obtain ⟨d, d0, a⟩ := continuousLinearMapProj s P.mul_inv
  replace a := (a T le_rfl t (by simpa using t1)).2
  have e : matrixInProof_49 V * (matrixInProof_49 P.1 * ((2 * d ^ 2 : ℂ) • (matrixInProof_49 P⁻¹.1 * noncommRing_2 (homogeneousComponentEqBind D.L (comapIdentity x)) * matrixInProof_49 P.1))) =
      (2 * d ^ 2 * m : ℂ) • ((1 + prodIdentity_3 l) * D.pm x * matrixInProof_49 P.1) := by
    rw [mul_smul_comm, mul_assoc, matrixEqM P.mul_inv, ← comapIdentityIdentity_5, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55 V, show SiegelModularVarieties.ThetaGaloisAction.matrixInProof_6 V = _ from z.hV, Nat.cast_smul_eq_nsmul,
      map_nsmul, map_add, map_one, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm, mul_comm (m : ℂ), mul_assoc (1 + prodIdentity_3 l)]
    rfl
  generalize (2 * d ^ 2 : ℂ) • (matrixInProof_49 P⁻¹.1 * noncommRing_2 (homogeneousComponentEqBind D.L (comapIdentity x)) * matrixInProof_49 P.1) = Y at a e
  have c := (secEqProd h).pm (m := D.mem) (m' := D.mem) x
  have l2Impl := (secEqProd h).polynomialEqMvPolynomial
  have i2Impl := mulIdentity_150 (yMemPts hx.1)
  rw [hx.2, A.Is.ofRealIdentity_8] at c
  refine ⟨(2 * m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y)), fun ξ => ⟨fun ⟨f1, f2⟩ => ⟨(2 * m * (2 * d ^ 2 * m) * 2 : ℂ)⁻¹ • matrixInProof_49 P⁻¹.1 *ᵥ ξ, ?_⟩, ?_⟩,
    fun a' => ?_, fun i => ?_⟩
  · rw [e, smul_smul, smul_mulVec, mulVec_smul, mulVec_mulVec, mul_assoc _ (matrixInProof_49 P.1), ← map_mul, P.mul_inv, map_one, mul_one,
      ← mulVec_mulVec, f2, add_mulVec, one_mulVec, f1, ← two_smul ℂ, smul_comm, smul_smul _ (2 : ℂ), inv_smul_smul₀]
    simp [d0.ne', z.m0.ne']
  · rintro ⟨a, rfl⟩
    rw [e, smul_smul, mulVec_mulVec, mulVec_mulVec, mul_smul_comm, mul_smul_comm]
    constructor <;> congr 2
    · linear_combination (norm := noncomm_ring) l2Impl * D.pm x * matrixInProof_49 P.1
    · linear_combination (norm := noncomm_ring) (i2Impl + c * prodIdentity_3 l * D.pm x + prodIdentity_3 l * D.pm x * l2Impl * D.pm x + prodIdentity_3 l * i2Impl) * matrixInProof_49 P.1
  · have y1Impl : ContinuousDifferentiableCondition isIntegrallyClosedMvPolynomial (ad D.L ℂ (((m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y))) *ᵥ fun i => a' i)) := fun i j => by
      rw [ad, Matrix.sum_apply]
      refine sum_mem fun k _ => mul_mem ?_ (intCast_mem _ _)
      rw [mulVec, dotProduct]
      exact sum_mem fun s _ => mul_mem (mul_mem (natCast_mem _ m) ((matrixInProof_284 isIntegrallyClosedMvPolynomial V).mul ((matrixInProof_284 _ P.1).mul
        fun i j => (a i j).1) k s)) (natCast_mem _ _)
    rw [mul_smul, smul_mulVec, Dt.e2, matrixMapSmulEq]
    generalize ad D.L ℂ _ = X at y1Impl
    rw [show 1 + (2 : ℂ) • X + (2 : ℂ)⁻¹ • ((2 : ℂ) • X) ^ 2 = matrixInProof_49 1 + (X + X) + (X * X + X * X) by rw [map_one]; ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)]
    exact fun i j => add_mem (add_mem (matrixInProof_284 _ 1 i j) (add_mem (y1Impl i j) (y1Impl i j))) (add_mem (y1Impl.mul y1Impl i j) (y1Impl.mul y1Impl i j))
  · have y2 : matrixInProof_49 δ.1 * zMod_7 r (((2 * m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y)))ᵀ i) * matrixInProof_49 δ⁻¹.1 =
        ∑ j, (2 * Y j i) • matrixInProof_49 (δ.1 * algebraMapEqSingle R (V *ᵥ P.1ᵀ j) * δ⁻¹.1) := by
      rw [show ((2 * m : ℂ) • (matrixInProof_49 V * (matrixInProof_49 P.1 * Y)))ᵀ i = ∑ j, (2 * Y j i) • comapIdentity ((m : ℝ) • cardIdentity_2 (V *ᵥ P.1ᵀ j)) from funext fun s => by
        rw [← mul_assoc, ← map_mul, transpose_apply, Matrix.smul_apply, mul_apply, Finset.smul_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by
          rw [SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_70, show (V * P.1) s j = (V *ᵥ P.1ᵀ j) s from rfl]
          simp only [comapIdentity, cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring,
        map_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, ← matrixEqZMod_3, map_smul, ← z.hR, map_mul, map_mul, mul_smul_comm, smul_mul_assoc, ← SiegelModularVarieties.ThetaGaloisAction.matrixIdentity_55 (algebraMapEqSingle _ _)]; rfl
    intro u v
    rw [y2, Matrix.sum_apply]
    refine hupImpl t (scaleRootsIffEval t (by simpa using t1) fun j =>
      houseBound_3 t (houseBound_3 t (hupImpl t (hint (k := 1) 2 (by simpa using t))) (a j i)) (hint _ (powBoundInProof_85 t ?_)))
    obtain ⟨f1, f2⟩ := z.aevalEqU h hx (P.1ᵀ j)
    obtain ⟨f3Impl, f4⟩ := z.dNotMemAdjoin h hx f1
    have := k.hA _ f3Impl u v
    have n0 := submoduleCardGtLe hx.1 (cardIdentity_2 (P.1ᵀ j))
    have n1 := submoduleCardGtLe hx.1 (cardIdentity_2 (V *ᵥ P.1ᵀ j))
    rw [← mulIdentity_21, ← mulIdentity_21] at this
    refine this.trans (le_trans ?_ (idealBound t (k := 9) (by omega)))
    calc _ ≤ T * (T * (T ^ 2 * (T ^ 2 * (T ^ 2 * T)))) := by
          gcongr
          refine f4.trans ?_
          gcongr
          refine f2.trans ?_
          gcongr
          exacts [by nlinarith, k.hP j]
      _ = _ := by ring

theorem inlIdentity_10 (k : ModelClosedConditionCondition) (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) : CoreConditionArithmeticAction_3 := fun nu morSubalgebraEndGt mvPolynomialInProof_15 polynomialMvPolynomial topEquivFin sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := mvPolynomialEqAeval_2 fractionRingAlgebraMap nu morSubalgebraEndGt mvPolynomialInProof_15 sp n g q
  obtain ⟨c₂, st⟩ := commuteRefl polynomialMvPolynomial topEquivFin n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, e3Impl⟩ : ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c :=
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
    PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono (b3Impl i j) (by rwa [pow_one, pow_one])⟩⟩ t (expLeNorm _ (by omega)) t2 t3Impl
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
      exact ⟨zeroLeInr _ u1 ofRealInv_2, zeroLeInr _ w1Impl hSuccIdentity, castAddNeNatAdd_2 (topEquivFin x hx y hy) finsuppStrictBound hNormIdentity_3⟩) fun s hs => by
      have := valueEqZero_18 (s • fun I => ∏ j, ((matrixInProof_37 (τ y) * W)ᴴ * matrixInProof_49 (J (Fin g) ℤ) * matrixInProof_49 δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← prodGt_15, Matrix.mul_assoc _ (matrixInProof_49 δ'⁻¹.1), matrixEqM (SiegelModularVarieties.MumfordTateBounds.T.mulInvRoot δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := submatrixNeZero_3 (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (idealBound (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (subInProof_38 (mvPolynomialPolynomial_3 h hy) δ k₁.hJImpl (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero subalgebraInProof_4 (pow_ne_zero _ finsuppStrictBound), ?_⟩
  rintro (S | S) <;> refine PureShimura.W.ConsInjectiveIffLinearIndependentTheory.mono ?_ fin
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

end PureShimura.InvariantKernel.R

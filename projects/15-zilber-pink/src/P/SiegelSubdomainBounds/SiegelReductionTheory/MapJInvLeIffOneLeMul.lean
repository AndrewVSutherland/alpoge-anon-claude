import P.InvariantKernelsAndNorms.WeightFiltrations.LieTry
import P.MumfordTateHeights.ThetaFunctions.StarTotalDegreeSmulLe
import P.MumfordTateHeights.ThetaFunctions.Count
import P.SiegelSubdomainBounds.SiegelReductionTheory.Matrix
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap
import P.SiegelSubdomainBounds.SiegelReductionTheory.MvPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.R
open Matrix Complex PureShimura.L
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 matrixInProof_37 toR derivationInProof matrixInProof_33 SubringIsHomogeneousOneData grpOver coefficientNormInProof_2 zmultiplesInProof)
open SiegelModularVarieties.ThetaGaloisAction (matrixInProof_12)
open W (PowLePowRightOneLeTwoCondition CardCondition subgroupRingAut matrixInProof_6 aevalIff_2 SecNilIsNilpotentSecData IsStarProjectionCondition DenMatrixCondition)
open AutomorphicForms (cardEqT kroneckerMapEqTrace adjoinEqA)
open SiegelModularVarieties.MumfordTateBounds.T (mulIdentity_21 mulEqOne_13 toRDerivation up)
open PureShimura.InvariantKernel.T (starRingEndEqPadicAlgCl clear)
variable {D : Dt} {g B : ℕ} {q : ℚ} {l : FlipCondition D.n ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y v : MatrixMvPolynomialCondition D.n ℝ} {T : ℝ}

theorem valuationIdentity_2 {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ c, P m c) (n : ℕ) : ∃ c₀, ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c hc using h
  exact ⟨(Finset.range (n + 1)).sup c, fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩⟩
theorem mulLePow_12 (t : 2 ≤ T) {a b : ℝ} {i j : ℕ} (h : a ≤ T ^ i) (h' : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) :=
  (mul_le_mul h h' z (by positivity)).trans_eq (pow_add _ _ _).symm
theorem powBoundInProof_239 (t : 2 ≤ T) (C : ℕ) : (C : ℝ) ≤ T ^ C := by simpa using starRingEndEqPadicAlgCl C 0 t
theorem powBoundInProof_85 {a : ℝ} {i : ℕ} (t : 2 ≤ T) (h : a ^ 2 ≤ T ^ (i + i)) : |a| ≤ T ^ i :=
  abs_le_of_sq_le_sq (by rwa [sq (T ^ i), ← pow_add]) (by positivity)
def dNotMemAdjoin (J A : matrixSymplecticGroup g ℝ) : ℝ := (J * A * J * A).trace
theorem matrixIdentity_117 {σ : Pt g} (h : σ ∈ pNeEval g) {A : matrixSymplecticGroup g ℤ} (s : SubringIsHomogeneousOneData (matrixInProof_33 A)) (c : ofRealIdentity σ * matrixInProof_33 A = matrixInProof_33 A * ofRealIdentity σ) :
    dNotMemAdjoin (ofRealIdentity σ) (matrixInProof_33 A) = (traceLeMul A : ℤ) := by
  have j := ((coefficientNormInProof_2 g).1 σ h).1
  replace s : _ = _ := s
  rw [traceLeMul, Int.cast_neg, ← Rat.cast_intCast, ← SiegelModularVarieties.MumfordTateBounds.T.derivationEqTrace, ← SiegelModularVarieties.MumfordTateBounds.T.toREqTrace, toRDerivation, mulIdentity_21, mulIdentity_21, mulIdentity_21, dNotMemAdjoin,
    ← trace_neg, show matrixInProof_33 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show matrixInProof_33 Aᵀ = (matrixInProof_33 A)ᵀ from rfl]
  exact congrArg trace (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (c * ofRealIdentity σ + matrixInProof_33 A * j + J (Fin g) ℝ * s - J_squared (Fin g) ℝ * matrixInProof_33 A) * matrixInProof_33 A)
theorem matrixIff_12 {A : matrixSymplecticGroup g ℤ} : SubringIsHomogeneousOneData (matrixInProof_33 A) ↔ SubringIsHomogeneousOneData A := by
  rw [SubringIsHomogeneousOneData, SubringIsHomogeneousOneData, ← show matrixInProof_33 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show (matrixInProof_33 A)ᵀ = matrixInProof_33 Aᵀ from rfl,
    ← mulIdentity_21, ← mulIdentity_21, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [matrixInProof_33, Matrix.add_apply, map_apply, Matrix.zero_apply, ← Int.cast_add, Int.cast_eq_zero]
theorem totalDegreeEqZero (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (g : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ σ ∈ pNeEval g, ∀ (𝒜 : Set (matrixSymplecticGroup g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, SubringIsHomogeneousOneData (matrixInProof_33 A) ∧ dNotMemAdjoin (ofRealIdentity σ) (matrixInProof_33 A) ≤ ν) → ofRealIdentity σ ∈ Submodule.span ℝ (matrixInProof_33 '' 𝒜) → ∃ δ : SiegelModularVarieties.submoduleAddSubmonoid g,
      (∀ i j, |ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, SubringIsHomogeneousOneData A → ∀ i j, (matrixInProof_33 δ.1 * A * matrixInProof_33 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * dNotMemAdjoin (ofRealIdentity σ) A := by
  obtain ⟨c, hc, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap g
  obtain ⟨a, ha, H⟩ := SiegelModularVarieties.mvPolynomialInProof_101 g c hc
  obtain ⟨b, hb, H'⟩ := SiegelModularVarieties.matrixInProof_150 (idealMvPowerSeries_2 g) a ha
  have m0 := lt_min ha hb
  obtain ⟨R, R1Impl, R2Impl, SubmoduleEvalCondition, MatrixMvPolynomialCondition_3⟩ : ∃ R : ℕ, 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    obtain ⟨R, hR⟩ := exists_nat_ge (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨R, by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν hNeInProof_2 h hs => ?_⟩
  obtain ⟨δ, r⟩ := fractionRingAlgebraMap σ hσ
  have e := SiegelModularVarieties.MumfordTateBounds.T.toRIdentity zmultiplesInProof δ hσ
  obtain ⟨χ, x1, x2Impl⟩ : ∃ χ : idealMvPowerSeries_2 g → ℝ, (∀ i, χ (.inl i) = ((SiegelModularVarieties.arithmeticActionImpl δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (SiegelModularVarieties.arithmeticActionImpl δ.1 σ i i).im) ∧
    SiegelModularVarieties.submoduleInProof_3 a (SiegelModularVarieties.matrixInProof_17 (SiegelModularVarieties.arithmeticActionImpl δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((SiegelModularVarieties.kroneckerMapInProof _ _ _ _ _ m0 ((SiegelModularVarieties.kroneckerMapInProof _ Unit _ _ _ ha x2Impl).1 _ m0 (min_le_left _ _))).2 _ _
    ((SiegelModularVarieties.kroneckerMapInProof _ Unit _ _ _ hb (H' _ _ x2Impl).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, SubringIsHomogeneousOneData A → ∀ i j, χ i * (χ j)⁻¹ * (matrixInProof_33 δ.1 * A * matrixInProof_33 δ⁻¹.1) i j ^ 2 ≤ R * dNotMemAdjoin (ofRealIdentity σ) A := fun A s i j => by
    have n : dNotMemAdjoin (ofRealIdentity σ) A = dNotMemAdjoin (ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 σ)) (matrixInProof_33 δ.1 * A * matrixInProof_33 δ⁻¹.1) := by
      rw [dNotMemAdjoin, dNotMemAdjoin, e, ← mul_assoc, trace_mul_comm _ (matrixInProof_33 δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (matrixInProof_33 δ⁻¹.1) (matrixInProof_33 δ.1), mulEqOne_13, one_mul]
    have s' := SiegelModularVarieties.MumfordTateBounds.T.conjIdentity_2 δ s
    generalize matrixInProof_33 δ.1 * A * matrixInProof_33 δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = dNotMemAdjoin (ofRealIdentity σ) A by
      rw [n, dNotMemAdjoin, ← SiegelModularVarieties.MumfordTateBounds.T.countableLeIntermediateField coefficientNormInProof_2 r.1 s', ← SiegelModularVarieties.MumfordTateBounds.T.mulIdentity_130, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) MatrixMvPolynomialCondition_3).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have hMulEqOneLeMulOfOneLeOfOneLe_11 : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le R1Impl hNeInProof_2
  have y1Impl : ∀ i, (SiegelModularVarieties.arithmeticActionImpl δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (matrixInProof_33 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (matrixInProof_33 δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (matrixInProof_33 δ.1 * matrixInProof_33 A * matrixInProof_33 δ⁻¹.1) _ _ = 0
    rw [← mulIdentity_21, ← mulIdentity_21, matrixInProof_33, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have z1Impl : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left z1Impl (mul_self_nonneg (SiegelModularVarieties.arithmeticActionImpl δ.1 σ i i).im)]
  have y2 : ∀ i, ((SiegelModularVarieties.arithmeticActionImpl δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 R2Impl).trans (le_mul_of_one_le_right R.cast_nonneg hNeInProof_2))
  have hRLeY : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, y1Impl i⟩, by rw [(x1 i).2]; exact ⟨y1Impl i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |SiegelModularVarieties.aevalEqZero_2 ((SiegelModularVarieties.arithmeticActionImpl δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) R2Impl).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (y1Impl i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have n2Impl := (le_mul_of_one_le_left (abs_nonneg _) SubmoduleEvalCondition).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 σ) + SiegelModularVarieties.aevalEqZero_2 ((SiegelModularVarieties.arithmeticActionImpl δ.1 σ).map im)) i j) (SiegelModularVarieties.aevalEqZero_2 ((SiegelModularVarieties.arithmeticActionImpl δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hMulEqOneLeMulOfOneLeOfOneLe_11 R.cast_nonneg, mul_le_mul_of_nonneg_right R1Impl (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := x2Impl.2.1 i
    have p2 := x2Impl.2.1 j
    have k1Impl := k A s i j
    have := mul_le_mul (mul_le_mul (hRLeY i).2 (hRLeY j).1 p2.le (by positivity)) k1Impl (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((matrixInProof_33 δ.1 * A * matrixInProof_33 δ⁻¹.1) i j)]

theorem cardIdentityCast {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (v : MatrixMvPolynomialCondition b ℤ) : cardIdentity_2 (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ cardIdentity_2 v :=
  funext fun i => by simp [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, mulVec, dotProduct]
theorem cardIdentityIdentity_3 (a b : MatrixMvPolynomialCondition D.n ℤ) : cardIdentity_2 a ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ cardIdentity_2 b = (a ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ b : ℤ) := by
  simp [cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, mulVec, dotProduct, isKillingDistinct]
theorem cardIdentityIdentity (a : MatrixMvPolynomialCondition D.n ℤ) : ad D.L ℝ (cardIdentity_2 a) = matrixInProof_33 (ad D.L ℤ a) := by
  ext i j; simp [ad, cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, matrixInProof_33, Matrix.sum_apply, -zsmul_eq_mul]
theorem submoduleCardGtLe (h : y ∈ D.X) (v : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ instValuationSubringMax D y v := (matrixPosDef (yMemPts h)).posSemidef.dotProduct_mulVec_nonneg v
theorem vEqZero_12 (h : y ∈ D.X) (e : instValuationSubringMax D y v = 0) : v = 0 := by_contra fun z => ((matrixPosDef (yMemPts h)).dotProduct_mulVec_pos z).ne' e
theorem negMulVecMulVecMulVecEq (e : ad D.L ℝ y *ᵥ v = 0) : D.summableGtExp y *ᵥ v = -(isKillingDistinct D.L ℝ *ᵥ v) := by
  rw [Dt.summableGtExp, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero]
theorem traceIdentityMulVecNegEq (e : ad D.L ℝ y *ᵥ v = 0) : instValuationSubringMax D y v = -(v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v) := by rw [instValuationSubringMax, negMulVecMulVecMulVecEq e, dotProduct_neg]
theorem powIdentity_539 (c : ℝ) : instValuationSubringMax D y (c • v) = c ^ 2 * instValuationSubringMax D y v := by
  simp only [instValuationSubringMax, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
theorem addBound_552 (h : y ∈ D.X) (u v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D y (u + v) ≤ 2 * instValuationSubringMax D y u + 2 * instValuationSubringMax D y v := by
  have := submoduleCardGtLe h (u - v)
  simp only [instValuationSubringMax, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at this ⊢
  linarith
theorem vEqCardIdentity (P : memPts D.n) (v : MatrixMvPolynomialCondition D.n ℝ) : ∃ c : MatrixMvPolynomialCondition D.n ℝ, v = ∑ i, c i • cardIdentity_2 (P.1ᵀ i) := ⟨idealIdentity ℝ P⁻¹ *ᵥ v, by
  conv_lhs => rw [← one_mulVec v, ← (idealIdentityIdentity P).1, ← mulVec_mulVec]
  exact funext fun j => by simp [mulVec, dotProduct, cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, mul_comm]⟩
def algebraMapEqSingle (R : Fin D.n → matrixSymplecticGroup g ℤ) (v : MatrixMvPolynomialCondition D.n ℤ) : matrixSymplecticGroup g ℤ := ∑ k, v k • R k
variable (l r) in
structure Zd (m : ℕ) (V : FlipCondition D.n ℤ) (R : Fin D.n → matrixSymplecticGroup g ℤ) : Prop where
  m0 : 0 < m
  hV : matrixInProof_33 V = (m : ℝ) • (1 + matrixInProof_6 l)
  hR : ∀ v, matrixInProof_33 (algebraMapEqSingle R v) = (m : ℝ) • continuousLinearMapProj_2 r (cardIdentity_2 v)
variable (D τ) in
structure NormedAddCommGroupNormedSpaceAddData (y : MatrixMvPolynomialCondition D.n ℝ) (T : ℝ) (P : memPts D.n) (δ : SiegelModularVarieties.submoduleAddSubmonoid g) : Prop where
  hP : ∀ i, instValuationSubringMax D y (cardIdentity_2 (P.1ᵀ i)) ≤ T
  hJImpl : ∀ i j, |ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl δ.1 (τ y)) i j| ≤ T
  hA : ∀ A, SubringIsHomogeneousOneData A → ∀ i j, (matrixInProof_33 δ.1 * A * matrixInProof_33 δ⁻¹.1) i j ^ 2 ≤ T * dNotMemAdjoin (ofRealIdentity (τ y)) A

variable (h : submonoidEnd_2 D l r τ B q) {m : ℕ} {V : FlipCondition D.n ℤ} {R : Fin D.n → matrixSymplecticGroup g ℤ}
include h
theorem cardIdentityEqZero : ∃ m V R, Zd l r m V R ∧ m ≤ B ^ (D.n + 1) := by
  obtain ⟨-, -, ⟨a, a0, a1, a2⟩, k, -⟩ := h.inv
  choose b b0Impl b1Impl b2Impl using k
  obtain ⟨L, hL⟩ := clear fun i j => (a2 i j).trans (dvd_mul_left a (∏ k, b k))
  choose R hR using fun k => clear fun i j => (b2Impl k i j).trans ((Finset.dvd_prod_of_mem b (Finset.mem_univ k)).mul_right a)
  refine ⟨_, (((∏ k, b k) * a : ℕ) : ℤ) • 1 + L, R, ⟨Nat.mul_pos (Finset.prod_pos fun k _ => b0Impl k) a0, ?_, fun v => ?_⟩,
    Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ B fun k _ => b1Impl k).trans_eq (congrArg _ (Finset.card_fin _))) a1⟩ <;> generalize (∏ k, b k) * a = m at *
  · ext i j
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hL i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [matrixInProof_33, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, one_apply,
      Int.cast_add, this]
    split_ifs <;> simp [matrixInProof_6, mul_add]
  · ext i j
    have := fun k => congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hR k) i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    simp [matrixInProof_33, algebraMapEqSingle, continuousLinearMapProj_2, Fintype.linearCombination_apply, Matrix.sum_apply, this, cardIdentity_2, isAdicCompleteIdeal, zeroLocusGt, toR, Finset.mul_sum, mul_left_comm,
      -zsmul_eq_mul]
theorem matrixIdentity_412 (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (v : MatrixMvPolynomialCondition D.n ℝ) : instValuationSubringMax D y (matrixInProof_6 l *ᵥ v) = instValuationSubringMax D y v := by
  have := (secEqProd h).instValuationSubringMax (m := D.mem) (m' := D.mem) y v
  rwa [hy.2] at this
theorem valuationSubringGtMax (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (b : matrixInProof_6 l *ᵥ v = v) (e : ad D.L ℝ y *ᵥ v = 0) : ofRealIdentity (τ y) * continuousLinearMapProj_2 r v = continuousLinearMapProj_2 r v * ofRealIdentity (τ y) :=
  sub_eq_zero.1 (by rw [mvPolynomialIdentity_40 h hy b, e, map_zero, smul_zero])
theorem addBound_459 (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (b : matrixInProof_6 l *ᵥ v = v) : dNotMemAdjoin (ofRealIdentity (τ y)) (continuousLinearMapProj_2 r v) ≤ (B + q) * instValuationSubringMax D y v := by
  obtain ⟨p, k, p1, p2, k1Impl, k2Impl, rfl⟩ : ∃ p k, matrixInProof_6 l *ᵥ p = p ∧ p ∈ D.pp y ∧ matrixInProof_6 l *ᵥ k = k ∧ ad D.L ℝ y *ᵥ k = 0 ∧ v = k + p := by
    have := closedConditionIdentity_3 h hy.2 (closedConditionIdentity_3 h hy.2 b)
    exact ⟨-(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v), v + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v, by rw [mulVec_neg, this], neg_mem ⟨_, rfl⟩,
      by rw [mulVec_add, this, b], by rw [mulVec_add, mulVecLinApplyMulVecMulVecEq (x := ad D.L ℝ y *ᵥ v) hy.1 ⟨v, rfl⟩]; exact add_neg_cancel _, by simp⟩
  have e : instValuationSubringMax D y (k + p) = instValuationSubringMax D y k + instValuationSubringMax D y p := by
    rw [traceIdentityMulVecNegEq k2Impl, matrixNegMulVecEq hy.1 p2, instValuationSubringMax, mulVec_add, negMulVecMulVecMulVecEq k2Impl, show D.summableGtExp y = -(isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) from rfl, neg_mulVec,
      ← mulVec_mulVec, (iffMulVecLinApplyMulVecNeg (yMemPts hy.1)).1 p2, mulVec_neg, neg_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, traceIdentityTraceMulCommEq p k]
    ring
  have t1 := (h.totalDegreeEqTrace y hy p p1).1 p2
  have t2 := (h.totalDegreeEqTrace y hy k k1Impl).2 k2Impl
  have a1 := (normLeSingle h hy p1 p2).1
  have a2 := valuationSubringGtMax h hy k1Impl k2Impl
  have j := ((coefficientNormInProof_2 g).1 _ (mvPolynomialPolynomial_3 h hy)).1
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  rw [castInProof_3] at t1 t2
  rw [e, map_add, dNotMemAdjoin, show ofRealIdentity (τ y) * (continuousLinearMapProj_2 r k + continuousLinearMapProj_2 r p) * ofRealIdentity (τ y) = continuousLinearMapProj_2 r p - continuousLinearMapProj_2 r k by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) a2 * ofRealIdentity (τ y) + continuousLinearMapProj_2 r k * j + ofRealIdentity (τ y) * a1 - j * continuousLinearMapProj_2 r p]
  simp only [sub_mul, mul_add, trace_sub, trace_add, trace_mul_comm (continuousLinearMapProj_2 r p) (continuousLinearMapProj_2 r k), ← sq]
  nlinarith [mul_nonneg q0.le (submoduleCardGtLe hy.1 k), mul_nonneg (B.cast_nonneg (α := ℝ)) (submoduleCardGtLe hy.1 p)]
theorem Zd.aevalEqU (z : Zd l r m V R) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) (u : MatrixMvPolynomialCondition D.n ℤ) :
    matrixInProof_6 l *ᵥ cardIdentity_2 (V *ᵥ u) = cardIdentity_2 (V *ᵥ u) ∧ instValuationSubringMax D y (cardIdentity_2 (V *ᵥ u)) ≤ m ^ 2 * (4 * instValuationSubringMax D y (cardIdentity_2 u)) := by
  rw [cardIdentityCast, show V.map _ = _ from z.hV, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, (secEqProd h).submatrixIdentity, powIdentity_539, add_comm]
  exact ⟨rfl, mul_le_mul_of_nonneg_left ((addBound_552 hy.1 _ _).trans_eq (by rw [matrixIdentity_412 h hy]; ring)) (sq_nonneg _)⟩
theorem Zd.dNotMemAdjoin (z : Zd l r m V R) (hy : y ∈ subgroupRingAut D (matrixInProof_6 l)) {u : MatrixMvPolynomialCondition D.n ℤ} (b : matrixInProof_6 l *ᵥ cardIdentity_2 u = cardIdentity_2 u) :
    SubringIsHomogeneousOneData (matrixInProof_33 (algebraMapEqSingle R u)) ∧ dNotMemAdjoin (ofRealIdentity (τ y)) (matrixInProof_33 (algebraMapEqSingle R u)) ≤ (B + q) * (m ^ 2 * instValuationSubringMax D y (cardIdentity_2 u)) := by
  have b' : matrixInProof_6 l *ᵥ (m : ℝ) • cardIdentity_2 u = (m : ℝ) • cardIdentity_2 u := by rw [mulVec_smul, b]
  rw [z.hR, ← map_smul, ← powIdentity_539]
  exact ⟨(h.lie _ _ b' b').1, addBound_459 h hy b'⟩
theorem cenImpl : ∃ Z : Set (matrixSymplecticGroup g ℤ), (∀ A ∈ Z, (∀ A' ∈ Z, A * A' = A' * A) ∧ SubringIsHomogeneousOneData (matrixInProof_33 A) ∧ traceLeMul A ≤ B ∧
    ∀ v, matrixInProof_6 l *ᵥ v = v → matrixInProof_33 A * continuousLinearMapProj_2 r v = continuousLinearMapProj_2 r v * matrixInProof_33 A) ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), (∀ A ∈ Z, ofRealIdentity (τ y) * matrixInProof_33 A = matrixInProof_33 A * ofRealIdentity (τ y)) ∧
      ∀ m V R, Zd l r m V R → ∀ U : Set (MatrixMvPolynomialCondition D.n ℤ), y ∈ Submodule.span ℝ (cardIdentity_2 '' U) →
        ofRealIdentity (τ y) ∈ Submodule.span ℝ (matrixInProof_33 '' (algebraMapEqSingle R '' U ∪ Z)) := by
  obtain ⟨ζ, Z, z1Impl, z2Impl, k⟩ := h.cenImpl
  refine ⟨Z, fun A a => ⟨(z2Impl A a).2.2.1, matrixIff_12.2 (z2Impl A a).2.1, (z2Impl A a).1, (z2Impl A a).2.2.2⟩, fun y hy => ⟨fun A a => ?_,
    fun m V R z U hU => (k y hy).2 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.mem_comap (f := continuousLinearMapProj_2 r).1 (Submodule.span_le.2 ?_ hU)))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) z1Impl)⟩⟩
  · rw [(k y hy).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (z2Impl A a).2.2.2 y hy.2, (Commute.span_left (by
      rintro _ ⟨A', a', rfl⟩
      exact (mulIdentity_21 _ _).symm.trans ((congrArg matrixInProof_33 ((z2Impl A' a').2.2.1 A a)).trans (mulIdentity_21 _ _))) ζ z1Impl).eq]
  · rintro _ ⟨u, m, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')).1 (Submodule.subset_span ⟨_, .inl ⟨u, m, rfl⟩, (z.hR u).trans (map_smul _ _ _).symm⟩)
omit h
theorem idealInProof_2 (fractionRingAlgebraMap : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (morSubalgebraEndGt : MemPtsSubMembershipCondition) : ElimInrCondition_3 fun c q D _ l r τ B => ∃ m V R, Zd l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ subgroupRingAut D (matrixInProof_6 l), SecNilIsNilpotentSecData D Z y → ∃ P δ, NormedAddCommGroupNormedSpaceAddData D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, polynomialMvPolynomial⟩ := totalDegreeEqZero fractionRingAlgebraMap g
  obtain ⟨c, morSubalgebraEndGt⟩ := morSubalgebraEndGt n
  obtain ⟨e, e1, e2, e3Impl⟩ : ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e := ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 k1Impl h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := cardIdentityEqZero h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  have SubalgebraAddBoundMatrixIdentityData : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k mvPolynomialInProof => le_self_pow₀ (by linarith) mvPolynomialInProof.ne'
  have prodEqMul : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ constantZeroImpl (by linarith) _).trans (idealBound t (by omega)))
  have q1Impl : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((powBoundInProof_239 t _).trans (idealBound t (Nat.le_succ _))))).trans ((subInProof_7 t _).trans (idealBound t e3Impl))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := idealBound t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (powBoundInProof_239 t _).trans (idealBound t (by omega)), prodEqMul.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    q1Impl.trans l1⟩, fun y hy hZImpl => ?_⟩
  obtain ⟨P, hP⟩ := (morSubalgebraEndGt D B n1 s1 k1Impl 3 Z y hZImpl).1
  replace hP : ∀ i, instValuationSubringMax D y (cardIdentity_2 (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ idealBound (hx ▸ t) e2)
  obtain ⟨Z', z1Impl, z2Impl⟩ := cenImpl h
  have logLeSubmodule : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := polynomialMvPolynomial _ (mvPolynomialPolynomial_3 h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.aevalEqU h hy (P.1ᵀ i)
        refine ⟨(z.dNotMemAdjoin h hy f1).1, (z.dNotMemAdjoin h hy f1).2.trans ?_⟩
        have := submoduleCardGtLe hy.1 (cardIdentity_2 (P.1ᵀ i))
        have := submoduleCardGtLe hy.1 (cardIdentity_2 (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(z1Impl A a).2.1, (matrixIdentity_117 (mvPolynomialPolynomial_3 h hy) (z1Impl A a).2.1 ((z2Impl y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (z1Impl A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((z2Impl y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := vEqCardIdentity P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = matrixInProof_33 V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, cardIdentityCast _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((starRingEndEqPadicAlgCl _ _ t).trans (idealBound t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (starRingEndEqPadicAlgCl _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))

end PureShimura.InvariantKernel.R

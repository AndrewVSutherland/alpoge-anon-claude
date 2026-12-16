import P.PureShimuraVarieties.SymplecticEmbeddings.OfVectorSpaceToSubmodule
import P.PureShimuraVarieties.SymplecticEmbeddings.SymplecticGroupSymplecticGroup
import P.PureShimuraVarieties.SymplecticEmbeddings.CastRingHomIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix SiegelModularVarieties SiegelModularVarieties.ThetaGaloisAction
open scoped Kronecker
variable {g : ℕ}
section
variable {R : Type} [CommRing R] {x y : matrixSymplecticGroup g R}
def ringHomEqSupport (x : matrixSymplecticGroup g R) : matrixSymplecticGroup g R := -J (Fin g) R * xᵀ * J (Fin g) R
theorem matrixInProof_181 (x : matrixSymplecticGroup g R) : xᵀ * J (Fin g) R = J (Fin g) R * ringHomEqSupport x := by
  rw [ringHomEqSupport, ← mul_assoc, ← mul_assoc, mul_neg, J_squared, neg_neg, one_mul]
theorem adjoinEqPow (h : xᵀ * J (Fin g) R = J (Fin g) R * y) : ringHomEqSupport x = y := by
  rw [ringHomEqSupport, mul_assoc, h, ← mul_assoc, neg_mul, J_squared, neg_neg, one_mul]
theorem totalDegreeLeC (x y : matrixSymplecticGroup g R) : ringHomEqSupport (x * y) = ringHomEqSupport y * ringHomEqSupport x :=
  adjoinEqPow (by rw [transpose_mul, mul_assoc, matrixInProof_181, ← mul_assoc, matrixInProof_181, mul_assoc])
theorem singleEqDiagonal_2 : ringHomEqSupport (1 : matrixSymplecticGroup g R) = 1 := adjoinEqPow (by simp)
theorem conjTransposeNegMulNegEq (x : matrixSymplecticGroup g R) : ringHomEqSupport (-x) = -ringHomEqSupport x := by simp [ringHomEqSupport]
theorem mIdentity_11 (x : matrixSymplecticGroup g R) : ringHomEqSupport (ringHomEqSupport x) = x := adjoinEqPow (by
  simpa [J_transpose] using (congrArg transpose (matrixInProof_181 x)).symm)
theorem iffMulNegEqNegOfAddEqZeroLeft : SubringIsHomogeneousOneData x ↔ ringHomEqSupport x = -x :=
  ⟨fun h => adjoinEqPow (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h), fun h => by rw [SubringIsHomogeneousOneData, matrixInProof_181, h, mul_neg, neg_add_cancel]⟩
theorem diagonalIff {Γ : Subring R} (h : x ∈ Γ.matrix) : ringHomEqSupport x ∈ Γ.matrix := by
  have : J (Fin g) R ∈ Γ.matrix := by
    rw [← Matrix.map_J _ (Int.castRingHom R)]; exact fun i j => intCast_mem Γ _
  exact mul_mem (mul_mem (neg_mem this) fun i j => h j i) this
theorem mulIdentity_222 {a a' b b' : matrixSymplecticGroup g R} (h : x * a = b * x) (p : ringHomEqSupport a = a') (q : ringHomEqSupport b = b') : ringHomEqSupport x * b' = a' * ringHomEqSupport x := by
  rw [← p, ← q, ← totalDegreeLeC, ← h, totalDegreeLeC]
end
theorem matrixIdentity_181 (K : Type) [Field K] [CharZero K] (x : matrixSymplecticGroup g ℚ) : matrixInProof_10 K (ringHomEqSupport x) = ringHomEqSupport (matrixInProof_10 K x) := by
  rw [ringHomEqSupport, ringHomEqSupport, map_mul, map_mul, map_neg, ← Matrix.map_J _ (Rat.castHom K)]; rfl
theorem matrixIdentity_244 (l1 : coefficientNormImpl) {τ₁ τ₂ : Pt g} (h₁ : τ₁ ∈ pNeEval g) (h₂ : τ₂ ∈ pNeEval g) {ψ : matrixSymplecticGroup g ℝ} (h : ψ * ofRealIdentity τ₁ = ofRealIdentity τ₂ * ψ) :
    ψᵀ * matrixInProof_17 τ₂ = matrixInProof_17 τ₁ * ringHomEqSupport ψ := by
  have := mulIdentity_222 h (iffMulNegEqNegOfAddEqZeroLeft.1 ((l1 g).1 _ h₁).2.1) (iffMulNegEqNegOfAddEqZeroLeft.1 ((l1 g).1 _ h₂).2.1)
  rw [matrixInProof_17, matrixInProof_17, ← mul_neg, ← mul_neg, ← mul_assoc, matrixInProof_181, mul_assoc, this, mul_assoc]
def DetToRCondition (δ : ℕ) (τ₁ τ₂ : Pt g) : Prop := ∃ 𝔞 : Submodule ℚ (matrixSymplecticGroup g ℚ), (∃ φ ∈ 𝔞, IsUnit φ) ∧
  (∀ φ ∈ 𝔞, matrixInProof_10 ℝ φ * ofRealIdentity τ₁ = ofRealIdentity τ₂ * matrixInProof_10 ℝ φ) ∧ ∀ T, EvalElimCondition T → ∃ φ ∈ 𝔞, EvalElimCondition ((δ : ℚ) • φ) ∧ ∀ ψ ∈ 𝔞, (ringHomEqSupport ψ * φ).trace = (ringHomEqSupport ψ * T).trace
theorem DetToRCondition.arithmeticActionImpl (l2Impl : TendstoFilterCondition) {δ : ℕ} {τ₁ τ₂ : Pt g} (h₁ : τ₁ ∈ pNeEval g) (h₂ : τ₂ ∈ pNeEval g) (h : DetToRCondition δ τ₁ τ₂) (γ₁ γ₂ : submoduleAddSubmonoid g) :
    DetToRCondition δ (SiegelModularVarieties.arithmeticActionImpl γ₁.1 τ₁) (SiegelModularVarieties.arithmeticActionImpl γ₂.1 τ₂) := by
  obtain ⟨𝔞, ⟨φ, a, u⟩, b, c⟩ := h
  have k : ∀ γ : submoduleAddSubmonoid g, ∃ x : matrixSymplecticGroup g ℚ, EvalElimCondition x ∧ EvalElimCondition (ringHomEqSupport x) ∧ ringHomEqSupport x * x = 1 ∧ ∀ τ ∈ pNeEval g, matrixInProof_10 ℝ x * ofRealIdentity τ = ofRealIdentity (SiegelModularVarieties.arithmeticActionImpl γ.1 τ) * matrixInProof_10 ℝ x :=
    fun γ => ⟨derivationInProof γ.1, matrixAddMem _, diagonalIff (Γ := (Int.castRingHom ℚ).range) (matrixAddMem _), by
      rw [ringHomEqSupport, mul_assoc, mul_assoc, ← mul_assoc _ᵀ, SymplecticGroup.mem_iff'.1 ((l2Impl g).2.1 γ).1, neg_mul, J_squared, neg_neg],
      fun τ m => by rw [(l2Impl g).1]; exact (toRIdentity l2Impl ((l2Impl g).2.1 γ).1 m).2⟩
  obtain ⟨x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := k γ₁
  obtain ⟨y, y1Impl, y2, hRLeY, maxInProof⟩ := k γ₂
  have valuePos_6 := mul_eq_one_comm.1 powBoundInProof_2
  refine ⟨𝔞.map (LinearMap.mulLeft ℚ y ∘ₗ LinearMap.mulRight ℚ (ringHomEqSupport x)), ⟨_, ⟨φ, a, rfl⟩, (IsUnit.of_mul_eq_one_right _ hRLeY).mul
    (u.mul (.of_mul_eq_one _ powBoundInProof_2))⟩, ?_, fun T z => ?_⟩
  · rintro _ ⟨φ, a, rfl⟩
    refine ((IsUnit.of_mul_eq_one_right _ powBoundInProof_2).map (matrixInProof_10 ℝ)).mul_right_cancel ?_
    change matrixInProof_10 ℝ (y * (φ * ringHomEqSupport x)) * _ * _ = _ * matrixInProof_10 ℝ (y * (φ * ringHomEqSupport x)) * _
    rw [mul_assoc, ← powBoundInProof_8 _ h₁, ← mul_assoc, mul_assoc (ofRealIdentity _), ← map_mul, mul_assoc y, mul_assoc φ, powBoundInProof_2, mul_one, map_mul, mul_assoc,
      b φ a, ← mul_assoc, maxInProof _ h₂, mul_assoc]
  · obtain ⟨φ, a, d, e⟩ := c _ (y2.mul (z.mul x1))
    refine ⟨_, ⟨φ, a, rfl⟩, by simpa using y1Impl.mul (d.mul x2Impl), ?_⟩
    rintro _ ⟨ψ, m, rfl⟩
    change (ringHomEqSupport (y * (ψ * ringHomEqSupport x)) * (y * (φ * ringHomEqSupport x))).trace = (ringHomEqSupport (y * (ψ * ringHomEqSupport x)) * T).trace
    simp only [totalDegreeLeC, mIdentity_11, mul_assoc, ← mul_assoc (ringHomEqSupport y) y, hRLeY, one_mul]
    rw [trace_mul_comm x, trace_mul_comm x]
    simp only [mul_assoc, powBoundInProof_2, mul_one, e ψ m]
theorem countImpl (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) (red : SiegelModularVarieties.SubmoduleIsHomogeneousCondition) (s1 : matrixInProof_59) (s3Impl : NumberFieldIndepConditionCondition) (s4Impl : mvPolynomialInProof_18) (cardGt : NumberFieldFinrankCondition_7) (g : ℕ) : ∃ c : ℕ, ∀ δ, 0 < δ →
    ∀ τ₁ ∈ pNeEval g, ∃ F : Finset (Pt g), F.card ≤ (δ + 2) ^ c ∧ ∀ τ₂ ∈ pNeEval g, DetToRCondition δ τ₁ τ₂ → ∃ γ : submoduleAddSubmonoid g, SiegelModularVarieties.arithmeticActionImpl γ.1 τ₂ ∈ F := by
  obtain ⟨c₀, c0, red⟩ := red g
  obtain ⟨c₁, c1, s4Impl⟩ := s4Impl g c₀ c0
  obtain ⟨c₂, c2, s1⟩ := s1 (idealMvPowerSeries_2 g) c₁ c1
  have c3Impl := lt_min c1 c2
  obtain ⟨C, mulBoundInProof⟩ := PureShimura.R.mulBoundInProof cardGt (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (pow_pos c3Impl 2)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨c, hc⟩ := isPullbackSpec (((2 * (Polynomial.C A * (Polynomial.X * (Polynomial.X * Polynomial.C (Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g))) + 1)) + 1) ^
    Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) ^ Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : submonoidEnd_2 _ fun τ => MatrixIsSymmHermiteHermiteData c₀ τ ∧ DetToRCondition δ (SiegelModularVarieties.arithmeticActionImpl γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.arithmeticActionImpl l2Impl h₁ h₂ _ _⟩⟩
  generalize SiegelModularVarieties.arithmeticActionImpl γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + 1) = X
  have : ∀ τ, MatrixIsSymmHermiteHermiteData c₀ τ ∧ DetToRCondition δ τ₁ τ → ∃ M : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, matrixInProof_33 M *ᵥ w = morGt T → T * ofRealIdentity τ₁ = ofRealIdentity τ * T) ∧ ∃ φ w, IsUnit φ ∧ matrixInProof_33 M *ᵥ w = morGt φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 e3Impl using fun q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => e (idealEqTop (single q.1 q.2 1)) (matrixAddMem _)
    choose Z hZImpl using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) ℝ, P = Matrix.of fun p q => morGt (matrixInProof_10 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : matrixInProof_33 (Matrix.of fun p q : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [matrixInProof_33, idealEqTop, hP, morGt] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hZImpl q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((s3Impl _ (idealMvPowerSeries_2 g) _ _ _ c3Impl ((s3Impl _ (idealMvPowerSeries_2 g) _ _ _ c1 (s4Impl τ r).1).1 _ c3Impl (min_le_left _ _))).2 _ _
      ((s3Impl _ (idealMvPowerSeries_2 g) _ _ _ c2 (s1 _ _ (s4Impl τ₁ r₁).1).2).1 _ c3Impl (min_le_right _ _))).1
    have morMvPolynomialGt := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, morGt (matrixInProof_10 ℝ ψ) ᵥ* (matrixInProof_17 τ ⊗ₖ (matrixInProof_17 τ₁)⁻¹ * P) = morGt (matrixInProof_10 ℝ ψ) ᵥ* (matrixInProof_17 τ ⊗ₖ (matrixInProof_17 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := morGtEqTrace p1 (matrixIdentity_244 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (matrixInProof_10 ℝ (φ q))).trans ?_
      rw [← matrixIdentity_181, ← map_mul, matrixEqTrace_3, e3Impl q ψ m, ← matrixEqTrace_3, map_mul, matrixIdentity_181, ← this,
        show morGt (matrixInProof_10 ℝ (idealEqTop (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [morGt, idealEqTop]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [morGt, idealEqTop, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize matrixInProof_17 τ ⊗ₖ (matrixInProof_17 τ₁)⁻¹ = G at w morMvPolynomialGt k
    have s : Gᵀ = G := morMvPolynomialGt.1
    have k1Impl : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have k2Impl : Pᵀ * G = G * P := by
      have := congrArg transpose k1Impl
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, k1Impl, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, j1Impl, j2Impl⟩ := PureShimura.R.cardEqK (morMvPolynomialGt.isUnit.mul_left_cancel (by rw [← mul_assoc, ← k2Impl, mul_assoc, k1Impl]) : P * P = P)
    have k3 : P * P = P := morMvPolynomialGt.isUnit.mul_left_cancel (by rw [← mul_assoc, ← k2Impl, mul_assoc, k1Impl])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • morGt (matrixInProof_10 ℝ φ₀), u.map (matrixInProof_10 ℝ), ?_⟩
    · have := mulBoundInProof G _ 1 1 _ (δ * (δ * Fintype.card (idealMvPowerSeries_2 g × idealMvPowerSeries_2 g)) + 1) (one_mul 1) (by simpa [matrixInProof_33] using w) morMvPolynomialGt.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, k2Impl, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, k3, trace_smul, trace_smul, j2Impl, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • matrixInProof_10 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, morGt, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← k2Impl, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit morMvPolynomialGt.isUnit this
  choose! f f1 f2 f3Impl using this
  refine injectiveInProof_29 (submonoidEndCard fun _ => submonoidEndCard fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := f3Impl τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))

end PureShimura.SymplecticEmbeddings

import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.PureShimuraVarieties.HermitianSymmetricDomains.PolynomialIdentityEqIdeal
import P.SiegelSubdomainBounds.SiegelReductionTheory.KroneckerMap

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura PureShimura.Dt PureShimura.L PureShimura.R Matrix
open SiegelModularVarieties (matrixInProof_33 submoduleInProof_3)
open scoped Kronecker

theorem submoduleInProof_656 {κ : Type} [Fintype κ] {c c' : ℝ} {Q : Matrix κ κ ℝ} {χ : κ → ℝ} (h : submoduleInProof_3 c Q χ) (l : c' ≤ c) : submoduleInProof_3 c' Q χ := by
  obtain ⟨s, p, b, m⟩ := h
  refine ⟨s, p, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (b i j), fun v => le_trans ?_ (m v)⟩
  exact mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (p i).le (sq_nonneg _))

theorem mulBoundMatrix (mulBoundInProof : aevalIdentityEqArithmeticAction) {κ : Type} [Fintype κ] [DecidableEq κ] {R : ℕ} (B : ContainsSpecialLinearImpl R) (c : Fintype.card κ ≤ R) (Q : Matrix κ κ ℝ)
    (Y P P' : Matrix κ κ ℤ) (χ : κ → ℝ) (ν : ℝ) (e : P * P' = 1) (w : submoduleInProof_3 (1 / R) ((matrixInProof_33 P)ᵀ * Q * matrixInProof_33 P) χ)
    (d : Q.det ≠ 0) (s : (matrixInProof_33 Y)ᵀ * Q = Q * matrixInProof_33 Y) (h0 : 0 < ν) (t : (matrixInProof_33 Y * matrixInProof_33 Y).trace ≤ ν) (i j : κ) :
    |((P' * Y * P) i j : ℝ)| ≤ A 1 R * ν :=
  mulBoundInProof κ R B c Q (matrixInProof_33 Y) (matrixInProof_33 P) (matrixInProof_33 P') (P' * Y * P) χ ν
    (by rw [← matrixIdentity_141, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one) (by rw [matrixIdentity_141, matrixIdentity_141]) w d s h0 t i j

theorem ackMonoRightIterateLe {k a a' : ℕ} (h : a ≤ a') : A k a ≤ A k a' := (ack_mono_right 6).iterate k h

theorem posDefLtOfLtOfLeMem (fromBlocksApply_6 : ContainsSpecialLinearPosDefCondition) {D : Dt} {R b : ℕ} (s : mvPowerSeries_3 D R) (l : A 1 R ≤ b) : ∀ y ∈ D.X, ∃ P, D.KillingFormToSubmoduleCondition P (1 / b) y := fun y hy => by
  obtain ⟨P, χ, w⟩ := fromBlocksApply_6 D.n R s.1 s.2.1.1 (D.summableGtExp y) (TorCondition.posDefInProof hy)
  have a0 : (0 : ℝ) < A 1 R := by exact_mod_cast (lt_of_lt_of_le (by decide) (ValInvImpTheory.powIdentity_2 (j := 1) s.1))
  exact ⟨P, hy, χ, submoduleInProof_656 w (one_div_le_one_div_of_le a0 (by exact_mod_cast l))⟩

theorem memConnectedComponentInMem_6 {D : Dt} {b₁ b : ℕ} (z : ComapIdentityCondition D b₁) (b1Impl : 1 ≤ b₁) (l : D.n * (b₁ * (1 + b₁) ^ 2) ≤ b) (b0Impl : 0 < b) :
    D.KillingFormToSubmoduleCondition 1 (1 / b) D.y₀ := by
  have hy : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩ := (z.1 _ hy)
  have yb := z.2.1
  have e : ((1 : memPts D.n).1.map (Int.cast : ℤ → ℝ)) = 1 := by simp
  have hAckBound : (0 : ℝ) < b := by exact_mod_cast b0Impl
  have lR : (D.n : ℝ) * (b₁ * (1 + b₁) ^ 2) ≤ b := by exact_mod_cast l
  have hFromBlocksApply_7 : (1 : ℝ) ≤ b₁ := by exact_mod_cast b1Impl
  have K : (b₁ : ℝ) * (1 + ‖D.y₀‖) ^ 2 ≤ b₁ * (1 + b₁) ^ 2 := by gcongr
  have K0 : (0 : ℝ) < b₁ * (1 + ‖D.y₀‖) ^ 2 := by positivity
  refine ⟨hy, fun _ => 1, ?_⟩
  rw [e, transpose_one, Matrix.one_mul, Matrix.mul_one]
  refine ⟨(TorCondition.posDefInProof hy).1, fun _ => one_pos, fun i j => ?_, fun m => ?_⟩
  · have n1 : (1 : ℝ) ≤ D.n := by exact_mod_cast Fin.pos i
    rw [one_div, inv_mul_le_iff₀ hAckBound, mul_one]
    have := z2Impl i j
    nlinarith
  · have q0 := z1Impl m
    have hs : ∑ i, (1 : ℝ) * m i ^ 2 ≤ D.n * ‖m‖ ^ 2 := by
      have : ∀ i, (1 : ℝ) * m i ^ 2 ≤ ‖m‖ ^ 2 := fun i => by
        have := norm_le_pi_norm m i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (m i), sq_abs (m i)]
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => this i).trans ?_
      simp [Finset.card_univ, nsmul_eq_mul]
    have q1Impl : 0 ≤ m ⬝ᵥ D.summableGtExp D.y₀ *ᵥ m := by nlinarith [sq_nonneg ‖m‖]
    rw [one_div, inv_mul_le_iff₀ hAckBound]
    have n0 : (0 : ℝ) ≤ D.n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left K n0, mul_le_mul_of_nonneg_left q0 n0, mul_le_mul_of_nonneg_right lR q1Impl,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0) q1Impl]


theorem detNeZero_52 {n : ℕ} (P : memPts n) : ((P.1.map (Int.cast : ℤ → ℝ))).det ≠ 0 := det_ne_zero_of_right_inverse (idealIdentityIdentity (R := ℝ) P).1

theorem containsSpecialLinearUnfoldMap (mulBoundInProof : aevalIdentityEqArithmeticAction) {D : Dt} {R b : ℕ} (s : mvPowerSeries_3 D R) (l : A 1 (2 * R) * (2 * D.n + 1) ≤ b) :
    ∀ P P' y, D.KillingFormToSubmoduleCondition P (1 / R) y → D.KillingFormToSubmoduleCondition P' (1 / R) y → subringMvPolynomial b (P⁻¹ * P') := fun P P' y ⟨hy, χ, w⟩ ⟨_, χ', w'⟩ => by
  have B2Impl : ContainsSpecialLinearImpl (2 * R) := by have := s.1; unfold ContainsSpecialLinearImpl at this ⊢; omega
  have c2 : Fintype.card (Fin D.n ⊕ Fin D.n) ≤ 2 * R := by
    rw [Fintype.card_sum, Fintype.card_fin]; have := s.2.1.1; omega
  have intermediateFieldFrame : (0 : ℝ) < R := by have := s.1; unfold ContainsSpecialLinearImpl at this; exact_mod_cast (show 0 < R by omega)
  have hc : (0 : ℝ) < 1 / R := by positivity
  have wbImpl := ((SiegelModularVarieties.kroneckerMapInProof (Fin D.n) (Fin D.n) _ _ _ hc w).2 _ _ w').2
  have hTransLeIdentity_7 := submoduleInProof_656 wbImpl (show (1 : ℝ) / ((2 * R : ℕ) : ℝ) ≤ 1 / R from one_div_le_one_div_of_le intermediateFieldFrame (by push_cast; linarith))
  set a := P.1.map (Int.cast : ℤ → ℝ)
  set a' := P'.1.map (Int.cast : ℤ → ℝ)
  set algebraicIndependentElim := P⁻¹.1.map (Int.cast : ℤ → ℝ)
  set algebraicIndependent_60 := P'⁻¹.1.map (Int.cast : ℤ → ℝ)
  set M := D.summableGtExp y
  have i1Impl : a * algebraicIndependentElim = 1 := (idealIdentityIdentity (R := ℝ) P).1
  have i2Impl : a' * algebraicIndependent_60 = 1 := (idealIdentityIdentity (R := ℝ) P').1
  have e1 : ∀ X, algebraicIndependent_60ᵀ * (a'ᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, i2Impl, transpose_one, Matrix.one_mul]
  have e2 : ∀ X, a * (algebraicIndependentElim * X) = X := fun X => by rw [← Matrix.mul_assoc, i1Impl, Matrix.one_mul]
  have e3Impl : ∀ X, algebraicIndependentElimᵀ * (aᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, ← transpose_mul, i1Impl, transpose_one, Matrix.one_mul]
  have e4 : ∀ X, a' * (algebraicIndependent_60 * X) = X := fun X => by rw [← Matrix.mul_assoc, i2Impl, Matrix.one_mul]
  have hG : (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) = algebraicIndependentElim * a' := idealIdentityIdentity_2 _ _
  have hH : (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) = algebraicIndependent_60 * a := by
    rw [show (P⁻¹ * P')⁻¹ = P'⁻¹ * P by group]; exact idealIdentityIdentity_2 _ _
  set G := (P⁻¹ * P').1.map (Int.cast : ℤ → ℝ) with differentiableAtInProof_33
  set H := (P⁻¹ * P')⁻¹.1.map (Int.cast : ℤ → ℝ) with differentiableOnBall_4
  have MvPolynomialAlgebraicIndependent_4 : G * H = 1 := (idealIdentityIdentity (R := ℝ) (P⁻¹ * P')).1
  have subgroupSubalgebra : H * G = 1 := (idealIdentityIdentity (R := ℝ) (P⁻¹ * P')).2
  let Y : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ := fromBlocks 0 (P⁻¹ * P').1 (P⁻¹ * P')⁻¹.1 0
  have algebraMapTrace : matrixInProof_33 Y = fromBlocks 0 G H 0 := by
    ext (i | i) (j | j) <;> simp [matrixInProof_33, Y, G, H]
  have t1 : matrixInProof_33 (1 : Matrix (Fin D.n ⊕ Fin D.n) (Fin D.n ⊕ Fin D.n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have ddImpl : (fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a')).det ≠ 0 := by
    rw [det_fromBlocks_zero₂₁, det_mul, det_mul, det_transpose, det_mul, det_mul, det_transpose]
    have m0 := (TorCondition.posDefInProof hy).det_pos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (detNeZero_52 P) m0) (detNeZero_52 P)) (mul_ne_zero (mul_ne_zero (detNeZero_52 P') m0) (detNeZero_52 P'))
  have sa' : (matrixInProof_33 Y)ᵀ * fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') = fromBlocks (aᵀ * M * a) 0 0 (a'ᵀ * M * a') * matrixInProof_33 Y := by
    rw [algebraMapTrace, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [hG, hH]
    simp only [transpose_mul, Matrix.mul_assoc, e1, e2, e3Impl, e4]
  have tr : (matrixInProof_33 Y * matrixInProof_33 Y).trace ≤ ((2 * D.n + 1 : ℕ) : ℝ) := by
    rw [algebraMapTrace, fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, MvPolynomialAlgebraicIndependent_4, subgroupSubalgebra, fromBlocks_one, trace_one, Fintype.card_sum,
      Fintype.card_fin]
    push_cast; linarith
  have key := mulBoundMatrix mulBoundInProof B2Impl c2 _ Y 1 1 (Sum.elim χ χ') _ (mul_one 1)
    (by rw [t1, transpose_one, Matrix.one_mul, Matrix.mul_one]; exact hTransLeIdentity_7) ddImpl sa' (by positivity) tr
  have lR : ((A 1 (2 * R) : ℕ) : ℝ) * ((2 * D.n + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast l
  refine fun i j => ⟨?_, ?_⟩
  · have := (key (.inl i) (.inr j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₁₂] at this
    exact_mod_cast this
  · have := (key (.inr i) (.inl j)).trans lR
    simp only [Matrix.one_mul, Matrix.mul_one, Y, fromBlocks_apply₂₁] at this
    exact_mod_cast this

section
variable {l m o ι : Type} [Fintype m] [Fintype ι]
theorem mulBoundInProof_410 {X : Matrix l m ℤ} {Y : Matrix m o ℤ} {a b c : ℕ} (hc : Fintype.card m ≤ c) (u : ∀ i j, |X i j| ≤ a)
    (v : ∀ i j, |Y i j| ≤ b) (i : l) (k : o) : |(X * Y) i k| ≤ (c * (a * b) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((a * b : ℕ) : ℤ) fun j _ => ?_).trans ?_)
  · rw [abs_mul]; push_cast; exact mul_le_mul (u i j) (v j k) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
theorem traceLeMul_3 {X : Matrix ι ι ℤ} {a c : ℕ} (h : ∀ i j, |X i j| ≤ a) (hc : Fintype.card ι ≤ c) : |X.trace| ≤ (c * a : ℕ) := by
  unfold Matrix.trace
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (a : ℤ) fun j _ => h j j).trans ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; push_cast
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
variable [DecidableEq ι]
theorem detCard_3 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) :
    |X.det| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  have := Matrix.det_le (A := X) (abv := AbsoluteValue.abs) (x := (x : ℤ)) fun i j => h i j
  simpa [nsmul_eq_mul] using this
theorem adjugateCard_3 {X : Matrix ι ι ℤ} {x : ℕ} (h : ∀ i j, |X i j| ≤ x) (h1 : 1 ≤ x) (i j : ι) :
    |X.adjugate i j| ≤ ((Fintype.card ι).factorial * x ^ Fintype.card ι : ℕ) := by
  rw [adjugate_apply]
  refine detCard_3 fun k l => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simp; exact_mod_cast h1
    · simp
  · exact h k l
end

theorem matrixLeN_2 (mulBoundInProof : aevalIdentityEqArithmeticAction) {D : Dt} {R : ℕ} (s : mvPowerSeries_3 D R) : ∃ N : ℕ, N ≤ A 17 R ∧
    ∀ (P : memPts D.n) y, D.KillingFormToSubmoduleCondition P (1 / R) y → ∀ i j, |(P⁻¹.1 * matrixInProof_20 D.L ℤ * (P.1 ⊗ₖ P.1)) i j| ≤ N := by
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have matrixInProof_11 := s.2.1.2
  have R1Impl : (1 : ℝ) ≤ R := by have := s.1; unfold ContainsSpecialLinearImpl at this; exact_mod_cast (show 1 ≤ R by omega)
  have kroneckerMapEqTrace : matrixInProof_33 (isKillingDistinct D.L ℤ) = isKillingDistinct D.L ℝ := by ext; simp [matrixInProof_33, isKillingDistinct]
  have kkImpl : ∀ X : FlipCondition D.n ℤ, matrixInProof_33 (X ⊗ₖ X) = matrixInProof_33 X ⊗ₖ matrixInProof_33 X := fun X => by ext; simp [matrixInProof_33]
  have hc' : ∀ i j k, |D.L.c i j k| ≤ (R : ℤ) := matrixInProof_11
  have hk : ∀ i j, |isKillingDistinct D.L ℤ i j| ≤ (D.n * (D.n * (R * R)) : ℕ) := fun i j => by
    show |(((D.L.c i * D.L.c j).trace : ℤ) : ℤ)| ≤ _
    exact traceLeMul_3 (fun a b => mulBoundInProof_410 (c := D.n) (by rw [Fintype.card_fin]) (hc' i) (hc' j) a b) (by rw [Fintype.card_fin])
  set algebraMapIdentity_6 := D.n * (D.n * (R * R)) with mvPolynomialOptionEquivPolynomial
  have hKInclusion : ∀ i j, |(isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ) i j| ≤ (algebraMapIdentity_6 * algebraMapIdentity_6 + 1 : ℕ) := fun i j => by
    rw [kroneckerMap_apply, abs_mul]; push_cast
    nlinarith [hk i.1 j.1, hk i.2 j.2, abs_nonneg (isKillingDistinct D.L ℤ i.1 j.1), abs_nonneg (isKillingDistinct D.L ℤ i.2 j.2)]
  set eK := (D.n * D.n).factorial * (algebraMapIdentity_6 * algebraMapIdentity_6 + 1) ^ (D.n * D.n) with hELeK
  have hCardEqCardProd : Fintype.card (Fin D.n × Fin D.n) = D.n * D.n := by rw [Fintype.card_prod, Fintype.card_fin]
  have hd : |(isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).det| ≤ eK := by have := detCard_3 hKInclusion; rwa [hCardEqCardProd] at this
  have hK' : ∀ i j, |(isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).adjugate i j| ≤ eK := fun i j => by
    have := adjugateCard_3 hKInclusion (by omega) i j; rwa [hCardEqCardProd] at this
  have hB : ∀ i j, |matrixInProof_20 D.L ℤ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  have hBt : ∀ i j, |(matrixInProof_20 D.L ℤ)ᵀ i j| ≤ (R : ℤ) := fun i j => hc' _ _ _
  obtain ⟨d, K', d0, hK, hFinrankLeFactorial, hKK'⟩ : ∃ (d : ℤ) (K' : Matrix _ _ ℤ), d ≠ 0 ∧ (isKillingDistinct D.L ℝ ⊗ₖ isKillingDistinct D.L ℝ) * matrixInProof_33 K' = (d : ℝ) • 1 ∧
      |d| ≤ eK ∧ ∀ i j, |K' i j| ≤ eK :=
    ⟨(isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).det, adjugate (isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ), by
      have : (isKillingDistinct D.L ℤ).det ≠ 0 := fun e => detNeZero (R := ℝ) D.mem (by rw [← kroneckerMapEqTrace, matrixInProof_33, ← Int.cast_det, e, Int.cast_zero])
      rw [det_kronecker]; positivity, by
      rw [← kroneckerMapEqTrace, ← kkImpl, ← matrixIdentity_141, mul_adjugate]
      generalize (isKillingDistinct D.L ℤ ⊗ₖ isKillingDistinct D.L ℤ).det = e
      ext a b; simp only [matrixInProof_33, map_apply, Matrix.smul_apply, one_apply, smul_eq_mul]; split_ifs <;> simp, hd, hK'⟩
  set e1 := D.n * D.n * (eK * R) with he1
  have h1 : ∀ i j, |(K' * (matrixInProof_20 D.L ℤ)ᵀ) i j| ≤ e1 := mulBoundInProof_410 (by rw [hCardEqCardProd]) hKK' hBt
  set e2 := D.n * (e1 * algebraMapIdentity_6) with he2Impl
  have h2 : ∀ i j, |(K' * (matrixInProof_20 D.L ℤ)ᵀ * isKillingDistinct D.L ℤ) i j| ≤ e2 := mulBoundInProof_410 (by rw [Fintype.card_fin]) h1 hk
  set e := e2 + eK * R with he
  obtain ⟨Ab, hA⟩ : ∃ Ab, Ab = fromBlocks 0 (-(K' * (matrixInProof_20 D.L ℤ)ᵀ * isKillingDistinct D.L ℤ)) (d • matrixInProof_20 D.L ℤ) 0 := ⟨_, rfl⟩
  have hMatrixNonneg : ∀ i j, |Ab i j| ≤ e := by
    rw [hA]; rintro (i | i) (j | j)
    · simp
    · rw [fromBlocks_apply₁₂, neg_apply, abs_neg]; exact (h2 i j).trans (Nat.cast_le.2 (Nat.le_add_right _ _))
    · rw [fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, abs_mul]
      refine le_trans ?_ (Nat.cast_le.2 (Nat.le_add_left (eK * R) e2))
      push_cast; exact mul_le_mul hFinrankLeFactorial (hB i j) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp
  have hCardLeR_2 : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) = D.n * D.n + D.n := by
    rw [Fintype.card_sum, hCardEqCardProd, Fintype.card_fin]
  set T := (D.n * D.n + D.n) * ((D.n * D.n + D.n) * (e * e)) with hT
  have hTr : |(matrixInProof_33 Ab * matrixInProof_33 Ab).trace| ≤ (T : ℝ) := by
    have t1 := traceLeMul_3 (mulBoundInProof_410 (c := D.n * D.n + D.n) (le_of_eq hCardLeR_2) hMatrixNonneg hMatrixNonneg) (le_of_eq hCardLeR_2)
    have t2 : (matrixInProof_33 Ab * matrixInProof_33 Ab).trace = (((Ab * Ab).trace : ℤ) : ℝ) := by
      rw [← matrixIdentity_141]; simp [matrixInProof_33, Matrix.trace]
    rw [t2, ← Int.cast_abs]; exact_mod_cast t1

  have hquotInProof_2 : A 1 (2 * R ^ 2) * (T + 1) ≤ A 17 R := by
    have n0 : D.n ≤ A 0 R := nR
    have tendstoGtAtTop : R ≤ A 0 R := le_rfl
    have q1Impl : R * R ≤ A 1 R := ValInvImpTheory.evalGtIdentity B tendstoGtAtTop tendstoGtAtTop
    have q2Impl : D.n * (R * R) ≤ A 2 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up n0) q1Impl
    have q3Impl : algebraMapIdentity_6 ≤ A 3 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up n0) q2Impl
    have q4Impl : algebraMapIdentity_6 * algebraMapIdentity_6 ≤ A 4 R := ValInvImpTheory.evalGtIdentity B q3Impl q3Impl
    have q5 : algebraMapIdentity_6 * algebraMapIdentity_6 + 1 ≤ A 5 R := ValInvImpTheory.ad B q4Impl (ValInvImpTheory.coeffEqSupport B (by decide))
    have quantitativeInProof_4 : D.n * D.n ≤ A 1 R := ValInvImpTheory.evalGtIdentity B n0 n0
    have q6 : (algebraMapIdentity_6 * algebraMapIdentity_6 + 1) ^ (D.n * D.n) ≤ A 6 R := ValInvImpTheory.finrankEqSubmodule B q5 (ValInvImpTheory.up quantitativeInProof_4)
    have hSubmoduleIdentity_4 : (D.n * D.n).factorial ≤ A 6 R := ValInvImpTheory.traceEqZero B (ValInvImpTheory.up quantitativeInProof_4)
    have matrixGt_5 : eK ≤ A 7 R := ValInvImpTheory.evalGtIdentity B hSubmoduleIdentity_4 q6
    have hSubmonoidIdentity : eK * R ≤ A 8 R := ValInvImpTheory.evalGtIdentity B matrixGt_5 (ValInvImpTheory.up tendstoGtAtTop)
    have hMulEqZeroIdentity : e1 ≤ A 9 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up quantitativeInProof_4) hSubmonoidIdentity
    have hMulIdentity_133 : e1 * algebraMapIdentity_6 ≤ A 10 R := ValInvImpTheory.evalGtIdentity B hMulEqZeroIdentity (ValInvImpTheory.up q3Impl)
    have hLeTransIdentity_58 : e2 ≤ A 11 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up n0) hMulIdentity_133
    have hPowIdentity_46 : e ≤ A 12 R := ValInvImpTheory.ad B hLeTransIdentity_58 (ValInvImpTheory.up hSubmonoidIdentity)
    have hSource : e * e ≤ A 13 R := ValInvImpTheory.evalGtIdentity B hPowIdentity_46 hPowIdentity_46
    have qc : D.n * D.n + D.n ≤ A 2 R := ValInvImpTheory.ad B quantitativeInProof_4 (ValInvImpTheory.up n0)
    have hLift : (D.n * D.n + D.n) * (e * e) ≤ A 14 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up qc) hSource
    have hFromBlocksApply_6 : T ≤ A 15 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up qc) hLift
    have hAddIdentity_79 : T + 1 ≤ A 16 R := ValInvImpTheory.ad B hFromBlocksApply_6 (ValInvImpTheory.coeffEqSupport B (by decide))
    have matrixInProof_82 : 2 * R ^ 2 ≤ A 2 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.finrankEqSubmodule B tendstoGtAtTop (ValInvImpTheory.coeffEqSupport B (by decide)))
    have matrixInProof_10 : A 1 (2 * R ^ 2) ≤ A 3 R := (ackMonoRightIterateLe matrixInProof_82).trans_eq ValInvImpTheory.addIdentity_4
    exact ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.up matrixInProof_10) hAddIdentity_79

  have Bc : ContainsSpecialLinearImpl (2 * R ^ 2) := by unfold ContainsSpecialLinearImpl at B ⊢; nlinarith
  have cc : Fintype.card ((Fin D.n × Fin D.n) ⊕ Fin D.n) ≤ 2 * R ^ 2 := by rw [hCardLeR_2]; nlinarith [Nat.mul_le_mul nR nR, Nat.le_mul_self R]
  refine ⟨A 1 (2 * R ^ 2) * (T + 1), hquotInProof_2, ?_⟩
  rintro P y ⟨hy, χ, w⟩ i j
  have tendstoGtAtTop : (0 : ℝ) < R := by linarith
  have hc : (0 : ℝ) < 1 / R := by positivity
  have m0 : 0 < min (1 / (R : ℝ)) ((1 / R) ^ 2) := by positivity
  have low : (1 : ℝ) / ((2 * R ^ 2 : ℕ) : ℝ) ≤ min (1 / (R : ℝ)) ((1 / R) ^ 2) := by
    refine le_min (one_div_le_one_div_of_le tendstoGtAtTop (by push_cast; nlinarith)) ?_
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (pow_pos tendstoGtAtTop 2) (by push_cast; nlinarith)
  have p := TorCondition.xMemPts hy
  have w2Impl := ((SiegelModularVarieties.kroneckerMapInProof _ _ _ _ χ hc w).2 _ χ w).1
  have submoduleExpSym := ((SiegelModularVarieties.kroneckerMapInProof _ _ _ _ _ m0 ((SiegelModularVarieties.kroneckerMapInProof _ Unit _ _ _ (pow_pos hc 2) w2Impl).1 _ m0 (min_le_right _ _))).2 _ χ
    ((SiegelModularVarieties.kroneckerMapInProof _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have q : D.summableGtExp y = -((matrixInProof_21 D.L y)ᵀ * isKillingDistinct D.L ℝ) := by rw [idealInProof_2 p]; rfl
  have subIsSymm : (D.summableGtExp y)ᵀ = D.summableGtExp y := (TorCondition.posDefInProof hy).1
  have a1 : ((d : ℝ) • matrixInProof_20 D.L ℝ)ᵀ * D.summableGtExp y = (D.summableGtExp y ⊗ₖ D.summableGtExp y) * -(matrixInProof_33 K' * (matrixInProof_20 D.L ℝ)ᵀ * isKillingDistinct D.L ℝ) := by
    rw [q, show ∀ X : FlipCondition D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (matrixInProof_33 K'),
      hK, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (matrixInProof_20 D.L ℝ), ← mapMatrixIff.1 (matrixInProof_71 p.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have := (mulBoundMatrix mulBoundInProof Bc cc (fromBlocks (D.summableGtExp y ⊗ₖ D.summableGtExp y) 0 0 (D.summableGtExp y)) Ab (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1)
    (fromBlocks (P⁻¹.1 ⊗ₖ P⁻¹.1) 0 0 P⁻¹.1) _ ((T + 1 : ℕ) : ℝ) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, Units.mul_inv,
        one_kronecker_one, fromBlocks_one]) (by
      rw [show matrixInProof_33 (fromBlocks (P.1 ⊗ₖ P.1) 0 0 P.1) = fromBlocks (matrixInProof_33 P.1 ⊗ₖ matrixInProof_33 P.1) 0 0 (matrixInProof_33 P.1) by
        ext (a | a) (b | b) <;> simp [matrixInProof_33]]
      simpa only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, mul_kronecker_mul, kroneckerMap_transpose, matrixInProof_33] using submoduleInProof_656 submoduleExpSym low) (by
      have := (TorCondition.posDefInProof hy).det_pos
      rw [det_fromBlocks_zero₂₁, det_kronecker]; positivity) (by
      have a2 := congrArg transpose a1
      rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, subIsSymm, transpose_transpose] at a2
      rw [show matrixInProof_33 Ab = fromBlocks 0 (-(matrixInProof_33 K' * (matrixInProof_20 D.L ℝ)ᵀ * isKillingDistinct D.L ℝ)) ((d : ℝ) • matrixInProof_20 D.L ℝ) 0 by
        rw [hA, ← kroneckerMapEqTrace]; ext (a | a) (b | b) <;> simp [matrixInProof_33, matrixInProof_20, mul_apply, -zsmul_eq_mul]]
      simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, a1, a2]) (by positivity) ((le_abs_self _).trans (hTr.trans (Nat.cast_le.2 (Nat.le_succ T)))) (.inr i) (.inl j)).trans
    (Nat.cast_mul (A 1 (2 * R ^ 2)) (T + 1)).ge
  simp only [hA, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_apply₂₁,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at this
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.cast_le, abs_mul] at this
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs d0)).trans this

theorem piFinsetEqPow_2 {n N : ℕ} : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n × Fin n =>
    Finset.Icc (-(N : ℤ)) N).card = ((2 * N + 1) ^ (n * n)) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Int.card_Icc]
  congr 2; omega
theorem piFinsetEqPow {n M : ℕ} [NeZero M] : (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin n =>
    (Finset.univ : Finset (ZMod M))).card = (M ^ n) ^ n := by
  rw [Fintype.card_piFinset, Finset.prod_const, Fintype.card_piFinset, Finset.prod_const]
  simp only [Finset.card_univ, ZMod.card, Fintype.card_fin]

theorem powLeB_5 {n R N M b b₁ : ℕ} (B : ContainsSpecialLinearImpl R) (nR : n ≤ R) (hN : N ≤ A 17 R) (matrixInProof_60 : M ≤ R) (l : A 22 R * b₁ ≤ b) :
    ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) ≤ b := by
  have n0 : n ≤ A 0 R := nR
  have q0 : 2 * N ≤ A 18 R := ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.coeffEqSupport B (by decide)) hN
  have q1Impl : 2 * N + 1 ≤ A 19 R := ValInvImpTheory.ad B q0 (ValInvImpTheory.coeffEqSupport B (by decide))
  have quantitativeInProof_4 : n * n ≤ A 1 R := ValInvImpTheory.evalGtIdentity B n0 n0
  have q2Impl : (2 * N + 1) ^ (n * n) ≤ A 20 R := ValInvImpTheory.finrankEqSubmodule B q1Impl (ValInvImpTheory.up quantitativeInProof_4)
  have q3Impl : ((2 * N + 1) ^ (n * n)) ^ n ≤ A 21 R := ValInvImpTheory.finrankEqSubmodule B q2Impl (ValInvImpTheory.up n0)
  have idealSpan_2 : M ^ n ≤ A 1 R := ValInvImpTheory.finrankEqSubmodule B (matrixInProof_60 : M ≤ A 0 R) n0
  have hPowEqIdealSpan : (M ^ n) ^ n ≤ A 2 R := ValInvImpTheory.finrankEqSubmodule B idealSpan_2 (ValInvImpTheory.up n0)
  have q4Impl := ValInvImpTheory.evalGtIdentity B q3Impl (ValInvImpTheory.up hPowEqIdealSpan : _ ≤ A 21 R)
  calc ((2 * N + 1) ^ (n * n)) ^ n * (b₁ * (M ^ n) ^ n) = ((2 * N + 1) ^ (n * n)) ^ n * (M ^ n) ^ n * b₁ := by ring
    _ ≤ A 22 R * b₁ := Nat.mul_le_mul_right _ q4Impl
    _ ≤ b := l

theorem mulMemSubMembership_2 (mulBoundInProof : aevalIdentityEqArithmeticAction) {D : Dt} {R b b₁ : ℕ} (s : mvPowerSeries_3 D R) (zzImpl : PtsNcardCondition D b₁) (l : A 22 R * b₁ ≤ b) (b0Impl : 0 < b) :
    ∀ M, 0 < M → M ≤ R → ∃ f : memPts D.n → Fin b,
      ∀ P P' y y', D.KillingFormToSubmoduleCondition P (1 / R) y → D.KillingFormToSubmoduleCondition P' (1 / R) y' → f P = f P' → P' * P⁻¹ ∈ D.subMembership M := by
  intro M m0 matrixInProof_60
  haveI : NeZero M := ⟨m0.ne'⟩
  obtain ⟨N, hN, str⟩ := matrixLeN_2 mulBoundInProof s
  obtain ⟨β, hβ⟩ : ∃ β : memPts D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ, β = fun P => P⁻¹.1 * matrixInProof_20 D.L ℤ * (P.1 ⊗ₖ P.1) :=
    ⟨_, rfl⟩
  have hm : ∀ a c, β a = β c → MvPolynomialIsHomogeneousCondition D.L (a * c⁻¹).1 := fun a c e => mapMatrixIff.2 (by
    have := congrArg (fun X => a.1 * X * (c⁻¹.1 ⊗ₖ c⁻¹.1)) e
    simp only [hβ, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  obtain ⟨Q, hQ1Impl, hQ2Impl⟩ : ∃ Q : memPts D.n → memPts D.n, (∀ P, β (Q P) = β P) ∧ ∀ P P', β P = β P' → Q P = Q P' :=
    ⟨fun P => Function.invFun β (β P), fun P => Function.invFun_eq ⟨P, rfl⟩, fun P P' e => by simp only [e]⟩
  have h1 : ∀ P, MvPolynomialIsHomogeneousCondition D.L (matrixInProof_33 (Q P * P⁻¹).1) := fun P => mapMatrixInProof (hm _ _ (hQ1Impl P))
  choose Y z z1Impl z2Impl powMemAddSubmonoid using fun P => aevalIffImp _ _ _ D.mem _ ((h1 P).pts (idealIdentityIdentity _).1 D.mem)
  have finCasesExacts := fun P => (powMemAddSubmonoid P).symm ▸ expMembership (Y P) (mem_connectedComponentIn (z1Impl P))
  have instValuationSubringStar : ∀ P y, D.KillingFormToSubmoduleCondition P (1 / R) y → ∀ i j, |β P i j| ≤ N := by rw [hβ]; exact str
  let cl : memPts D.n → Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ × (Fin D.n → ℝ) × (Fin D.n → Fin D.n → ZMod M) :=
    fun P => (β P, z P, fun i j => ((P.1 i j : ℤ) : ZMod M))
  have hZImpl : {z ∈ pts D.L | matrixInProof_21 D.L z = matrixInProof_21 D.L D.y₀}.Finite := existsRangeAtTop D.mem
  let T1 : Finset (Matrix (Fin D.n) (Fin D.n × Fin D.n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let SpanBoundArithmeticActionCondition : Finset (Fin D.n → Fin D.n → ZMod M) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.univ
  let T := T1 ×ˢ (hZImpl.toFinset ×ˢ SpanBoundArithmeticActionCondition)
  have mem : ∀ P y, D.KillingFormToSubmoduleCondition P (1 / R) y → cl P ∈ T := fun P y h => by
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2
      (abs_le.1 (instValuationSubringStar P y h i j)), Finset.mem_product.2 ⟨hZImpl.mem_toFinset.2 ⟨z1Impl P, z2Impl P⟩,
        Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_univ _⟩⟩
  have gam_2 : T.card ≤ b := by
    have c1 : T1.card = ((2 * N + 1) ^ (D.n * D.n)) ^ D.n := piFinsetEqPow_2
    have c2 : hZImpl.toFinset.card ≤ b₁ := by rw [← Set.ncard_eq_toFinset_card _ hZImpl]; exact zzImpl
    have c3Impl : SpanBoundArithmeticActionCondition.card = (M ^ D.n) ^ D.n := piFinsetEqPow
    simp only [T, Finset.card_product, c1, c3Impl]
    exact (Nat.mul_le_mul le_rfl (Nat.mul_le_mul_right _ c2)).trans (powLeB_5 s.1 s.2.1.1 hN matrixInProof_60 l)
  let f : memPts D.n → Fin b := fun P => if h : cl P ∈ T then Fin.castLE gam_2 (T.equivFin ⟨cl P, h⟩) else ⟨0, b0Impl⟩
  refine ⟨f, fun P P' y y' hP hP' e => ?_⟩
  have e' : cl P = cl P' := by
    simp only [f, dif_pos (mem P y hP), dif_pos (mem P' y' hP'), Fin.castLE_inj] at e
    exact congrArg Subtype.val (T.equivFin.injective e)
  obtain ⟨e1, e2, e3Impl⟩ : β P = β P' ∧ z P = z P' ∧ (fun i j => ((P.1 i j : ℤ) : ZMod M)) = fun i j => ((P'.1 i j : ℤ) : ZMod M) := by
    simpa only [cl, Prod.mk.injEq] using e'
  have a := hm P' P e1.symm
  have i := (idealIdentityIdentity (R := ℝ) (P' * P⁻¹)).1
  have m : idealIdentity ℝ (P' * P⁻¹) *ᵥ D.y₀ ∈ D.X := by
    have := fderivIdentityMulEqOneCommMem (h1 P') (idealIdentityIdentity _).1 D.mem (finCasesExacts P') (e2 ▸ finCasesExacts P)
    rw [hQ2Impl P' P e1.symm] at this
    rwa [mulVec_mulVec, matrixInProof_33, ← idealIdentityIdentity_2, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  have auImpl : ArithmeticActionCondition_2 D.L D.y₀ (P' * P⁻¹) := ⟨a, Set.Subset.antisymm
    (Set.image_subset_iff.2 fun _ h => connectedComponentInEqMulVecMem (mapMatrixInProof a) i D.mem m h) fun v h =>
      ⟨_, fderivIdentityMulEqOneCommMem (mapMatrixInProof a) i D.mem m h, by rw [arithmeticAction, mulVec_mulVec, i, one_mulVec]⟩⟩
  refine Subgroup.subset_closure ⟨auImpl, fun p q => ?_⟩
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun (congrFun e3Impl p) k)) _

theorem zMembershipLeRfl {F : ℕ → ℕ} (g : submoduleCompletion F) (fromBlocksApply_6 : ContainsSpecialLinearPosDefCondition) (mulBoundInProof : aevalIdentityEqArithmeticAction) (valuationSubringValuation : NumberFieldDifferentiableOnCondition F) (zMembership_2 : MatrixIsHomogeneousCondition_2 F) : LieSubgroupCondition (casesZero F) := by
  intro D R b s l
  have sz : ComapIdentityCondition D (F R) := zMembership_2 D R (F R) s le_rfl
  have zzImpl : PtsNcardCondition D (F R) := valuationSubringValuation D R (F R) s le_rfl
  have B := s.1
  have nR : D.n ≤ R := s.2.1.1
  have mvPolynomialInProof_96 : R ≤ F R := J.idLeG g R
  have B1Impl : ContainsSpecialLinearImpl (F R) := le_trans B mvPolynomialInProof_96
  have hDivNeZeroDistinct_5 : ∀ k, k ≤ 882 → A k (F R) ≤ b := fun k h => (ValInvImpTheory.leRflSuccLe g h).trans l
  have b0Impl : 0 < b := lt_of_lt_of_le (by decide) ((ValInvImpTheory.coeffEqSupport B1Impl (j := 0) (by decide) : 1 ≤ A 0 (F R)).trans (hDivNeZeroDistinct_5 0 (by decide)))
  refine ⟨posDefLtOfLtOfLeMem fromBlocksApply_6 s ?_, memConnectedComponentInMem_6 sz (le_trans (by decide) B1Impl) ?_ b0Impl, containsSpecialLinearUnfoldMap mulBoundInProof s ?_, mulMemSubMembership_2 mulBoundInProof s zzImpl ?_ b0Impl⟩
  · exact (ackMonoRightIterateLe mvPolynomialInProof_96).trans (hDivNeZeroDistinct_5 1 (by decide))
  · have n0 : D.n ≤ A 0 (F R) := nR.trans mvPolynomialInProof_96
    have pairIdentity : F R ≤ A 0 (F R) := le_rfl
    have q1Impl : 1 + F R ≤ A 1 (F R) := ValInvImpTheory.ad B1Impl (ValInvImpTheory.coeffEqSupport B1Impl (by decide)) pairIdentity
    have q2Impl : (1 + F R) ^ 2 ≤ A 2 (F R) := ValInvImpTheory.finrankEqSubmodule B1Impl q1Impl (ValInvImpTheory.coeffEqSupport B1Impl (by decide))
    have q3Impl : F R * (1 + F R) ^ 2 ≤ A 3 (F R) := ValInvImpTheory.evalGtIdentity B1Impl (ValInvImpTheory.up pairIdentity) q2Impl
    exact (ValInvImpTheory.evalGtIdentity B1Impl (ValInvImpTheory.up n0) q3Impl).trans (hDivNeZeroDistinct_5 4 (by decide))
  · have q0 : 2 * R ≤ A 1 (F R) := ValInvImpTheory.evalGtIdentity B1Impl (ValInvImpTheory.coeffEqSupport B1Impl (by decide)) mvPolynomialInProof_96
    have matrixInProof_10 : A 1 (2 * R) ≤ A 2 (F R) := (ackMonoRightIterateLe q0).trans_eq ValInvImpTheory.addIdentity_4
    have quantitativeInProof_4 : 2 * D.n + 1 ≤ A 2 (F R) := ValInvImpTheory.ad B1Impl (ValInvImpTheory.evalGtIdentity B1Impl (ValInvImpTheory.coeffEqSupport B1Impl (by decide)) (nR.trans mvPolynomialInProof_96)) (ValInvImpTheory.coeffEqSupport B1Impl (by decide))
    exact (ValInvImpTheory.evalGtIdentity B1Impl matrixInProof_10 quantitativeInProof_4).trans (hDivNeZeroDistinct_5 3 (by decide))
  · exact (ValInvImpTheory.evalGtIdentity B1Impl (ackMonoRightIterateLe mvPolynomialInProof_96 : A 22 R ≤ A 22 (F R)) (ValInvImpTheory.powIdentity_2 le_rfl : F R ≤ A 22 (F R))).trans (hDivNeZeroDistinct_5 23 (by decide))

end PureShimuraBounds.SiegelSetBounds

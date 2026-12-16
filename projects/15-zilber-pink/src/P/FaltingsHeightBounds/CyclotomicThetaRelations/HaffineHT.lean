module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.MatrixSymplecticGroupCondition2
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.ENNRealLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g M : ℕ}

private def matrixInProof_507 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) : Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t =>
    t.elim (expInProof_2 M τ z (I s)) fun j =>
      fderiv ℂ (fun w => expInProof_2 M τ w (I s)) z (Pi.single j 1)

private def matrixInProof_341 (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Option (Fin g)) (Option (Fin g)) ℂ :=
  Matrix.of fun s t => s.elim (t.elim a v) fun i => t.elim 0 (A i)

private lemma matrixEqDet_5 (a : ℂ) (v : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (matrixInProof_341 a v A).det = A.det * a := by
  let e : Option (Fin g) ≃ Fin g ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit (Fin g)
  have h : matrixInProof_341 a v A =
      (fromBlocks A 0 (Matrix.of fun (_ : PUnit.{1}) j => v j)
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => a)).submatrix e e := by
    ext s t
    cases s <;> cases t <;> simp [matrixInProof_341, e]
  rw [h, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]
  simp [Matrix.det_unique]

private lemma hasFDerivAtGtLinearMap (A : Matrix (Fin g) (Fin g) ℂ) (b z : Fin g → ℂ) :
    HasFDerivAt (fun w => A *ᵥ w + b) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) z :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).hasFDerivAt.add_const b

private lemma matrixElimIdentity {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (hτ' : SiegelImpl τ') (A : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) (u : (Fin g → ℂ) → ℂ)
    (z₀ : Fin g → ℂ) (hu : DifferentiableAt ℂ u z₀)
    (hrel : ∀ z c, expInProof_2 M τ' (A *ᵥ z + b) c = u z * expInProof_2 M τ z c)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    matrixElim M τ' (A *ᵥ z₀ + b) I * A.det = u z₀ ^ (g + 1) * matrixElim M τ z₀ I := by
  have hd : ∀ {σ : Matrix (Fin g) (Fin g) ℂ}, SiegelImpl σ → ∀ c : CharZeroDerivationRankGermData g M,
      Differentiable ℂ fun w => expInProof_2 M σ w c :=
    fun hσ c => ExistsPartitionApproximatesLinearTheory.differentiableGt hσ.2 c
  have hL : ∀ (c : CharZeroDerivationRankGermData g M) (j : Fin g),
      fderiv ℂ (fun z => expInProof_2 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        ∑ i, fderiv ℂ (fun w => expInProof_2 M τ' w c) (A *ᵥ z₀ + b) (Pi.single i 1) * A i j := by
    intro c j
    have h0 := ((hd hτ' c) (A *ᵥ z₀ + b)).hasFDerivAt.comp z₀ (hasFDerivAtGtLinearMap A b z₀)
    have h1 : HasFDerivAt (fun z => expInProof_2 M τ' (A *ᵥ z + b) c) _ z₀ := h0
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
    have hvImpl : (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)) (Pi.single j 1) =
        ∑ i, A i j • (Pi.single i (1 : ℂ) : Fin g → ℂ) := by
      ext k
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [hvImpl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hR : ∀ (c : CharZeroDerivationRankGermData g M) (j : Fin g),
      fderiv ℂ (fun z => expInProof_2 M τ' (A *ᵥ z + b) c) z₀ (Pi.single j 1) =
        u z₀ * fderiv ℂ (fun w => expInProof_2 M τ w c) z₀ (Pi.single j 1) +
          expInProof_2 M τ z₀ c * fderiv ℂ u z₀ (Pi.single j 1) := by
    intro c j
    rw [show (fun z => expInProof_2 M τ' (A *ᵥ z + b) c) =
        fun z => u z * expInProof_2 M τ z c from funext fun z => hrel z c,
      fderiv_fun_mul hu ((hd hτ c) z₀)]
    simp
  have hmat : matrixInProof_507 M τ' (A *ᵥ z₀ + b) I * matrixInProof_341 1 0 A =
      matrixInProof_507 M τ z₀ I *
        matrixInProof_341 (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1) := by
    ext s t
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, matrixInProof_341, matrixInProof_507, hrel]
      ring
    | some j =>
      have e1 : (matrixInProof_507 M τ' (A *ᵥ z₀ + b) I * matrixInProof_341 1 0 A) s (some j) =
          fderiv ℂ (fun z => expInProof_2 M τ' (A *ᵥ z + b) (I s)) z₀ (Pi.single j 1) := by
        rw [hL]
        simp [Matrix.mul_apply, Fintype.sum_option, matrixInProof_341, matrixInProof_507]
      have e2 : (matrixInProof_507 M τ z₀ I *
          matrixInProof_341 (u z₀) (fun j => fderiv ℂ u z₀ (Pi.single j 1)) (u z₀ • 1)) s (some j) =
          u z₀ * fderiv ℂ (fun w => expInProof_2 M τ w (I s)) z₀ (Pi.single j 1) +
            expInProof_2 M τ z₀ (I s) * fderiv ℂ u z₀ (Pi.single j 1) := by
        simp [Matrix.mul_apply, Fintype.sum_option, matrixInProof_341, matrixInProof_507,
          Matrix.one_apply]
        ring
      rw [e1, e2, hR]
  have := congrArg Matrix.det hmat
  rw [det_mul, det_mul, matrixEqDet_5, matrixEqDet_5, det_smul, det_one] at this
  simp only [Fintype.card_fin, mul_one] at this
  change (matrixInProof_507 M τ' (A *ᵥ z₀ + b) I).det * A.det =
    u z₀ ^ (g + 1) * (matrixInProof_507 M τ z₀ I).det
  rw [this]
  ring

private def expInProof_66 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  exp (-(Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (((M : ℤ) * p j : ℤ) : ℂ))) -
    2 * Real.pi * I * ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z))

private lemma differentiableExp_2 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (p : Fin g → ℤ) : Differentiable ℂ (expInProof_66 M τ p) := by
  unfold expInProof_66
  simp only [dotProduct]
  fun_prop

private lemma addEqExp_7 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hM : 0 < M) (p q : Fin g → ℤ) (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 M τ (z + (M : ℂ) • toAffinePoint_3 τ p q) c =
      expInProof_66 M τ p z * expInProof_2 M τ z c := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have submoduleSpanInProof_52 : (M : ℂ) • toAffinePoint_3 τ p q =
      toAffinePoint_3 τ (fun j => (M : ℤ) * p j) (fun j => (M : ℤ) * q j) := by
    ext k
    simp only [toAffinePoint_3, Pi.smul_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      smul_eq_mul]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [submoduleSpanInProof_52, cexpIdentityTsumMulLeft g M τ z _ _ c hτ]
  have h1 : ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / M) =
      ((fun j => (((M : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z) + ((∑ j, p j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ fun j => (((M : ℤ) * q j : ℤ) : ℂ)) =
      ((∑ j, ((c.1 j : ℕ) : ℤ) * q j : ℤ) : ℂ) := by
    simp only [dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have key : ∀ (a X : ℂ) (n₁ n₂ : ℤ), exp (a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂) =
      exp (a - 2 * Real.pi * I * X) := by
    intro a X n₁ n₂
    rw [show a - 2 * Real.pi * I * (X + n₁) + 2 * Real.pi * I * n₂ =
        (a - 2 * Real.pi * I * X) + ((n₂ - n₁ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
      exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  rw [h1, h2, key]
  rfl

private lemma dvdTransDvd {ι : Type} [DecidableEq ι] {γ : Matrix ι ι ℤ}
    (h : ArithmeticAbelianHeightsCondition_3 (M * 2) γ) : ArithmeticAbelianHeightsCondition_3 M γ :=
  fun i j => dvd_trans (by push_cast; exact Dvd.intro 2 rfl) (h i j)

theorem haffineHT_2 (hB : MatrixIsSymmCondition_2)
    (hE : MatrixSiegelCondition_67) (liftInProof_39 : MatrixSiegelCondition_48) (hdescInProof_3 : MatrixSiegelCondition_52)
    (haffine : MatrixSiegelCondition_32) (hInj : MatrixSiegelCondition_17) (hJImpl : MatrixSiegelCondition_36)
    (hT : MatrixSymplecticGroupCondition_5) (hC : MatrixSiegelCondition_41)
    (hV : MatrixSiegelCondition_12) (hS : MatrixSymplecticGroupCondition_11) :
    MatrixSiegelCondition_44 := by
  intro g
  obtain ⟨K₁, hK₁, hN⟩ := matrixIdentity_375 hB hE liftInProof_39 hdescInProof_3 haffine hInj hJImpl g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  obtain ⟨K₃, hK₃, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂ * K₃, by positivity,
    fun M hM hdivImpl I τ₁ τ₂ z₁ z₂ s₁ t₁ s₂ t₂ h₁ h₂ heq => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K₁ * K₂ * K₃, by ring⟩ hdivImpl
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  have hs : ∀ c, s₁ * expInProof M τ₁ c = s₂ * expInProof M τ₂ c := fun c => by
    simpa [elimInProof_13, expInProof_4] using congrFun heq (Sum.inl c)
  have ht : ∀ c, t₁ * expInProof_2 M τ₁ z₁ c = t₂ * expInProof_2 M τ₂ z₂ c := fun c => by
    simpa [elimInProof_13] using congrFun heq (Sum.inr c)
  let c₀ : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  have mvPolynomialInProof_1019 : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ c, expInProof M τ c ≠ 0 :=
    fun τ hτ =>
    (hC g 2 M τ c₀ le_rfl hM h2 hτ).imp fun _ h => h.2
  have hfunImpl : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), SiegelImpl τ →
      ∃ c, expInProof_2 M τ z c ≠ 0 := by
    intro τ z hτ
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hV g M τ z hM2 hτ (funext fun c => by simpa [expInProof_9] using hcon c)
  by_cases hs₁ : s₁ = 0
  · have hs₂ : s₂ = 0 := by
      obtain ⟨c, hc⟩ := mvPolynomialInProof_1019 τ₂ h₂
      have := hs c
      rw [hs₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [hs₁, hs₂]
  by_cases hs₂ : s₂ = 0
  · obtain ⟨c, hc⟩ := mvPolynomialInProof_1019 τ₁ h₁
    have := hs c
    rw [hs₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) hs₁
  by_cases ht₁ : t₁ = 0
  · have ht₂ : t₂ = 0 := by
      obtain ⟨c, hc⟩ := hfunImpl τ₂ z₂ h₂
      have := ht c
      rw [ht₁, zero_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hc
    simp [ht₁, ht₂]
  by_cases ht₂ : t₂ = 0
  · obtain ⟨c, hc⟩ := hfunImpl τ₁ z₁ h₁
    have := ht c
    rw [ht₂, zero_mul] at this
    exact absurd ((mul_eq_zero.mp this).resolve_right hc) ht₁
  have hExpIdentity_8 : expInProof M τ₂ = (s₁ / s₂) • expInProof M τ₁ := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hs₂]
    linear_combination (-1 : ℂ) * hs c
  have hprop : ExpCondition_9 M τ₁ τ₂ := ⟨s₁ / s₂, div_ne_zero hs₁ hs₂, hExpIdentity_8⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ :=
    hN M hM (dvd_trans ⟨K₂ * K₃, by ring⟩ hdivImpl) τ₁ τ₂ h₁ h₂ hprop
  obtain ⟨ε, hInfinitePlace, mvPolynomialEval_45⟩ := hT' M hM (dvd_trans ⟨2 * K₁ * K₃, by ring⟩ hdivImpl) h2 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := mvPolynomialEval_45 τ₁ h₁
  subst hτ
  have key : ∀ c, h 0 * ε c = s₁ / s₂ := by
    intro c
    obtain ⟨c', hValuationIff, hNeInProof⟩ := hC g 2 M τ₁ c le_rfl hM h2 h₁
    have e₁ := congrFun hExpIdentity_8 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [expInProof, Pi.smul_apply, smul_eq_mul] at e₁ hNeInProof
    rw [hInfinitePlace c c' hValuationIff]
    apply mul_right_cancel₀ hNeInProof
    rw [← e₁, e₂]
  obtain ⟨u, starProjectionInProof⟩ : ∃ u : (Fin g → ℂ) → ℂ, u = fun z => h z * (s₁ / s₂ / h 0) := ⟨_, rfl⟩
  have hu : ∀ z c, expInProof_2 M (matrixInProof_64 γ τ₁) (A *ᵥ z) c =
      u z * expInProof_2 M τ₁ z c := by
    intro z c
    rw [hθ z c, starProjectionInProof]
    simp only
    rw [← key c]
    field_simp [hh 0]
  have hu0 : u 0 = s₁ / s₂ := by
    rw [starProjectionInProof]
    simp only
    field_simp [hh 0]
  have hdetImpl : (s₁ / s₂) ^ 2 * A.det = 1 := by
    have := hS' M hM (dvd_trans ⟨2 * K₁ * K₂, by ring⟩ hdivImpl) γ hγ
      (dvdTransDvd hcong) τ₁ h₁ A u hu
    rwa [hu0] at this
  have hdet' : s₁ ^ 2 * A.det = s₂ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_eq_one_iff_eq (pow_ne_zero 2 hs₂)] at hdetImpl
    exact hdetImpl
  have hA : A.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdetImpl
    exact zero_ne_one hdetImpl
  have hDistLeO : ∀ z, u z ≠ 0 := fun z => starProjectionInProof ▸
    mul_ne_zero (hh z) (div_ne_zero (div_ne_zero hs₁ hs₂) (hh 0))
  set w := A⁻¹ *ᵥ z₂ with algebraMapInProof_188
  have hw : A *ᵥ w = z₂ := by
    rw [algebraMapInProof_188, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]
  have htwImpl : ∀ c, expInProof_2 M τ₁ w c = (t₁ / (t₂ * u w)) * expInProof_2 M τ₁ z₁ c := by
    intro c
    have e := ht c
    rw [← hw, hu] at e
    field_simp [ht₂, hDistLeO w]
    linear_combination (-1 : ℂ) * e
  obtain ⟨p, q, hpq⟩ := hInj g M τ₁ z₁ w hM2 h₁
    ⟨t₁ / (t₂ * u w), div_ne_zero ht₁ (mul_ne_zero ht₂ (hDistLeO w)),
      funext fun c => by simpa [expInProof_9] using htwImpl c⟩
  have submoduleSpanInProof_52 : ∀ z c, expInProof_2 M τ₁ (1 *ᵥ z + (M : ℂ) • toAffinePoint_3 τ₁ p q) c =
      expInProof_66 M τ₁ p z * expInProof_2 M τ₁ z c := by
    intro z c
    rw [one_mulVec]
    exact addEqExp_7 h₁.1 hM p q z c
  have hud : DifferentiableAt ℂ u w := by
    obtain ⟨c, hc⟩ := hfunImpl τ₁ w h₁
    have hDifferentiableAtEqDifferentiable := ExistsPartitionApproximatesLinearTheory.differentiableGt h₁.2 c
    have hDifferentiableGtIdentity := ExistsPartitionApproximatesLinearTheory.differentiableGt h₂.2 c
    have logHeightLeFinrank : ∀ᶠ z in nhds w, expInProof_2 M τ₁ z c ≠ 0 :=
      (hDifferentiableAtEqDifferentiable w).continuousAt.eventually_ne hc
    have hq : DifferentiableAt ℂ (fun z => expInProof_2 M (matrixInProof_64 γ τ₁) (A *ᵥ z) c *
        (expInProof_2 M τ₁ z c)⁻¹) w := by
      have ha : DifferentiableAt ℂ
          (fun z => expInProof_2 M (matrixInProof_64 γ τ₁) (A *ᵥ z + 0) c) w :=
        (hDifferentiableGtIdentity _).comp w (hasFDerivAtGtLinearMap A 0 w).differentiableAt
      simp only [add_zero] at ha
      exact ha.mul ((hDifferentiableAtEqDifferentiable w).inv hc)
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [logHeightLeFinrank] with z hz
    rw [hu z c, mul_inv_cancel_right₀ hz]
  have LamAlgebraicNumbersCondition := matrixElimIdentity h₁ h₂ A 0 u w hud (fun z c => by rw [add_zero]; exact hu z c) I
  have NumberFieldIsCMCondition := matrixElimIdentity h₁ h₁ 1 ((M : ℂ) • toAffinePoint_3 τ₁ p q) _ z₁
    ((differentiableExp_2 M τ₁ p) z₁) submoduleSpanInProof_52 I
  rw [add_zero, hw] at LamAlgebraicNumbersCondition
  rw [one_mulVec, ← hpq, det_one, mul_one] at NumberFieldIsCMCondition
  have ht' : t₁ = t₂ * u w * expInProof_66 M τ₁ p z₁ := by
    obtain ⟨c, hc⟩ := hfunImpl τ₁ z₁ h₁
    have e := ht c
    have e2 : expInProof_2 M τ₁ w c = expInProof_66 M τ₁ p z₁ * expInProof_2 M τ₁ z₁ c := by
      rw [hpq]
      exact addEqExp_7 h₁.1 hM p q z₁ c
    rw [← hw, hu, e2] at e
    apply mul_right_cancel₀ hc
    linear_combination e
  rw [ht']
  linear_combination (t₂ ^ (g + 1) * matrixElim M (matrixInProof_64 γ τ₁) z₂ I) * hdet' -
    (t₂ ^ (g + 1) * s₁ ^ 2) * LamAlgebraicNumbersCondition - (t₂ ^ (g + 1) * s₁ ^ 2 * u w ^ (g + 1)) * NumberFieldIsCMCondition

end Arithmetic.AbelianHeights

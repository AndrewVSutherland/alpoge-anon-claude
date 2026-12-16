module
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HVHcong
public import P.FaltingsHeightBounds.ThetaTransformationFormula.LamBound2
public import P.FaltingsHeightBounds.ThetaCongruenceSubgroups.HzeroSiegel

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma expIdentity_293 {τ τ' P N : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (hτ' : τ'.IsSymm) (s : ℂ)
    (hs : ∀ w, expInProof_18 τ' 0 0 (P *ᵥ w) * exp (-(Real.pi * I * (w ⬝ᵥ N *ᵥ w))) =
      s * expInProof_18 τ 0 0 w)
    (m₁ m₂ x y : Fin g → ℂ) (hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ m₁ + m₂))
    (hy : Pᵀ *ᵥ x = m₁ - N *ᵥ (τ *ᵥ m₁ + m₂)) :
    expInProof_18 τ' x y 0 =
      exp (Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂)) * s * expInProof_18 τ m₁ m₂ 0 := by
  set w := τ *ᵥ m₁ + m₂ with hw
  have k1Impl := expIdentity_33 hτ' x y 0
  have k2Impl := expIdentity_33 hτ m₁ m₂ 0
  simp only [zero_add] at k1Impl k2Impl
  rw [hx] at k1Impl
  rw [← hw] at k2Impl
  have hMulMemAdjoin : expInProof_18 τ' 0 0 (P *ᵥ w) =
      s * expInProof_18 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)) := by
    rw [← hs w, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [k1Impl, k2Impl, hMulMemAdjoin]
  have S1 : x ⬝ᵥ τ' *ᵥ x = x ⬝ᵥ P *ᵥ w - x ⬝ᵥ y := by
    rw [show τ' *ᵥ x = P *ᵥ w - y by rw [← hx]; abel, dotProduct_sub]
  have S2Impl : x ⬝ᵥ P *ᵥ w = m₁ ⬝ᵥ w - w ⬝ᵥ N *ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hy, sub_dotProduct, dotProduct_comm (N *ᵥ w) w]
  have NumberFieldIndepConditionCondition : m₁ ⬝ᵥ w = m₁ ⬝ᵥ τ *ᵥ m₁ + m₁ ⬝ᵥ m₂ := by
    rw [hw, dotProduct_add]
  have E : Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
      Real.pi * I * (w ⬝ᵥ N *ᵥ w) = Real.pi * I * (x ⬝ᵥ y - m₁ ⬝ᵥ m₂) +
        (Real.pi * I * (m₁ ⬝ᵥ τ *ᵥ m₁) + 2 * Real.pi * I * (m₁ ⬝ᵥ m₂)) := by
    rw [S1, S2Impl, NumberFieldIndepConditionCondition]; ring
  calc exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y)) *
        (s * expInProof_18 τ 0 0 w * exp (Real.pi * I * (w ⬝ᵥ N *ᵥ w)))
      = exp (Real.pi * I * (x ⬝ᵥ τ' *ᵥ x) + 2 * Real.pi * I * (x ⬝ᵥ y) +
          Real.pi * I * (w ⬝ᵥ N *ᵥ w)) * s * expInProof_18 τ 0 0 w := by
        simp only [Complex.exp_add]; ring
    _ = _ := by rw [E, Complex.exp_add]; ring

private abbrev arithmeticAbelianHeights_198 (u : Fin g → ℤ) : Fin g → ℂ := fun j => ((u j : ℤ) : ℂ) / 2

private lemma mulEdivCancelLeftTwoNeZeroGt_2 {w : Fin g → ℤ} (hw : ∀ i, 2 ∣ w i) :
    eqnInProof (fun i => w i / 2) = fun i => ((w i : ℤ) : ℂ) / 2 := by
  ext i
  obtain ⟨k, hk⟩ := hw i
  simp only [eqnInProof, hk, Int.mul_ediv_cancel_left k two_ne_zero]
  push_cast
  ring

private lemma expIdentity_242 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h2 : ArithmeticAbelianHeightsCondition_3 2 γ) (u v : Fin g → ℤ) :
    ∃ ε : ℂ, ε ≠ 0 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∀ s : ℂ,
      ExpMatrixCondition γ τ s →
        expInProof_18 (matrixInProof_64 γ τ) (arithmeticAbelianHeights_198 u) (arithmeticAbelianHeights_198 v) 0 =
          ε * s * expInProof_18 τ (arithmeticAbelianHeights_198 u) (arithmeticAbelianHeights_198 v) 0 := by
  set castInProof_2 := matrixInProof_244 γ.toBlocks₁₁ with hasCompactSupportInProof_5
  set Bc := matrixInProof_244 γ.toBlocks₁₂ with hBc
  set Cc := matrixInProof_244 γ.toBlocks₂₁ with hCc
  set Dc := matrixInProof_244 γ.toBlocks₂₂ with hDrestrict
  have hm : ∀ X : Matrix (Fin g) (Fin g) ℤ,
      matrixInProof_244 (X - 1) = matrixInProof_244 X - 1 := fun X => by
    ext a b
    by_cases h : a = b <;> simp [matrixInProof_244, h]
  have logHeightLeFinrank : ∀ (X : Matrix (Fin g) (Fin g) ℤ), (∀ i j, 2 ∣ X i j) → ∀ (p : Fin g → ℤ) i,
      2 ∣ (X *ᵥ p) i := fun X hX p i => by
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (hX i j).mul_right _
  have hD : ∀ i j, 2 ∣ (γ.toBlocks₂₂ - 1) i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inr j)
    simpa [toBlocks₂₂, Matrix.one_apply, Matrix.sub_apply] using this
  have hA : ∀ i j, 2 ∣ (γ.toBlocks₁₁ - 1) i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inl j)
    simpa [toBlocks₁₁, Matrix.one_apply, Matrix.sub_apply] using this
  have hC : ∀ i j, 2 ∣ γ.toBlocks₂₁ i j := fun i j => by
    have := h2 (Sum.inr i) (Sum.inl j)
    simpa [toBlocks₂₁] using this
  have hB : ∀ i j, 2 ∣ γ.toBlocks₁₂ i j := fun i j => by
    have := h2 (Sum.inl i) (Sum.inr j)
    simpa [toBlocks₁₂] using this
  set submatrixEqMul : Fin g → ℤ := (γ.toBlocks₂₂ - 1) *ᵥ u - γ.toBlocks₂₁ *ᵥ v with hkv
  set lv : Fin g → ℤ := (γ.toBlocks₁₁ - 1) *ᵥ v - γ.toBlocks₁₂ *ᵥ u with hlv
  have hk2Impl : ∀ i, 2 ∣ submatrixEqMul i := fun i => by
    rw [hkv, Pi.sub_apply]; exact dvd_sub (logHeightLeFinrank _ hD u i) (logHeightLeFinrank _ hC v i)
  have hl2Impl : ∀ i, 2 ∣ lv i := fun i => by
    rw [hlv, Pi.sub_apply]; exact dvd_sub (logHeightLeFinrank _ hA v i) (logHeightLeFinrank _ hB u i)
  set k : Fin g → ℤ := fun i => submatrixEqMul i / 2
  set l : Fin g → ℤ := fun i => lv i / 2
  set x : Fin g → ℂ := arithmeticAbelianHeights_198 u + eqnInProof k with hxdef
  set y : Fin g → ℂ := arithmeticAbelianHeights_198 v + eqnInProof l with hydef
  have hcast : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (p : Fin g → ℤ),
      (fun i => (((X *ᵥ p) i : ℤ) : ℂ) / 2) = matrixInProof_244 X *ᵥ arithmeticAbelianHeights_198 p := by
    intro X p; ext i
    simp only [mulVec, dotProduct, matrixInProof_244, Matrix.map_apply, arithmeticAbelianHeights_198]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hxe : x = Dc *ᵥ arithmeticAbelianHeights_198 u - Cc *ᵥ arithmeticAbelianHeights_198 v := by
    rw [hxdef, mulEdivCancelLeftTwoNeZeroGt_2 hk2Impl]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₂₂ - 1) u) i
    have h2' := congrFun (hcast γ.toBlocks₂₁ v) i
    simp only [hkv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, hDrestrict, hCc]
    simp only [Pi.sub_apply, arithmeticAbelianHeights_198]
    ring
  have hyeImpl : y = castInProof_2 *ᵥ arithmeticAbelianHeights_198 v - Bc *ᵥ arithmeticAbelianHeights_198 u := by
    rw [hydef, mulEdivCancelLeftTwoNeZeroGt_2 hl2Impl]
    ext i
    have h1 := congrFun (hcast (γ.toBlocks₁₁ - 1) v) i
    have h2' := congrFun (hcast γ.toBlocks₁₂ u) i
    simp only [hlv, Pi.sub_apply, Int.cast_sub, Pi.add_apply] at h1 h2' ⊢
    rw [sub_div, h1, h2', hm, sub_mulVec, one_mulVec, hasCompactSupportInProof_5, hBc]
    simp only [Pi.sub_apply, arithmeticAbelianHeights_198]
    ring
  refine ⟨exp (-(2 * Real.pi * I * (x ⬝ᵥ eqnInProof l))) *
    exp (Real.pi * I * (x ⬝ᵥ y - arithmeticAbelianHeights_198 u ⬝ᵥ arithmeticAbelianHeights_198 v)), by
      exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), fun τ hτ s hs => ?_⟩
  obtain ⟨dvdTrans_4, -, hP₁, hP₂, hQ, hN⟩ := siegelEqMatrix castToBlocks_2 hγ hτ
  have hs' : ∀ w, expInProof_18 (matrixInProof_70 γ τ) 0 0 ((matrixInProof_79 γ τ)⁻¹ᵀ *ᵥ w) *
      exp (-(Real.pi * I * (w ⬝ᵥ (Ccᵀ * (matrixInProof_79 γ τ)⁻¹ᵀ) *ᵥ w))) =
        s * expInProof_18 τ 0 0 w := fun w => hs w
  change expInProof_18 (matrixInProof_70 γ τ) (arithmeticAbelianHeights_198 u) (arithmeticAbelianHeights_198 v) 0 = _
  generalize (matrixInProof_79 γ τ)⁻¹ᵀ = P at hs' hP₁ hP₂ hQ hN
  generalize matrixInProof_70 γ τ = τ' at hs' hP₁ hP₂ dvdTrans_4 ⊢
  have hPCImpl : Pᵀ * Cc = Ccᵀ * P := by
    have := hN.eq
    rw [transpose_mul, transpose_transpose] at this
    exact this
  have elimInProof_170 : Pᵀ * Dc + Pᵀ * Cc * τ = 1 := by
    have := congrArg transpose hQ
    simp only [transpose_mul, transpose_add, transpose_transpose, transpose_one, hτ.1.eq,
      Matrix.mul_add, ← Matrix.mul_assoc] at this
    exact this
  have hdInProof : Pᵀ * Dc = 1 - Ccᵀ * P * τ := by
    rw [← elimInProof_170, ← hPCImpl]; abel
  have hx : τ' *ᵥ x + y = P *ᵥ (τ *ᵥ arithmeticAbelianHeights_198 u + arithmeticAbelianHeights_198 v) := by
    rw [hxe, hyeImpl, mulVec_add, mulVec_mulVec, hP₂, hP₁]
    simp only [mulVec_sub, sub_mulVec, mulVec_mulVec]
    abel
  have hy : Pᵀ *ᵥ x = arithmeticAbelianHeights_198 u - (Ccᵀ * P) *ᵥ (τ *ᵥ arithmeticAbelianHeights_198 u + arithmeticAbelianHeights_198 v) := by
    rw [hxe, mulVec_sub, mulVec_mulVec, mulVec_mulVec, hdInProof, hPCImpl]
    simp only [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec]
    abel
  have key := expIdentity_293 hτ.1 dvdTrans_4.1 s hs' _ _ x y hx hy
  have hshift : expInProof_18 τ' x y 0 =
      exp (2 * Real.pi * I * (x ⬝ᵥ eqnInProof l)) * expInProof_18 τ' (arithmeticAbelianHeights_198 u) (arithmeticAbelianHeights_198 v) 0 := by
    rw [hydef, expIdentity_30, hxdef, expIdentity_28]
  have hfin : expInProof_18 τ' (arithmeticAbelianHeights_198 u) (arithmeticAbelianHeights_198 v) 0 =
      exp (-(2 * Real.pi * I * (x ⬝ᵥ eqnInProof l))) * expInProof_18 τ' x y 0 := by
    rw [hshift, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  rw [hfin, key]
  ring

private lemma expIdentity_309 (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g 2) :
    expInProof 2 τ c = expInProof_18 τ (arithmeticAbelianHeights_198 fun j => ((c.1 j : ℕ) : ℤ))
      (arithmeticAbelianHeights_198 fun j => ((c.2 j : ℕ) : ℤ)) 0 := by
  unfold expInProof
  rw [expIdentity_22]
  congr 1 <;> ext j <;> simp [arithmeticAbelianHeights_12, arithmeticAbelianHeights_198]

private lemma posDefMem {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    τ ∈ matrixInProof_141 g := by
  have h : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]; ext i j; simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [h]
  exact hτ.2.add hτ.2

private lemma convexMatrix_2 : Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | SiegelImpl τ} := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add (hy.1.smul b), ?_⟩
  have hmapImpl : (a • x + b • y).map Complex.im = a • x.map Complex.im + b • y.map Complex.im := by
    ext i j; simp
  rw [hmapImpl]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (hx.2.smul ha').add_posSemidef (hy.2.posSemidef.smul hb)
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy.2

private lemma continuousOnMatrix_6 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (matrixInProof_64 γ) {τ : Matrix (Fin g) (Fin g) ℂ | SiegelImpl τ} := by
  intro τ hτ
  have hdetImpl : IsUnit (matrixInProof_87 γ τ).det := (castToBlocks_2 g γ hγ τ hτ).1
  have hden : Continuous (matrixInProof_87 γ) := by
    unfold matrixInProof_87
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (matrixInProof_87 γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (matrixInProof_87 γ τ).det := by
      have := NormedRing.inverse_continuousAt hdetImpl.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have hnum : Continuous fun σ : Matrix (Fin g) (Fin g) ℂ =>
      (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * σ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂ :=
    (continuous_const.matrix_mul continuous_id).add continuous_const
  have : ContinuousAt (matrixInProof_64 γ) τ := by
    unfold matrixInProof_64
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt

theorem dvdReflTwoPos : MatrixSymplecticGroupCondition_7 := by
  classical
  intro g γ hγ h2
  obtain ⟨σ, ζ, -, hmodImpl⟩ :=
    addIdentity_473 castToBlocks_2 g 2 (dvd_refl 2) two_pos γ hγ
  choose ε hε0 hε using fun c : CharZeroDerivationRankGermData g 2 => expIdentity_242 hγ h2
    (fun j => ((c.1 j : ℕ) : ℤ)) (fun j => ((c.2 j : ℕ) : ℤ))
  have hθ : ∀ τ, SiegelImpl τ → ∀ s, ExpMatrixCondition γ τ s → ∀ c,
      expInProof 2 (matrixInProof_64 γ τ) c = ε c * s * expInProof 2 τ c := by
    intro τ hτ s hs c
    rw [expIdentity_309, expIdentity_309]
    exact hε c τ hτ s hs
  have hdetImpl : ∀ τ, SiegelImpl τ → (matrixInProof_87 γ τ).det ≠ 0 := fun τ hτ =>
    (castToBlocks_2 g γ hγ τ hτ).1.ne_zero
  set T : Matrix (CharZeroDerivationRankGermData g 2) (CharZeroDerivationRankGermData g 2) ℂ :=
    fun c d => if d = σ c then ζ c / ε c else 0 with hT
  set S : Set ℂ := ((T.charpoly.roots.map fun r => r ^ 2).toFinset : Set ℂ) with hS
  have hSfinImpl : S.Finite := Finset.finite_toSet _
  have hvalImpl : ∀ τ, SiegelImpl τ → ∀ s, ExpMatrixCondition γ τ s →
      s ^ 2 / (matrixInProof_87 γ τ).det ∈ S := by
    intro τ hτ s hs
    obtain ⟨h, hh2Impl, hrel⟩ := hmodImpl τ hτ
    have hd := hdetImpl τ hτ
    have hPowEqDet : h ^ 2 = (matrixInProof_87 γ τ).det := hh2Impl
    have listHeightLog : h ≠ 0 := by
      rintro rfl
      exact hd (by rw [← hPowEqDet]; ring)
    set V : CharZeroDerivationRankGermData g 2 → ℂ := fun c => expInProof 2 τ c with hV
    obtain ⟨c₀, hc₀⟩ := hzeroSiegel g 2 (dvd_refl 2) two_pos τ hτ
    have hV0 : V ≠ 0 := fun h0 => hc₀ (congrFun h0 c₀)
    have dvdRefl : T *ᵥ V = (s / h) • V := by
      ext c
      have e1 := hθ τ hτ s hs c
      have e2 := hrel c
      have e : ε c * s * V c = h * ζ c * V (σ c) := by
        rw [hV]; rw [← e1]; exact e2
      simp only [mulVec, dotProduct, hT, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (hε0 c) listHeightLog]
      linear_combination -e
    have hkerImpl : (Matrix.scalar _ (s / h) - T) *ᵥ V = 0 := by
      have hscImpl : (Matrix.scalar (CharZeroDerivationRankGermData g 2) (s / h)) *ᵥ V = (s / h) • V := by
        ext c; simp [Matrix.scalar_apply, mulVec_diagonal]
      rw [sub_mulVec, hscImpl, dvdRefl, sub_self]
    have hdet0 : (Matrix.scalar _ (s / h) - T).det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff).1 ⟨V, hV0, hkerImpl⟩
    have oneLeExpExp : s / h ∈ T.charpoly.roots := by
      rw [Polynomial.mem_roots (T.charpoly_monic.ne_zero), Polynomial.IsRoot, eval_charpoly]
      exact hdet0
    have : s ^ 2 / (matrixInProof_87 γ τ).det = (s / h) ^ 2 := by
      rw [← hPowEqDet]; field_simp
    rw [this, hS]
    simp only [Finset.coe_sort_coe, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_coe]
    exact ⟨s / h, oneLeExpExp, rfl⟩
  have huniq : ∀ τ, SiegelImpl τ → ∀ s s', ExpMatrixCondition γ τ s → ExpMatrixCondition γ τ s' →
      s = s' := by
    intro τ hτ s s' hs hs'
    obtain ⟨c₀, hc₀⟩ := hzeroSiegel g 2 (dvd_refl 2) two_pos τ hτ
    have e := (hθ τ hτ s hs c₀).symm.trans (hθ τ hτ s' hs' c₀)
    exact mul_left_cancel₀ (hε0 c₀) (mul_right_cancel₀ hc₀ e)
  set F : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if hτ : SiegelImpl τ then
    (sDistinct_3 hγ h2 hτ).choose ^ 2 / (matrixInProof_87 γ τ).det else 0 with hArgIdentity
  have hF : ∀ τ (hτ : SiegelImpl τ) s, ExpMatrixCondition γ τ s →
      F τ = s ^ 2 / (matrixInProof_87 γ τ).det := by
    intro τ hτ s hs
    rw [hArgIdentity]
    simp only [dif_pos hτ]
    rw [huniq τ hτ _ s (sDistinct_3 hγ h2 hτ).choose_spec.2 hs]
  have hdc : Continuous fun τ => (matrixInProof_87 γ τ).det := by
    unfold matrixInProof_87
    exact ((continuous_const.matrix_mul continuous_id).add continuous_const).matrix_det
  have hcont : ContinuousOn F {τ | SiegelImpl τ} := by
    intro τ₀ isSymmInProof_32
    obtain ⟨c₀, hc₀⟩ := hzeroSiegel g 2 (dvd_refl 2) two_pos τ₀ isSymmInProof_32
    have hPolynomialEqZero_3 : ContinuousOn (fun τ => expInProof 2 τ c₀) {τ | SiegelImpl τ} :=
      ((lamBound_47 g 2).1 c₀).2.mono fun τ hτ => posDefMem hτ
    have hContinuousOnIdentity_25 : ContinuousOn (fun τ => expInProof 2 (matrixInProof_64 γ τ) c₀) {τ | SiegelImpl τ} :=
      ((lamBound_47 g 2).1 c₀).2.comp (continuousOnMatrix_6 hγ)
        fun τ hτ => posDefMem (castToBlocks_2 g γ hγ τ hτ).2.1
    set G : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ =>
      (expInProof 2 (matrixInProof_64 γ τ) c₀ / (ε c₀ * expInProof 2 τ c₀)) ^ 2 /
        (matrixInProof_87 γ τ).det with hGdef
    have hG : ContinuousWithinAt G {τ | SiegelImpl τ} τ₀ :=
      (((hContinuousOnIdentity_25 τ₀ isSymmInProof_32).div (continuousWithinAt_const.mul (hPolynomialEqZero_3 τ₀ isSymmInProof_32))
        (mul_ne_zero (hε0 c₀) hc₀)).pow 2).div hdc.continuousWithinAt (hdetImpl τ₀ isSymmInProof_32)
    have hFG : ∀ τ, SiegelImpl τ → expInProof 2 τ c₀ ≠ 0 → F τ = G τ := by
      intro τ hτ hNeInProof
      obtain ⟨s, -, hs⟩ := sDistinct_3 hγ h2 hτ
      rw [hF τ hτ s hs, hGdef]
      simp only
      rw [hθ τ hτ s hs c₀]
      have hq : ε c₀ * s * expInProof 2 τ c₀ / (ε c₀ * expInProof 2 τ c₀) = s := by
        rw [div_eq_iff (mul_ne_zero (hε0 c₀) hNeInProof)]; ring
      rw [hq]
    have hNeInProof : ∀ᶠ τ in nhdsWithin τ₀ {τ | SiegelImpl τ}, expInProof 2 τ c₀ ≠ 0 :=
      (hPolynomialEqZero_3 τ₀ isSymmInProof_32).eventually (isOpen_compl_singleton.mem_nhds hc₀)
    have logHeightLeFinrank : F =ᶠ[nhdsWithin τ₀ {τ | SiegelImpl τ}] G := by
      filter_upwards [self_mem_nhdsWithin, hNeInProof] with τ hτ hAlgebraMapDistinct_5
      exact hFG τ hτ hAlgebraMapDistinct_5
    exact hG.congr_of_eventuallyEq logHeightLeFinrank (hFG τ₀ isSymmInProof_32 hc₀)
  have hSiegelEqBy : SiegelImpl (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
    refine ⟨Matrix.isSymm_one.smul I, ?_⟩
    have h1 : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [h1]
    exact Matrix.PosDef.one
  have hmaps : Set.MapsTo F {τ | SiegelImpl τ} S := fun τ hτ => by
    obtain ⟨s, -, hs⟩ := sDistinct_3 hγ h2 hτ
    rw [hF τ hτ s hs]
    exact hvalImpl τ hτ s hs
  refine ⟨F (I • 1), fun τ hτ s hs => ?_⟩
  have hc := convexMatrix_2.isPreconnected.constant_of_mapsTo hSfinImpl.isDiscrete hcont hmaps hτ hSiegelEqBy
  rw [← hc, hF τ hτ s hs, div_mul_cancel₀ _ (hdetImpl τ hτ)]

end Arithmetic.AbelianHeights


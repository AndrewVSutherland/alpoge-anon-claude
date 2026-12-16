module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ToNatEmodNonneg

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex FinjImageSubsetTheory

variable {g : ℕ}

private def ToEmbeddingMatrixCondition (g M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
    (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
    (∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
      BijOnCondition M (T.map σ.toEmbedding)) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧
        ∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c)

private lemma finjInjective (hsym : MatrixExpCondition_2) {M : ℕ} (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (p q : CharZeroDerivationRankGermData g M → Fin g → ℤ)
    (ξ : CharZeroDerivationRankGermData g M → ℂ) (hξ : ∀ c, ξ c ^ (8 * M ^ 2) = 1)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ p c j - p c' j) → (∀ j, (M : ℤ) ∣ q c j - q c' j) → c = c')
    (eqnCondition_7 : ∀ c, EqnCondition_4 M c → ∀ j, (M : ℤ) ∣ 4 * p c j ∧ (M : ℤ) ∣ 4 * q c j)
    (hMap_294 : ∀ c c', EqnCondition_4 M c → EqnCondition_4 M c' →
      (∀ j, (2 : ℤ) ∣ 4 * p c j / M - 4 * p c' j / M) →
      (∀ j, (2 : ℤ) ∣ 4 * q c j / M - 4 * q c' j / M) → eqnInProof_2 M c = eqnInProof_2 M c')
    (hf : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ h : ℂ,
      h ^ 2 = (matrixInProof_79 γ τ).det ∧ ∀ c, expInProof M (matrixInProof_70 γ τ) c =
        h * ξ c * expInProof_26 τ (fun j => (p c j : ℝ) / M) (fun j => (q c j : ℝ) / M)) :
    ToEmbeddingMatrixCondition g M γ := by
  let f : CharZeroDerivationRankGermData g M → CharZeroDerivationRankGermData g M :=
    fun c => (toNatEmodNonneg_2 M hM (p c), toNatEmodNonneg_2 M hM (q c))
  have finj : Function.Injective f := by
    intro c c' hcc
    simp only [f, Prod.mk.injEq] at hcc
    apply hinj
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.1
      simp only [toNatOfNonnegEmodNonnegEq] at e
      exact Int.ModEq.dvd e.symm
    · intro j
      have e := congrArg (fun v => ((v j : ℕ) : ℤ)) hcc.2
      simp only [toNatOfNonnegEmodNonnegEq] at e
      exact Int.ModEq.dvd e.symm
  have hq : ∀ c, EqnCondition_4 M c → EqnCondition_4 M (f c) := by
    intro c hc j
    obtain ⟨h1, h2⟩ := eqnCondition_7 c hc j
    have e1 := (mulIdentity_699 hM h1).1
    have e2 := (mulIdentity_699 hM h2).1
    rw [← toNatOfNonnegEmodNonnegEq hM (p c) j] at e1
    rw [← toNatOfNonnegEmodNonnegEq hM (q c) j] at e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  have hclImpl : ∀ c c', EqnCondition_4 M c → EqnCondition_4 M c' →
      eqnInProof_2 M (f c) = eqnInProof_2 M (f c') → eqnInProof_2 M c = eqnInProof_2 M c' := by
    intro c c' hc hc' h
    obtain ⟨h1, h2⟩ := (mulIff_38 _ _).mp h
    apply hMap_294 c c' hc hc'
    · intro j
      have h := h1 j
      have e1 := (mulIdentity_699 hM (eqnCondition_7 c hc j).1).2
      have e2 := (mulIdentity_699 hM (eqnCondition_7 c' hc' j).1).2
      simp only [f, toNatOfNonnegEmodNonnegEq] at h
      generalize 4 * (p c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (p c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * p c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * p c' j / (M : ℤ) = B' at e2 ⊢
      omega
    · intro j
      have h := h2 j
      have e1 := (mulIdentity_699 hM (eqnCondition_7 c hc j).2).2
      have e2 := (mulIdentity_699 hM (eqnCondition_7 c' hc' j).2).2
      simp only [f, toNatOfNonnegEmodNonnegEq] at h
      generalize 4 * (q c j % (M : ℤ)) / (M : ℤ) = A at h e1
      generalize 4 * (q c' j % (M : ℤ)) / (M : ℤ) = A' at h e2
      generalize 4 * q c j / (M : ℤ) = B at e1 ⊢
      generalize 4 * q c' j / (M : ℤ) = B' at e2 ⊢
      omega
  refine ⟨Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩,
    fun c => ξ c * exp (2 * Real.pi * I * (((fun j => ((p c j % M : ℤ) : ℝ) / M) ⬝ᵥ
      fun j => ((q c j / M : ℤ) : ℝ) : ℝ) : ℂ)), fun c => ?_, fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [mul_pow, hξ, one_mul]
    exact expEqOne_9 M (fun j => p c j % M) (fun j => q c j / M)
  · have e : T.map (Equiv.ofBijective f ⟨finj, Finite.injective_iff_surjective.mp finj⟩).toEmbedding
        = T.image f := by
      rw [Finset.map_eq_image]
      rfl
    rw [e]
    exact imageInProof_6 f finj hq hclImpl T hT
  · obtain ⟨h, hh, hc⟩ := hf τ hτ
    refine ⟨h, hh, fun c => ?_⟩
    rw [hc, expIdentity_114 hsym hM]
    simp only [mul_assoc]
    rfl

private lemma matrixToBlocks_4 (M : ℕ) : ToEmbeddingMatrixCondition g M 1 := by
  have h11Impl : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_pow _, fun T hT => by simpa using hT,
    fun τ _ => ⟨1, ?_, fun c => ?_⟩⟩
  · simp [matrixEqOne_68]
  · simp [matrixInProof_70, matrixInProof_98, matrixEqOne_68, h11Impl, h12]

private lemma htHf (hact : MatrixSymplecticGroupCondition) {M : ℕ}
    {γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) (h' : ToEmbeddingMatrixCondition g M γ')
    (h : ToEmbeddingMatrixCondition g M γ) : ToEmbeddingMatrixCondition g M (γ' * γ) := by
  obtain ⟨σ', ζ', hζ', ht', hf'⟩ := h'
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  refine ⟨σ'.trans σ, fun c => ζ' c * ζ (σ' c), fun c => by rw [mul_pow, hζ', hζ, one_mul],
    fun T hT => ?_, fun τ hτ => ?_⟩
  · rw [Equiv.trans_toEmbedding, ← Finset.map_map]
    exact ht _ (ht' T hT)
  obtain ⟨hu, hs, hcomp⟩ := hact g γ hγ τ hτ
  obtain ⟨k, hk, realInProof_40⟩ := hf τ hτ
  obtain ⟨k', hk', hToF⟩ := hf' _ hs
  refine ⟨k' * k, ?_, fun c => ?_⟩
  · rw [matrixToBlocks _ _ _ hu, det_mul, mul_pow, hk', hk]
  · rw [hcomp γ' hγ', hToF, realInProof_40, Equiv.trans_apply]
    ring

private lemma zeroPowZeroNeOne_2 (hact : MatrixSymplecticGroupCondition) {M : ℕ} (hM : 0 < M)
    {γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hδ : δ ∈ symplecticGroup (Fin g) ℤ) (hMulEqOne_6 : γ * δ = 1) (h : ToEmbeddingMatrixCondition g M γ) :
    ToEmbeddingMatrixCondition g M δ := by
  obtain ⟨σ, ζ, hζ, ht, hf⟩ := h
  have hValueNonneg_2 : ∀ c, ζ c ≠ 0 := by
    intro c h0
    have := hζ c
    rw [h0, zero_pow (by positivity)] at this
    exact zero_ne_one this
  refine ⟨σ.symm, fun d => (ζ (σ.symm d))⁻¹, fun d => by rw [inv_pow, hζ, inv_one],
    toEmbeddingInProof σ ht, fun τ hτ => ?_⟩
  obtain ⟨hSubmoduleDepEqPowBound, hsδ, hFinj_5⟩ := hact g δ hδ τ hτ
  obtain ⟨hFinj_4, -, -⟩ := hact g γ hγ _ hsδ
  have hback : matrixInProof_70 γ (matrixInProof_70 δ τ) = τ := by
    rw [← hFinj_5 γ hγ, hMulEqOne_6]
    have h11Impl : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
      ext i j
      simp [toBlocks₁₁, one_apply]
    have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
      ext i j
      simp [toBlocks₁₂, one_apply]
    simp [matrixInProof_70, matrixInProof_98, matrixEqOne_68, h11Impl, h12]
  obtain ⟨k, hk, realInProof_40⟩ := hf _ hsδ
  rw [hback] at realInProof_40
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hk
    exact hFinj_4.ne_zero hk.symm
  have hIdealIdentity_4 := matrixToBlocks γ δ τ hSubmoduleDepEqPowBound
  rw [hMulEqOne_6, matrixEqOne_68] at hIdealIdentity_4
  have hdetImpl := congrArg Matrix.det hIdealIdentity_4
  rw [det_one, det_mul, ← hk] at hdetImpl
  refine ⟨k⁻¹, ?_, fun d => ?_⟩
  · rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right hdetImpl.symm
  · have e := realInProof_40 (σ.symm d)
    rw [Equiv.apply_symm_apply] at e
    rw [e]
    field_simp [hValueNonneg_2 (σ.symm d), hk0Impl]

private lemma expExpNatMul (hinv : MatrixSiegelCondition_94) (hsym : MatrixExpCondition_2)
    {M : ℕ} (hM : 0 < M) : ToEmbeddingMatrixCondition g M (J (Fin g) ℤ) := by
  have e1 : exp (Real.pi / 4 * I) ^ 2 = I := by
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  set κ : ℂ := exp (Real.pi / 4 * I) ^ g with hκ
  have hValueNonneg_22 : κ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hCardBound_13 : κ ^ 2 = I ^ g := by rw [hκ, ← pow_mul, mul_comm g 2, pow_mul, e1]
  have hMulEqLeTrans_7 : κ ^ 8 = 1 := by
    rw [show 8 = 2 * 4 from rfl, pow_mul, hCardBound_13, ← pow_mul, mul_comm g 4, pow_mul,
      Complex.I_pow_four, one_pow]
  have hden : ∀ τ, matrixInProof_79 (J (Fin g) ℤ) τ = τ := by
    intro τ
    simp [matrixInProof_79, J]
  have hact : ∀ τ, matrixInProof_70 (J (Fin g) ℤ) τ = -τ⁻¹ := by
    intro τ
    have hm : ((-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ)) = -1 := by
      ext i j
      by_cases h : i = j <;> simp [one_apply, h]
    rw [matrixInProof_70, hden]
    simp [matrixInProof_98, J, hm]
  have hdvd : ∀ c : CharZeroDerivationRankGermData g M, EqnCondition_4 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply finjInjective hsym hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c => κ⁻¹ * exp (2 * Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M : ℝ) : ℂ)))
  · intro c
    rw [mul_pow, expEqOne_13 hM, inv_pow, show 8 * M ^ 2 = 8 * M ^ 2 from rfl, pow_mul,
      hMulEqLeTrans_7, one_pow, inv_one, one_mul]
  · intro c c' h1 h2
    refine Prod.ext (funext fun j => ?_) (funext fun j => xEqY_47 (h1 j))
    have := h2 j
    rw [neg_sub_neg] at this
    exact (xEqY_47 this).symm
  · intro c hc j
    refine ⟨(hdvd c hc j).2, ?_⟩
    rw [mul_neg]
    exact (dvd_neg).mpr (hdvd c hc j).1
  · intro c c' hc hc' h1 h2
    rw [mulIff_38]
    refine ⟨fun j => ?_, h1⟩
    have := h2 j
    simp only [mul_neg] at this
    rw [Int.neg_ediv_of_dvd (hdvd c hc j).1, Int.neg_ediv_of_dvd (hdvd c' hc' j).1,
      neg_sub_neg] at this
    exact dvd_sub_comm.mp this
  · intro τ hτ
    obtain ⟨h, hh, hθ⟩ := hinv g τ hτ
    refine ⟨h * κ, ?_, fun c => ?_⟩
    · rw [hden, mul_pow, hh, hCardBound_13, det_neg, det_smul, Fintype.card_fin]
      calc (-1 : ℂ) ^ g * (I ^ g * τ.det) * I ^ g = ((-1) * I * I) ^ g * τ.det := by ring
        _ = τ.det := by
          rw [show (-1 : ℂ) * I * I = 1 by rw [mul_assoc, I_mul_I]; ring, one_pow, one_mul]
    · rw [hact, (hsym g).2.2, hθ]
      have hneg : -(fun j => ((c.1 j : ℕ) : ℝ) / M) =
          fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [hneg, castNatCastGt_2 c.1, castNatCastGt_2 c.2, mul_assoc h κ, ← mul_assoc κ,
        mul_inv_cancel₀ hValueNonneg_22, one_mul]

private lemma fromBlocksInProof_10 (htrImpl : MatrixSiegelCondition_81)
    (hsym : MatrixExpCondition_2) {M : ℕ} (hM2 : 2 ∣ M) (hM : 0 < M)
    (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    ToEmbeddingMatrixCondition g M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, hm⟩ := hM2
  have hM0Impl : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have realInProof_34 : (M : ℤ) = 2 * m := by exact_mod_cast hm
  have hMultiplicityEqBy : (M : ℝ) = 2 * m := by exact_mod_cast hm
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hden : ∀ τ, matrixInProof_79 (fromBlocks 1 B 0 1) τ = 1 := by
    intro τ
    simp [matrixInProof_79]
  have hact : ∀ τ, matrixInProof_70 (fromBlocks 1 B 0 1) τ = τ + B.map Int.cast := by
    intro τ
    simp [matrixInProof_70, matrixInProof_98, hden]
  have hdvd : ∀ c : CharZeroDerivationRankGermData g M, EqnCondition_4 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  have hOneLePow : ∀ c : CharZeroDerivationRankGermData g M, EqnCondition_4 M c → ∀ j,
      (M : ℤ) ∣ 4 * (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j := by
    intro c hc j
    rw [mulIdentity_681]
    exact mDivisibility_4 B (fun k => (hdvd c hc k).1) j
  have hmBImpl : ∀ j, (M : ℤ) ∣ 4 * (m * B j j) := fun j => ⟨2 * B j j, by rw [realInProof_34]; ring⟩
  have hq4 : ∀ c : CharZeroDerivationRankGermData g M, EqnCondition_4 M c → ∀ j,
      4 * (((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j) / M =
        4 * ((c.2 j : ℕ) : ℤ) / M + (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j + 2 * B j j := by
    intro c hc j
    rw [mul_add, mul_add, Int.add_ediv_of_dvd_right (hmBImpl j),
      Int.add_ediv_of_dvd_right (hOneLePow c hc j), mulIdentity_681,
      mulIdentityMulEdivCancelGt B hM0Impl (fun k => by exact (hdvd c hc k).1),
      show 4 * ((m : ℤ) * B j j) = M * (2 * B j j) by rw [realInProof_34]; ring,
      Int.mul_ediv_cancel_left _ hM0Impl]
  apply finjInjective hsym hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c => exp (-(Real.pi * I *
      (((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ
          fun i => ((B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) i : ℝ) / M : ℝ) +
        ((fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / M) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
  · intro c
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    refine expEqOne_11 (-(4 * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
      B *ᵥ fun j => ((c.1 j : ℕ) : ℤ)) + 4 * M * ((fun j => ((c.1 j : ℕ) : ℤ)) ⬝ᵥ
        fun j => B j j))) ?_
    rw [powIdentity_343, dotProductCastSumGt]
    push_cast
    field_simp
    ring
  · intro c c' h1 h2
    have e1 : c.1 = c'.1 := funext fun j => xEqY_47 (h1 j)
    simp only [e1, add_sub_add_right_eq_sub] at h2
    exact Prod.ext e1 (funext fun j => xEqY_47 (h2 j))
  · intro c hc j
    refine ⟨(hdvd c hc j).1, ?_⟩
    rw [mul_add, mul_add]
    exact dvd_add (dvd_add (hdvd c hc j).2 (hOneLePow c hc j)) (hmBImpl j)
  · intro c c' hc hc' h1 h2
    rw [mulIff_38]
    refine ⟨h1, fun j => ?_⟩
    have h2' := h2 j
    rw [hq4 c hc j, hq4 c' hc' j] at h2'
    have hB2 : (2 : ℤ) ∣ (B *ᵥ fun k => 4 * ((c.1 k : ℕ) : ℤ) / M) j -
        (B *ᵥ fun k => 4 * ((c'.1 k : ℕ) : ℤ) / M) j := by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact mDivisibility_4 B (fun k => h1 k) j
    have := dvd_sub h2' hB2
    convert this using 1
    ring
  · intro τ hτ
    refine ⟨1, by rw [hden, det_one, one_pow], fun c => ?_⟩
    rw [hact, (hsym g).2.2, htrImpl g τ hτ B hB, castNatCastGt_2 c.1, castNatCastGt_2 c.2,
      castInProof_23, one_mul]
    congr 2
    funext j
    simp only [Pi.add_apply]
    push_cast
    have hm0 : (m : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hMultiplicityEqBy
      exact hMr hMultiplicityEqBy
    rw [hMultiplicityEqBy]
    field_simp

private lemma fromBlocksInProof_17 (huni : MatrixSiegelCondition_93)
    (hsym : MatrixExpCondition_2) {M : ℕ} (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ)
    (hU : IsUnit U.det) : ToEmbeddingMatrixCondition g M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hM0Impl : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hUinv : U⁻¹ * U = 1 := nonsing_inv_mul U hU
  have hMulEqMulNonsingInv_2 : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have hEqInProof_39 : (U⁻¹)ᵀ * Uᵀ = 1 := by rw [← transpose_mul, hMulEqMulNonsingInv_2, transpose_one]
  have hden : ∀ τ, matrixInProof_79 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [matrixInProof_79]
  have hV : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map Int.cast)ᵀ := by
    refine inv_eq_left_inv ?_
    rw [← transpose_map]
    refine (castIdentity_2 (R := ℂ) _ _).symm.trans ?_
    rw [← transpose_mul, hUinv, transpose_one, Matrix.map_one] <;> simp
  have hact : ∀ τ, matrixInProof_70 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map Int.cast * τ * (U.map Int.cast)ᵀ := by
    intro τ
    rw [matrixInProof_70, hden, hV]
    simp [matrixInProof_98]
  have hR : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map Int.cast := by
    refine inv_eq_left_inv ?_
    refine (castIdentity_2 (R := ℝ) _ _).symm.trans ?_
    rw [hUinv, Matrix.map_one] <;> simp
  have hdetImpl : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = (((U⁻¹)ᵀ).det : ℂ) :=
    (RingHom.map_det (Int.castRingHom ℂ) ((U⁻¹)ᵀ)).symm
  have hu : IsUnit ((U⁻¹)ᵀ).det := by
    rw [det_transpose]
    exact isUnit_nonsing_inv_det U hU
  obtain ⟨k, hk2Impl, hPowLeT_2⟩ : ∃ k : ℂ, k ^ 2 = (((U⁻¹)ᵀ).det : ℂ) ∧ k ^ 4 = 1 := by
    rcases Int.isUnit_iff.mp hu with h | h
    · exact ⟨1, by simp [h], by simp⟩
    · exact ⟨I, by simp [h], Complex.I_pow_four⟩
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    norm_num at hPowLeT_2
  have hdvd : ∀ c : CharZeroDerivationRankGermData g M, EqnCondition_4 M c → ∀ j,
      (M : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) ∧ (M : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) :=
    fun c hc j => ⟨by exact_mod_cast (hc j).1, by exact_mod_cast (hc j).2⟩
  apply finjInjective hsym hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun _ => k⁻¹)
  · intro c
    rw [inv_pow, show 8 * M ^ 2 = 4 * (2 * M ^ 2) by ring, pow_mul, hPowLeT_2, one_pow, inv_one]
  · intro c c' h1 h2
    exact Prod.ext (funext fun j => xEqY_47 (mDvdSub _ _ hEqInProof_39 h1 j))
      (funext fun j => xEqY_47 (mDvdSub _ _ hMulEqMulNonsingInv_2 h2 j))
  · intro c hc j
    constructor
    · rw [mulIdentity_681]
      exact mDivisibility_4 _ (fun k => (hdvd c hc k).1) j
    · rw [mulIdentity_681]
      exact mDivisibility_4 _ (fun k => (hdvd c hc k).2) j
  · intro c c' hc hc' h1 h2
    rw [mulIff_38]
    constructor
    · refine mDvdSub _ _ hEqInProof_39 (fun j => ?_)
      have := h1 j
      rwa [mulIdentity_681, mulIdentity_681, mulIdentityMulEdivCancelGt _ hM0Impl (fun k => (hdvd c hc k).1),
        mulIdentityMulEdivCancelGt _ hM0Impl (fun k => (hdvd c' hc' k).1)] at this
    · refine mDvdSub _ _ hMulEqMulNonsingInv_2 (fun j => ?_)
      have := h2 j
      rwa [mulIdentity_681, mulIdentity_681, mulIdentityMulEdivCancelGt _ hM0Impl (fun k => (hdvd c hc k).2),
        mulIdentityMulEdivCancelGt _ hM0Impl (fun k => (hdvd c' hc' k).2)] at this
  · intro τ hτ
    refine ⟨k, by rw [hden, hdetImpl, hk2Impl], fun c => ?_⟩
    rw [hact, (hsym g).2.2, huni g τ hτ U hU, hR, castNatCastGt_2 c.1, castNatCastGt_2 c.2,
      ← transpose_map, castInProof_23, castInProof_23, mul_inv_cancel₀ hk0Impl, one_mul]

theorem keySymplecticGroup : ArithmeticAbelianHeightsCondition_341 := by
  intro hinv htrImpl huni hsym hgen hact g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, ToEmbeddingMatrixCondition g M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx : x ∈ Subgroup.closure {γ : symplecticGroup (Fin g) ℤ | γ.1 = J (Fin g) ℤ ∨
      (∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧ γ.1 = fromBlocks 1 B 0 1) ∨
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧ γ.1 = fromBlocks U 0 0 (U⁻¹)ᵀ} := by
    rw [hgen g]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with h | ⟨B, hB, h⟩ | ⟨U, hU, h⟩
    · rw [h]
      exact expExpNatMul hinv hsym hM
    · rw [h]
      exact fromBlocksInProof_10 htrImpl hsym hM2 hM B hB
    · rw [h]
      exact fromBlocksInProof_17 huni hsym hM U hU
  | one => exact matrixToBlocks_4 M
  | mul y z _ _ hy hz => exact htHf hact y.2 z.2 hy hz
  | inv y _ hy =>
    exact zeroPowZeroNeOne_2 hact hM y.2 (y⁻¹).2 (congrArg Subtype.val (mul_inv_cancel y)) hy

end Arithmetic.AbelianHeights

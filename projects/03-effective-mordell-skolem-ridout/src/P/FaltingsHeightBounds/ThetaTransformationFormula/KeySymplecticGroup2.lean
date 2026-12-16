module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition3

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g M : ℕ}

private def MatrixSiegelCondition_193 (M : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) : Prop :=
  ∃ (σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : CharZeroDerivationRankGermData g M → ℂ),
    (∀ c, ‖ζ c‖ = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧
        ∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c)

private lemma toBlocksIdentity_16 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₁ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₁ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma toBlocksIdentity_23 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).toBlocks₂₂ = γ₁.toBlocks₂₁ * γ₂.toBlocks₁₂ + γ₁.toBlocks₂₂ * γ₂.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma castIdentity_2 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

private lemma castInProof_27 {R : Type*} [Ring R] (A B : Matrix (Fin g) (Fin g) ℤ) :
    (A + B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) + B.map (Int.cast : ℤ → R) :=
  Matrix.map_add _ (fun a b => Int.cast_add a b) A B

private lemma matrixIdentity_529 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hD : IsUnit (matrixInProof_79 γ₂ τ).det) :
    matrixInProof_79 (γ₁ * γ₂) τ =
      matrixInProof_79 γ₁ (matrixInProof_70 γ₂ τ) * matrixInProof_79 γ₂ τ := by
  have hinv : (matrixInProof_79 γ₂ τ)⁻¹ * matrixInProof_79 γ₂ τ = 1 :=
    Matrix.nonsing_inv_mul _ hD
  have key : ∀ C E N D : Matrix (Fin g) (Fin g) ℂ, D⁻¹ * D = 1 →
      (C * (N * D⁻¹) + E) * D = C * N + E * D := by
    intro C E N D h
    rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [show matrixInProof_79 γ₁ (matrixInProof_70 γ₂ τ) * matrixInProof_79 γ₂ τ =
    (γ₁.toBlocks₂₁.map (Int.cast : ℤ → ℂ) *
      (matrixInProof_98 γ₂ τ * (matrixInProof_79 γ₂ τ)⁻¹) +
        γ₁.toBlocks₂₂.map (Int.cast : ℤ → ℂ)) * matrixInProof_79 γ₂ τ from rfl,
    key _ _ _ _ hinv]
  simp only [matrixInProof_79, matrixInProof_98, toBlocksIdentity_16, toBlocksIdentity_23,
    castInProof_27, castIdentity_2, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

private lemma matrixEqOne_117 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_79 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [toBlocks₂₁]
  have memComplSingletonIff_2 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [toBlocks₂₂, Matrix.one_apply]
  simp [matrixInProof_79, h21, memComplSingletonIff_2]

private lemma matrixIdentity_1185 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h11Impl : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [toBlocks₁₂]
  simp [matrixInProof_70, matrixEqOne_117, matrixInProof_98, h11Impl, h12]

private lemma expEqOne_22 {z : ℂ} (hz : z.re = 0) : ‖exp z‖ = 1 := by
  rw [Complex.norm_exp, hz, Real.exp_zero]

private lemma powEqNorm_5 (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ w : ℂ, w ^ 2 = z ∧ ‖w‖ = 1 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  refine ⟨w, hw, ?_⟩
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw, hz]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).mp h2

private def toNatEmodNonneg_3 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(u j % M).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma mulIdentity_1241 (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    ((toNatEmodNonneg_3 M hM u j : ℕ) : ℤ) = u j - M * (u j / M) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  simp only [toNatEmodNonneg_3]
  rw [Int.toNat_of_nonneg h1, Int.emod_def]

private lemma addIdentity_1053 (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℝ) / M) =
      (fun j => ((toNatEmodNonneg_3 M hM u j : ℕ) : ℝ) / M) + fun j => ((u j / M : ℤ) : ℝ) := by
  funext j
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := congrArg (fun x : ℤ => (x : ℝ)) (mulIdentity_1241 hM u j)
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at h
  simp only [Pi.add_apply, h]
  field_simp
  ring

private lemma subDivisibility_15 (hM : 0 < M) {u u' : Fin g → ℤ}
    (h : toNatEmodNonneg_3 M hM u = toNatEmodNonneg_3 M hM u') (j : Fin g) : (M : ℤ) ∣ u j - u' j := by
  have h1 := congrArg (fun w => ((w j : ℕ) : ℤ)) h
  simp only [mulIdentity_1241] at h1
  exact ⟨u j / M - u' j / M, by rw [mul_sub]; linarith⟩

private lemma aIdentity_67 {a a' : Fin g → Fin M}
    (h : ∀ j, (M : ℤ) ∣ ((a j : ℕ) : ℤ) - ((a' j : ℕ) : ℤ)) : a = a' := by
  funext j
  apply Fin.ext
  have hmodImpl := Int.modEq_iff_dvd.mpr (h j)
  unfold Int.ModEq at hmodImpl
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a' j).isLt),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (a j).isLt)] at hmodImpl
  exact_mod_cast hmodImpl.symm

private lemma expEqOne_38 (x : ℝ) : ‖exp (2 * Real.pi * I * (x : ℂ))‖ = 1 :=
  expEqOne_22 (by simp)

private lemma normEqMatrix (hS : MatrixExpCondition_2) (hM : 0 < M) (u v : Fin g → ℤ) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      expInProof_26 τ (fun j => (u j : ℝ) / M) (fun j => (v j : ℝ) / M) =
        ζ * expInProof M τ (toNatEmodNonneg_3 M hM u, toNatEmodNonneg_3 M hM v) := by
  obtain ⟨hshift, -, hconst⟩ := hS g
  refine ⟨exp (2 * Real.pi * I * ((fun j => ((toNatEmodNonneg_3 M hM u j : ℕ) : ℝ) / M) ⬝ᵥ
    fun j => ((v j / M : ℤ) : ℝ) : ℝ)), expEqOne_38 _, fun τ => ?_⟩
  have h1 := (hshift τ (fun j => ((toNatEmodNonneg_3 M hM u j : ℕ) : ℝ) / M)
    (fun j => (v j : ℝ) / M) (fun j => u j / M)).1
  have h2 := (hshift τ (fun j => ((toNatEmodNonneg_3 M hM u j : ℕ) : ℝ) / M)
    (fun j => ((toNatEmodNonneg_3 M hM v j : ℕ) : ℝ) / M) (fun j => v j / M)).2
  rw [hconst, addIdentity_1053 hM u, h1, addIdentity_1053 hM v, h2]

private lemma hinjInjective (hS : MatrixExpCondition_2) (hM : 0 < M)
    (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (u v : CharZeroDerivationRankGermData g M → Fin g → ℤ)
    (hinj : ∀ c c', (∀ j, (M : ℤ) ∣ u c j - u c' j) → (∀ j, (M : ℤ) ∣ v c j - v c' j) → c = c')
    (isOfFinOrderInProof_8 : CharZeroDerivationRankGermData g M → ℂ) (isPrimitiveRoot_16 : ∀ c, ‖isOfFinOrderInProof_8 c‖ = 1)
    (hθ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ h : ℂ, h ^ 2 = (matrixInProof_79 γ τ).det ∧ ∀ c,
        expInProof M (matrixInProof_70 γ τ) c =
          h * isOfFinOrderInProof_8 c * expInProof_26 τ (fun j => (u c j : ℝ) / M) (fun j => (v c j : ℝ) / M)) :
    MatrixSiegelCondition_193 M γ := by
  choose ζ₁ hζ₁ hred using fun c => normEqMatrix hS hM (u c) (v c)
  have hinjImpl : Function.Injective
      fun c => (toNatEmodNonneg_3 M hM (u c), toNatEmodNonneg_3 M hM (v c)) := by
    intro c c' hcc
    simp only [Prod.mk.injEq] at hcc
    exact hinj c c' (subDivisibility_15 hM hcc.1) (subDivisibility_15 hM hcc.2)
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinjImpl), fun c => isOfFinOrderInProof_8 c * ζ₁ c,
    fun c => by rw [norm_mul, isPrimitiveRoot_16, hζ₁, one_mul], fun τ hτ => ?_⟩
  obtain ⟨h, hh, hc⟩ := hθ τ hτ
  refine ⟨h, hh, fun c => ?_⟩
  rw [hc, hred, Equiv.ofBijective_apply]
  ring

private lemma normMulOneMul (toBlocksInProof_3 : MatrixSymplecticGroupCondition)
    {γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h₁ : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (h₂ : γ₂ ∈ symplecticGroup (Fin g) ℤ) (P₁ : MatrixSiegelCondition_193 M γ₁)
    (P₂ : MatrixSiegelCondition_193 M γ₂) : MatrixSiegelCondition_193 M (γ₁ * γ₂) := by
  obtain ⟨σ₁, ζ₁, hζ₁, hθ₁⟩ := P₁
  obtain ⟨σ₂, ζ₂, hζ₂, hStarTrivial⟩ := P₂
  refine ⟨σ₁.trans σ₂, fun c => ζ₁ c * ζ₂ (σ₁ c),
    fun c => by rw [norm_mul, hζ₁, hζ₂, one_mul], fun τ hτ => ?_⟩
  obtain ⟨hPowBound_75, hS₂, hcomp⟩ := toBlocksInProof_3 g γ₂ h₂ τ hτ
  obtain ⟨k₁, hk₁, hc₁⟩ := hθ₁ _ hS₂
  obtain ⟨k₂, hk₂, hc₂⟩ := hStarTrivial τ hτ
  refine ⟨k₁ * k₂, ?_, fun c => ?_⟩
  · rw [mul_pow, hk₁, hk₂, ← Matrix.det_mul, matrixIdentity_529 _ _ _ hPowBound_75]
  · rw [hcomp γ₁ h₁, hc₁, hc₂, Equiv.trans_apply]
    ring

private lemma normInvInvOne (toBlocksInProof_3 : MatrixSymplecticGroupCondition)
    {γ γ' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    (hγ' : γ' ∈ symplecticGroup (Fin g) ℤ) (hmul : γ * γ' = 1) (P : MatrixSiegelCondition_193 M γ) :
    MatrixSiegelCondition_193 M γ' := by
  obtain ⟨σ, ζ, hζ, hθ⟩ := P
  refine ⟨σ.symm, fun c => (ζ (σ.symm c))⁻¹, fun c => by rw [norm_inv, hζ, inv_one],
    fun τ hτ => ?_⟩
  obtain ⟨hD', hS', hcomp⟩ := toBlocksInProof_3 g γ' hγ' τ hτ
  obtain ⟨k, hk, hc⟩ := hθ _ hS'
  have hback : matrixInProof_70 γ (matrixInProof_70 γ' τ) = τ := by
    rw [← hcomp γ hγ, hmul, matrixIdentity_1185]
  have hden := congrArg Matrix.det (matrixIdentity_529 γ γ' τ hD')
  rw [hmul, matrixEqOne_117, Matrix.det_one, Matrix.det_mul, ← hk] at hden
  have hk0Impl : k ≠ 0 := by
    rintro rfl
    simp at hden
  refine ⟨k⁻¹, ?_, fun c => ?_⟩
  · rw [inv_pow]
    exact (eq_inv_of_mul_eq_one_right hden.symm).symm
  · have hz : ζ (σ.symm c) ≠ 0 := by
      intro h0
      have := hζ (σ.symm c)
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := hc (σ.symm c)
    rw [hback, Equiv.apply_symm_apply] at this
    rw [this]
    field_simp

private lemma matrixInProof_944 :
    MatrixSiegelCondition_193 M (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  ⟨Equiv.refl _, fun _ => 1, fun _ => norm_one, fun τ _ => ⟨1, by
    rw [matrixEqOne_117, Matrix.det_one, one_pow], fun c => by
    rw [matrixIdentity_1185, Equiv.refl_apply, one_mul, one_mul]⟩⟩

private lemma matrixIdentity_1079 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 (J (Fin g) ℤ) τ = -τ⁻¹ := by
  have h : (-1 : Matrix (Fin g) (Fin g) ℤ).map (Int.cast : ℤ → ℂ) = -1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  simp [matrixInProof_70, matrixInProof_98, matrixInProof_79, Matrix.J, h]

private lemma matrixIdentity_1248 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_79 (J (Fin g) ℤ) τ = τ := by
  simp [matrixInProof_79, Matrix.J]

private lemma hinjInjectiveExp (hInv : MatrixSiegelCondition_94) (hS : MatrixExpCondition_2)
    (hM : 0 < M) : MatrixSiegelCondition_193 M (J (Fin g) ℤ) := by
  obtain ⟨w, hw, hw1⟩ := powEqNorm_5 (I ^ g) (by simp)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  refine hinjInjective hS hM _ (fun c j => ((c.2 j : ℕ) : ℤ))
    (fun c j => -((c.1 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_)
    (fun c => w⁻¹ * exp (2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℝ) / M) ⬝ᵥ
      (fun j => ((c.2 j : ℕ) : ℝ) / M) : ℝ))) (fun c => ?_) (fun τ hτ => ?_)
  · refine Prod.ext (aIdentity_67 fun j => ?_) (aIdentity_67 h1)
    have := (h2 j).neg_right
    convert this using 1
    ring
  · rw [norm_mul, norm_inv, hw1, expEqOne_38, inv_one, one_mul]
  · obtain ⟨h, hh, hθ⟩ := hInv g τ hτ
    refine ⟨h * w, ?_, fun c => ?_⟩
    · rw [matrixIdentity_1248, mul_pow, hh, hw, ← neg_smul, Matrix.det_smul, Fintype.card_fin,
        mul_comm, ← mul_assoc, ← mul_pow]
      simp
    · rw [matrixIdentity_1079, (hS g).2.2, hθ]
      have e1 : (fun j => (((c.2 j : ℕ) : ℤ) : ℝ) / M) = fun j => ((c.2 j : ℕ) : ℝ) / M := by
        funext j
        simp
      have e2 : (fun j => ((-((c.1 j : ℕ) : ℤ) : ℤ) : ℝ) / M) =
          -fun j => ((c.1 j : ℕ) : ℝ) / M := by
        funext j
        simp [neg_div]
      rw [e1, e2]
      field_simp

private lemma matrixFromBlocks_6 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 (fromBlocks 1 B 0 1) τ = τ + B.map (Int.cast : ℤ → ℂ) := by
  simp [matrixInProof_70, matrixInProof_98, matrixInProof_79]

private lemma matrixEqOne_89 (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : matrixInProof_79 (fromBlocks 1 B 0 1) τ = 1 := by
  simp [matrixInProof_79]

private lemma castInProof_23 (L : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℤ) :
    L.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (w j : ℝ) / M) = fun j => ((L *ᵥ w) j : ℝ) / M := by
  funext j
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
    mul_div_assoc]

private lemma fromBlocksInProof_8 (hTr : MatrixSiegelCondition_81) (hS : MatrixExpCondition_2)
    (hM2 : 2 ∣ M) (hM : 0 < M) (B : Matrix (Fin g) (Fin g) ℤ) (hB : B.IsSymm) :
    MatrixSiegelCondition_193 M (fromBlocks 1 B 0 1) := by
  obtain ⟨m, rfl⟩ := hM2
  have hm : (m : ℝ) ≠ 0 := by
    have : 0 < m := by omega
    positivity
  refine hinjInjective hS hM _ (fun c j => ((c.1 j : ℕ) : ℤ))
    (fun c j => ((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j + m * B j j)
    (fun c c' h1 h2 => ?_) (fun c => exp (-(Real.pi * I *
      (((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ B.map (Int.cast : ℤ → ℝ) *ᵥ
        (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) : ℝ) +
      ((fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) ⬝ᵥ fun j => (B j j : ℝ) : ℝ)))))
    (fun c => expEqOne_22 (by simp))
    (fun τ hτ => ⟨1, by rw [matrixEqOne_89, Matrix.det_one, one_pow], fun c => ?_⟩)
  · obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    have ha : a = a' := aIdentity_67 h1
    subst ha
    refine Prod.ext rfl (aIdentity_67 fun j => ?_)
    convert h2 j using 1
    ring
  · have e1 : (fun j => (((c.1 j : ℕ) : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by
      funext j
      simp
    have e2 : (fun j => ((((c.2 j : ℕ) : ℤ) + (B *ᵥ fun k => ((c.1 k : ℕ) : ℤ)) j +
        m * B j j : ℤ) : ℝ) / ((2 * m : ℕ) : ℝ)) =
        (fun j => ((c.2 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + B.map (Int.cast : ℤ → ℝ) *ᵥ
          (fun j => ((c.1 j : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)) + fun j => (B j j : ℝ) / 2 := by
      funext j
      simp only [Pi.add_apply, mulVec, dotProduct, Matrix.map_apply, Int.cast_add, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast, add_div, Finset.sum_div, mul_div_assoc]
      push_cast
      field_simp
    rw [matrixFromBlocks_6, (hS g).2.2, hTr g τ hτ B hB, one_mul, e1, e2]

private lemma mDvdSub (L K : Matrix (Fin g) (Fin g) ℤ) (hKL : K * L = 1)
    (x y : Fin g → ℤ) (h : ∀ j, (M : ℤ) ∣ (L *ᵥ x) j - (L *ᵥ y) j) (j : Fin g) :
    (M : ℤ) ∣ x j - y j := by
  have e : x - y = K *ᵥ (L *ᵥ x - L *ᵥ y) := by
    rw [← Matrix.mulVec_sub, Matrix.mulVec_mulVec, hKL, Matrix.one_mulVec]
  have e' : x j - y j = (K *ᵥ (L *ᵥ x - L *ᵥ y)) j := by rw [← e]; rfl
  rw [e']
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_left (by simpa [mulVec, dotProduct] using h k) _

private lemma fromBlocksInProof_11 (eReal_12 : MatrixSiegelCondition_93) (hS : MatrixExpCondition_2)
    (hM : 0 < M) (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    MatrixSiegelCondition_193 M (fromBlocks U 0 0 (U⁻¹)ᵀ) := by
  have hUV : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU
  have hVU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU
  have hdet' : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det = ((U⁻¹).det : ℂ) := by
    rw [← Matrix.det_transpose (U⁻¹)]
    exact ((Int.castRingHom ℂ).map_det _).symm
  have hdetImpl : ‖(((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ)).det‖ = 1 := by
    rw [hdet']
    rcases Int.isUnit_iff.mp (Matrix.isUnit_nonsing_inv_det U hU) with h | h <;> simp [h]
  obtain ⟨w, hw, hw1⟩ := powEqNorm_5 _ hdetImpl
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hden : ∀ τ : Matrix (Fin g) (Fin g) ℂ, matrixInProof_79 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      ((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ) := by
    intro τ
    simp [matrixInProof_79]
  have hByIdentity_279 : (((U⁻¹)ᵀ).map (Int.cast : ℤ → ℂ))⁻¹ = (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.transpose_map, ← castIdentity_2, ← Matrix.transpose_mul, hVU,
      Matrix.transpose_one, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have hact : ∀ τ : Matrix (Fin g) (Fin g) ℂ, matrixInProof_70 (fromBlocks U 0 0 (U⁻¹)ᵀ) τ =
      U.map (Int.cast : ℤ → ℂ) * τ * (U.map (Int.cast : ℤ → ℂ))ᵀ := by
    intro τ
    rw [matrixInProof_70, hden, hByIdentity_279]
    simp [matrixInProof_98]
  have hByIdentity_131 : (U.map (Int.cast : ℤ → ℝ))⁻¹ = (U⁻¹).map (Int.cast : ℤ → ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [← castIdentity_2, hUV, Matrix.map_one _ Int.cast_zero Int.cast_one]
  refine hinjInjective hS hM _ (fun c => Uᵀ *ᵥ fun j => ((c.1 j : ℕ) : ℤ))
    (fun c => U⁻¹ *ᵥ fun j => ((c.2 j : ℕ) : ℤ)) (fun c c' h1 h2 => ?_) (fun _ => w⁻¹)
    (fun _ => by rw [norm_inv, hw1, inv_one])
    (fun τ hτ => ⟨w, by rw [hw, hden], fun c => ?_⟩)
  · refine Prod.ext (aIdentity_67 (mDvdSub Uᵀ (U⁻¹)ᵀ ?_ _ _ h1))
      (aIdentity_67 (mDvdSub U⁻¹ U hUV _ _ h2))
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  · have e1 : ∀ a : Fin g → Fin M, (fun j => ((a j : ℕ) : ℝ) / M) =
        fun j => ((((a j : ℕ) : ℤ)) : ℝ) / M := by
      intro a
      funext j
      simp
    rw [hact, (hS g).2.2, eReal_12 g τ hτ U hU, hByIdentity_131, ← Matrix.transpose_map, e1, e1,
      castInProof_23, castInProof_23, mul_inv_cancel₀ hw0, one_mul]

public theorem keySymplecticGroup_2 : ArithmeticAbelianHeightsCondition_303 := by
  intro hInv hTr eReal_12 hS leMaxRight toBlocksInProof_3 g M hM2 hM γ hγ
  suffices key : ∀ x : symplecticGroup (Fin g) ℤ, MatrixSiegelCondition_193 M x.1 from key ⟨γ, hγ⟩
  intro x
  have hx := (Subgroup.eq_top_iff' _).mp (leMaxRight g) x
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨B, hB, hy⟩ | ⟨U, hU, hy⟩
    · rw [hy]
      exact hinjInjectiveExp hInv hS hM
    · rw [hy]
      exact fromBlocksInProof_8 hTr hS hM2 hM B hB
    · rw [hy]
      exact fromBlocksInProof_11 eReal_12 hS hM U hU
  | one => exact matrixInProof_944
  | mul y z _ _ hy hz => exact normMulOneMul toBlocksInProof_3 y.2 z.2 hy hz
  | inv y _ hy =>
    have hyyImpl : (y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
        ((y⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := by
      rw [← MulMemClass.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
    exact normInvInvOne toBlocksInProof_3 y.2 (y⁻¹).2 hyyImpl hy

end Arithmetic.AbelianHeights

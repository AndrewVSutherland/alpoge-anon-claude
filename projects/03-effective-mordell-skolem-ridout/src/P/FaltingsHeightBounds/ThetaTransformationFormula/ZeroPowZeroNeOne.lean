module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.ThetaTransformationFormula.Matrix

public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex Filter Topology

variable {g : ℕ}

private theorem matrixPosDef_3 {T : Type*} [TopologicalSpace T] {t₀ : T}
    {F : T → Matrix (Fin g) (Fin g) ℝ} (hF : ContinuousAt F t₀) (hsymm : ∀ t, (F t).IsHermitian)
    (h0 : (F t₀).PosDef) : ∀ᶠ t in 𝓝 t₀, (F t).PosDef := by
  obtain ⟨-, hPowEqPowPos⟩ := posDef_iff_dotProduct_mulVec.mp h0
  have hK : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  have hcont : Continuous fun p : Matrix (Fin g) (Fin g) ℝ × (Fin g → ℝ) => p.2 ⬝ᵥ p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hloc : ∀ᶠ Z in 𝓝 (F t₀), ∀ u ∈ Metric.sphere (0 : Fin g → ℝ) 1, 0 < u ⬝ᵥ Z *ᵥ u := by
    refine hK.eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have hpos : 0 < u ⬝ᵥ F t₀ *ᵥ u := by simpa using hPowEqPowPos hu0
    exact (hcont.tendsto (F t₀, u)).eventually (lt_mem_nhds hpos)
  filter_upwards [hF.eventually hloc] with t ht
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hsymm t, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := ht _ hu
  have heq : (‖x‖⁻¹ • x) ⬝ᵥ F t *ᵥ (‖x‖⁻¹ • x) = ‖x‖⁻¹ ^ 2 * (x ⬝ᵥ F t *ᵥ x) := by
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [heq] at h1
  have h2 : 0 < x ⬝ᵥ F t *ᵥ x := pos_of_mul_pos_right h1 (by positivity)
  simpa using h2

private theorem isHermitianInProof (x : Matrix (Fin g) (Fin g) ℂ) :
    ((x + xᵀ).map Complex.im).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [add_comm]

private theorem twoMulPosDefMem {τ : Matrix (Fin g) (Fin g) ℂ} (h : SiegelImpl τ) :
    τ ∈ matrixInProof_141 g := by
  have hs : τᵀ = τ := h.1
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hs, Matrix.map_add _ Complex.add_im]
  exact h.2.add h.2

private theorem matrixMembership_34 : IsOpen {x : Fin g → Fin g → ℂ | Matrix.of x ∈ matrixInProof_141 g} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : Continuous fun y : Fin g → Fin g → ℂ =>
      ((Matrix.of y + (Matrix.of y)ᵀ).map Complex.im) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  exact matrixPosDef_3 hc.continuousAt (fun y => isHermitianInProof _) hx

private theorem siegel_5 {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (hX : X.IsSymm) :
    ∀ᶠ t : ℂ in 𝓝 0, SiegelImpl (τ + t • X) := by
  have hc : Continuous fun t : ℂ => (τ + t • X).map Complex.im := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hsymm : ∀ t : ℂ, ((τ + t • X).map Complex.im).IsHermitian := fun t =>
    Matrix.IsHermitian.ext fun i j => by
      simp [hτ.1.apply i j, hX.apply i j]
  have h0 : ((τ + (0 : ℂ) • X).map Complex.im).PosDef := by simpa using hτ.2
  filter_upwards [matrixPosDef_3 hc.continuousAt hsymm h0] with t ht
  exact ⟨hτ.1.add (hX.smul t), ht⟩


private theorem toBlocksCast {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
          (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  have h := (SymplecticGroup.mem_iff').1 hγ
  rw [← fromBlocks_toBlocks γ, fromBlocks_transpose, J, fromBlocks_multiply,
    fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero,
    Matrix.neg_mul] at h
  obtain ⟨h1, h2, h3, h4⟩ := fromBlocks_inj.1 h
  have k1Impl := congrArg (Int.castRingHom ℂ).mapMatrix h1
  have k2Impl := congrArg (Int.castRingHom ℂ).mapMatrix h2
  have k3 := congrArg (Int.castRingHom ℂ).mapMatrix h3
  have k4 := congrArg (Int.castRingHom ℂ).mapMatrix h4
  simp only [map_add, map_neg, map_mul, map_zero, map_one, RingHom.mapMatrix_apply,
    Int.coe_castRingHom] at k1Impl k2Impl k3 k4
  refine ⟨add_neg_eq_zero.1 k1Impl, ?_, ?_, add_neg_eq_zero.1 k4⟩
  · rw [← neg_inj, neg_sub, sub_eq_add_neg]
    exact k2Impl
  · rw [sub_eq_add_neg]
    exact k3

private theorem matrixIdentity_639 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ' : τ'.IsSymm)
    (hQ : IsUnit (matrixInProof_79 γ τ).det) (hQ' : IsUnit (matrixInProof_79 γ τ').det)
    (hs : (matrixInProof_70 γ τ').IsSymm) :
    matrixInProof_70 γ τ' - matrixInProof_70 γ τ =
      ((matrixInProof_79 γ τ')⁻¹)ᵀ * (τ' - τ) * (matrixInProof_79 γ τ)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := toBlocksCast hγ
  set A := γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ)
  set B := γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)
  set C := γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ)
  set D := γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)
  have hNatDegreeLeN_2 : matrixInProof_79 γ τ = C * τ + D := rfl
  have hMatrixEqAdd : matrixInProof_79 γ τ' = C * τ' + D := rfl
  have hNdImpl : matrixInProof_98 γ τ = A * τ + B := rfl
  have hPowEqPowLePowLeft_3 : matrixInProof_98 γ τ' = A * τ' + B := rfl
  unfold matrixInProof_70 at hs ⊢
  set Q := matrixInProof_79 γ τ
  set Q' := matrixInProof_79 γ τ'
  set N := matrixInProof_98 γ τ
  set N' := matrixInProof_98 γ τ'
  have hs' : N' * Q'⁻¹ = (Q'⁻¹)ᵀ * N'ᵀ := by
    have := hs
    unfold Matrix.IsSymm at this
    rw [transpose_mul] at this
    exact this.symm
  have hAddBound_19 : Q'ᵀ * (Q'⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ hQ', transpose_one]
  have e1 : Q'ᵀ * ((Q'⁻¹)ᵀ * N'ᵀ) * Q = N'ᵀ * Q := by
    rw [← Matrix.mul_assoc Q'ᵀ, hAddBound_19, Matrix.one_mul]
  have e2 : Q'ᵀ * (N * Q⁻¹) * Q = Q'ᵀ * N := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hQ, Matrix.mul_one]
  have key : Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q = τ' - τ := by
    rw [hs', Matrix.mul_sub, Matrix.sub_mul, e1, e2, hNatDegreeLeN_2, hMatrixEqAdd, hPowEqPowLePowLeft_3, hNdImpl, transpose_add,
      transpose_add, transpose_mul, transpose_mul, hτ'.eq]
    have expand : (τ' * Aᵀ + Bᵀ) * (C * τ + D) - (τ' * Cᵀ + Dᵀ) * (A * τ + B) =
        τ' * (Aᵀ * C - Cᵀ * A) * τ + τ' * (Aᵀ * D - Cᵀ * B) + (Bᵀ * C - Dᵀ * A) * τ +
          (Bᵀ * D - Dᵀ * B) := by
      noncomm_ring
    have addBound : Bᵀ * C - Dᵀ * A = -1 := by rw [← h3]; abel
    rw [expand, h1, sub_self, h2, addBound, h4, sub_self]
    simp [sub_eq_add_neg]
  have hLogLePow_22 : IsUnit Q'ᵀ.det := by rwa [det_transpose]
  have back : N' * Q'⁻¹ - N * Q⁻¹ =
      (Q'ᵀ)⁻¹ * (Q'ᵀ * (N' * Q'⁻¹ - N * Q⁻¹) * Q) * Q⁻¹ := by
    rw [Matrix.mul_assoc Q'ᵀ _ Q, nonsing_inv_mul_cancel_left _ _ hLogLePow_22,
      mul_nonsing_inv_cancel_right _ _ hQ]
  rw [back, key, transpose_nonsing_inv]

private theorem hasDerivAtGtMatrix_2 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ X : Matrix (Fin g) (Fin g) ℂ} (hX : X.IsSymm)
    (hτ : τ.IsSymm) (hQ : IsUnit (matrixInProof_79 γ τ).det)
    (logHeightLeFinrank : ∀ᶠ t : ℂ in 𝓝 0, IsUnit (matrixInProof_79 γ (τ + t • X)).det ∧
      (matrixInProof_70 γ (τ + t • X)).IsSymm) :
    HasDerivAt (fun t : ℂ => Matrix.of.symm (matrixInProof_70 γ (τ + t • X)))
      (Matrix.of.symm (((matrixInProof_79 γ τ)⁻¹)ᵀ * X * (matrixInProof_79 γ τ)⁻¹))
      0 := by
  set Q := matrixInProof_79 γ τ
  have equationInProof : ∀ᶠ t : ℂ in 𝓝[≠] 0,
      slope (fun t : ℂ => Matrix.of.symm (matrixInProof_70 γ (τ + t • X))) 0 t =
        Matrix.of.symm (((matrixInProof_79 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds logHeightLeFinrank, self_mem_nhdsWithin]
      with t ht ht0Impl
    have hsub := matrixIdentity_639 hγ (τ := τ) (τ' := τ + t • X) (hτ.add (hX.smul t)) hQ
      ht.1 ht.2
    rw [slope_def_module, sub_zero, zero_smul, add_zero]
    change t⁻¹ • (matrixInProof_70 γ (τ + t • X) - matrixInProof_70 γ τ) =
      ((matrixInProof_79 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹
    rw [hsub, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      inv_smul_smul₀ (Set.mem_compl_singleton_iff.1 ht0Impl)]
  rw [hasDerivAt_iff_tendsto_slope]
  refine Tendsto.congr'
    (f₁ := fun t : ℂ => Matrix.of.symm (((matrixInProof_79 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹))
    (equationInProof.mono fun t ht => ht.symm) ?_
  have hden : Continuous fun t : ℂ => matrixInProof_79 γ (τ + t • X) := by
    unfold matrixInProof_79
    exact (continuous_const.matrix_mul (continuous_const.add
      (continuous_id.smul continuous_const))).add continuous_const
  have hinv : ContinuousAt Inv.inv (matrixInProof_79 γ (τ + (0 : ℂ) • X)) := by
    rw [zero_smul, add_zero]
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hQ.ne_zero
  have hc : ContinuousAt
      (fun t : ℂ => ((matrixInProof_79 γ (τ + t • X))⁻¹)ᵀ * X * Q⁻¹) 0 :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_const).continuousAt.comp
      (ContinuousAt.comp (g := Inv.inv)
        (f := fun t : ℂ => matrixInProof_79 γ (τ + t • X)) hinv hden.continuousAt)
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  simp only [zero_smul, add_zero] at this
  exact this


private def matrixInProof_651 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (x : Fin g → Fin g → ℂ) : ℂ :=
  expInProof M (Matrix.of x) c

private theorem differentiableAtMatrix (updateInProof_19 : MvPolynomialEvalDualCondition)
    (ofSymmApply : MatrixExpCondition) {M : ℕ} (c : CharZeroDerivationRankGermData g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) : DifferentiableAt ℂ (matrixInProof_651 M c) (Matrix.of.symm τ) := by
  have hfunImpl : matrixInProof_651 M c = fun x => evalDual M 1 (Matrix.of x) c :=
    funext fun x => (ofSymmApply g M _ c).1
  rw [hfunImpl]
  exact ((updateInProof_19 g M 1 c).2.2.1).differentiableAt
    (matrixMembership_34.mem_nhds (show Matrix.of (Matrix.of.symm τ) ∈ matrixInProof_141 g from
      twoMulPosDefMem hτ))

private theorem hasDerivAtGtMatrix {F : (Fin g → Fin g → ℂ) → ℂ} {x : Fin g → Fin g → ℂ}
    (hF : DifferentiableAt ℂ F x) (D : Fin g → Fin g → ℂ) :
    HasDerivAt (fun t : ℂ => F (x + t • D)) (fderiv ℂ F x D) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • D) D 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
  have hF' : HasFDerivAt F (fderiv ℂ F x) (x + (0 : ℂ) • D) := by simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt (0 : ℂ) hl

private theorem fderivIdentity_10 (updateInProof_19 : MvPolynomialEvalDualCondition) (ofSymmApply : MatrixExpCondition)
    {M : ℕ} (c : CharZeroDerivationRankGermData g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (p : arithmeticAbelianHeights g) :
    derivExp M τ c p = fderiv ℂ (matrixInProof_651 M c) (Matrix.of.symm τ)
        (Matrix.of.symm (matrixInProof_67 p)) / (2 * Real.pi * I) := by
  unfold derivExp
  congr 1
  exact (hasDerivAtGtMatrix (differentiableAtMatrix updateInProof_19 ofSymmApply c hτ) _).deriv


private theorem fderivIdentity_62 (updateInProof_19 : MvPolynomialEvalDualCondition) (ofSymmApply : MatrixExpCondition)
    (toBlocksInProof_3 : MatrixSymplecticGroupCondition) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M} {ζ : CharZeroDerivationRankGermData g M → ℂ}
    (hmodImpl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ h : ℂ,
      h ^ 2 = (matrixInProof_79 γ τ).det ∧
        ∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c))
    {τ X : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (hX : X.IsSymm)
    (c c₀ : CharZeroDerivationRankGermData g M) :
    fderiv ℂ (matrixInProof_651 M c) (Matrix.of.symm (matrixInProof_70 γ τ))
          (Matrix.of.symm (((matrixInProof_79 γ τ)⁻¹)ᵀ * X * (matrixInProof_79 γ τ)⁻¹)) *
        (ζ c₀ * expInProof M τ (σ c₀)) +
      expInProof M (matrixInProof_70 γ τ) c *
        (ζ c₀ * fderiv ℂ (matrixInProof_651 M (σ c₀)) (Matrix.of.symm τ) (Matrix.of.symm X)) =
    fderiv ℂ (matrixInProof_651 M c₀) (Matrix.of.symm (matrixInProof_70 γ τ))
          (Matrix.of.symm (((matrixInProof_79 γ τ)⁻¹)ᵀ * X * (matrixInProof_79 γ τ)⁻¹)) *
        (ζ c * expInProof M τ (σ c)) +
      expInProof M (matrixInProof_70 γ τ) c₀ *
        (ζ c * fderiv ℂ (matrixInProof_651 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm X)) := by
  have logHeightLeFinrank := siegel_5 hτ hX
  have hInjBound := hasDerivAtGtMatrix_2 hγ hX hτ.1 (toBlocksInProof_3 g γ hγ τ hτ).1
    (logHeightLeFinrank.mono fun t ht => ⟨(toBlocksInProof_3 g γ hγ _ ht).1, (toBlocksInProof_3 g γ hγ _ ht).2.1.1⟩)
  have hA : ∀ c, HasDerivAt
      (fun t : ℂ => matrixInProof_651 M c (Matrix.of.symm (matrixInProof_70 γ (τ + t • X))))
      (fderiv ℂ (matrixInProof_651 M c) (Matrix.of.symm (matrixInProof_70 γ τ))
        (Matrix.of.symm (((matrixInProof_79 γ τ)⁻¹)ᵀ * X * (matrixInProof_79 γ τ)⁻¹)))
      0 := by
    intro c
    have hd := differentiableAtMatrix updateInProof_19 ofSymmApply c (toBlocksInProof_3 g γ hγ τ hτ).2.1
    have hd' : HasFDerivAt (matrixInProof_651 M c)
        (fderiv ℂ (matrixInProof_651 M c) (Matrix.of.symm (matrixInProof_70 γ τ)))
        (Matrix.of.symm (matrixInProof_70 γ (τ + (0 : ℂ) • X))) := by
      simpa using hd.hasFDerivAt
    exact hd'.comp_hasDerivAt (0 : ℂ) hInjBound
  have hB : ∀ c, HasDerivAt
      (fun t : ℂ => matrixInProof_651 M c (Matrix.of.symm τ + t • Matrix.of.symm X))
      (fderiv ℂ (matrixInProof_651 M c) (Matrix.of.symm τ) (Matrix.of.symm X)) 0 :=
    fun c => hasDerivAtGtMatrix (differentiableAtMatrix updateInProof_19 ofSymmApply c hτ) _
  have h1 := (hA c).mul ((hB (σ c₀)).const_mul (ζ c₀))
  have h2 := (hA c₀).mul ((hB (σ c)).const_mul (ζ c))
  have heq : (fun t : ℂ => matrixInProof_651 M c (Matrix.of.symm (matrixInProof_70 γ (τ + t • X))) *
        (ζ c₀ * matrixInProof_651 M (σ c₀) (Matrix.of.symm τ + t • Matrix.of.symm X))) =ᶠ[𝓝 0]
      fun t : ℂ => matrixInProof_651 M c₀ (Matrix.of.symm (matrixInProof_70 γ (τ + t • X))) *
        (ζ c * matrixInProof_651 M (σ c) (Matrix.of.symm τ + t • Matrix.of.symm X)) := by
    filter_upwards [logHeightLeFinrank] with t ht
    obtain ⟨h', -, hIcoMembership⟩ := hmodImpl _ ht
    change expInProof M (matrixInProof_70 γ (τ + t • X)) c *
        (ζ c₀ * expInProof M (τ + t • X) (σ c₀)) =
      expInProof M (matrixInProof_70 γ (τ + t • X)) c₀ *
        (ζ c * expInProof M (τ + t • X) (σ c))
    rw [hIcoMembership, hIcoMembership]
    ring
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  simpa [matrixInProof_651] using this

private theorem matrixEqProd_2 (updateInProof_19 : MvPolynomialEvalDualCondition) (ofSymmApply : MatrixExpCondition)
    (toBlocksInProof_3 : MatrixSymplecticGroupCondition) {M : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {σ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M} {ζ : CharZeroDerivationRankGermData g M → ℂ}
    (hValueNonneg_2 : ∀ c, ζ c ≠ 0)
    (hmodImpl : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ h : ℂ,
      h ^ 2 = (matrixInProof_79 γ τ).det ∧
        ∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c))
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {c₁ : CharZeroDerivationRankGermData g M}
    (hc₁ : expInProof M τ c₁ ≠ 0) {h : ℂ} (hh2Impl : h ^ 2 = (matrixInProof_79 γ τ).det)
    (hθ : ∀ c, expInProof M (matrixInProof_70 γ τ) c = h * ζ c * expInProof M τ (σ c))
    (f : Frame g M) :
    genFinsuppMembership M (matrixInProof_70 γ τ) f =
      h ^ arithmeticAbelianHeights_2 g * (∏ s, ζ (f s)) * genFinsuppMembership M τ (fun s => σ (f s)) := by
  have hQ : IsUnit (matrixInProof_79 γ τ).det := (toBlocksInProof_3 g γ hγ τ hτ).1
  have hSiegelIdentity : SiegelImpl (matrixInProof_70 γ τ) := (toBlocksInProof_3 g γ hγ τ hτ).2.1
  have hApplySymmApplyIdentity : σ (σ.symm c₁) = c₁ := σ.apply_symm_apply c₁
  have hu0 : ζ (σ.symm c₁) * expInProof M τ (σ (σ.symm c₁)) ≠ 0 :=
    mul_ne_zero (hValueNonneg_2 _) (by rwa [hApplySymmApplyIdentity])
  obtain ⟨Q, hQEqAdd⟩ : ∃ Q, Q = matrixInProof_79 γ τ := ⟨_, rfl⟩
  rw [← hQEqAdd] at hQ hh2Impl
  let a : arithmeticAbelianHeights g → ℂ := fun p =>
    (fderiv ℂ (matrixInProof_651 M (σ.symm c₁)) (Matrix.of.symm (matrixInProof_70 γ τ))
        (Matrix.of.symm (matrixInProof_67 p)) -
      h * ζ (σ.symm c₁) * fderiv ℂ (matrixInProof_651 M (σ (σ.symm c₁))) (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * matrixInProof_67 p * Q))) /
      (ζ (σ.symm c₁) * expInProof M τ (σ (σ.symm c₁)))
  have hcol : ∀ c p, fderiv ℂ (matrixInProof_651 M c) (Matrix.of.symm (matrixInProof_70 γ τ))
      (Matrix.of.symm (matrixInProof_67 p)) =
      ζ c * (h * ∑ q, matrixInProof_439 Q q p *
          fderiv ℂ (matrixInProof_651 M (σ c)) (Matrix.of.symm τ) (Matrix.of.symm (matrixInProof_67 q)) +
        expInProof M τ (σ c) * a p) := by
    intro c p
    have hXs : (Qᵀ * matrixInProof_67 p * Q).IsSymm := by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, (isSymmInProof_8 p).eq]
    have hK : (Q⁻¹)ᵀ * (Qᵀ * matrixInProof_67 p * Q) * Q⁻¹ = matrixInProof_67 p := by
      have e1 : (Q⁻¹)ᵀ * Qᵀ = 1 := by
        rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hQ, Matrix.transpose_one]
      have e2 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv _ hQ
      calc (Q⁻¹)ᵀ * (Qᵀ * matrixInProof_67 p * Q) * Q⁻¹
          = ((Q⁻¹)ᵀ * Qᵀ) * matrixInProof_67 p * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
        _ = matrixInProof_67 p := by rw [e1, e2, Matrix.one_mul, Matrix.mul_one]
    have hrel := fderivIdentity_62 updateInProof_19 ofSymmApply toBlocksInProof_3 hγ hmodImpl hτ hXs c (σ.symm c₁)
    rw [← hQEqAdd, hK, hθ, hθ] at hrel
    have hsum : Matrix.of.symm (Qᵀ * matrixInProof_67 p * Q) =
        ∑ q, matrixInProof_439 Q q p • Matrix.of.symm (matrixInProof_67 q) := by
      conv_lhs => rw [← sumEqA hXs]
      rfl
    have hψ : ∀ c', fderiv ℂ (matrixInProof_651 M c') (Matrix.of.symm τ)
        (Matrix.of.symm (Qᵀ * matrixInProof_67 p * Q)) = ∑ q, matrixInProof_439 Q q p *
          fderiv ℂ (matrixInProof_651 M c') (Matrix.of.symm τ) (Matrix.of.symm (matrixInProof_67 q)) := by
      intro c'
      rw [hsum, map_sum]
      simp
    rw [← hψ]
    simp only [a]
    have hz : ζ (σ.symm c₁) ≠ 0 := hValueNonneg_2 _
    have ht : expInProof M τ (σ (σ.symm c₁)) ≠ 0 := by rwa [hApplySymmApplyIdentity]
    field_simp
    linear_combination hrel
  let W : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ :=
    Matrix.of fun s t => t.elim (expInProof M τ (σ (f s)))
      fun q => derivExp M τ (σ (f s)) q
  let T : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ :=
    Matrix.of fun r t => t.elim (r.elim h fun _ => 0)
      fun p => r.elim (a p / (2 * Real.pi * I)) fun q => h * matrixInProof_439 Q q p
  have hJImpl : (Matrix.of fun s t : Option (arithmeticAbelianHeights g) =>
      t.elim (expInProof M (matrixInProof_70 γ τ) (f s))
        fun p => derivExp M (matrixInProof_70 γ τ) (f s) p) =
      Matrix.diagonal (fun s => ζ (f s)) * W * T := by
    rw [Matrix.mul_assoc]
    ext s t
    rw [Matrix.diagonal_mul]
    cases t with
    | none =>
      simp [Matrix.mul_apply, Fintype.sum_option, T, W, hθ]
      ring
    | some p =>
      simp only [Matrix.mul_apply, Fintype.sum_option, T, W, Matrix.of_apply,
        Option.elim_none, Option.elim_some, fderivIdentity_10 updateInProof_19 ofSymmApply _ hSiegelIdentity,
        fderivIdentity_10 updateInProof_19 ofSymmApply _ hτ, hcol]
      have hs : ∑ i, fderiv ℂ (matrixInProof_651 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (matrixInProof_67 i)) / (2 * Real.pi * I) * (h * matrixInProof_439 Q i p) =
          h * (∑ q, matrixInProof_439 Q q p * fderiv ℂ (matrixInProof_651 M (σ (f s))) (Matrix.of.symm τ)
            (Matrix.of.symm (matrixInProof_67 q))) / (2 * Real.pi * I) := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      ring
  have hT : T.det = h ^ (Fintype.card (arithmeticAbelianHeights g) + 1) * Q.det ^ (g + 1) := by
    rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0, 0} (arithmeticAbelianHeights g)) T]
    have hAddBound_18 : Matrix.reindex (Equiv.optionEquivSumPUnit.{0, 0} (arithmeticAbelianHeights g))
        (Equiv.optionEquivSumPUnit.{0, 0} (arithmeticAbelianHeights g)) T =
        Matrix.fromBlocks (h • matrixInProof_439 Q) 0 (Matrix.of fun _ p => a p / (2 * Real.pi * I))
          (Matrix.of fun _ _ => h) := by
      ext (i | i) (j | j) <;> simp [T]
    rw [hAddBound_18, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, matrixEqDet_9]
    simp only [Matrix.det_unique, Matrix.of_apply]
    ring
  change (Matrix.of fun s t : Option (arithmeticAbelianHeights g) =>
      t.elim (expInProof M (matrixInProof_70 γ τ) (f s))
        fun p => derivExp M (matrixInProof_70 γ τ) (f s) p).det = _ * _ * W.det
  rw [hJImpl, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hT, ← hh2Impl, cardEqAdd_2,
    arithmeticAbelianHeights_2]
  ring

theorem zeroPowZeroNeOne : ArithmeticAbelianHeightsCondition_310 := by
  intro toBlocksInProof_4 updateInProof_19 ofSymmApply toBlocksInProof_3 hNZ g M h2 hM γ hγ
  obtain ⟨σ, ζ, hζ, hT, hmodImpl⟩ := toBlocksInProof_4 g M h2 hM γ hγ
  have hValueNonneg_2 : ∀ c, ζ c ≠ 0 := fun c h0 => by
    have h := hζ c
    rw [h0, zero_pow (by positivity)] at h
    exact zero_ne_one h
  refine ⟨σ, ζ, hζ, hT, fun τ hτ => ?_⟩
  obtain ⟨h, hh2Impl, hθ⟩ := hmodImpl τ hτ
  obtain ⟨c₁, hc₁⟩ := hNZ g M h2 hM τ hτ
  exact ⟨h, hh2Impl, hθ, matrixEqProd_2 updateInProof_19 ofSymmApply toBlocksInProof_3 hγ hValueNonneg_2 hmodImpl hτ hc₁ hh2Impl hθ⟩

end Arithmetic.AbelianHeights

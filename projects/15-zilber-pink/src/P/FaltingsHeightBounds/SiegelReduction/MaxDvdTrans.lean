module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private lemma addEqExp_5 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (w : Fin g → ℂ) (m q : Fin g → ℤ) (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 M τ (w + τ *ᵥ eqnInProof ((M : ℤ) • m) + eqnInProof ((M : ℤ) • q)) c =
      exp (-(Real.pi * I * (eqnInProof ((M : ℤ) • m) ⬝ᵥ τ *ᵥ eqnInProof ((M : ℤ) • m))) -
        2 * Real.pi * I * (eqnInProof ((M : ℤ) • m) ⬝ᵥ w)) * expInProof_2 M τ w c := by
  have hM0Impl : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set m' : Fin g → ℂ := eqnInProof ((M : ℤ) • m) with hm'
  set q' : Fin g → ℂ := eqnInProof ((M : ℤ) • q) with hq'
  have key : ∀ u : Fin g → ℂ, (u + m') ⬝ᵥ τ *ᵥ (u + m') =
      u ⬝ᵥ τ *ᵥ u + 2 * (u ⬝ᵥ τ *ᵥ m') + m' ⬝ᵥ τ *ᵥ m' := by
    intro u
    have hs : m' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ m' := by
      rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hs]
    ring
  unfold expInProof_2
  conv_rhs => rw [← (Equiv.addRight ((M : ℤ) • m)).tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.coe_addRight]
  set bM : Fin g → ℂ := fun j => ((c.2 j : ℕ) : ℂ) / M with hbMImpl
  set u : Fin g → ℂ := fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M with hu
  have hvImpl : (fun j => (((n + (M : ℤ) • m) j : ℤ) : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = u + m' := by
    funext j
    simp [hu, hm', eqnInProof]
    ring
  have hz : (fun j => (w + τ *ᵥ m' + q') j + ((c.2 j : ℕ) : ℂ) / M) =
      (w + bM) + τ *ᵥ m' + q' := by
    funext j
    simp [hbMImpl]
    ring
  have hw : (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) = w + bM := by
    funext j
    simp [hbMImpl]
  simp only [hvImpl, hz, hw]
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j - m j * ((c.2 j : ℕ) : ℤ)), ?_⟩
  have hN : u ⬝ᵥ q' - m' ⬝ᵥ bM = ((∑ j, (n j * ((M : ℤ) * q j) + ((c.1 j : ℕ) : ℤ) * q j -
      m j * ((c.2 j : ℕ) : ℤ)) : ℤ) : ℂ) := by
    simp only [dotProduct, hu, hq', hm', hbMImpl, eqnInProof, ← Finset.sum_sub_distrib, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [key]
  simp only [dotProduct_add, add_dotProduct]
  linear_combination (2 * Real.pi * I) * hN

private def arithmeticAbelianHeights_136 (D : Matrix (Fin g) (Fin g) ℂ) : arithmeticAbelianHeights g → ℂ :=
  fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.1 / 2 else D p.1.1 p.1.2

private lemma continuousInProof_93 : Continuous (arithmeticAbelianHeights_136 (g := g)) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [arithmeticAbelianHeights_136, h, ite_true]
    fun_prop
  · simp only [arithmeticAbelianHeights_136, h, ite_false]
    fun_prop

private lemma sumEqA {D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) :
    ∑ p, arithmeticAbelianHeights_136 D p • matrixInProof_67 p = D := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixInProof_67, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Fintype.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [arithmeticAbelianHeights_136, hij.ne]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [arithmeticAbelianHeights_136]; ring
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = i) := fun h => hp (Subtype.ext (Prod.ext h.1 h.2))
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = i) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2]
  · rw [Fintype.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [arithmeticAbelianHeights_136, hij.ne, hD.apply]
    · intro p hp
      have h1 : ¬ (p.1.1 = i ∧ p.1.2 = j) := fun h => by
        have := p.2; rw [h.1, h.2] at this; exact absurd hij (not_lt.mpr this)
      have h2 : ¬ (p.1.2 = i ∧ p.1.1 = j) := fun h => hp (Subtype.ext (Prod.ext h.2 h.1))
      simp [h1, h2]

private lemma tendstoGtAtTop_63 (hS : MatrixSiegelCondition_6) {M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) {w : Fin g → ℂ} (c : CharZeroDerivationRankGermData g M)
    {matrixInProof_967 : ℕ → Matrix (Fin g) (Fin g) ℂ} {ws : ℕ → Fin g → ℂ} (hsym : ∀ k, (matrixInProof_967 k).IsSymm)
    (tendstoAtTop_25 : Tendsto matrixInProof_967 atTop (𝓝 τ)) (hws : Tendsto ws atTop (𝓝 w)) :
    Tendsto (fun k => expInProof_2 M (matrixInProof_967 k) (ws k) c) atTop (𝓝 (expInProof_2 M τ w c)) := by
  obtain ⟨ε, hε, -, hcd⟩ := hS g M τ hτ
  have hcont : ContinuousAt (fun p : (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) =>
      expInProof_2 M (matrixInProof_77 τ p.1) p.2 c) (0, w) :=
    (hcd c).continuousOn.continuousAt
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨by simpa using hε, trivial⟩)
  have h1 : Tendsto (fun k => arithmeticAbelianHeights_136 (matrixInProof_967 k - τ)) atTop (𝓝 0) := by
    have := ((continuousInProof_93.comp
      (continuous_id.sub (continuous_const (y := τ)))).tendsto τ).comp tendstoAtTop_25
    have h0 : arithmeticAbelianHeights_136 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
      ext p; simp [arithmeticAbelianHeights_136]
    simpa [Function.comp_def, h0] using this
  have := hcont.tendsto.comp (h1.prodMk_nhds hws)
  have hchart : ∀ k, matrixInProof_77 τ (arithmeticAbelianHeights_136 (matrixInProof_967 k - τ)) = matrixInProof_967 k := fun k => by
    rw [matrixInProof_77, sumEqA ((hsym k).sub hτ.1)]; abel
  have h0 : matrixInProof_77 τ 0 = τ := by simp [matrixInProof_77]
  convert this using 2 with k
  · simp only [Function.comp_apply, hchart]
  · simp only [h0]


private lemma siegel_3 {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hr : MinCondition c τ) : SiegelImpl τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h1 := hr.2.2.1 x
    have hpos : 0 < ∑ k, (τ k k).im * x k ^ 2 := by
      apply Finset.sum_pos' (fun k _ => mul_nonneg (hc.le.trans (hr.1 k)) (sq_nonneg _))
      exact ⟨i, Finset.mem_univ _, mul_pos (hc.trans_le (hr.1 i))
        (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
    simpa using (mul_pos hc hpos).trans_le h1

private lemma isCompactBound_2 {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ MinCondition c τ ∧ ∑ i, (τ i i).im ≤ R} := by
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun i =>
    isCompact_univ_pi fun j => isCompact_closedBall (0 : ℂ) (1 / 2 + R / c))
  · have hred : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ | MinCondition c τ} := by
      simp only [MinCondition, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
      · exact isClosed_iInter fun i => isClosed_le continuous_const
          (Complex.continuous_im.comp (continuous_id.matrix_elem i i))
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (continuous_const.mul (Complex.continuous_im.comp
            (continuous_id.matrix_elem i j)).abs)
          ((Complex.continuous_im.comp (continuous_id.matrix_elem i i)).min
            (Complex.continuous_im.comp (continuous_id.matrix_elem j j)))
      · refine isClosed_iInter fun m => isClosed_le ?_ ?_
        · exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (Complex.continuous_im.comp (continuous_id.matrix_elem i i)).mul continuous_const)
        · simp only [dotProduct, mulVec, Matrix.map_apply]
          exact continuous_finsetSum _ fun i _ => continuous_const.mul
            (continuous_finsetSum _ fun j _ =>
              (Complex.continuous_im.comp (continuous_id.matrix_elem i j)).mul continuous_const)
      · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
          (Complex.continuous_re.comp (continuous_id.matrix_elem i j)).abs continuous_const
    simp only [Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter hred ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_le (continuous_finsetSum _ fun i _ =>
        Complex.continuous_im.comp (continuous_id.matrix_elem i i)) continuous_const
  · rintro τ ⟨hs, hr, htrImpl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    have hii : (τ i i).im ≤ R :=
      (Finset.single_le_sum (fun k _ => hc.le.trans (hr.1 k)) (Finset.mem_univ i)).trans htrImpl
    have hij : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc]
      nlinarith [hr.2.1 i j, min_le_left (τ i i).im (τ j j).im]
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := by linarith [hr.2.2.2 i j]


private lemma normLeSum_7 {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (w : Fin g → ℂ) :
    ∃ m q : Fin g → ℤ, ‖w - τ *ᵥ eqnInProof ((M : ℤ) • m) - eqnInProof ((M : ℤ) • q)‖ ≤
      M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
  classical
  set Y : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im with hY
  have hdetImpl : IsUnit Y.det := (hτ.2.det_pos).ne'.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ (fun j => (w j).im) with ha
  have hLamIdentity : Y *ᵥ a = fun j => (w j).im := by
    rw [ha, mulVec_mulVec, mul_nonsing_inv _ hdetImpl, one_mulVec]
  set b : Fin g → ℝ := fun i => (w i - ∑ j, τ i j * (a j : ℂ)).re with hb
  have hSumIdentity_36 : ∀ i, w i - ∑ j, τ i j * (a j : ℂ) = (b i : ℂ) := by
    intro i
    apply Complex.ext
    · simp [hb]
    · have h := congrFun hLamIdentity i
      simp only [mulVec, dotProduct, hY, map_apply] at h
      simp [Complex.im_sum, Complex.mul_im, h]
  have hMPos : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : ∀ x : ℝ, 0 ≤ x - M * ⌊x / M⌋ ∧ x - M * ⌊x / M⌋ ≤ M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hMPos] at h1
    rw [div_lt_iff₀ hMPos] at h2
    constructor <;> nlinarith
  refine ⟨fun j => ⌊a j / M⌋, fun j => ⌊b j / M⌋, ?_⟩
  have key : ∀ i, (w - τ *ᵥ eqnInProof ((M : ℤ) • fun j => ⌊a j / M⌋) -
      eqnInProof ((M : ℤ) • fun j => ⌊b j / M⌋)) i =
      ∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ) := by
    intro i
    have h := hSumIdentity_36 i
    simp only [Pi.sub_apply, mulVec, dotProduct, eqnInProof, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [← h]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hnn : (0 : ℝ) ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by positivity
  rw [pi_norm_le_iff_of_nonneg hnn]
  intro i
  rw [key i]
  calc ‖∑ j, τ i j * ((a j - M * ⌊a j / M⌋ : ℝ) : ℂ) + ((b i - M * ⌊b i / M⌋ : ℝ) : ℂ)‖
      ≤ ∑ j, ‖τ i j‖ * M + M := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [hfl (a j)], (hfl (a j)).2⟩)
            (norm_nonneg _)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.2 ⟨by linarith [hfl (b i)], (hfl (b i)).2⟩
    _ ≤ M * (∑ i, ∑ j, ‖τ i j‖ + 1) := by
        rw [← Finset.sum_mul]
        have : ∑ j, ‖τ i j‖ ≤ ∑ i, ∑ j, ‖τ i j‖ :=
          Finset.single_le_sum (f := fun i => ∑ j, ‖τ i j‖)
            (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ i)
        nlinarith


private lemma xIdentity_111 {ι : Type*} {a : ℕ → ℂ} {v : ℕ → ι → ℂ}
    {v₀ x : ι → ℂ} (hvImpl : Tendsto v atTop (𝓝 v₀)) (hx : Tendsto (fun k => a k • v k) atTop (𝓝 x))
    (hNeInProof : v₀ ≠ 0) : ∃ b : ℂ, x = b • v₀ := by
  obtain ⟨i, hi⟩ : ∃ i, v₀ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  have hviImpl : Tendsto (fun k => v k i) atTop (𝓝 (v₀ i)) := (tendsto_pi_nhds.mp hvImpl) i
  have hxi : Tendsto (fun k => a k * v k i) atTop (𝓝 (x i)) := (tendsto_pi_nhds.mp hx) i
  have ha : Tendsto a atTop (𝓝 (x i / v₀ i)) := by
    refine (hxi.div hviImpl hi).congr' ?_
    filter_upwards [hviImpl.eventually_ne hi] with k hk
    simp only [Pi.div_apply]
    field_simp
  exact ⟨x i / v₀ i, tendsto_nhds_unique hx (ha.smul hvImpl)⟩

private lemma matrixIdentity_143 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have e11 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have e12Impl : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have e21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have e22 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp only [matrixInProof_70, matrixInProof_98, matrixInProof_79, e11, e12Impl, e21, e22]
  simp

private lemma siegelIdentity (toBlocksInProof_3 : MatrixSymplecticGroupCondition)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    ∃ τ₀, SiegelImpl τ₀ ∧ matrixInProof_70 γ τ₀ = τ := by
  have hinv : γ⁻¹ ∈ symplecticGroup (Fin g) ℤ := by
    have h := (⟨γ, hγ⟩⁻¹ : symplecticGroup (Fin g) ℤ).2
    rwa [SymplecticGroup.coe_inv'] at h
  refine ⟨matrixInProof_70 γ⁻¹ τ, (toBlocksInProof_3 g _ hinv τ hτ).2.1, ?_⟩
  rw [← (toBlocksInProof_3 g _ hinv τ hτ).2.2 γ hγ, Matrix.mul_nonsing_inv _ (SymplecticGroup.symplectic_det hγ),
    matrixIdentity_143]

private lemma existsIsLtIntervalCases {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (h : CharZeroDerivationRankGermData g 2) :
    ∃ c : CharZeroDerivationRankGermData g M, expInProof_2 M τ w c = expInProof_2 2 τ w h := by
  obtain ⟨k, rfl⟩ := h2
  have hk : 0 < k := by omega
  have hlt : ∀ a : Fin 2, k * (a : ℕ) < 2 * k := fun a => by
    have := a.isLt
    interval_cases (a : ℕ) <;> omega
  have key : ∀ a : ℕ, ((k * a : ℕ) : ℂ) / ((2 * k : ℕ) : ℂ) = (a : ℂ) / ((2 : ℕ) : ℂ) := by
    intro a
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  refine ⟨(fun j => ⟨k * h.1 j, hlt _⟩, fun j => ⟨k * h.2 j, hlt _⟩), ?_⟩
  simp only [expInProof_2, key]

private lemma strictMonoEqB {M : ℕ} (hM : 0 < M)
    (π : ℕ → CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (ζ : ℕ → CharZeroDerivationRankGermData g M → ℂ)
    (hζ : ∀ k c, ζ k c ^ (8 * M ^ 2) = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π₀ isOfFinOrderInProof_8, ∀ k, π (φ k) = π₀ ∧ ζ (φ k) = isOfFinOrderInProof_8 := by
  let S : Set ((CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) × (CharZeroDerivationRankGermData g M → ℂ)) :=
    Set.univ ×ˢ Set.pi Set.univ (fun _ => {z : ℂ | z ^ (8 * M ^ 2) = 1})
  have hroots : {z : ℂ | z ^ (8 * M ^ 2) = 1}.Finite := by
    refine (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots (by positivity : 0 < 8 * M ^ 2)] using hz
  have hfin : S.Finite := Set.finite_univ.prod (Set.Finite.pi fun _ => hroots)
  have := hfin.to_subtype
  let f : ℕ → S := fun k => ⟨(π k, ζ k), ⟨trivial, fun c _ => hζ k c⟩⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  replace hy := Set.infinite_coe_iff.mp hy
  refine ⟨Nat.nth (fun k => f k ∈ ({y} : Set S)), Nat.nth_strictMono hy, y.1.1, y.1.2,
    fun k => ?_⟩
  have h := congrArg Subtype.val (Set.mem_singleton_iff.mp (Nat.nth_mem_of_infinite hy k))
  exact Prod.ext_iff.mp h

private lemma xMembership_36 (toBlocksInProof_3 : MatrixSymplecticGroupCondition)
    (hValuationIdentity_2 : MatrixSiegelCondition_6) (argumentInProof_16 : MatrixSiegelCondition_28) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {M : ℕ} (hM : 0 < M) (h2 : 2 ∣ M) {C δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c₀ τ →
      (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
      (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
        ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    (π₀ : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) (isOfFinOrderInProof_8 : CharZeroDerivationRankGermData g M → ℂ)
    (isPrimitiveRoot_16 : ∀ c, isOfFinOrderInProof_8 c ^ (8 * M ^ 2) = 1)
    (numberFieldHouse_2 : ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
      BijOnCondition M (T.map π₀.toEmbedding))
    (γ : ℕ → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (hγ : ∀ k, γ k ∈ symplecticGroup (Fin g) ℤ)
    (hform : ∀ k, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ (s : ℂ) (A N : Matrix (Fin g) (Fin g) ℂ), s ≠ 0 ∧ IsUnit A.det ∧
        ∀ (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M),
          expInProof_2 M (matrixInProof_70 (γ k) τ) (A *ᵥ z) (π₀ c) =
            s * isOfFinOrderInProof_8 c * exp (Real.pi * I * (z ⬝ᵥ N *ᵥ z)) * expInProof_2 M τ z c)
    (τ : ℕ → Matrix (Fin g) (Fin g) ℂ) (hτ : ∀ k, SiegelImpl (τ k))
    (minConditionMatrix : ∀ k, MinCondition c₀ (matrixInProof_70 (γ k) (τ k)))
    (z : ℕ → Fin g → ℂ) (s r : ℕ → ℂ) {x : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ}
    (tendstoAtTop_26 : Tendsto (fun k => Sum.elim (s k • expInProof_4 M (τ k))
      (r k • fun c => expInProof_2 M (τ k) (z k) c)) atTop (𝓝 x))
    {T : Finset (CharZeroDerivationRankGermData g M)} (hT : BijOnCondition M T)
    (hEvalGtInl : eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) :
    x ∈ matrixSiegel g M := by
  set U := fun k => Sum.elim (s k • expInProof_4 M (τ k))
    (r k • fun c => expInProof_2 M (τ k) (z k) c) with hU
  choose σ A N hσ hA hN using fun k => hform k (τ k) (hτ k)
  set τ' := fun k => matrixInProof_70 (γ k) (τ k) with matrixInProof_983
  have hτ' : ∀ k, SiegelImpl (τ' k) := fun k => (toBlocksInProof_3 g _ (hγ k) _ (hτ k)).2.1
  have hNeZeroDistinct_5 : ∀ c, isOfFinOrderInProof_8 c ≠ 0 := fun c h => by
    have := isPrimitiveRoot_16 c
    rw [h, zero_pow (by positivity)] at this
    exact zero_ne_one this
  have hNormEqNormEqOneOfPowEqOne : ∀ c, ‖isOfFinOrderInProof_8 c‖ = 1 := fun c => norm_eq_one_of_pow_eq_one (isPrimitiveRoot_16 c) (by positivity)
  set lam : ℕ → ℂ := fun k => s k * (σ k)⁻¹ with hlam
  set v : ℕ → CharZeroDerivationRankGermData g M → ℂ :=
    fun k c => (isOfFinOrderInProof_8 c)⁻¹ * expInProof_2 M (τ' k) 0 (π₀ c) with hvImpl
  have hOneBound_24 : ∀ k c, U k (Sum.inl c) = lam k * v k c := by
    intro k c
    have h := hN k 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    simp only [hU, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, expInProof_4, expInProof, hlam, hvImpl,
      matrixInProof_983, h]
    field_simp [hσ k, hNeZeroDistinct_5 c]
  choose m q hmqImpl using fun k => normLeSum_7 hM (hτ' k) (A k *ᵥ z k)
  set w : ℕ → Fin g → ℂ := fun k => A k *ᵥ z k - τ' k *ᵥ eqnInProof ((M : ℤ) • m k) -
    eqnInProof ((M : ℤ) • q k) with hw
  set mu : ℕ → ℂ := fun k => r k * (σ k * exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ *
    exp (-(Real.pi * I * (eqnInProof ((M : ℤ) • m k) ⬝ᵥ τ' k *ᵥ eqnInProof ((M : ℤ) • m k))) -
      2 * Real.pi * I * (eqnInProof ((M : ℤ) • m k) ⬝ᵥ w k)) with hmuImpl
  set v2 : ℕ → CharZeroDerivationRankGermData g M → ℂ :=
    fun k c => (isOfFinOrderInProof_8 c)⁻¹ * expInProof_2 M (τ' k) (w k) (π₀ c) with hv2Impl
  have hOneBound_31 : ∀ k c, U k (Sum.inr c) = mu k * v2 k c := by
    intro k c
    have h1 := hN k (z k) c
    have h2 := addEqExp_5 hM (hτ' k).1 (w k) (m k) (q k) (π₀ c)
    have hsum : w k + τ' k *ᵥ eqnInProof ((M : ℤ) • m k) + eqnInProof ((M : ℤ) • q k) =
        A k *ᵥ z k := by
      simp only [hw]
      abel
    rw [hsum] at h2
    simp only [matrixInProof_983] at h2
    rw [h2] at h1
    simp only [hU, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hmuImpl, hv2Impl]
    have he : exp (Real.pi * I * (z k ⬝ᵥ N k *ᵥ z k)) ≠ 0 := Complex.exp_ne_zero _
    have hθ : expInProof_2 M (τ k) (z k) c = (σ k * isOfFinOrderInProof_8 c * exp (Real.pi * I *
        (z k ⬝ᵥ N k *ᵥ z k)))⁻¹ * (exp (-(Real.pi * I * (eqnInProof ((M : ℤ) • m k) ⬝ᵥ
        τ' k *ᵥ eqnInProof ((M : ℤ) • m k))) - 2 * Real.pi * I * (eqnInProof ((M : ℤ) • m k) ⬝ᵥ
        w k)) * expInProof_2 M (τ' k) (w k) (π₀ c)) := by
      rw [h1]
      field_simp [hσ k, hNeZeroDistinct_5 c, he]
    rw [hθ]
    field_simp [hσ k, hNeZeroDistinct_5 c, he]
  obtain ⟨IntermediateFieldUnfoldInlCondition, hBuImpl⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto U tendstoAtTop_26)
  have hLamEqBy_24 : ∀ k, ‖lam k‖ ≤ IntermediateFieldUnfoldInlCondition / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hB (τ' k) (hτ' k) (minConditionMatrix k)).1
    have h1 : ‖U k (Sum.inl (π₀.symm c'))‖ ≤ IntermediateFieldUnfoldInlCondition :=
      (norm_le_pi_norm (U k) _).trans (hBuImpl _ ⟨k, rfl⟩)
    rw [hOneBound_24, hvImpl] at h1
    simp only [Equiv.apply_symm_apply, norm_mul, norm_inv, hNormEqNormEqOneOfPowEqOne, inv_one, one_mul] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have hCLeHi : ∀ k, eval (fun c => U k (Sum.inl c)) (mvPolynomialInProof_24 T) =
      ∏ c ∈ T, U k (Sum.inl c) := fun k => by simp [mvPolynomialInProof_24, map_prod]
  have hEvalBound : ∀ k, ‖eval (fun c => U k (Sum.inl c)) (mvPolynomialInProof_24 T)‖ ≤
      (IntermediateFieldUnfoldInlCondition / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) := by
    intro k
    have hT' := (hB (τ' k) (hτ' k) (minConditionMatrix k)).2.2 _ (numberFieldHouse_2 T hT)
    have he : eval (expInProof_4 M (τ' k)) (mvPolynomialInProof_24 (T.map π₀.toEmbedding)) =
        ∏ c ∈ T, expInProof_2 M (τ' k) 0 (π₀ c) := by
      simp [mvPolynomialInProof_24, map_prod, expInProof_4, expInProof, Finset.prod_map]
    rw [he] at hT'
    rw [hCLeHi, norm_prod]
    simp only [hOneBound_24, hvImpl, norm_mul, norm_inv, hNormEqNormEqOneOfPowEqOne, inv_one, one_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← norm_prod]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hLamEqBy_24 k) _) hT' (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (hLamEqBy_24 0)) _)
  have hTendstoGtEval : Tendsto (fun k => eval (fun c => U k (Sum.inl c)) (mvPolynomialInProof_24 T)) atTop
      (𝓝 (eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T))) := by
    have hcoord : ∀ c, Tendsto (fun k => U k (Sum.inl c)) atTop (𝓝 (x (Sum.inl c))) :=
      fun c => (tendsto_pi_nhds.mp tendstoAtTop_26) (Sum.inl c)
    simp only [hCLeHi]
    rw [show eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) = ∏ c ∈ T, x (Sum.inl c) by
      simp [mvPolynomialInProof_24, map_prod]]
    exact tendsto_finsetProd _ fun c _ => hcoord c
  set η := ‖eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T)‖ / 2 with hη
  have hValueNonneg_21 : 0 < η := by positivity
  have logHeightLeFinrank : ∀ᶠ k in atTop, η < ‖eval (fun c => U k (Sum.inl c)) (mvPolynomialInProof_24 T)‖ :=
    hTendstoGtEval.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hEvalGtInl)))
  set K := (IntermediateFieldUnfoldInlCondition / δ) ^ T.card * C with hK
  set R := (Real.log K - Real.log η) / δ with hR
  have htrImpl : ∀ᶠ k in atTop, ∑ i, (τ' k i i).im ≤ R := by
    filter_upwards [logHeightLeFinrank] with k hk
    have h := hk.trans_le (hEvalBound k)
    rw [← mul_assoc, ← hK] at h
    have hK0 : 0 < K := by
      by_contra hK0
      push Not at hK0
      have : K * Real.exp (-(δ * ∑ i, (τ' k i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hK0 (Real.exp_pos _).le
      linarith
    have hl := Real.log_lt_log hValueNonneg_21 h
    rw [Real.log_mul hK0.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    rw [hR, le_div_iff₀ hδ]
    linarith
  have evalIdentity_510 : ∃ᶠ k in atTop, τ' k ∈ {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ MinCondition c₀ τ ∧ ∑ i, (τ i i).im ≤ R} :=
    (htrImpl.mono fun k hk => ⟨(hτ' k).1, minConditionMatrix k, hk⟩).frequently
  have : FirstCountableTopology (Matrix (Fin g) (Fin g) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin g → Fin g → ℂ))
  obtain ⟨matrixInProof_967, ⟨hMatrixElem_3, hMatrixElem_2, -⟩, φ₁, hφ₁, hMatrixElem⟩ :=
    (isCompactBound_2 hc₀ R).tendsto_subseq' evalIdentity_510
  have tendstoAtTop_25 : SiegelImpl matrixInProof_967 := siegel_3 hc₀ hMatrixElem_3 hMatrixElem_2
  have hβ : Tendsto (fun k => (M : ℝ) * (∑ i, ∑ j, ‖τ' (φ₁ k) i j‖ + 1)) atTop
      (𝓝 ((M : ℝ) * (∑ i, ∑ j, ‖matrixInProof_967 i j‖ + 1))) := by
    refine ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_).add
      tendsto_const_nhds).const_mul _
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hMatrixElem) i)) j).norm
  obtain ⟨wMembership_2, hLogBound_49⟩ := hβ.bddAbove_range
  have hwball : ∀ k, w (φ₁ k) ∈ Metric.closedBall (0 : Fin g → ℂ) wMembership_2 := fun k => by
    rw [mem_closedBall_zero_iff]
    exact (hmqImpl (φ₁ k)).trans (hLogBound_49 ⟨k, rfl⟩)
  obtain ⟨ws, -, φ₂, hφ₂, hIsCompactClosedBallWMembership⟩ := (isCompact_closedBall (0 : Fin g → ℂ) wMembership_2).tendsto_subseq hwball
  set ψ := φ₁ ∘ φ₂ with hψ
  have hStrictMonoIdentity : StrictMono ψ := hφ₁.comp hφ₂
  have hTendstoEqTendstoAtTop : Tendsto (fun k => τ' (ψ k)) atTop (𝓝 matrixInProof_967) := hMatrixElem.comp hφ₂.tendsto_atTop
  have hTendstoIdentity_4 : Tendsto (fun k => w (ψ k)) atTop (𝓝 ws) := hIsCompactClosedBallWMembership
  have hTendstoEqTendstoAtTop_2 : Tendsto (fun k => U (ψ k)) atTop (𝓝 x) := tendstoAtTop_26.comp hStrictMonoIdentity.tendsto_atTop
  have hTendstoGtAtTop : Tendsto (fun k => v (ψ k)) atTop
      (𝓝 fun c => (isOfFinOrderInProof_8 c)⁻¹ * expInProof_2 M matrixInProof_967 0 (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendstoGtAtTop_63 hValuationIdentity_2 tendstoAtTop_25 (π₀ c) (fun k => (hτ' _).1)
      hTendstoEqTendstoAtTop tendsto_const_nhds).const_mul _
  have hv0Impl : (fun c => (isOfFinOrderInProof_8 c)⁻¹ * expInProof_2 M matrixInProof_967 0 (π₀ c)) ≠ 0 := by
    obtain ⟨c', hc'⟩ := (hB matrixInProof_967 tendstoAtTop_25 hMatrixElem_2).1
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hNeZeroDistinct_5,
      false_or] at h'
    rw [expInProof, h', norm_zero] at hc'
    linarith
  have hx1 : Tendsto (fun k => lam (ψ k) • v (ψ k)) atTop (𝓝 fun c => x (Sum.inl c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← hOneBound_24]
    exact (tendsto_pi_nhds.mp hTendstoEqTendstoAtTop_2) (Sum.inl c)
  obtain ⟨a, ha⟩ := xIdentity_111 hTendstoGtAtTop hx1 hv0Impl
  have hTendstoGtAtTop_2 : Tendsto (fun k => v2 (ψ k)) atTop
      (𝓝 fun c => (isOfFinOrderInProof_8 c)⁻¹ * expInProof_2 M matrixInProof_967 ws (π₀ c)) :=
    tendsto_pi_nhds.mpr fun c => (tendstoGtAtTop_63 hValuationIdentity_2 tendstoAtTop_25 (π₀ c) (fun k => (hτ' _).1)
      hTendstoEqTendstoAtTop hTendstoIdentity_4).const_mul _
  have hPowEqPowPos_17 : (fun c => (isOfFinOrderInProof_8 c)⁻¹ * expInProof_2 M matrixInProof_967 ws (π₀ c)) ≠ 0 := by
    obtain ⟨e, he⟩ := argumentInProof_16 g matrixInProof_967 tendstoAtTop_25 ws
    obtain ⟨c', hc'⟩ := existsIsLtIntervalCases hM h2 matrixInProof_967 ws e
    intro h
    have h' := congrFun h (π₀.symm c')
    simp only [Equiv.apply_symm_apply, Pi.zero_apply, mul_eq_zero, inv_eq_zero, hNeZeroDistinct_5,
      false_or] at h'
    exact he (hc' ▸ h')
  have hx2 : Tendsto (fun k => mu (ψ k) • v2 (ψ k)) atTop (𝓝 fun c => x (Sum.inr c)) := by
    refine tendsto_pi_nhds.mpr fun c => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ← hOneBound_31]
    exact (tendsto_pi_nhds.mp hTendstoEqTendstoAtTop_2) (Sum.inr c)
  obtain ⟨b, hb⟩ := xIdentity_111 hTendstoGtAtTop_2 hx2 hPowEqPowPos_17
  obtain ⟨τ₀, isSymmInProof_32, hSiegelIdentity_10⟩ := siegelIdentity toBlocksInProof_3 (hγ 0) tendstoAtTop_25
  obtain ⟨σ₀, A₀, N₀, hValuationGt, hA₀, hN₀⟩ := hform 0 τ₀ isSymmInProof_32
  rw [hSiegelIdentity_10] at hN₀
  have hMulEqMatrix_2 : A₀ *ᵥ (A₀⁻¹ *ᵥ ws) = ws := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hA₀, one_mulVec]
  refine ⟨τ₀, isSymmInProof_32, A₀⁻¹ *ᵥ ws, a * σ₀,
    b * σ₀ * exp (Real.pi * I * ((A₀⁻¹ *ᵥ ws) ⬝ᵥ N₀ *ᵥ (A₀⁻¹ *ᵥ ws))), ?_⟩
  funext i
  cases i with
  | inl c =>
    have h := hN₀ 0 c
    simp only [mulVec_zero, dotProduct_zero, mul_zero, Complex.exp_zero, mul_one] at h
    have hx := congrFun ha c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, expInProof_4, expInProof, hx, h]
    field_simp [hNeZeroDistinct_5 c]
  | inr c =>
    have h := hN₀ (A₀⁻¹ *ᵥ ws) c
    rw [hMulEqMatrix_2] at h
    have hx := congrFun hb c
    simp only [Pi.smul_apply, smul_eq_mul] at hx
    simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, hx, h]
    field_simp [hNeZeroDistinct_5 c]

public theorem maxDvdTrans_2 : ArithmeticAbelianHeightsCondition_132 := by
  intro toBlocksInProof_3 hRed hTr hValuationIdentity_2 argumentInProof_17 argumentInProof_16 g
  obtain ⟨c₀, hc₀, hred⟩ := hRed g
  obtain ⟨M₁, hM₁⟩ := argumentInProof_17 g c₀ hc₀
  refine ⟨4 * max M₁ 1, by positivity, fun M hM hdvd x hx hT _ => ?_⟩
  obtain ⟨T, hT, hEvalGtInl⟩ := hT
  have h2 : 2 ∣ M := dvd_trans ⟨2 * max M₁ 1, by ring⟩ hdvd
  have hle : M₁ ≤ M := le_trans (by omega : M₁ ≤ 4 * max M₁ 1) (Nat.le_of_dvd hM hdvd)
  obtain ⟨C, δ, hδ, hB⟩ := hM₁ M hle
  obtain ⟨u, hu, tendstoAtTop_26⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ z s r hu using hu
  choose γ hγ minConditionMatrix using fun k => hred (τ k) (hτ k)
  choose π ζ hζ numberFieldHouse_2 hform using fun k => hTr g M h2 (γ k) (hγ k)
  obtain ⟨φ, hφ, π₀, isOfFinOrderInProof_8, hPowerSeries_2⟩ := strictMonoEqB hM π ζ hζ
  rw [show u = _ from funext hu] at tendstoAtTop_26
  refine xMembership_36 toBlocksInProof_3 hValuationIdentity_2 argumentInProof_16 hc₀ hM h2 hδ hB π₀ isOfFinOrderInProof_8
    (fun c => (hPowerSeries_2 0).2 ▸ hζ (φ 0) c) (fun T hT => (hPowerSeries_2 0).1 ▸ numberFieldHouse_2 (φ 0) T hT)
    (fun k => γ (φ k)) (fun k => hγ (φ k)) (fun k => ?_) (fun k => τ (φ k)) (fun k => hτ (φ k))
    (fun k => minConditionMatrix (φ k)) (fun k => z (φ k)) (fun k => s (φ k)) (fun k => r (φ k))
    (tendstoAtTop_26.comp hφ.tendsto_atTop) hT hEvalGtInl
  rw [← (hPowerSeries_2 k).1, ← (hPowerSeries_2 k).2]
  exact hform (φ k)

end Arithmetic.AbelianHeights

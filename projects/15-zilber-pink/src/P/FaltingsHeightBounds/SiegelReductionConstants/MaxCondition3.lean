module
public import P.FaltingsHeightBounds.SiegelReductionConstants.MaxCondition

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

private theorem strictMonoEqB {β : Type*} [Finite β] (f : ℕ → β) :
    ∃ b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = b := by
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber f
  have h : ∃ᶠ n in atTop, f n = b :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp hb)
  obtain ⟨φ, hφ, startInProof⟩ := extraction_of_frequently_atTop h
  exact ⟨b, φ, hφ, startInProof⟩

private theorem matrixIdentity_143 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 1 τ = τ := by
  have h11Impl : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j
    simp [toBlocks₁₁, one_apply]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j
    simp [toBlocks₁₂, one_apply]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have memComplSingletonIff_2 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [matrixInProof_70, matrixInProof_98, matrixInProof_79, h11Impl, h12, h21, memComplSingletonIff_2]

private theorem siegel_4 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ}
    (hsymm : ∀ k, (τ k).IsSymm) (hred : ∀ k, MinCondition c (τ k))
    (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j))) : SiegelImpl σ := by
  have himImpl : ∀ i j, Tendsto (fun k => (τ k i j).im) atTop (𝓝 (σ i j).im) := fun i j =>
    (Complex.continuous_im.tendsto _).comp (hlim i j)
  have hsym : σ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hlim j i).congr fun k => (hsymm k).apply i j) (hlim i j)
  have hdiag : ∀ i, c ≤ (σ i i).im := fun i => ge_of_tendsto' (himImpl i i) fun k => (hred k).1 i
  have logbInProof_3 : ∀ m : Fin g → ℝ,
      c * ∑ i, (σ i i).im * m i ^ 2 ≤ m ⬝ᵥ σ.map Complex.im *ᵥ m := by
    intro m
    refine le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => (himImpl i i).mul_const _)) ?_
      fun k => (hred k).2.2.1 m
    simp only [dotProduct, mulVec, Matrix.map_apply]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (himImpl i j).mul tendsto_const_nhds)
  refine ⟨hsym, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun m hm => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [hsym.apply i j]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
    have hi' : m i ≠ 0 := hi
    have h1 : 0 < (σ i i).im * m i ^ 2 := mul_pos (hc.trans_le (hdiag i)) (by positivity)
    have h2 : (σ i i).im * m i ^ 2 ≤ ∑ j, (σ j j).im * m j ^ 2 :=
      Finset.single_le_sum (f := fun j => (σ j j).im * m j ^ 2)
        (fun j _ => mul_nonneg (hc.le.trans (hdiag j)) (sq_nonneg _)) (Finset.mem_univ i)
    rw [star_trivial]
    nlinarith [logbInProof_3 m]

private noncomputable def arithmeticAbelianHeights_81 {g : ℕ} (Δ : Matrix (Fin g) (Fin g) ℂ)
    (p : arithmeticAbelianHeights g) : ℂ :=
  if p.1.1 = p.1.2 then Δ p.1.1 p.1.2 / 2 else Δ p.1.1 p.1.2

private theorem sumIdentity_263 {g : ℕ} {Δ : Matrix (Fin g) (Fin g) ℂ} (hΔ : Δ.IsSymm) :
    ∑ p, arithmeticAbelianHeights_81 Δ p • matrixInProof_67 p = Δ := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixInProof_67, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases le_or_gt i j with hij | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩]
    · by_cases h : i = j
      · subst h
        simp [arithmeticAbelianHeights_81]
        ring
      · simp [arithmeticAbelianHeights_81, h, Ne.symm h]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hNeInProof
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact hNeInProof rfl
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        obtain rfl : a = b := le_antisymm hab hij
        exact hNeInProof rfl
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [arithmeticAbelianHeights_81, hij.ne, hij.ne', hΔ.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hNeInProof
      have h1 : ¬ (a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (hab.trans_lt hij) (lt_irrefl _)
      have h2 : ¬ (b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact hNeInProof rfl
      simp [h1, h2]
    · simp

private theorem tendstoGtAtTop_70 {g M : ℕ} (hsmooth : MatrixSiegelCondition_5)
    {τ : ℕ → Matrix (Fin g) (Fin g) ℂ} {σ : Matrix (Fin g) (Fin g) ℂ} (hσ : SiegelImpl σ)
    (hsymm : ∀ k, (τ k).IsSymm) (hlim : ∀ i j, Tendsto (fun k => τ k i j) atTop (𝓝 (σ i j)))
    (c : CharZeroDerivationRankGermData g M) :
    Tendsto (fun k => expInProof M (τ k) c) atTop (𝓝 (expInProof M σ c)) := by
  obtain ⟨ε, hε, -, hdiff⟩ := hsmooth g M σ hσ
  have hcont : ContinuousAt (fun t => expInProof M (matrixInProof_77 σ t) c) 0 :=
    (hdiff c).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
  have ht : Tendsto (fun k => arithmeticAbelianHeights_81 (τ k - σ)) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun p => ?_
    have h0 : Tendsto (fun k => (τ k - σ) p.1.1 p.1.2) atTop (𝓝 0) := by
      simpa using (hlim p.1.1 p.1.2).sub_const (σ p.1.1 p.1.2)
    unfold arithmeticAbelianHeights_81
    split_ifs
    · simpa using h0.div_const 2
    · exact h0
  have algebraMapInProof_146 : matrixInProof_77 σ 0 = σ := by simp [matrixInProof_77]
  have h := hcont.tendsto.comp ht
  simp only [Function.comp_def, algebraMapInProof_146] at h
  refine h.congr fun k => ?_
  rw [matrixInProof_77, sumIdentity_263 ((hsymm k).sub hσ.1), add_sub_cancel]

private def MatrixSiegelCondition_156 (g M : ℕ) (c C δ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
    (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
    (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
    ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
      ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))

private theorem siegelEqMul {g M : ℕ} {c C δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hsmooth : MatrixSiegelCondition_5) (hbdImpl : MatrixSiegelCondition_156 g M c C δ)
    (π : CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) {ζ : CharZeroDerivationRankGermData g M → ℂ}
    (hζ : ∀ c', ‖ζ c'‖ = 1) {T : Finset (CharZeroDerivationRankGermData g M)}
    (numberFieldHouse_2 : BijOnCondition M (T.map π.toEmbedding))
    {u : ℕ → CharZeroDerivationRankGermData g M → ℂ} {x : CharZeroDerivationRankGermData g M → ℂ}
    (tendstoAtTop_26 : Tendsto u atTop (𝓝 x)) (hxTImpl : eval x (mvPolynomialInProof_24 T) ≠ 0)
    {σ : ℕ → Matrix (Fin g) (Fin g) ℂ} (hσ : ∀ n, SiegelImpl (σ n))
    (cardInProof_127 : ∀ n, MinCondition c (σ n)) {μ : ℕ → ℂ}
    (hu : ∀ n c', u n c' = μ n * ((ζ c')⁻¹ * expInProof M (σ n) (π c'))) :
    ∃ σ' : Matrix (Fin g) (Fin g) ℂ, SiegelImpl σ' ∧ ∃ μ' : ℂ,
      ∀ c', x c' = μ' * ((ζ c')⁻¹ * expInProof M σ' (π c')) := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto u tendstoAtTop_26)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ ⟨0, rfl⟩)
  have hNatDegreeLeN_3 : ∀ n c', ‖u n c'‖ ≤ B := fun n c' => (norm_le_pi_norm (u n) c').trans (hB _ ⟨n, rfl⟩)
  have hnorm : ∀ n c', ‖u n c'‖ = ‖μ n‖ * ‖expInProof M (σ n) (π c')‖ := fun n c' => by
    rw [hu, norm_mul, norm_mul, norm_inv, hζ, inv_one, one_mul]
  have hμ : ∀ n, ‖μ n‖ ≤ B / δ := fun n => by
    obtain ⟨c1, hc1⟩ := (hbdImpl _ (hσ n) (cardInProof_127 n)).1
    rw [le_div_iff₀ hδ]
    calc ‖μ n‖ * δ ≤ ‖μ n‖ * ‖expInProof M (σ n) c1‖ :=
          mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
      _ = ‖u n (π.symm c1)‖ := by rw [hnorm, π.apply_symm_apply]
      _ ≤ B := hNatDegreeLeN_3 _ _
  have hCLeHi : ∀ n, ‖eval (u n) (mvPolynomialInProof_24 T)‖ =
      ‖μ n‖ ^ T.card * ‖eval (expInProof_4 M (σ n)) (mvPolynomialInProof_24 (T.map π.toEmbedding))‖ :=
    fun n => by
      simp only [mvPolynomialInProof_24, map_prod, eval_X, norm_prod, Finset.prod_map, hnorm,
        Finset.prod_mul_distrib, Finset.prod_const]
      rfl
  set η := ‖eval x (mvPolynomialInProof_24 T)‖ / 2 with antidiagonalTupleInProof_5
  have hη : 0 < η := half_pos (norm_pos_iff.mpr hxTImpl)
  have logHeightLeFinrank : ∀ᶠ n in atTop, η < ‖eval (u n) (mvPolynomialInProof_24 T)‖ := by
    have h : Tendsto (fun n => ‖eval (u n) (mvPolynomialInProof_24 T)‖) atTop
        (𝓝 ‖eval x (mvPolynomialInProof_24 T)‖) :=
      (((MvPolynomial.continuous_eval _).tendsto x).comp tendstoAtTop_26).norm
    exact h.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hxTImpl)))
  set K := (B / δ) ^ T.card * C with hLogIdentity_4
  set R := K / (η * δ) with hSubmoduleConditionEqMaxSubmodule
  have htrImpl : ∀ n, η < ‖eval (u n) (mvPolynomialInProof_24 T)‖ → ∑ i, (σ n i i).im ≤ R := fun n hn => by
    set t := ∑ i, (σ n i i).im
    have h1 := (hbdImpl _ (hσ n) (cardInProof_127 n)).2.2 _ numberFieldHouse_2
    have hC : 0 ≤ C :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).mp ((norm_nonneg _).trans h1)
    have h2 : η < K * Real.exp (-(δ * t)) := calc
      η < ‖eval (u n) (mvPolynomialInProof_24 T)‖ := hn
      _ = ‖μ n‖ ^ T.card * ‖eval (expInProof_4 M (σ n)) (mvPolynomialInProof_24 (T.map π.toEmbedding))‖ :=
        hCLeHi n
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * t))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ n) _) h1 (norm_nonneg _)
          (by positivity)
      _ = K * Real.exp (-(δ * t)) := by rw [hLogIdentity_4, mul_assoc]
    have h3 : η * Real.exp (δ * t) < K := by
      have h := mul_lt_mul_of_pos_right h2 (Real.exp_pos (δ * t))
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
    have h4 : η * (δ * t + 1) ≤ η * Real.exp (δ * t) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hη.le
    rw [hSubmoduleConditionEqMaxSubmodule, le_div_iff₀ (mul_pos hη hδ)]
    nlinarith
  set r := 1 / 2 + R / c with maxInProof_116
  have hNormLeX : ∀ n, ∑ i, (σ n i i).im ≤ R → ∀ i j, ‖σ n i j‖ ≤ r := fun n ht i j => by
    have hii : (σ n i i).im ≤ R :=
      (Finset.single_le_sum (f := fun k => (σ n k k).im)
        (fun k _ => hc.le.trans ((cardInProof_127 n).1 k)) (Finset.mem_univ i)).trans ht
    have himImpl : |(σ n i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((cardInProof_127 n).2.1 i j).trans ((min_le_left _ _).trans hii)
    calc ‖σ n i j‖ ≤ |(σ n i j).re| + |(σ n i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ r := add_le_add ((cardInProof_127 n).2.2.2 i j) himImpl
  let w : ℕ → ℂ × (Fin g → Fin g → ℂ) := fun n => (μ n, fun i j => σ n i j)
  let S : Set (ℂ × (Fin g → Fin g → ℂ)) := Metric.closedBall (0 : ℂ) (B / δ) ×ˢ
    Set.pi Set.univ fun _ : Fin g => Set.pi Set.univ fun _ : Fin g => Metric.closedBall (0 : ℂ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).prod
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  have evalIdentity_510 : ∃ᶠ n in atTop, w n ∈ S := (logHeightLeFinrank.mono fun n hn =>
    ⟨mem_closedBall_zero_iff.mpr (hμ n), fun i _ j _ =>
      mem_closedBall_zero_iff.mpr (hNormLeX n (htrImpl n hn) i j)⟩).frequently
  obtain ⟨⟨μ', σ'⟩, -, ψ, hψ, hlim⟩ := hS.tendsto_subseq' evalIdentity_510
  have hTendstoEqContinuousFst : Tendsto (fun k => μ (ψ k)) atTop (𝓝 μ') := (continuous_fst.tendsto _).comp hlim
  have hTendstoIdentity_12 : ∀ i j, Tendsto (fun k => σ (ψ k) i j) atTop (𝓝 (σ' i j)) := fun i j => by
    have hcont : Continuous fun p : ℂ × (Fin g → Fin g → ℂ) => p.2 i j :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
    exact (hcont.tendsto _).comp hlim
  have hσ' : SiegelImpl (σ' : Matrix (Fin g) (Fin g) ℂ) :=
    siegel_4 hc (fun k => (hσ (ψ k)).1) (fun k => cardInProof_127 (ψ k)) hTendstoIdentity_12
  refine ⟨σ', hσ', μ', fun c' => ?_⟩
  have h1 : Tendsto (fun k => u (ψ k) c') atTop (𝓝 (x c')) :=
    ((continuous_apply c').tendsto x).comp (tendstoAtTop_26.comp hψ.tendsto_atTop)
  have h2 : Tendsto (fun k => u (ψ k) c') atTop
      (𝓝 (μ' * ((ζ c')⁻¹ * expInProof M σ' (π c')))) := by
    simp only [hu]
    exact hTendstoEqContinuousFst.mul (tendsto_const_nhds.mul
      (tendstoGtAtTop_70 hsmooth hσ' (fun k => (hσ (ψ k)).1) hTendstoIdentity_12 _))
  exact tendsto_nhds_unique h1 h2

public theorem maxCondition_12 : ThetaEmbeddingBounds.MaxCondition_22 := by
  intro c₀ L hact hred htrans hsmooth hTendstoEqBy_2 g
  obtain ⟨hc, hHsmooth_5⟩ := hred g
  have hM₁ := hTendstoEqBy_2 g _ hc
  beta_reduce
  generalize L g (c₀ g) = M₁ at hM₁ ⊢
  generalize c₀ g = c at hc hHsmooth_5 hM₁
  refine ⟨by positivity, fun M hM hdvd x hx ⟨T, hT, hxTImpl⟩ => ?_⟩
  have hM2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hLeMaxLeftIdentity_2 : M₁ ≤ M := (le_max_left _ _).trans
    ((Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_of_dvd hM hdvd))
  obtain ⟨C, δ, hδ, hbdImpl⟩ := hM₁ M hLeMaxLeftIdentity_2
  obtain ⟨u, hu, tendstoAtTop_26⟩ := mem_closure_iff_seq_limit.mp hx
  choose τ hτ lam hlam using hu
  choose γ hγ hsmoothInProof_4 using fun n => hHsmooth_5 (τ n) (hτ n)
  choose π ζ hζ numberFieldHouse_2 hspec using fun n => htrans g M hM2 (γ n) (hγ n)
  choose s A N hs hA heq using fun n => hspec n (τ n) (hτ n)
  have hθ : ∀ n c', expInProof M (matrixInProof_70 (γ n) (τ n)) (π n c') =
      s n * ζ n c' * expInProof M (τ n) c' := fun n c' => by
    simpa [expInProof] using heq n 0 c'
  have hpos : 0 < 8 * M ^ 2 := by positivity
  let S : Set ℂ := {z | z ^ (8 * M ^ 2) = 1}
  have hS : S.Finite := (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset.finite_toSet.subset
    fun z hz =>
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hpos).mpr hz))
  have : Finite S := hS.to_subtype
  obtain ⟨⟨π₀, isOfFinOrderInProof_8⟩, φ, hφ, hCompDerIdentity⟩ :=
    strictMonoEqB fun n => (π n, fun c' => (⟨ζ n c', hζ n c'⟩ : S))
  have hHsmooth_3 : ∀ n, π (φ n) = π₀ := fun n => congrArg Prod.fst (hCompDerIdentity n)
  have hHsmooth : ∀ n c', ζ (φ n) c' = isOfFinOrderInProof_8 c' := fun n c' =>
    congrArg (fun p : (CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M) × (CharZeroDerivationRankGermData g M → S) =>
      (p.2 c' : ℂ)) (hCompDerIdentity n)
  have isPrimitiveRoot_16 : ∀ c', ‖(isOfFinOrderInProof_8 c' : ℂ)‖ = 1 := fun c' => norm_eq_one_of_pow_eq_one (isOfFinOrderInProof_8 c').2 hpos.ne'
  have hHsmooth_2 : ∀ c', (isOfFinOrderInProof_8 c' : ℂ) ≠ 0 := fun c' h => by simpa [h] using isPrimitiveRoot_16 c'
  have key : ∀ n c', u (φ n) c' = lam (φ n) * (s (φ n))⁻¹ *
      ((isOfFinOrderInProof_8 c' : ℂ)⁻¹ * expInProof M (matrixInProof_70 (γ (φ n)) (τ (φ n))) (π₀ c')) :=
    fun n c' => by
      rw [hlam, ← hHsmooth_3 n, hθ, hHsmooth]
      have h1 := hs (φ n)
      have h2 := hHsmooth_2 c'
      simp only [Pi.smul_apply, smul_eq_mul, expInProof_4]
      field_simp
  have hToEmbeddingEqBy : BijOnCondition M (T.map π₀.toEmbedding) := by
    simpa only [hHsmooth_3 0] using numberFieldHouse_2 (φ 0) T hT
  obtain ⟨σ', hσ', μ', hx'⟩ := siegelEqMul hc hδ hsmooth hbdImpl π₀ isPrimitiveRoot_16 hToEmbeddingEqBy
    (tendstoAtTop_26.comp hφ.tendsto_atTop) hxTImpl (fun n => (hact g _ (hγ (φ n)) _ (hτ (φ n))).2.1)
    (fun n => hsmoothInProof_4 (φ n)) key
  let G : symplecticGroup (Fin g) ℤ := ⟨γ (φ 0), hγ (φ 0)⟩
  obtain ⟨-, isSymmInProof_33, hcomp⟩ := hact g (G⁻¹).1 (G⁻¹).2 σ' hσ'
  have honeImpl : γ (φ 0) * (G⁻¹).1 = 1 := by
    change ((G * G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1
    rw [mul_inv_cancel]
    rfl
  have hback : matrixInProof_70 (γ (φ 0)) (matrixInProof_70 (G⁻¹).1 σ') = σ' := by
    rw [← hcomp _ (hγ (φ 0)), honeImpl, matrixIdentity_143]
  obtain ⟨s'', A'', N'', hs'', -, hWeierstrassCurveIdentity_2⟩ := hspec (φ 0) _ isSymmInProof_33
  refine ⟨_, isSymmInProof_33, μ' * s'', funext fun c' => ?_⟩
  have h := hWeierstrassCurveIdentity_2 0 c'
  simp only [mulVec_zero, zero_dotProduct, mul_zero, Complex.exp_zero, mul_one, hback, hHsmooth_3,
    hHsmooth] at h
  rw [hx' c']
  change μ' * ((isOfFinOrderInProof_8 c' : ℂ)⁻¹ * expInProof_2 M σ' 0 (π₀ c')) =
    μ' * s'' * expInProof_2 M (matrixInProof_70 (G⁻¹).1 σ') 0 c'
  rw [h]
  have h2 := hHsmooth_2 c'
  field_simp

end Arithmetic.AbelianHeights

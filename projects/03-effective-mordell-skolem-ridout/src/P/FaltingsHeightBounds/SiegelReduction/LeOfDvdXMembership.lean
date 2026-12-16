module
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition6

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial Filter Topology

private lemma matrixIdentity_143 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixInProof_70 1 τ = τ := by
  have h1 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = fromBlocks 1 0 0 1 :=
    Matrix.fromBlocks_one.symm
  rw [matrixInProof_70, matrixInProof_98, matrixInProof_79, h1]
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  simp [Matrix.map_one]

private lemma matrixIdentity_1173 (hA : MatrixSymplecticGroupCondition) {g : ℕ}
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    ∃ β ∈ symplecticGroup (Fin g) ℤ, matrixInProof_70 β (matrixInProof_70 γ τ) = τ := by
  let a : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
  refine ⟨((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ), (a⁻¹).2, ?_⟩
  have h1 : ((a⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix _ _ ℤ) * γ = 1 :=
    congrArg Subtype.val (inv_mul_cancel a)
  rw [← (hA g γ hγ τ hτ).2.2 _ (a⁻¹).2, h1, matrixIdentity_143]

private def arithmeticAbelianHeights_136 {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (p : arithmeticAbelianHeights g) : ℂ :=
  if p.1.1 = p.1.2 then A p.1.1 p.1.2 / 2 else A p.1.1 p.1.2

private lemma sumEqA {g : ℕ} {A : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsSymm) :
    ∑ p : arithmeticAbelianHeights g, arithmeticAbelianHeights_136 A p • matrixInProof_67 p = A := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixInProof_67, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [Finset.sum_eq_single ⟨(i, j), h.le⟩]
    · simp [arithmeticAbelianHeights_136, h.ne, h.ne']
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(b = i ∧ a = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      simp [hp, this]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [arithmeticAbelianHeights_136]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have h2 : ¬(b = i ∧ a = i) := fun h => hp ⟨h.2, h.1⟩
      simp [hp, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h.le⟩]
    · simp [arithmeticAbelianHeights_136, h.ne, h.ne', hA.apply i j]
    · rintro ⟨⟨a, b⟩, hab⟩ - hp
      simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq] at hp
      have : ¬(a = i ∧ b = j) := by
        rintro ⟨rfl, rfl⟩
        exact absurd (lt_of_lt_of_le h hab) (lt_irrefl _)
      have h3 : ¬(b = i ∧ a = j) := fun h' => hp ⟨h'.2, h'.1⟩
      simp [this, h3]
    · simp

private lemma matrixEqA_6 {g : ℕ} {τ A : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (hA : A.IsSymm) : matrixInProof_77 τ (arithmeticAbelianHeights_136 (A - τ)) = A := by
  rw [matrixInProof_77, sumEqA (hA.sub hτ), add_sub_cancel]

private lemma tendstoGtAtTop_96 {g : ℕ} {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hF : ContinuousOn (fun t => F (matrixInProof_77 τ t)) (Metric.ball 0 ε))
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hu : ∀ n, (u n).IsSymm) (hlim : Tendsto u atTop (𝓝 τ)) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F τ)) := by
  have hcont : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => arithmeticAbelianHeights_136 (A - τ) := by
    refine continuous_pi fun p => ?_
    unfold arithmeticAbelianHeights_136
    split_ifs
    · exact ((continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)).div_const _
    · exact (continuous_apply_apply _ _).comp (continuous_id.sub continuous_const)
  have h0 : arithmeticAbelianHeights_136 (τ - τ) = 0 := by
    funext p
    simp [arithmeticAbelianHeights_136]
  have ht : Tendsto (fun n => arithmeticAbelianHeights_136 (u n - τ)) atTop (𝓝 0) := by
    rw [← h0]
    exact (hcont.tendsto τ).comp hlim
  have hat := (hF.continuousAt (Metric.ball_mem_nhds 0 hε)).tendsto.comp ht
  have hc0 : matrixInProof_77 τ 0 = τ := by simp [matrixInProof_77]
  simp only [Function.comp_def, matrixEqA_6 hτ (hu _), hc0] at hat
  exact hat

private lemma normLeAdd_12 {g : ℕ} {c R : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : MinCondition c τ) (hR : ∑ i, (τ i i).im ≤ R)
    (i j : Fin g) : ‖τ i j‖ ≤ 1 / 2 + |R| / c := by
  have hii : (τ i i).im ≤ R := by
    refine le_trans ?_ hR
    exact Finset.single_le_sum (fun k _ => (hc.le.trans (hτ.1 k))) (Finset.mem_univ i)
  have himImpl : |(τ i j).im| ≤ |R| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans (hii.trans (le_abs_self R))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (hτ.2.2.2 i j) himImpl)

private lemma siegel_4 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {u : ℕ → Matrix (Fin g) (Fin g) ℂ} (hsymm : ∀ n, (u n).IsSymm)
    (hred : ∀ n, MinCondition c (u n)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hlim : Tendsto u atTop (𝓝 τ)) : SiegelImpl τ := by
  have hNormLeX : ∀ i j, Tendsto (fun n => u n i j) atTop (𝓝 (τ i j)) := fun i j =>
    ((continuous_apply_apply i j).tendsto τ).comp hlim
  have hsym : τ.IsSymm := Matrix.IsSymm.ext fun i j =>
    tendsto_nhds_unique ((hNormLeX j i).congr fun n => (hsymm n).apply i j) (hNormLeX i j)
  have hdiag : ∀ i, c ≤ (τ i i).im := fun i =>
    ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (hNormLeX i i))
      (Eventually.of_forall fun n => (hred n).1 i)
  have hform : ∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m := by
    intro m
    have hl : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => c * ∑ i, (A i i).im * m i ^ 2 := by
      fun_prop
    have hr : Continuous fun A : Matrix (Fin g) (Fin g) ℂ => m ⬝ᵥ A.map Complex.im *ᵥ m := by
      simp only [dotProduct, mulVec, Matrix.map_apply]
      fun_prop
    exact le_of_tendsto_of_tendsto' ((hl.tendsto τ).comp hlim) ((hr.tendsto τ).comp hlim)
      fun n => (hred n).2.2.1 m
  refine ⟨hsym, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym.apply i j]
  · have hpos : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (by simpa using hi)))⟩
    have h2 : c * ∑ i, x i ^ 2 ≤ ∑ i, (τ i i).im * x i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (sq_nonneg _)
    have := hform x
    simp only [star_trivial]
    nlinarith [mul_pos hc hpos]

private lemma tLeLog_3 {ε A δ t : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (h : ε < A * Real.exp (-(δ * t))) : t ≤ (Real.log A - Real.log ε) / δ := by
  have hexpImpl := Real.exp_pos (-(δ * t))
  have hA : 0 < A := by
    by_contra hA
    have hA' := not_lt.1 hA
    nlinarith
  have differentiableOnEqExp := Real.log_lt_log hε h
  rw [Real.log_mul hA.ne' hexpImpl.ne', Real.log_exp] at differentiableOnEqExp
  rw [le_div_iff₀ hδ]
  linarith

private lemma powIdentity_601 {N : ℕ} (hN : 0 < N) : {z : ℂ | z ^ N = 1}.Finite :=
  (Polynomial.nthRoots N (1 : ℂ)).toFinset.finite_toSet.subset fun z hz => by
    simpa [Polynomial.mem_nthRoots hN] using hz

private lemma xMembership_45 (hA : MatrixSymplecticGroupCondition) (hJImpl : SymplecticGroupToEmbeddingCondition_2)
    (hθ : MatrixSiegelCondition_5) (hW : MatrixSiegelCondition_50) {g M : ℕ} (h2 : 2 ∣ M) (hM : 0 < M)
    {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, MinCondition c (matrixInProof_70 γ τ))
    {C δ : ℝ} (hδ : 0 < δ)
    (hCD : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
      (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
        ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {x : CharZeroDerivationRankGermData g M ⊕ Frame g M → ℂ} (hx : x ∈ closure (frameInProof_39 g M))
    {T : Finset (CharZeroDerivationRankGermData g M)} (hT : BijOnCondition M T)
    (hχ : eval (fun c => x (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) : x ∈ frameInProof_39 g M := by
  classical
  obtain ⟨u, hSpaceMemSubmodule, hMemClosureIffSeqLimit_2⟩ := mem_closure_iff_seq_limit.1 hx
  choose τ hτ a ha using hSpaceMemSubmodule
  choose γ hγ hred using fun k => hc (τ k) (hτ k)
  set τ' : ℕ → Matrix (Fin g) (Fin g) ℂ := fun k => matrixInProof_70 (γ k) (τ k)
  have hSiegelIdentity_2 : ∀ k, SiegelImpl (τ' k) := fun k => (hA g (γ k) (hγ k) (τ k) (hτ k)).2.1
  choose β hβ hArithmeticActionMemSubmodule using fun k => matrixIdentity_1173 hA (hγ k) (hτ k)
  choose σ ζ hζ cardInProof_130 hmodImpl using fun k => hJImpl g M h2 hM (β k) (hβ k)
  choose h hh2Impl hMulEqValueNonneg_2 hLogHeightIdentity using fun k => hmodImpl k (τ' k) (hSiegelIdentity_2 k)
  have hInlEqMul : ∀ k c, u k (Sum.inl c) = a k * h k * ζ k c * expInProof M (τ' k) (σ k c) := by
    intro k c
    have e := hMulEqValueNonneg_2 k c
    rw [hArithmeticActionMemSubmodule k] at e
    rw [ha k, Sum.elim_inl, e]
    ring
  have hAevalRename : ∀ k f, u k (Sum.inr f) = (a k * h k) ^ arithmeticAbelianHeights_2 g * (∏ s, ζ k (f s)) *
      genFinsuppMembership M (τ' k) (fun s => σ k (f s)) := by
    intro k f
    have e := hLogHeightIdentity k f
    rw [hArithmeticActionMemSubmodule k] at e
    rw [ha k, Sum.elim_inr, e, mul_pow]
    ring
  have hIsPrimitiveRootEqPowOfCoprime : ∀ k c, ‖ζ k c‖ = 1 := fun k c =>
    norm_eq_one_of_pow_eq_one (hζ k c) (by positivity)
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u hMemClosureIffSeqLimit_2)
  have topInProof_63 : ∀ k, ‖u k‖ ≤ B := fun k => hB _ ⟨k, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (topInProof_63 0)
  have hμ : ∀ k, ‖a k * h k‖ ≤ B / δ := by
    intro k
    obtain ⟨c', hc'⟩ := (hCD (τ' k) (hSiegelIdentity_2 k) (hred k)).1
    have h1 : ‖u k (Sum.inl ((σ k).symm c'))‖ ≤ B := (norm_le_pi_norm (u k) _).trans (topInProof_63 k)
    rw [hInlEqMul, Equiv.apply_symm_apply, norm_mul, norm_mul, hIsPrimitiveRootEqPowOfCoprime, mul_one] at h1
    rw [le_div_iff₀ hδ]
    exact (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans h1
  have hContinuousApplyApply : ∀ (S : Finset (CharZeroDerivationRankGermData g M)) (y : CharZeroDerivationRankGermData g M → ℂ),
      eval y (mvPolynomialInProof_24 S) = ∏ c ∈ S, y c := by
    intro S y
    simp [mvPolynomialInProof_24, map_prod]
  have hTendstoGtInl : Tendsto (fun k => ∏ c ∈ T, u k (Sum.inl c)) atTop
      (𝓝 (∏ c ∈ T, x (Sum.inl c))) :=
    tendsto_finsetProd T fun c _ => ((continuous_apply (Sum.inl c)).tendsto x).comp hMemClosureIffSeqLimit_2
  have hValueEqZero_20 : 0 < ‖∏ c ∈ T, x (Sum.inl c)‖ := norm_pos_iff.2 (by simpa [hContinuousApplyApply] using hχ)
  set ε := ‖∏ c ∈ T, x (Sum.inl c)‖ / 2
  have logHeightLeFinrank : ∀ᶠ k in atTop, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ :=
    ((continuous_norm.tendsto _).comp hTendstoGtInl).eventually (lt_mem_nhds (half_lt_self hValueEqZero_20))
  set R := (Real.log ((B / δ) ^ T.card * C) - Real.log ε) / δ
  have htrImpl : ∀ k, ε < ‖∏ c ∈ T, u k (Sum.inl c)‖ → ∑ i, (τ' k i i).im ≤ R := by
    intro k hk
    apply tLeLog_3 (half_pos hValueEqZero_20) hδ
    have hprodImpl : ∏ c ∈ T, u k (Sum.inl c) = (a k * h k) ^ T.card * (∏ c ∈ T, ζ k c) *
        eval (expInProof_4 M (τ' k)) (mvPolynomialInProof_24 (T.map (σ k).toEmbedding)) := by
      rw [hContinuousApplyApply, Finset.prod_map]
      simp only [hInlEqMul, Finset.prod_mul_distrib, Finset.prod_const, expInProof_4,
        Equiv.coe_toEmbedding, mul_pow]
    have hnorm : ‖∏ c ∈ T, ζ k c‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun c _ => hIsPrimitiveRootEqPowOfCoprime k c
    have hdec := (hCD (τ' k) (hSiegelIdentity_2 k) (hred k)).2.2 _ (cardInProof_130 k T hT)
    rw [hprodImpl, norm_mul, norm_mul, hnorm, mul_one, norm_pow] at hk
    calc ε < _ := hk
      _ ≤ (B / δ) ^ T.card * (C * Real.exp (-(δ * ∑ i, (τ' k i i).im))) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hμ k) _) hdec (norm_nonneg _)
          (pow_nonneg (div_nonneg hB0 hδ.le) _)
      _ = _ := by ring
  set N := 8 * M ^ 2
  have hN : 0 < N := by positivity
  have hIfin : ((Set.univ : Set (CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)) ×ˢ
      Set.pi Set.univ (fun _ : CharZeroDerivationRankGermData g M => {z : ℂ | z ^ N = 1})).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => powIdentity_601 hN)
  have evalIdentity_510 : ∃ᶠ k in atTop, ∃ i ∈ (Set.univ : Set (CharZeroDerivationRankGermData g M ≃ CharZeroDerivationRankGermData g M)) ×ˢ
      Set.pi Set.univ (fun _ : CharZeroDerivationRankGermData g M => {z : ℂ | z ^ N = 1}), (σ k, ζ k) = i :=
    Frequently.of_forall fun k =>
      ⟨(σ k, ζ k), ⟨Set.mem_univ _, fun c _ => show ζ k c ^ N = 1 from hζ k c⟩, rfl⟩
  obtain ⟨⟨σ₀, isOfFinOrderInProof_8⟩, -, hi⟩ := hIfin.frequently_exists.1 evalIdentity_510
  obtain ⟨φ, hφ, hIdealEqMvPolynomial⟩ := extraction_of_frequently_atTop (hi.and_eventually logHeightLeFinrank)
  obtain ⟨P, hP1, hP2⟩ : ∃ P : ℕ → (Fin g → Fin g → ℂ) × ℂ,
      (∀ n i j, (P n).1 i j = τ' (φ n) i j) ∧ ∀ n, (P n).2 = a (φ n) * h (φ n) :=
    ⟨fun n => (fun i j => τ' (φ n) i j, a (φ n) * h (φ n)), fun _ _ _ => rfl, fun _ => rfl⟩
  have hr : 0 ≤ 1 / 2 + |R| / c := by positivity
  have hMvPolynomialIdentity_4 : ∀ n, P n ∈ Metric.closedBall 0 (max (1 / 2 + |R| / c) (B / δ)) := by
    intro n
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun i =>
      (pi_norm_le_iff_of_nonneg (hr.trans (le_max_left _ _))).2 fun j => ?_,
      by rw [hP2]; exact (hμ _).trans (le_max_right _ _)⟩
    rw [hP1]
    exact (normLeAdd_12 hc0 (hred _) (htrImpl _ (hIdealEqMvPolynomial n).2) i j).trans (le_max_left _ _)
  obtain ⟨⟨mvPolynomialInProof_1027, hContinuousApplyApply_5⟩, -, φ₂, hφ₂, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hMvPolynomialIdentity_4
  have hψ : StrictMono (φ ∘ φ₂) := hφ.comp hφ₂
  have hTendstoEqBy_15 : Tendsto (fun n => τ' (φ (φ₂ n))) atTop (𝓝 (mvPolynomialInProof_1027 : Matrix (Fin g) (Fin g) ℂ)) := by
    have e : Tendsto (fun n => (P (φ₂ n)).1) atTop (𝓝 mvPolynomialInProof_1027) := (continuous_fst.tendsto _).comp hlim
    have hfunImpl : (fun n => τ' (φ (φ₂ n))) = fun n => (P (φ₂ n)).1 :=
      funext fun n => funext fun i => funext fun j => (hP1 _ i j).symm
    rw [hfunImpl]
    exact e
  have hTendstoEqContinuousFst : Tendsto (fun n => a (φ (φ₂ n)) * h (φ (φ₂ n))) atTop (𝓝 hContinuousApplyApply_5) := by
    have e : Tendsto (fun n => (P (φ₂ n)).2) atTop (𝓝 hContinuousApplyApply_5) := (continuous_snd.tendsto _).comp hlim
    exact e.congr fun n => hP2 _
  have hSiegelIdentity_6 : SiegelImpl (mvPolynomialInProof_1027 : Matrix (Fin g) (Fin g) ℂ) :=
    siegel_4 hc0 (u := fun n => τ' (φ (φ₂ n))) (fun n => (hSiegelIdentity_2 _).1)
      (fun n => hred _) hTendstoEqBy_15
  obtain ⟨ε₁, hε₁, -, hPolynomialEqZero_3⟩ := hθ g M mvPolynomialInProof_1027 hSiegelIdentity_6
  obtain ⟨ε₂, hε₂, -, hWcImpl⟩ := hW g M mvPolynomialInProof_1027 hSiegelIdentity_6
  have hAlgebraMapIdentity_55 : ∀ n, σ (φ (φ₂ n)) = σ₀ := fun n => (Prod.ext_iff.1 (hIdealEqMvPolynomial (φ₂ n)).1).1
  have hExtIffIdentity_2 : ∀ n, ζ (φ (φ₂ n)) = isOfFinOrderInProof_8 := fun n => (Prod.ext_iff.1 (hIdealEqMvPolynomial (φ₂ n)).1).2
  have hTendstoEqTendstoAtTop_3 : Tendsto (fun n => u (φ (φ₂ n))) atTop (𝓝 x) := hMemClosureIffSeqLimit_2.comp hψ.tendsto_atTop
  have hAlgebraMapIdentity_14 : ∀ c, x (Sum.inl c) = hContinuousApplyApply_5 * isOfFinOrderInProof_8 c * expInProof M mvPolynomialInProof_1027 (σ₀ c) := by
    intro c
    have h1 := ((continuous_apply (Sum.inl c)).tendsto x).comp hTendstoEqTendstoAtTop_3
    have isIntegralUpdate_3 := tendstoGtAtTop_96 (F := fun τ => expInProof M τ (σ₀ c)) hSiegelIdentity_6.1 hε₁
      (hPolynomialEqZero_3 (σ₀ c)).continuousOn (fun n => (hSiegelIdentity_2 _).1) hTendstoEqBy_15
    have h2 := (hTendstoEqContinuousFst.mul_const (isOfFinOrderInProof_8 c)).mul isIntegralUpdate_3
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, hInlEqMul, hAlgebraMapIdentity_55, hExtIffIdentity_2]
  have hxW : ∀ f, x (Sum.inr f) = hContinuousApplyApply_5 ^ arithmeticAbelianHeights_2 g * (∏ s, isOfFinOrderInProof_8 (f s)) *
      genFinsuppMembership M mvPolynomialInProof_1027 (fun s => σ₀ (f s)) := by
    intro f
    have h1 := ((continuous_apply (Sum.inr f)).tendsto x).comp hTendstoEqTendstoAtTop_3
    have hWl := tendstoGtAtTop_96 (F := fun τ => genFinsuppMembership M τ (fun s => σ₀ (f s))) hSiegelIdentity_6.1
      hε₂ (hWcImpl (fun s => σ₀ (f s))).continuousOn (fun n => (hSiegelIdentity_2 _).1) hTendstoEqBy_15
    have h2 := ((hTendstoEqContinuousFst.pow (arithmeticAbelianHeights_2 g)).mul_const (∏ s, isOfFinOrderInProof_8 (f s))).mul hWl
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp_apply, hAevalRename, hAlgebraMapIdentity_55, hExtIffIdentity_2]
  obtain ⟨h₀, hContinuousApplyApply_4, hContinuousApplyApply_3, hContinuousApplyApply_2⟩ := hmodImpl (φ (φ₂ 0)) mvPolynomialInProof_1027 hSiegelIdentity_6
  rw [hAlgebraMapIdentity_55, hExtIffIdentity_2] at hContinuousApplyApply_3 hContinuousApplyApply_2
  have hact := hA g (β (φ (φ₂ 0))) (hβ _) mvPolynomialInProof_1027 hSiegelIdentity_6
  have hh₀ : h₀ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hContinuousApplyApply_4
    exact hact.1.ne_zero hContinuousApplyApply_4.symm
  refine ⟨matrixInProof_70 (β (φ (φ₂ 0))) mvPolynomialInProof_1027, hact.2.1, hContinuousApplyApply_5 / h₀, ?_⟩
  funext z
  rcases z with c | f
  · rw [Sum.elim_inl, hAlgebraMapIdentity_14 c, hContinuousApplyApply_3 c]
    field_simp
  · rw [Sum.elim_inr, hxW f, hContinuousApplyApply_2 f, div_pow]
    field_simp

theorem leOfDvdXMembership : ArithmeticAbelianHeightsCondition_183 := by
  intro hA hR hJImpl hθ hW hD g
  obtain ⟨c, hc0, hc⟩ := hR g
  obtain ⟨M₁, hM₁⟩ := hD g c hc0
  refine ⟨2 * (M₁ + 1), by omega, fun M hM hdivImpl x hx ⟨T, hT, hχ⟩ => ?_⟩
  have hle : 2 * (M₁ + 1) ≤ M := Nat.le_of_dvd hM hdivImpl
  obtain ⟨C, δ, hδ, hCD⟩ := hM₁ M (by omega)
  exact xMembership_45 hA hJImpl hθ hW (dvd_trans ⟨M₁ + 1, rfl⟩ hdivImpl) hM hc0 hc hδ hCD hx
    hT hχ

end Arithmetic.AbelianHeights

module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition4

noncomputable section

namespace Arithmetic.AbelianHeights

open Filter Topology

variable {g : ℕ}

private def arithmeticAbelianHeights_46 (τ₀ τ : Matrix (Fin g) (Fin g) ℂ) : arithmeticAbelianHeights g → ℂ :=
  fun p => if p.1.1 = p.1.2 then (τ - τ₀) p.1.1 p.1.1 / 2 else (τ - τ₀) p.1.1 p.1.2

private lemma continuousInProof_34 (τ₀ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (arithmeticAbelianHeights_46 τ₀) := by
  refine continuous_pi fun p => ?_
  by_cases h : p.1.1 = p.1.2
  · simp only [arithmeticAbelianHeights_46, h, ↓reduceIte]
    fun_prop
  · simp only [arithmeticAbelianHeights_46, h, ↓reduceIte]
    fun_prop

private lemma valueEqZero_532 (τ₀ : Matrix (Fin g) (Fin g) ℂ) : arithmeticAbelianHeights_46 τ₀ τ₀ = 0 := by
  funext p
  simp [arithmeticAbelianHeights_46]

private lemma matrixIdentity_844 {τ₀ τ : Matrix (Fin g) (Fin g) ℂ} (h₀ : τ₀.IsSymm)
    (h : τ.IsSymm) : matrixInProof_77 τ₀ (arithmeticAbelianHeights_46 τ₀ τ) = τ := by
  have hD : (τ - τ₀).IsSymm := h.sub h₀
  set D := τ - τ₀ with denInProof_12
  suffices hs : ∑ p, arithmeticAbelianHeights_46 τ₀ τ p • matrixInProof_67 p = D by
    rw [matrixInProof_77, hs, denInProof_12, add_sub_cancel]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixInProof_67, Matrix.add_apply,
    Matrix.single_apply, smul_eq_mul]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [Finset.sum_eq_single ⟨(i, j), hij.le⟩]
    · simp [arithmeticAbelianHeights_46, hij.ne, hij.ne', denInProof_12]
    · rintro ⟨⟨a, b⟩, hab⟩ - hNeInProof
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) hNeInProof
      by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
    · simp [arithmeticAbelianHeights_46, denInProof_12]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ - hNeInProof
      simp only at hab ⊢
      by_cases h1 : a = i ∧ b = i
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h1; rfl) hNeInProof
      have h2 : ¬ (b = i ∧ a = i) := fun h2 => h1 ⟨h2.2, h2.1⟩
      simp [h1, h2]
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), hij.le⟩]
    · simp [arithmeticAbelianHeights_46, hij.ne, hij.ne', denInProof_12]
      simpa [denInProof_12, Matrix.sub_apply] using (hD.apply j i).symm
    · rintro ⟨⟨a, b⟩, hab⟩ - hNeInProof
      simp only at hab ⊢
      by_cases h2 : b = i ∧ a = j
      · exact absurd (by obtain ⟨rfl, rfl⟩ := h2; rfl) hNeInProof
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        exact absurd hab (not_le.2 hij)
      simp [h1, h2]
    · simp

private lemma fderivIdentity_39 {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {t : E} {w : F} (hf : DifferentiableAt ℂ f (t, w)) :
    fderiv ℂ (fun w' => f (t, w')) w = (fderiv ℂ f (t, w)).comp (ContinuousLinearMap.inr ℂ E F) :=
  (hf.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).fderiv

private lemma siegelGt (hsmooth : MatrixSiegelCondition_6) (g M : ℕ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixElim M p.1 p.2 I)
      {p | SiegelImpl p.1} := by
  intro q hq
  obtain ⟨τ₀, z₀⟩ := q
  have h₀ : SiegelImpl τ₀ := hq
  obtain ⟨ε, hε, -, hF⟩ := hsmooth g M τ₀ h₀
  set U : Set ((arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ)) := Metric.ball 0 ε ×ˢ Set.univ with hUdef
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_univ
  set Φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) :=
    fun q => (arithmeticAbelianHeights_46 τ₀ q.1, q.2) with depInProof_147
  have hΦ : Continuous Φ := (continuousInProof_34 τ₀).comp continuous_fst |>.prodMk continuous_snd
  have pointIsOfFinAddOrder : Φ (τ₀, z₀) ∈ U := by
    simp [depInProof_147, hUdef, valueEqZero_532, hε]
  have hMemNhdsIdentity_2 : U ∈ 𝓝 (Φ (τ₀, z₀)) := hU.mem_nhds pointIsOfFinAddOrder
  set F : CharZeroDerivationRankGermData g M → (arithmeticAbelianHeights g → ℂ) × (Fin g → ℂ) → ℂ :=
    fun c p => expInProof_2 M (matrixInProof_77 τ₀ p.1) p.2 c with hArgIdentity
  set G : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ := fun q =>
    (Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (arithmeticAbelianHeights g → ℂ) (Fin g → ℂ) (Pi.single j 1))).det
    with hGdef
  have hG : ContinuousAt G (τ₀, z₀) := by
    refine (continuous_id.matrix_det).continuousAt.comp
      (f := fun q => Matrix.of fun s t : Option (Fin g) =>
      t.elim (F (I s) (Φ q)) fun j => fderiv ℂ (F (I s)) (Φ q)
        (ContinuousLinearMap.inr ℂ (arithmeticAbelianHeights g → ℂ) (Fin g → ℂ) (Pi.single j 1))) ?_
    refine continuousAt_pi.2 fun s => continuousAt_pi.2 fun t => ?_
    cases t with
    | none =>
      exact ((hF (I s)).continuousOn.continuousAt hMemNhdsIdentity_2).comp hΦ.continuousAt
    | some j =>
      exact (((hF (I s)).continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hMemNhdsIdentity_2).comp
        hΦ.continuousAt |>.clm_apply continuousAt_const
  have heq : ∀ᶠ q in 𝓝[{p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | SiegelImpl p.1}] (τ₀, z₀),
      matrixElim M q.1 q.2 I = G q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hΦ.continuousAt.preimage_mem_nhds hMemNhdsIdentity_2)] with q hq hLogLeU
    obtain ⟨τ, z⟩ := q
    have hτ : SiegelImpl τ := hq
    have hchart : matrixInProof_77 τ₀ (arithmeticAbelianHeights_46 τ₀ τ) = τ := matrixIdentity_844 h₀.1 hτ.1
    simp only [hGdef, matrixElim]
    congr 1
    ext s t
    cases t with
    | none => simp [hArgIdentity, depInProof_147, hchart]
    | some j =>
      have hd : DifferentiableAt ℂ (F (I s)) (Φ (τ, z)) :=
        ((hF (I s)).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hLogLeU)
      have := fderivIdentity_39 hd
      simp only [Matrix.of_apply, Option.elim_some, depInProof_147]
      rw [← ContinuousLinearMap.comp_apply, ← this]
      simp [hArgIdentity, hchart]
  exact hG.continuousWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hq)

private def matrixElim_12 (M : ℕ) (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) : ℂ :=
  p.2.2.1 ^ 2 * p.2.2.2 ^ (g + 1) * (matrixElim M p.1 p.2.1 I / (2 * Real.pi * Complex.I) ^ g)

private lemma matrixSiegelEq {M : ℕ} (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (hsvImpl : ∀ (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), SiegelImpl τ₁ → SiegelImpl τ₂ →
      elimInProof_13 M τ₁ z₁ s₁ t₁ = elimInProof_13 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * matrixElim M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * matrixElim M τ₂ z₂ I)
    (p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) (hp : SiegelImpl p.1) :
    matrixSiegel_3 M I (elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2) = matrixElim_12 M I p := by
  have h : ∃ p' : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      SiegelImpl p'.1 ∧ elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2 =
        elimInProof_13 M p'.1 p'.2.1 p'.2.2.1 p'.2.2.2 := ⟨p, hp, rfl⟩
  rw [matrixSiegel_3, dite_eq_left_of_eq_true (eq_true h), matrixElim_12, ← mul_div_assoc,
    ← mul_div_assoc, hsvImpl _ _ _ _ _ _ _ _ h.choose_spec.1 hp h.choose_spec.2.symm]

private lemma matrixGt_48 (hsmooth : MatrixSiegelCondition_6) {M : ℕ}
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      matrixElim_12 M I (Matrix.of w.1, w.2.1, w.2.2.1, w.2.2.2))
      {w | SiegelImpl (Matrix.of w.1)} := by
  have hc : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1) :=
    (continuous_matrix fun i j => by fun_prop).prodMk (by fun_prop)
  have hmaps : Set.MapsTo (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1)) {w | SiegelImpl (Matrix.of w.1)} {p | SiegelImpl p.1} := fun _ hw => hw
  have h1 : ContinuousOn (fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      matrixElim M (Matrix.of w.1) w.2.1 I) {w | SiegelImpl (Matrix.of w.1)} :=
    ContinuousOn.comp (f := fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      (Matrix.of w.1, w.2.1))
      (g := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixElim M p.1 p.2 I)
      (siegelGt hsmooth g M I) hc.continuousOn hmaps
  have h2 : Continuous fun w : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ =>
      w.2.2.1 ^ 2 * w.2.2.2 ^ (g + 1) := by fun_prop
  unfold matrixElim_12
  exact h2.continuousOn.mul (h1.div_const _)

private def tendstoDistinct {M : ℕ} (a c : ℂ) (y : CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ) :
    CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M → ℂ :=
  Sum.elim (a • fun i => y (Sum.inl i)) (c • fun i => y (Sum.inr i))

private lemma continuousTendstoDistinct {M : ℕ} (a c : ℂ) :
    Continuous (tendstoDistinct (g := g) (M := M) a c) := by
  refine continuous_pi fun k => ?_
  cases k with
  | inl i => simp only [tendstoDistinct, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]; fun_prop
  | inr i => simp only [tendstoDistinct, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; fun_prop

private lemma tendstoDistinctEqMul {M : ℕ} (a c : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (s t : ℂ) :
    tendstoDistinct a c (elimInProof_13 M τ z s t) = elimInProof_13 M τ z (a * s) (c * t) := by
  funext k
  cases k <;> simp [tendstoDistinct, elimInProof_13, mul_assoc]

private lemma elimIdentity_54 {M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    elimInProof_13 M τ z 1 1 = elimInProof_14 M τ z := by
  funext k
  cases k <;> simp [elimInProof_13, elimInProof_14, expInProof_4]

private lemma sNeZero_2 {M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} {s r : ℂ}
    (h : ∃ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T ∧
      MvPolynomial.eval (fun c => elimInProof_13 M τ z s r (Sum.inl c)) (mvPolynomialInProof_24 T) ≠ 0) :
    s ≠ 0 := by
  rintro rfl
  obtain ⟨T, hT, hNeInProof⟩ := h
  have hzeroImpl : ((fun _ => 0, fun _ => 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈
      {e : (Fin g → ℕ) × (Fin g → ℕ) | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun _ => ⟨by norm_num, by norm_num⟩
  obtain ⟨c, hc, -⟩ := hT.2.surjOn hzeroImpl
  apply hNeInProof
  simp only [mvPolynomialInProof_24, map_prod, MvPolynomial.eval_X]
  exact Finset.prod_eq_zero hc (by simp [elimInProof_13])

public theorem himageDvdTrans (hsvImpl : MatrixSiegelCondition_44)
    (hsmooth : MatrixSiegelCondition_6) (himage : ZeroLocusEvalCondition)
    (valuationAlgebraMap_5 : MatrixSiegelCondition_64) : ContinuousOnMatrixSiegelCondition := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hsvImpl g
  obtain ⟨M₂, hM₂, h₂⟩ := himage g
  obtain ⟨M₃, hComputable, h₃⟩ := valuationAlgebraMap_5 g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd I x hx => ?_⟩
  have hDvdTransIdentity_6 := h₁ M hM (dvd_trans ((dvd_mul_right M₁ M₂).mul_right M₃) hdvd) I
  have hDvdTransIdentity_5 := h₂ M hM (dvd_trans ((dvd_mul_left M₂ M₁).mul_right M₃) hdvd)
  have hDvdTransIdentity_7 := h₃ M hM (dvd_trans (dvd_mul_left M₃ (M₁ * M₂)) hdvd)
  obtain ⟨τ, hτ, z, s, r, hXEqDivMulCancel⟩ := hDvdTransIdentity_5 x hx.1 hx.2.1 hx.2.2
  have hx' : x = elimInProof_13 M τ z s r := hXEqDivMulCancel
  have hs : s ≠ 0 := sNeZero_2 (hx' ▸ hx.2.1)
  obtain ⟨c₀, hc₀⟩ := hx.2.2
  rw [hx'] at hc₀
  simp only [elimInProof_13, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hc₀
  have hr : r ≠ 0 := left_ne_zero_of_mul hc₀
  have hθ : ∃ c, expInProof_2 M τ z c ≠ 0 := ⟨c₀, right_ne_zero_of_mul hc₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro η hη
  set w₀ : (Fin g → Fin g → ℂ) × (Fin g → ℂ) × ℂ × ℂ := (fun i j => τ i j, z, s, r) with hw₀
  obtain ⟨δ, hδ, hSumIdentity_9⟩ := Metric.continuousWithinAt_iff.1
    (matrixGt_48 hsmooth I w₀ hτ) η hη
  set ε := δ / (‖s‖ + ‖r‖ + 1) with univErase_21
  have hden : 0 < ‖s‖ + ‖r‖ + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hεδ : ε ≤ δ := div_le_self hδ.le (by linarith [norm_nonneg s, norm_nonneg r])
  have hPolynomialIdentity_3 : ‖s‖ * ε < δ := by
    rw [univErase_21, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  have hrε : ‖r‖ * ε < δ := by
    rw [univErase_21, mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [norm_nonneg s, norm_nonneg r]
  obtain ⟨O, hO, hMonoConditionIdentity⟩ := hDvdTransIdentity_7 τ z hτ hθ ε hε
  have castAddInProof_7 : tendstoDistinct s⁻¹ r⁻¹ x = elimInProof_14 M τ z := by
    rw [hx', tendstoDistinctEqMul, inv_mul_cancel₀ hs, inv_mul_cancel₀ hr, elimIdentity_54]
  have hpre : tendstoDistinct s⁻¹ r⁻¹ ⁻¹' O ∈ 𝓝 x :=
    (continuousTendstoDistinct s⁻¹ r⁻¹).continuousAt.preimage_mem_nhds (by rwa [castAddInProof_7])
  obtain ⟨δ', hLe_2, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨δ', hLe_2, fun y hy hyx => ?_⟩
  obtain ⟨τ', hτ', z', s₁, r₁, hyeq⟩ := hDvdTransIdentity_5 y hy.1 hy.2.1 hy.2.2
  have hy' : y = elimInProof_13 M τ' z' s₁ r₁ := hyeq
  have hyO : tendstoDistinct s⁻¹ r⁻¹ y ∈ O := hball hyx
  rw [hy', tendstoDistinctEqMul] at hyO
  obtain ⟨τ'', kInProof_2, s', r', isSymmInProof_33, heq, hCardLeG, hzcImpl, hscImpl, hrc⟩ := hMonoConditionIdentity τ' z' _ _ hτ' hyO
  have hBaseChangeEqAdd : y = elimInProof_13 M τ'' kInProof_2 (s * s') (r * r') := by
    rw [← tendstoDistinctEqMul, heq, tendstoDistinctEqMul, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hs, mul_inv_cancel₀ hr, one_mul, one_mul, hy']
  rw [hBaseChangeEqAdd, hx', matrixSiegelEq I hDvdTransIdentity_6 (τ'', kInProof_2, s * s', r * r') isSymmInProof_33,
    matrixSiegelEq I hDvdTransIdentity_6 (τ, z, s, r) hτ]
  refine hSumIdentity_9 (x := (fun i j => τ'' i j, kInProof_2, s * s', r * r')) isSymmInProof_33 ?_
  simp only [hw₀, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2 fun j => ?_,
    (dist_pi_lt_iff hδ).2 fun j => ?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    exact (hCardLeG i j).trans_le hεδ
  · rw [dist_eq_norm]
    exact (hzcImpl j).trans_le hεδ
  · rw [dist_eq_norm, show s * s' - s = s * (s' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hscImpl.le (norm_nonneg s)).trans_lt hPolynomialIdentity_3
  · rw [dist_eq_norm, show r * r' - r = r * (r' - 1) by ring, norm_mul]
    exact (mul_le_mul_of_nonneg_left hrc.le (norm_nonneg r)).trans_lt hrε

end Arithmetic.AbelianHeights

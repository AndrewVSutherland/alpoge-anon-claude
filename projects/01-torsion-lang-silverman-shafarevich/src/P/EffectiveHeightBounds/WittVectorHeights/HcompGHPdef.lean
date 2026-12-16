module
public import P.EffectiveHeightBounds.WittVectorHeights.ExpBoundLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial NumberField Height Module

private lemma isIntegralLeFinrank (𝒞 : Cone) {L L' : Type} [Field L] [Field L'] [NumberField L']
    [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L') {s₀ : L} {H B IsOpenIsConnectedCondition : ℝ}
    (hB : 0 ≤ B) (hLc : 0 ≤ IsOpenIsConnectedCondition) (hH : B < H) {N : ℕ} (inlInr : 0 < N) (hN1 : Real.exp H ≤ N)
    (hN2 : (N : ℝ) ≤ Real.exp (H + 1)) (hint : ∀ a, IsIntegral ℤ (s₀ * t a))
    (isIntegralAlgebraMap_4 : ∀ j, IsIntegral ℤ (algebraMap L L' s₀ ^ 𝒞.wt j * y j))
    (hbal_2 : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B)
    (hy : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp IsOpenIsConnectedCondition * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :
    (∀ v, IsIntegral ℤ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)) ∧
    (∀ (φ : L' →+* ℂ) v, ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤
      Real.exp (IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    (∀ v, 𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v = 𝒞.aevalIdentityLaurentPolynomial s₀ t y v / (N : L') ^ 𝒞.expBound v) ∧
    (∀ φ : L' →+* ℂ, (∃ a, Real.exp (-(B + 1)) ≤ ‖φ (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y (Sum.inl a))‖) ∧
      ∀ v, ‖φ (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + B * (1 + ∑ j, (𝒞.wt j : ℝ)))) ∧
    ∀ v, logHeight₁ (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v) ≤
      finrank ℚ L' * (IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ)) +
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (H + 1)) := by
  classical
  have independentInProof_2 : 0 ≤ H + B := by linarith
  have hInlInrDistinct : (0 : ℝ) < N := by exact_mod_cast inlInr
  have hw0 : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hupImpl : ∀ (φ : L' →+* ℂ) a, ‖φ (algebraMap L L' (s₀ * t a))‖ ≤ Real.exp (H + B) := by
    intro φ a
    obtain ⟨-, _, h⟩ := hbal_2 (φ.comp (algebraMap L L'))
    exact normLeExp_6 (h a)
  have hxt : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + (H + B) * 𝒞.expBound v) := by
    intro φ v
    rcases v with a | j
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl, Cone.expBound, Nat.cast_one, mul_one]
      exact (hupImpl φ a).trans (Real.exp_le_exp.mpr (by linarith))
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inr, Cone.expBound, map_mul, map_pow, norm_mul,
        norm_pow]
      have hISupNonnegIdentity : 0 ≤ ⨆ a, ‖φ (algebraMap L L' (t a))‖ :=
        Real.iSup_nonneg fun _ => norm_nonneg _
      have hsup : ‖φ (algebraMap L L' s₀)‖ * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ≤
          Real.exp (H + B) := by
        rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (Real.exp_pos _).le
        have := hupImpl φ a
        rwa [map_mul, map_mul, norm_mul] at this
      calc ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j * ‖φ (y j)‖
          ≤ ‖φ (algebraMap L L' s₀)‖ ^ 𝒞.wt j *
              (Real.exp IsOpenIsConnectedCondition * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j) :=
            mul_le_mul_of_nonneg_left (hy φ j) (by positivity)
        _ = Real.exp IsOpenIsConnectedCondition *
              (‖φ (algebraMap L L' s₀)‖ * ⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := by
            ring
        _ ≤ Real.exp IsOpenIsConnectedCondition * Real.exp (H + B) ^ 𝒞.wt j := by
            gcongr
        _ = Real.exp (IsOpenIsConnectedCondition + (H + B) * 𝒞.wt j) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            congr 1
            ring
  have hdivImpl : ∀ v, 𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y v =
      𝒞.aevalIdentityLaurentPolynomial s₀ t y v / (N : L') ^ 𝒞.expBound v := by
    rintro (a | j)
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl, Cone.expBound, pow_one, map_mul, map_div₀,
        map_natCast]
      ring
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inr, Cone.expBound, map_div₀, map_natCast, div_pow]
      ring
  have hExpEqBy_7 : ∀ v, Real.exp (H * 𝒞.expBound v) ≤ (N : ℝ) ^ 𝒞.expBound v := by
    intro v
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hN1 _
  have hLogHeight_5 : ∀ (φ : L' →+* ℂ) v,
      ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) := by
    intro φ v
    refine (hxt φ v).trans (Real.exp_le_exp.mpr ?_)
    have := expBoundLeSum 𝒞 v
    nlinarith
  have hIsIntegralEqBy_16 : ∀ v, IsIntegral ℤ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v) := by
    rintro (a | j)
    · simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl]
      exact (hint a).map (algebraMap L L').toIntAlgHom
    · simpa [Cone.aevalIdentityLaurentPolynomial] using isIntegralAlgebraMap_4 j
  refine ⟨hIsIntegralEqBy_16, hLogHeight_5, hdivImpl, fun φ => ⟨?_, fun v => ?_⟩, fun v => ?_⟩
  · obtain ⟨a, ha, -⟩ := hbal_2 (φ.comp (algebraMap L L'))
    refine ⟨a, ?_⟩
    rw [hdivImpl]
    simp only [Cone.aevalIdentityLaurentPolynomial, Sum.elim_inl, Cone.expBound, pow_one, map_div₀, map_natCast,
      norm_div, Complex.norm_natCast]
    have h1 : Real.exp (H - B) ≤ ‖φ (algebraMap L L' (s₀ * t a))‖ :=
      expLeNorm_2 (by linarith) ha
    rw [le_div_iff₀ hInlInrDistinct]
    calc Real.exp (-(B + 1)) * N ≤ Real.exp (-(B + 1)) * Real.exp (H + 1) := by gcongr
      _ = Real.exp (H - B) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := h1
  · rw [hdivImpl, map_div₀, map_pow, map_natCast, norm_div, norm_pow, Complex.norm_natCast,
      div_le_iff₀ (by positivity)]
    calc ‖φ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v)‖ ≤ Real.exp (IsOpenIsConnectedCondition + (H + B) * 𝒞.expBound v) := hxt φ v
      _ = Real.exp (IsOpenIsConnectedCondition + B * 𝒞.expBound v) * Real.exp (H * 𝒞.expBound v) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (IsOpenIsConnectedCondition + B * (1 + ∑ j, (𝒞.wt j : ℝ))) * (N : ℝ) ^ 𝒞.expBound v := by
          gcongr
          · exact expBoundLeSum 𝒞 v
          · exact hExpEqBy_7 v
  · rw [hdivImpl, div_eq_mul_inv]
    have hLogBound_38 : Real.log N ≤ H + 1 := by
      rw [Real.log_le_iff_le_exp hInlInrDistinct]
      exact hN2
    have hLogEqLogNonneg_10 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast inlInr)
    have hW := expBoundLeSum 𝒞 v
    have h1 := logHeightLeFinrank_11 (hIsIntegralEqBy_16 v)
      (by positivity : (0 : ℝ) ≤ IsOpenIsConnectedCondition + (H + B) * (1 + ∑ j, (𝒞.wt j : ℝ))) (hLogHeight_5 · v)
    have h2 : logHeight₁ (((N : L') ^ 𝒞.expBound v)⁻¹) ≤
        (1 + ∑ j, (𝒞.wt j : ℝ)) * (finrank ℚ L' * (H + 1)) := by
      rw [logHeight₁_inv, logHeight₁_pow]
      have h3 := logHeightLeFinrank_10 (K := L') N inlInr.ne'
      have hd : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
      have h4 : logHeight₁ (N : L') ≤ finrank ℚ L' * (H + 1) :=
        h3.trans (mul_le_mul_of_nonneg_left hLogBound_38 hd)
      exact mul_le_mul hW h4 (zero_le_logHeight₁ _) (by linarith)
    calc logHeight₁ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v * ((N : L') ^ 𝒞.expBound v)⁻¹)
        ≤ logHeight₁ (𝒞.aevalIdentityLaurentPolynomial s₀ t y v) + logHeight₁ (((N : L') ^ 𝒞.expBound v)⁻¹) :=
          logHeight₁_mul_le _ _
      _ ≤ _ := by nlinarith

private lemma logHeightIdentity_3 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

private lemma expDistinct_2 {L' : Type} [Field L'] [NumberField L'] {ι : Type}
    [Fintype ι] (g : ℕ)
    (u : ι → L') {s' : L'} (hs' : s' ≠ 0) {H' B' bu DifferentiableCondition_2 : ℝ} (hB' : 0 ≤ B') (hHImpl : B' < H')
    {N : ℕ} (inlInr : 0 < N) (hN1 : Real.exp H' ≤ N) (hN2 : (N : ℝ) ≤ Real.exp (H' + 1))
    (hint : ∀ f, IsIntegral ℤ (s' * u f))
    (hbal_2 : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B')
    (logHeightInProof_13 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * bu)
    (hBZ : ∀ (ω : ι → L') (B : ℝ), (∀ φ : L' →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L' →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L', ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (DifferentiableCondition_2 * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L'), A f] ≤ DifferentiableCondition_2 * (∑ f', logHeight ![(1 : L'), ω f'] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B + 1))) :
    ∃ (G : L') (A : ι → L'), G ≠ 0 ∧ ∑ f, A f * u f ^ g = G ^ g ∧
      (∀ φ : L' →+* ℂ, (∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖) ∧
        ∀ f, ‖φ (u f / G)‖ ≤ Real.exp B') ∧
      (∀ (φ : L' →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (|DifferentiableCondition_2| * (B' + 2))) ∧
      logHeight ![(1 : L'), G] ≤ finrank ℚ L' * (2 * H' + B' + 1 + bu) ∧
      ∀ f, logHeight ![(1 : L'), A f] ≤
        |DifferentiableCondition_2| * (Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2)) := by
  classical
  have hInlInrDistinct : (N : L') ≠ 0 := by exact_mod_cast inlInr.ne'
  have realInProof_33 : (0 : ℝ) < N := by exact_mod_cast inlInr
  have hLogBound_38 : Real.log N ≤ H' + 1 := by
    rw [Real.log_le_iff_le_exp realInProof_33]; exact hN2
  set G : L' := (N : L') / s' with hG
  have hG0Impl : G ≠ 0 := div_ne_zero hInlInrDistinct hs'
  have hω : ∀ f, u f / G = s' * u f / N := by
    intro f; rw [hG]; field_simp
  have hnorm : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ = ‖φ (s' * u f)‖ / N := by
    intro φ f; rw [hω, map_div₀, norm_div, map_natCast, Complex.norm_natCast]
  have hupImpl : ∀ (φ : L' →+* ℂ) f, ‖φ (u f / G)‖ ≤ Real.exp B' := by
    intro φ f
    obtain ⟨_, _, h2⟩ := hbal_2 φ
    rw [hnorm, div_le_iff₀ realInProof_33]
    calc ‖φ (s' * u f)‖ ≤ Real.exp (H' + B') := normLeExp_6 (h2 f)
      _ = Real.exp B' * Real.exp H' := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp B' * N := by gcongr
  have hlowImpl : ∀ φ : L' →+* ℂ, ∃ f, Real.exp (-(B' + 1)) ≤ ‖φ (u f / G)‖ := by
    intro φ
    obtain ⟨f, h1, _⟩ := hbal_2 φ
    refine ⟨f, ?_⟩
    rw [hnorm, le_div_iff₀ realInProof_33]
    calc Real.exp (-(B' + 1)) * N ≤ Real.exp (-(B' + 1)) * Real.exp (H' + 1) := by gcongr
      _ = Real.exp (H' - B') := by rw [← Real.exp_add]; ring_nf
      _ ≤ ‖φ (s' * u f)‖ := expLeNorm_2 (by linarith) h1
  obtain ⟨A, hA1, hA2, hA3⟩ := hBZ (fun f => u f / G) (B' + 1) (fun φ => by simpa using hlowImpl φ)
    (fun φ f => (hupImpl φ f).trans (Real.exp_le_exp.mpr (by linarith)))
  have hn : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hhN : logHeight₁ (N : L') ≤ finrank ℚ L' * (H' + 1) :=
    (logHeightLeFinrank_10 N inlInr.ne').trans (mul_le_mul_of_nonneg_left hLogBound_38 hn)
  have hsuImpl : ∀ f, logHeight₁ (s' * u f) ≤ finrank ℚ L' * (H' + B') := by
    intro f
    refine logHeightLeFinrank_11 (hint f) (by linarith) fun φ => ?_
    obtain ⟨_, _, h2⟩ := hbal_2 φ
    exact normLeExp_6 (h2 f)
  have hLogHeightEqBy_3 : ∀ f, logHeight₁ (u f / G) ≤ finrank ℚ L' * (2 * H' + B' + 1) := by
    intro f
    rw [hω, div_eq_mul_inv]
    calc logHeight₁ (s' * u f * (N : L')⁻¹)
        ≤ logHeight₁ (s' * u f) + logHeight₁ ((N : L')⁻¹) := logHeight₁_mul_le _ _
      _ = logHeight₁ (s' * u f) + logHeight₁ (N : L') := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * (H' + 1) := add_le_add (hsuImpl f) hhN
      _ = finrank ℚ L' * (2 * H' + B' + 1) := by ring
  have hdisc : 0 ≤ Real.log |(discr L' : ℝ)| := by
    apply Real.log_nonneg
    have h0 := NumberField.discr_ne_zero L'
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  refine ⟨G, A, hG0Impl, ?_, fun φ => ⟨hlowImpl φ, hupImpl φ⟩, ?_, ?_, ?_⟩
  · have hu' : ∀ f, u f = G * (u f / G) := fun f => by field_simp
    calc ∑ f, A f * u f ^ g = ∑ f, G ^ g * (A f * (u f / G) ^ g) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          conv_lhs => rw [hu' f]
          ring
      _ = G ^ g := by rw [← Finset.mul_sum, hA1, mul_one]
  · intro φ f
    refine (hA2 φ f).trans (Real.exp_le_exp.mpr ?_)
    have : DifferentiableCondition_2 * (B' + 1 + 1) ≤ |DifferentiableCondition_2| * (B' + 1 + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    linarith
  · rw [logHeightIdentity_3]
    let φ₀ : L' →+* ℂ := (Classical.arbitrary (InfinitePlace L')).embedding
    obtain ⟨f, h1, _⟩ := hbal_2 φ₀
    have hsuf : s' * u f ≠ 0 := by
      intro h0
      rw [h0, map_zero, norm_zero, Real.log_zero] at h1
      linarith
    have huf : u f ≠ 0 := right_ne_zero_of_mul hsuf
    have hLogHeightEqBy_6 : logHeight₁ s' ≤ finrank ℚ L' * (H' + B') + finrank ℚ L' * bu := by
      calc logHeight₁ s' = logHeight₁ (s' * u f * (u f)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ huf, mul_one]
        _ ≤ logHeight₁ (s' * u f) + logHeight₁ (u f)⁻¹ := logHeight₁_mul_le _ _
        _ = logHeight₁ (s' * u f) + logHeight₁ (u f) := by rw [logHeight₁_inv]
        _ ≤ _ := add_le_add (hsuImpl f) (logHeightInProof_13 f)
    calc logHeight₁ G = logHeight₁ ((N : L') * s'⁻¹) := by rw [hG, div_eq_mul_inv]
      _ ≤ logHeight₁ (N : L') + logHeight₁ s'⁻¹ := logHeight₁_mul_le _ _
      _ = logHeight₁ (N : L') + logHeight₁ s' := by rw [logHeight₁_inv]
      _ ≤ finrank ℚ L' * (H' + 1) + (finrank ℚ L' * (H' + B') + finrank ℚ L' * bu) :=
          add_le_add hhN hLogHeightEqBy_6
      _ = finrank ℚ L' * (2 * H' + B' + 1 + bu) := by ring
  · intro f
    have hsum : ∑ f', logHeight ![(1 : L'), u f' / G] ≤
        Fintype.card ι * (finrank ℚ L' * (2 * H' + B' + 1)) := by
      simp_rw [logHeightIdentity_3]
      calc ∑ f', logHeight₁ (u f' / G) ≤ ∑ _f' : ι, finrank ℚ L' * (2 * H' + B' + 1) :=
            Finset.sum_le_sum fun f' _ => hLogHeightEqBy_3 f'
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hs0 : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] :=
      Finset.sum_nonneg fun f' _ => logHeight_nonneg _
    have hClosedBallMembership : 0 ≤ ∑ f', logHeight ![(1 : L'), u f' / G] + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (B' + 1 + 1) := by
      have : 0 ≤ (finrank ℚ L' : ℝ) * (B' + 1 + 1) := mul_nonneg hn (by linarith)
      linarith
    calc logHeight ![(1 : L'), A f] ≤ DifferentiableCondition_2 * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) := hA3 f
      _ ≤ |DifferentiableCondition_2| * (∑ f', logHeight ![(1 : L'), u f' / G] +
          Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 1 + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hClosedBallMembership
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have : (finrank ℚ L' : ℝ) * (B' + 1 + 1) = finrank ℚ L' * (B' + 2) := by ring
          linarith

theorem hcompGHPdef : PadicValNatCondition_3 := by
  intro hcompG_3 hBS hBZ hBallMembership hcompG 𝒞 g d K a₀ α
  obtain ⟨CP, scaleInProof_5⟩ := hcompG_3 d
  obtain ⟨CardBoxCondition, hCB⟩ := hBS d 𝒞.θ
  obtain ⟨logHeightInProof_22, hLogHeight_2⟩ := hBS d 𝒞.Φ
  obtain ⟨DifferentiableCondition_2, hAddLeZ_2⟩ := hBZ d g 𝒞.Φ
  obtain ⟨IsDomainHenselianLocalRingCondition, extInProof_5⟩ := hBallMembership 𝒞
  obtain ⟨InlPolynomialCondition, hCD⟩ := hcompG 𝒞 d
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = |CP| := ⟨_, rfl⟩
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, B = |CardBoxCondition| := ⟨_, rfl⟩
  obtain ⟨B', hLogHeight_13⟩ : ∃ B' : ℝ, B' = |logHeightInProof_22| := ⟨_, rfl⟩
  obtain ⟨Z, spaceInProof_38⟩ : ∃ Z : ℝ, Z = |DifferentiableCondition_2| := ⟨_, rfl⟩
  obtain ⟨IsOpenIsConnectedCondition, hLogHeight_33⟩ : ∃ IsOpenIsConnectedCondition : ℝ, IsOpenIsConnectedCondition = |IsDomainHenselianLocalRingCondition| := ⟨_, rfl⟩
  obtain ⟨uniformPointsIffValuationSubring, hLogHeight_17⟩ : ∃ uniformPointsIffValuationSubring : ℝ, uniformPointsIffValuationSubring = 1 + ∑ j, (𝒞.wt j : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, hLogHeight_12⟩ : ∃ k : ℝ, k = (𝒞.k₁ : ℝ) := ⟨_, rfl⟩
  obtain ⟨toSubringMembership, hSupportCoeff⟩ : ∃ toSubringMembership : ℝ, toSubringMembership = ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    ⟨_, rfl⟩
  obtain ⟨finiteIndexInProof_5, hFiniteIndexTotalDegree⟩ : ∃ finiteIndexInProof_5 : ℕ, finiteIndexInProof_5 = ∑ f, (𝒞.W f).totalDegree := ⟨_, rfl⟩
  obtain ⟨EncArrTopEncData, hLogHeight_26⟩ : ∃ EncArrTopEncData : ℝ, EncArrTopEncData = IsOpenIsConnectedCondition + B * uniformPointsIffValuationSubring := ⟨_, rfl⟩
  obtain ⟨CastCharZeroIntegerData, hLogFiniteIndex⟩ : ∃ CastCharZeroIntegerData : ℝ, CastCharZeroIntegerData = Real.log (toSubringMembership + 1) + EncArrTopEncData * finiteIndexInProof_5 := ⟨_, rfl⟩
  obtain ⟨Δ, hPeriodPairIdentity_2⟩ : ∃ Δ : ℝ, Δ = d * (|K| + |InlPolynomialCondition|) := ⟨_, rfl⟩
  obtain ⟨C₁, hLogHeight_18⟩ : ∃ C₁ : ℝ, C₁ = (P + B + 1) * (Δ + d + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, hLogHeight_19⟩ : ∃ C₂ : ℝ, C₂ = B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) + B' + 1 :=
    ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hPdef ▸ abs_nonneg _
  have hB0 : 0 ≤ B := hBdefImpl ▸ abs_nonneg _
  have hMulNonneg_3 : 0 ≤ B' := hLogHeight_13 ▸ abs_nonneg _
  have hZ0 : 0 ≤ Z := spaceInProof_38 ▸ abs_nonneg _
  have hLogEqBy_20 : 0 ≤ IsOpenIsConnectedCondition := hLogHeight_33 ▸ abs_nonneg _
  have hW1Impl : 1 ≤ uniformPointsIffValuationSubring := by
    have : (0 : ℝ) ≤ ∑ j, (𝒞.wt j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [hLogHeight_17]; linarith
  have hk0Impl : 0 ≤ k := hLogHeight_12 ▸ Nat.cast_nonneg _
  have hSupportIdentity_5 : 0 ≤ toSubringMembership :=
    hSupportCoeff ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLogHeight_3 : 0 ≤ EncArrTopEncData := by rw [hLogHeight_26]; positivity
  have hByIdentity_10 : 0 ≤ CastCharZeroIntegerData := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ toSubringMembership + 1 by linarith)
    rw [hLogFiniteIndex]; positivity
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hValueNonneg_26 : 0 ≤ Δ := by rw [hPeriodPairIdentity_2]; positivity
  have hC₁ : P + B + 2 ≤ C₁ := by
    have : (P + B + 1) * 1 ≤ (P + B + 1) * (Δ + d + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hLogHeight_18]; linarith
  have hC₂ : B' + 1 ≤ C₂ := by
    have : 0 ≤ B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) := by
      have : 0 ≤ C₁ * k := mul_nonneg (by linarith) hk0Impl
      positivity
    rw [hLogHeight_19]; linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (P + 1) + (EncArrTopEncData + B + 1) + (B' + 1) + Z * (B' + 2) +
    (2 * C₁ + P + 1) + (EncArrTopEncData + uniformPointsIffValuationSubring + 2 * uniformPointsIffValuationSubring * C₁) + (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData) +
    Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := ⟨_, rfl⟩
  have hAlgebraMapEqBy : 0 ≤ Z * (B' + 2) := by positivity
  have insertOnePoint : 0 ≤ Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) := by
    have : 0 ≤ C₂ := by linarith
    positivity
  have hWC : 0 ≤ 2 * uniformPointsIffValuationSubring * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hDetNeZero : 0 ≤ 2 * k * C₁ := by
    have : 0 ≤ C₁ := by linarith
    positivity
  have hAddBound_40 : P + 1 ≤ C ∧ EncArrTopEncData + B + 1 ≤ C ∧ B' + 1 ≤ C ∧ Z * (B' + 2) ≤ C ∧
      2 * C₁ + P + 1 ≤ C ∧ EncArrTopEncData + uniformPointsIffValuationSubring + 2 * uniformPointsIffValuationSubring * C₁ ≤ C ∧
      2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData ≤ C ∧
      Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) ≤ C := by
    have hTransLeIdentity : 0 ≤ C₁ := by linarith only [hC₁, hP0, hB0]
    have hValueNonneg_73 : 0 ≤ C₂ := by linarith only [hC₂, hMulNonneg_3]
    rw [hCdef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith only [hP0, hB0, hMulNonneg_3, hAlgebraMapEqBy, insertOnePoint, hTransLeIdentity, hValueNonneg_73, hWC, hDetNeZero, hLogHeight_3, hByIdentity_10, hW1Impl, hk0Impl]
  obtain ⟨hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hSubmoduleFrameIdentity, hLogHeight_28, inclInProof_2, hCA⟩ := hAddBound_40
  have hHPdefIdentity : CP ≤ P := hPdef ▸ le_abs_self CP
  have hHBdefIdentity : CardBoxCondition ≤ B := hBdefImpl ▸ le_abs_self CardBoxCondition
  have hLeAbsSelfIdentity_2 : logHeightInProof_22 ≤ B' := hLogHeight_13 ▸ le_abs_self logHeightInProof_22
  have hLeAbsSelfIdentity : IsDomainHenselianLocalRingCondition ≤ IsOpenIsConnectedCondition := hLogHeight_33 ▸ le_abs_self IsDomainHenselianLocalRingCondition
  have hSumIdentity_16 : IsOpenIsConnectedCondition + B * (1 + ∑ j, (𝒞.wt j : ℝ)) = EncArrTopEncData := by rw [hLogHeight_26, hLogHeight_17]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ t y hgood
  obtain ⟨hdegImpl, hgen, hrel, -, ht0Impl, ⟨f₀, hf₀⟩, hdisc⟩ := hgood
  have hFinrankEqFinrankPos_6 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hFinrankEqBy_17 : (1 : ℝ) ≤ finrank ℚ L' := by
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L')
  have hFinrankIdentity_22 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hdegImpl
  have hJ0Impl : 0 ≤ logHeightFinrank t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = logHeightFinrank t + 1 := ⟨_, rfl⟩
  rw [← hTdef]
  rw [← hTdef] at hdisc
  have coefficientNormInProof : 1 ≤ T := by linarith only [hJ0Impl, hTdef]
  have hFinrankIdentity : logHeight t + finrank ℚ L = finrank ℚ L * T := by
    rw [hTdef, logHeightFinrank]
    field_simp
  obtain ⟨hAlgebraMapEqBy_2, hDL, hPowEqModularForm⟩ := finrankLeLog_4 hdegImpl coefficientNormInProof hFinrankIdentity hdisc (hCD L L' hdegImpl t y hgen hrel)
  rw [← hPeriodPairIdentity_2] at hDL hPowEqModularForm
  have hFinrankIdentity_17 : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast hAlgebraMapEqBy_2
  have hLogHeightEqBy_10 : logHeight t ≤ d * T := by
    have := mul_le_mul_of_nonneg_right hFinrankIdentity_17 (by linarith only [coefficientNormInProof] : (0 : ℝ) ≤ T)
    linarith only [this, hFinrankIdentity, hFinrankEqFinrankPos_6]
  have hLogEqLogNonneg_25 : 0 ≤ Real.log |(discr L : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L
    exact_mod_cast Int.one_le_abs this)
  have hLogEqLogNonneg_29 : 0 ≤ Real.log |(discr L' : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero L'
    exact_mod_cast Int.one_le_abs this)
  obtain ⟨H, hPInProof_3⟩ : ∃ H : ℝ, H = C₁ * T := ⟨_, rfl⟩
  have hByIdentity_115 : C₁ ≤ H := by
    have := mul_le_mul_of_nonneg_left coefficientNormInProof (show 0 ≤ C₁ by linarith only [hC₁, hP0, hB0])
    rw [hPInProof_3]; linarith only [this]
  have algebraMapInProof_158 : P + B + 2 ≤ H := hC₁.trans hByIdentity_115
  have hH0 : 0 ≤ H := by linarith only [algebraMapInProof_158, hP0, hB0]
  have hAddEqBy_39 : P * (Δ + 1) ≤ C₁ := by
    have : 0 ≤ P * d + (B + 1) * (Δ + d + 1) := by positivity
    rw [hLogHeight_18]; linarith only [this]
  have hAddEqBy_41 : B * (d + Δ + 1) ≤ C₁ := by
    have : 0 ≤ (P + 1) * (Δ + d + 1) := by positivity
    rw [hLogHeight_18]; linarith only [this]
  have hAddEqBy_28 : ∀ D : ℝ, 0 ≤ D → D ≤ Δ * T → CP * (D + 1) ≤ H := by
    intro D hD0 hD
    calc CP * (D + 1) ≤ P * (D + 1) := mul_le_mul_of_nonneg_right hHPdefIdentity (by linarith only [hD0])
      _ ≤ P * ((Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hD, coefficientNormInProof]) hP0
      _ = (P * (Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right hAddEqBy_39 (by linarith only [coefficientNormInProof])
      _ = H := hPInProof_3.symm
  have hLogHeightEqBy_8 : CardBoxCondition * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H := by
    have h0 : 0 ≤ logHeight t + Real.log |(discr L : ℝ)| + 1 := by
      have := logHeight_nonneg t; linarith only [this, hLogEqLogNonneg_25]
    calc CardBoxCondition * (logHeight t + Real.log |(discr L : ℝ)| + 1)
        ≤ B * (logHeight t + Real.log |(discr L : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right hHBdefIdentity h0
      _ ≤ B * ((d + Δ + 1) * T) := mul_le_mul_of_nonneg_left (by linarith only [hLogHeightEqBy_10, hDL, coefficientNormInProof]) hB0
      _ = (B * (d + Δ + 1)) * T := by ring
      _ ≤ C₁ * T := mul_le_mul_of_nonneg_right hAddEqBy_41 (by linarith only [coefficientNormInProof])
      _ = H := hPInProof_3.symm
  obtain ⟨N, inlInr, hN1, hN2⟩ := expPos_5 hH0
  have hNlt : (N : L) ≠ 0 := Nat.cast_ne_zero.mpr inlInr.ne'
  obtain ⟨θ, hSubfieldEqTop, hOneLeExp, hIsNonarchimedeanBound, hPowEqPowMul_2⟩ := scaleInProof_5 L hAlgebraMapEqBy_2 H (hAddEqBy_28 _ hLogEqLogNonneg_25 hDL)
  obtain ⟨θ', hLogHeight_15, hMaxEqMaxLt_2, hLogHeight_20, hLogHeight_32⟩ := scaleInProof_5 L' hdegImpl H (hAddEqBy_28 _ hLogEqLogNonneg_29 hPowEqModularForm)
  have hLogHeight_4 : CP < H := by linarith only [hHPdefIdentity, algebraMapInProof_158, hB0]
  obtain ⟨hInlIdentityInlInr_3, inlIdentity_10, hInlIdentityInlInr_2, hInlIdentityInlInr⟩ := expLeLogHeight θ hSubfieldEqTop hLogHeight_4 hOneLeExp hIsNonarchimedeanBound hPowEqPowMul_2 inlInr hN1 hN2
  obtain ⟨hLogHeight_25, hLogHeight_27, hLogHeight_24, hLogHeight_21⟩ :=
    expLeLogHeight θ' hLogHeight_15 hLogHeight_4 hMaxEqMaxLt_2 hLogHeight_20 hLogHeight_32 inlInr hN1 hN2
  have htne : t ≠ 0 := fun h => ht0Impl (by rw [h]; rfl)
  obtain ⟨s₀, hs₀, hint, hbal_2⟩ := hCB L hAlgebraMapEqBy_2 t htne H hLogHeightEqBy_8
  obtain ⟨isIntegralAlgebraMap_4, hy⟩ := extInProof_5 L L' t y hrel
  have hbal' : ∀ φ : L →+* ℂ, ∃ a, H - B ≤ Real.log ‖φ (s₀ * t a)‖ ∧
      ∀ a', Real.log ‖φ (s₀ * t a')‖ ≤ H + B := by
    intro φ
    obtain ⟨a, h1, h2⟩ := hbal_2 φ
    exact ⟨a, by linarith only [h1, hHBdefIdentity], fun a' => (h2 a').trans (by linarith only [hHBdefIdentity])⟩
  have hy' : ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp IsOpenIsConnectedCondition * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j := fun φ j =>
    (hy φ j).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLeAbsSelfIdentity)
      (pow_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _) _))
  have hCoeffBound : B < H := by linarith only [algebraMapInProof_158, hP0]
  obtain ⟨hLogHeight_22, hLogHeight_30, -, hxb, hxh⟩ :=
    isIntegralLeFinrank 𝒞 t y hB0 hLogEqBy_20 hCoeffBound inlInr hN1 hN2 hint (isIntegralAlgebraMap_4 s₀ hint) hbal' hy'
  rw [hSumIdentity_16] at hxb
  rw [← hLogHeight_17] at hxh
  have hFractionalIdealDistinct : (N : L') ≠ 0 := Nat.cast_ne_zero.mpr inlInr.ne'
  obtain ⟨u, hudef⟩ : ∃ u : 𝒞.Φ → L',
      u = fun f => aeval (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y) (𝒞.W f) := ⟨_, rfl⟩
  have hW : ∀ f, aeval (𝒞.aevalIdentityLaurentPolynomial s₀ t y) (𝒞.W f) =
      (N : L') ^ 𝒞.k₁ * aeval (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y) (𝒞.W f) := by
    intro f
    simp only [aevalEqAlgebraMap_4, map_div₀, map_natCast, div_pow]
    field_simp
  have hubImpl : ∀ (φ : L' →+* ℂ) f, ‖φ (aeval (𝒞.aevalIdentityLaurentPolynomial (s₀ / N) t y) (𝒞.W f))‖ ≤
      Real.exp CastCharZeroIntegerData := fun φ f => by
    have := aevalLeExp 𝒞 φ _ hLogHeight_3 (hxb φ).2 f
    rwa [← hSupportCoeff, ← hFiniteIndexTotalDegree, ← hLogFiniteIndex] at this
  obtain ⟨hInlInr_2, hInlInr_3⟩ := logHeightLeFinrank_15 𝒞 _ _ inlInr hH0 hByIdentity_10 hN2 hLogHeight_22 hW hubImpl
  rw [← hLogHeight_12] at hInlInr_2 hInlInr_3
  have logHeightInProof_13 : ∀ f, logHeight₁ (u f) ≤ finrank ℚ L' * (2 * k * (H + 1) + CastCharZeroIntegerData) := by
    rw [hudef]; exact hInlInr_2
  have hsN : algebraMap L L' (s₀ / N) ≠ 0 :=
    (map_ne_zero _).mpr (div_ne_zero hs₀ hNlt)
  have hUNeDivNeZero : u ≠ 0 := by
    intro h
    have h' := congrFun h f₀
    simp only [hudef, aevalEqAlgebraMap_4, Pi.zero_apply] at h'
    exact mul_ne_zero (pow_ne_zero _ hsN) hf₀ h'
  have hAddIdentity_37 : 0 ≤ k * (H + 1) + CastCharZeroIntegerData := by positivity
  have hLogHeightEqBy_11 : logHeight u ≤ d * ((C₁ * k + k + CastCharZeroIntegerData) * T) := by
    have h2 : k * (H + 1) + CastCharZeroIntegerData ≤ (C₁ * k + k + CastCharZeroIntegerData) * T := by
      have a1 : k * 1 ≤ k * T := mul_le_mul_of_nonneg_left coefficientNormInProof hk0Impl
      have a2 : CastCharZeroIntegerData * 1 ≤ CastCharZeroIntegerData * T := mul_le_mul_of_nonneg_left coefficientNormInProof hByIdentity_10
      rw [hPInProof_3]; linarith only [a1, a2]
    rw [hudef]
    exact hInlInr_3.trans (mul_le_mul hFinrankIdentity_22 h2 hAddIdentity_37 hd0Impl)
  obtain ⟨H', hLogHeight_14⟩ : ∃ H' : ℝ, H' = C₂ * T := ⟨_, rfl⟩
  have hByIdentity_101 : C₂ ≤ H' := by
    have := mul_le_mul_of_nonneg_left coefficientNormInProof (show 0 ≤ C₂ by linarith only [hC₂, hMulNonneg_3])
    rw [hLogHeight_14]; linarith only [this]
  have hValuePos_6 : 0 ≤ H' := by linarith only [hByIdentity_101, hC₂, hMulNonneg_3]
  have hLogHeightEqBy_12 : logHeightInProof_22 * (logHeight u + Real.log |(discr L' : ℝ)| + 1) ≤ H' := by
    have h0 : 0 ≤ logHeight u + Real.log |(discr L' : ℝ)| + 1 := by
      have := logHeight_nonneg u; linarith only [this, hLogEqLogNonneg_29]
    have hinImpl : logHeight u + Real.log |(discr L' : ℝ)| + 1 ≤
        (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) * T := by linarith only [hLogHeightEqBy_11, hPowEqModularForm, coefficientNormInProof]
    calc logHeightInProof_22 * (logHeight u + Real.log |(discr L' : ℝ)| + 1)
        ≤ B' * (logHeight u + Real.log |(discr L' : ℝ)| + 1) :=
          mul_le_mul_of_nonneg_right hLeAbsSelfIdentity_2 h0
      _ ≤ B' * ((d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) * T) := mul_le_mul_of_nonneg_left hinImpl hMulNonneg_3
      _ = (B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1)) * T := by ring
      _ ≤ C₂ * T := by
          have : B' * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) ≤ C₂ := by rw [hLogHeight_19]; linarith only [hMulNonneg_3]
          exact mul_le_mul_of_nonneg_right this (by linarith only [coefficientNormInProof])
      _ = H' := hLogHeight_14.symm
  obtain ⟨s', hs', hint', hHsHint⟩ := hLogHeight_2 L' hdegImpl u hUNeDivNeZero H' hLogHeightEqBy_12
  have hSubLeLog : ∀ φ : L' →+* ℂ, ∃ f, H' - B' ≤ Real.log ‖φ (s' * u f)‖ ∧
      ∀ f', Real.log ‖φ (s' * u f')‖ ≤ H' + B' := by
    intro φ
    obtain ⟨f, h1, h2⟩ := hHsHint φ
    exact ⟨f, by linarith only [h1, hLeAbsSelfIdentity_2], fun f' => (h2 f').trans (by linarith only [hLeAbsSelfIdentity_2])⟩
  have hLogHeight_6 : B' < H' := by linarith only [hByIdentity_101, hC₂]
  obtain ⟨N', hValueNonneg_61, hLeTransIdentity_28, hPowIdentity_54⟩ := expPos_5 hValuePos_6
  obtain ⟨G, A, hG, hsum, hω, hA, hCoeffEqBy, coeffInProof_56⟩ :=
    expDistinct_2 g u hs' hMulNonneg_3 hLogHeight_6 hValueNonneg_61 hLeTransIdentity_28 hPowIdentity_54 hint' hSubLeLog logHeightInProof_13 (hAddLeZ_2 L' hdegImpl)
  rw [← spaceInProof_38] at hA coeffInProof_56
  have hMulEqBy_52 : ∀ {X h n : ℝ}, X ≤ C * T → 0 < n → h ≤ n * X → h / n ≤ C * T := by
    intro X h n hX hn hh
    rw [div_le_iff₀ hn]
    calc h ≤ n * X := hh
      _ ≤ n * (C * T) := mul_le_mul_of_nonneg_left hX hn.le
      _ = C * T * n := by ring
  have hFinrankIdentity_19 : (0 : ℝ) < finrank ℚ L := by linarith only [hFinrankEqFinrankPos_6]
  have hFinrankIdentity_26 : (0 : ℝ) < finrank ℚ L' := by linarith only [hFinrankEqBy_17]
  have hAddEqBy_45 : 2 * H + CP + 1 ≤ C * T := by
    have a1 : (P + 1) * 1 ≤ (P + 1) * T := mul_le_mul_of_nonneg_left coefficientNormInProof (by linarith only [hP0])
    have a2 : (2 * C₁ + P + 1) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right hSubmoduleFrameIdentity (by linarith only [coefficientNormInProof])
    rw [hPInProof_3]; linarith only [a1, a2, hHPdefIdentity]
  subst hudef
  refine ⟨⟨(θ' : L') / N, (θ : L) / N, s₀ / N, G, A⟩,
    ⟨hLogHeight_25, hInlIdentityInlInr_3, div_ne_zero hs₀ hNlt, hG, hsum⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun φ => (hLogHeight_27 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) (hLogHeight_24 φ ψ h)
  · exact fun φ => (inlIdentity_10 φ).trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))
  · exact fun φ ψ h => le_trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) (hInlIdentityInlInr_2 φ ψ h)
  · intro φ
    obtain ⟨⟨a, ha⟩, hvImpl⟩ := hxb φ
    refine ⟨⟨a, le_trans (Real.exp_le_exp.mpr (by
        linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) ha⟩,
      fun v => (hvImpl v).trans (Real.exp_le_exp.mpr (by
          linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))⟩
  · intro φ
    obtain ⟨⟨f, hf⟩, hvImpl⟩ := hω φ
    refine ⟨⟨f, le_trans (Real.exp_le_exp.mpr (by
        linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0])) hf⟩,
      fun f => (hvImpl f).trans (Real.exp_le_exp.mpr (by
          linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))⟩
  · exact fun φ f => (hA φ f).trans (Real.exp_le_exp.mpr (by
      linarith only [hLogHeight_29, hLogHeight_16, hLogHeight_31, hLogHeight_23, hHPdefIdentity, hLogHeight_3, hB0]))
  · exact hMulEqBy_52 hAddEqBy_45 hFinrankIdentity_26 hLogHeight_21
  · exact hMulEqBy_52 hAddEqBy_45 hFinrankIdentity_19 hInlIdentityInlInr
  · intro v
    rw [logHeightIdentity_3]
    refine hMulEqBy_52 ?_ hFinrankIdentity_26 (hxh v)
    have a1 : (EncArrTopEncData + uniformPointsIffValuationSubring) * 1 ≤ (EncArrTopEncData + uniformPointsIffValuationSubring) * T :=
      mul_le_mul_of_nonneg_left coefficientNormInProof (by linarith only [hLogHeight_3, hW1Impl])
    have a2 : (EncArrTopEncData + uniformPointsIffValuationSubring + 2 * uniformPointsIffValuationSubring * C₁) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right hLogHeight_28 (by linarith only [coefficientNormInProof])
    rw [hPInProof_3]; linarith only [a1, a2, hLogHeight_26]
  · refine hMulEqBy_52 ?_ hFinrankIdentity_26 hCoeffEqBy
    have a1 : (B' + 1 + 2 * k + CastCharZeroIntegerData) * 1 ≤ (B' + 1 + 2 * k + CastCharZeroIntegerData) * T :=
      mul_le_mul_of_nonneg_left coefficientNormInProof (by linarith only [hMulNonneg_3, hk0Impl, hByIdentity_10])
    have a2 : (2 * C₂ + B' + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData) * T ≤ C * T :=
      mul_le_mul_of_nonneg_right inclInProof_2 (by linarith only [coefficientNormInProof])
    rw [hPInProof_3, hLogHeight_14]; linarith only [a1, a2]
  · intro f
    have hc0 : (0 : ℝ) ≤ Fintype.card 𝒞.Φ := Nat.cast_nonneg _
    have b1Impl : (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * (B' + 1) ≤
        (Fintype.card 𝒞.Φ : ℝ) * finrank ℚ L' * ((B' + 1) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [hMulNonneg_3]) coefficientNormInProof)
        (by positivity)
    have b2Impl : (finrank ℚ L' : ℝ) * (B' + 2) ≤ finrank ℚ L' * ((B' + 2) * T) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith only [hMulNonneg_3]) coefficientNormInProof)
        (by positivity)
    have b3Impl : Δ * T ≤ finrank ℚ L' * (Δ * T) := by
      have : 0 ≤ Δ * T := mul_nonneg hValueNonneg_26 (by linarith only [coefficientNormInProof])
      exact le_mul_of_one_le_left this hFinrankEqBy_17
    have hinImpl : (Fintype.card 𝒞.Φ : ℝ) * (finrank ℚ L' * (2 * H' + B' + 1)) +
        Real.log |(discr L' : ℝ)| + finrank ℚ L' * (B' + 2) ≤
        finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) := by
      rw [hLogHeight_14]; linarith only [b1Impl, b2Impl, b3Impl, hPowEqModularForm]
    refine hMulEqBy_52 (X := Z * (Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T) ?_ hFinrankIdentity_26 ?_
    · exact mul_le_mul_of_nonneg_right hCA (by linarith only [coefficientNormInProof])
    · calc _ ≤ _ := coeffInProof_56 f
        _ ≤ Z * (finrank ℚ L' * ((Fintype.card 𝒞.Φ * (2 * C₂ + B' + 1) + Δ + B' + 2) * T)) :=
          mul_le_mul_of_nonneg_left hinImpl hZ0
        _ = _ := by ring

end Arithmetic.AbelianHeights

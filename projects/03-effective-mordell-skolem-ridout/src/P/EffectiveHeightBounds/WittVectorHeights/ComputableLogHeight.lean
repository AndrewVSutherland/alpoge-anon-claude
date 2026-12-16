module
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.EffectiveHeightBounds.WittVectorHeights.ExpBoundLeSum

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

namespace LtAddOneIffLogHeightSwapTheory

open MvPolynomial NumberField Height Module

def valueImpl (P B Z IsOpenIsConnectedCondition W₁ k l δ d Δ c : ℝ) : ℝ :=
  let EncArrTopEncData := IsOpenIsConnectedCondition + B * W₁
  let CastCharZeroIntegerData := l + EncArrTopEncData * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) + B + 1
  (P + 1) + (EncArrTopEncData + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (EncArrTopEncData + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

def computableInProof_55 (P B Z IsOpenIsConnectedCondition W₁ k l δ d Δ c : ℕ) : ℕ :=
  let EncArrTopEncData := IsOpenIsConnectedCondition + B * W₁
  let CastCharZeroIntegerData := l + EncArrTopEncData * δ
  let C₁ := (P + B + 1) * (Δ + d + 1) + 1
  let C₂ := B * (d * (C₁ * k + k + CastCharZeroIntegerData) + Δ + 1) + B + 1
  (P + 1) + (EncArrTopEncData + B + 1) + (B + 1) + Z * (B + 2) + (2 * C₁ + P + 1) + (EncArrTopEncData + W₁ + 2 * W₁ * C₁) +
    (2 * C₂ + B + 1 + 2 * k * C₁ + 2 * k + CastCharZeroIntegerData) + Z * (c * (2 * C₂ + B + 1) + Δ + B + 2)

lemma valueIdentity_67 (P B Z IsOpenIsConnectedCondition W₁ k l δ d Δ c : ℕ) :
    ((computableInProof_55 P B Z IsOpenIsConnectedCondition W₁ k l δ d Δ c : ℕ) : ℝ) = valueImpl P B Z IsOpenIsConnectedCondition W₁ k l δ d Δ c := by
  simp only [computableInProof_55, valueImpl]
  push_cast
  ring

lemma valueBound_2 {P B Z IsOpenIsConnectedCondition W₁ k l δ d Δ c P' B' Z' valueBound_3 W₁' k' l' δ' d' Δ' c' : ℝ}
    (hP0 : 0 ≤ P) (hB0 : 0 ≤ B) (hZ0 : 0 ≤ Z) (hL0Impl : 0 ≤ IsOpenIsConnectedCondition) (hPolynomialGtAlgebraMap : 0 ≤ W₁) (hk0Impl : 0 ≤ k)
    (hAlgebraMapNeZero : 0 ≤ l) (hValueNonneg : 0 ≤ δ) (hd0Impl : 0 ≤ d) (hValueNonneg_26 : 0 ≤ Δ) (hc0 : 0 ≤ c)
    (hP : P ≤ P') (hB : B ≤ B') (hZImpl : Z ≤ Z') (hL : IsOpenIsConnectedCondition ≤ valueBound_3) (hW : W₁ ≤ W₁') (hk : k ≤ k')
    (hl : l ≤ l') (hδ : δ ≤ δ') (hd : d ≤ d') (hΔ : Δ ≤ Δ') (hc : c ≤ c') :
    valueImpl P B Z IsOpenIsConnectedCondition W₁ k l δ d Δ c ≤ valueImpl P' B' Z' valueBound_3 W₁' k' l' δ' d' Δ' c' := by
  have hCoeffNePowNeZero : 0 ≤ P' := hP0.trans hP
  have hB0' : 0 ≤ B' := hB0.trans hB
  have hZNeNe : 0 ≤ Z' := hZ0.trans hZImpl
  have hMulNonnegIdentity_7 : 0 ≤ valueBound_3 := hL0Impl.trans hL
  have hAlgebraMapIdentity_40 : 0 ≤ W₁' := hPolynomialGtAlgebraMap.trans hW
  have hMatrixIdentity_3 : 0 ≤ k' := hk0Impl.trans hk
  have integerInProof_23 : 0 ≤ l' := hAlgebraMapNeZero.trans hl
  have hComputable_7 : 0 ≤ δ' := hValueNonneg.trans hδ
  have hAlgebraMapNeIsFractionRing : 0 ≤ d' := hd0Impl.trans hd
  have hAlgebraMapNeMapNeZero_10 : 0 ≤ Δ' := hValueNonneg_26.trans hΔ
  have hCoeffEqPosOfNeZero : 0 ≤ c' := hc0.trans hc
  simp only [valueImpl]
  gcongr

lemma supportLeTotalDegree {σ : Type} [Fintype σ] (p : MvPolynomial σ ℤ) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ := by
  classical
  have hmaps : Set.MapsTo (fun (e : σ →₀ ℕ) (i : σ) => e i) (p.support : Set (σ →₀ ℕ))
      (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1) : Set (σ → ℕ)) := by
    intro e he
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_add_one_iff]
    intro i
    exact (monomial_le_degreeOf i he).trans (degreeOf_le_totalDegree p i)
  calc p.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (p.totalDegree + 1)).card :=
        Finset.card_le_card_of_injOn _ hmaps fun e _ e' _ h => DFunLike.coe_injective h
    _ = _ := by simp

lemma supportLePow_8 (𝒞 : Cone) {N : ℕ} (hs : 𝒞.CardEqnCondition N) :
    ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
  obtain ⟨_, _, _, _, _, _, hNBound_7, hNBound_9, hNatDegreeEqLtSuccSelf, _, _, _, hWDvdN, _⟩ := hs
  have hf : ∀ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤
      (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
    intro f
    have hcard : (𝒞.W f).support.card ≤ (N + 1) ^ (2 * N) := by
      have h2 : (𝒞.W f).totalDegree + 1 ≤ N + 1 := by have := (hWDvdN f).1; omega
      have h3 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
      exact (supportLeTotalDegree (𝒞.W f)).trans
        ((Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h3))
    calc ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| ≤ ∑ _e ∈ (𝒞.W f).support, (N : ℝ) :=
          Finset.sum_le_sum fun e _ => by
            rw [← Int.cast_abs]
            exact_mod_cast (hWDvdN f).2 e
      _ = (𝒞.W f).support.card * N := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
          push_cast
          gcongr
          exact_mod_cast hcard
  calc _ ≤ ∑ _f : 𝒞.Φ, (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := Finset.sum_le_sum fun f _ => hf f
    _ = Fintype.card 𝒞.Φ * (((N + 1) ^ (2 * N) * N : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        push_cast
        gcongr

def valueLog (𝒞 : Cone) (P B Z IsOpenIsConnectedCondition InlPolynomialCondition d K : ℕ) : ℝ :=
  valueImpl P B Z IsOpenIsConnectedCondition (1 + ∑ j, (𝒞.wt j : ℝ)) 𝒞.k₁
    (Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1))
    (∑ f, (𝒞.W f).totalDegree : ℕ) d (d * (K + InlPolynomialCondition)) (Fintype.card 𝒞.Φ)

def bound (FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData : ℕ → ℕ) (N : ℕ) : ℕ :=
  computableInProof_55 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (1 + N * N) N (N * ((N + 1) ^ (2 * N) * N)) (N * N) N
    (N * (N + RelAevalAllRelData N)) N

lemma valueLogLeBound {FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData : ℕ → ℕ} {𝒞 : Cone} {N d K : ℕ}
    (hs : 𝒞.CardEqnCondition N) (hd : d ≤ N) (hK : K ≤ N) :
    valueLog 𝒞 (FP N) (MvPolynomialSubringCondition_2 N) (IdealMvPolynomialCondition N) (submoduleFrame N) (RelAevalAllRelData N) d K ≤ bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData N := by
  have hsWImpl := supportLePow_8 𝒞 hs
  obtain ⟨_, _, _, _, _, _, _, hNBound_9, hNatDegreeEqLtSuccSelf, _, hComputable_19, hkN, hWDvdN, _⟩ := hs
  have hSupportIdentity_5 : 0 ≤ ∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hwt : 1 + ∑ j, 𝒞.wt j ≤ 1 + N * N := by
    have : ∑ j, 𝒞.wt j ≤ ∑ _j : 𝒞.η, N := Finset.sum_le_sum fun j _ => hComputable_19 j
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have := Nat.mul_le_mul_right N hNBound_9
    omega
  have hdegImpl : ∑ f, (𝒞.W f).totalDegree ≤ N * N := by
    have : ∑ f, (𝒞.W f).totalDegree ≤ ∑ _f : 𝒞.Φ, N := Finset.sum_le_sum fun f _ => (hWDvdN f).1
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    exact this.trans (Nat.mul_le_mul_right N hNatDegreeEqLtSuccSelf)
  have differentiableOnEqExp : Real.log (∑ f, ∑ e ∈ (𝒞.W f).support, |((𝒞.W f).coeff e : ℝ)| + 1) ≤
      ((N * ((N + 1) ^ (2 * N) * N) : ℕ) : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < _ + 1)
    linarith
  rw [bound, valueIdentity_67, valueLog]
  refine valueBound_2 (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (Real.log_nonneg (by linarith)) (by positivity) (by positivity)
    (by positivity) (by positivity) le_rfl le_rfl le_rfl le_rfl ?_ (by exact_mod_cast hkN) differentiableOnEqExp
    (by exact_mod_cast hdegImpl) (by exact_mod_cast hd) ?_ (by exact_mod_cast hNatDegreeEqLtSuccSelf)
  · exact_mod_cast hwt
  · exact_mod_cast Nat.mul_le_mul hd (Nat.add_le_add_right hK _)

lemma computableBound_3 {FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData : ℕ → ℕ} (hP : Computable FP)
    (hB : Computable MvPolynomialSubringCondition_2) (hZImpl : Computable IdealMvPolynomialCondition) (hL : Computable submoduleFrame) (hD : Computable RelAevalAllRelData) :
    Computable (bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData) := by
  have haddImpl : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n + g n :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have hmul : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n * g n :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have hpowImpl : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun n => f n ^ g n :=
    fun hf hg => (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
  have hconst : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  change Computable fun N => bound FP MvPolynomialSubringCondition_2 IdealMvPolynomialCondition submoduleFrame RelAevalAllRelData N
  simp only [bound, computableInProof_55]
  repeat' first
    | apply haddImpl | apply hmul | apply hpowImpl | exact hP | exact hB | exact hZImpl | exact hL | exact hD
    | exact Computable.id | exact hconst 1 | exact hconst 2

lemma expExpLeExp {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : PadicValNatData 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.ExpValuationIdentityCondition C t y) :
    D.ExpValuationIdentityCondition C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, hLe_60, b₆, hPowEqPowLeOne⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (hPowEqPowLeOne φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, hallImpl⟩ := hLe_60 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (hallImpl v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, hallImpl⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (hallImpl f).trans h₁⟩

lemma logHeightIdentity_3 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight_swap, logHeight₁_eq_logHeight]

lemma expDistinct_2 {L' : Type} [Field L'] [NumberField L'] {ι : Type}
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

end LtAddOneIffLogHeightSwapTheory

end Arithmetic.AbelianHeights

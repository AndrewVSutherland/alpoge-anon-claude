module

public import P.ArtinLFunctions.ExplicitFormula.CexpTopology

@[expose] public section

namespace ArtinLSeries.EVariationOnBoundedVariationOnTheory

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace CharZeroMatrixCondition_4

theorem valueEqZero_607 {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : ContDiffHasCompactSupportCondition T F) (σ : G) {y : ℝ}
    (hy : T < y) : rangeWittVector T F σ y = 0 := by
  unfold rangeWittVector
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h : Set.EqOn (fun u => F τ (u - y) * F (σ * τ) u) (fun _ => (0 : ℝ)) (Set.uIcc 0 T) := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    have hout : u - y ∉ Set.Icc 0 T := fun h' => by linarith [h'.1, hu.2]
    simp only [(hF τ).2.2 _ hout, zero_mul]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

theorem powEqExp_5 {p : ℕ} (hp : 0 < p) (j : ℕ) (δ : ℝ) :
    (p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) =
      Real.exp (-((j : ℝ) * Real.log p) / 2) * Real.exp (-(δ * j * Real.log p)) := by
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp), ← Real.exp_add]
  congr 1
  ring

theorem expIdentity_296 (T : ℝ) (F : G → ℝ → ℝ) (τ τ' : G) (y : ℝ) :
    ∫ u in (0 : ℝ)..T, expInProof_33 F τ (u - y) * expInProof_33 F τ' u * Real.exp (-u) =
      Real.exp (-y / 2) * ∫ u in (0 : ℝ)..T, F τ (u - y) * F τ' u := by
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  have h : Real.exp ((u - y) / 2) * Real.exp (u / 2) * Real.exp (-u) = Real.exp (-y / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp only [expInProof_33]
  rw [← h]
  ring

open scoped Classical in
theorem sumIdentity_713 (T : ℝ) (F : G → ℝ → ℝ) (sh : G → ℕ → ℝ) (p j : ℕ) (y : ℝ) :
    ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (c ^ j * τ) u =
      ∑ σ : G, (∑ c with c ^ j = σ, sh c p) * rangeWittVector T F σ y := by
  rw [← Finset.sum_fiberwise Finset.univ (fun c : G => c ^ j)
    (fun c => sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ (u - y) * F (c ^ j * τ) u)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [(Finset.mem_filter.1 hc).2]
  rfl

open scoped Classical in
theorem inlEqMonomial {T δ : ℝ} (F : G → ℝ → ℝ) (sh : G → ℕ → ℝ) {p j : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) :
    ∑ σ : G, primeLog sh σ (1 / 2 + δ) (p, j) * (rangeWittVector T F σ (j * Real.log p) : ℂ) =
      ((Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, expInProof_33 F τ (u - j * Real.log p) * expInProof_33 F (c ^ j * τ) u *
          Real.exp (-u) : ℝ) : ℂ) := by
  have hp0 : 0 < p := hp.pos
  have h1 : ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
      expInProof_33 F τ (u - j * Real.log p) * expInProof_33 F (c ^ j * τ) u * Real.exp (-u) =
      Real.exp (-(j * Real.log p) / 2) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T, F τ (u - j * Real.log p) * F (c ^ j * τ) u := by
    simp only [Finset.mul_sum, expIdentity_296]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun τ _ => ?_
    ring
  have h2 : Real.log p * Real.exp (-(δ * j * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
      ∫ u in (0 : ℝ)..T, expInProof_33 F τ (u - j * Real.log p) * expInProof_33 F (c ^ j * τ) u *
        Real.exp (-u) =
      ∑ σ : G, (Real.log p * ∑ c with c ^ j = σ, sh c p) *
        (p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) * rangeWittVector T F σ (j * Real.log p) := by
    rw [h1, sumIdentity_713, powEqExp_5 hp0]
    calc _ = (Real.log p * (Real.exp (-(j * Real.log p) / 2) *
            Real.exp (-(δ * j * Real.log p)))) *
          ∑ σ : G, (∑ c with c ^ j = σ, sh c p) * rangeWittVector T F σ (j * Real.log p) := by ring
      _ = ∑ σ : G, (Real.log p * (Real.exp (-(j * Real.log p) / 2) *
            Real.exp (-(δ * j * Real.log p)))) *
          ((∑ c with c ^ j = σ, sh c p) * rangeWittVector T F σ (j * Real.log p)) := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun σ _ => by ring
  have hc : (((p : ℝ) ^ (-((j : ℝ) * (1 / 2 + δ))) : ℝ) : ℂ) =
      (p : ℂ) ^ (-((j : ℂ) * (1 / 2 + δ))) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    ring_nf
  rw [h2, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [primeLog]
  rw [if_pos ⟨hp, hj⟩, ← hc]
  push_cast
  ring

end CharZeroMatrixCondition_4

open CharZeroMatrixCondition_4

theorem hasSumGtLog_5 {T δ : ℝ} (hT : 0 < T) {F : G → ℝ → ℝ} (hF : ContDiffHasCompactSupportCondition T F)
    (sh : G → ℕ → ℝ) :
    HasSum (fun pj : ℕ × ℕ => ∑ σ : G,
        primeLog sh σ (1 / 2 + δ) pj * (rangeWittVector T F σ (pj.2 * Real.log pj.1) : ℂ))
      (iicExp sh 0 T δ (expInProof_33 F) : ℂ) := by
  classical
  have hT0Impl := hT.le
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hvan : ∀ p j : ℕ, T < (j : ℝ) * Real.log p →
      ∑ σ : G, primeLog sh σ (1 / 2 + δ) (p, j) * (rangeWittVector T F σ (j * Real.log p) : ℂ) = 0 := by
    intro p j h
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [valueEqZero_607 hT0Impl hF σ h, Complex.ofReal_zero, mul_zero]
  have hAevalIdentity_25 : ∀ p j : ℕ, ¬ (p.Prime ∧ 1 ≤ j) →
      ∑ σ : G, primeLog sh σ (1 / 2 + δ) (p, j) * (rangeWittVector T F σ (j * Real.log p) : ℂ) = 0 := by
    intro p j h
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [primeLog, if_neg h, zero_mul]
  have hbig : ∀ p j : ℕ, p.Prime → ⌊T / Real.log p⌋₊ < j → T < (j : ℝ) * Real.log p := by
    intro p j hp hj
    have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    have := (Nat.floor_lt (div_nonneg hT0Impl hl.le)).1 hj
    rwa [div_lt_iff₀ hl] at this
  have hsub : ∀ p : ℕ, p.Prime → ⌊T / Real.log p⌋₊ ≤ ⌊T / Real.log 2⌋₊ := by
    intro p hp
    apply Nat.floor_le_floor
    apply div_le_div_of_nonneg_left hT0Impl hLogIdentity_3
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
  have hzeroImpl : ∀ pj ∉ ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)) ×ˢ
      Finset.Icc 1 ⌊T / Real.log 2⌋₊,
      ∑ σ : G, primeLog sh σ (1 / 2 + δ) pj * (rangeWittVector T F σ (pj.2 * Real.log pj.1) : ℂ) = 0 := by
    rintro ⟨p, j⟩ h
    by_cases hpj : p.Prime ∧ 1 ≤ j
    · apply hvan
      by_cases coprimeCard : p ≤ ⌊Real.exp T⌋₊
      · have hValuationEqBy_6 : ⌊T / Real.log 2⌋₊ < j := by
          by_contra hc
          exact h (Finset.mem_product.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_Iic.2 coprimeCard, hpj.1, hpj.1.pos⟩, Finset.mem_Icc.2 ⟨hpj.2, not_lt.1 hc⟩⟩)
        exact hbig p j hpj.1 ((hsub p hpj.1).trans_lt hValuationEqBy_6)
      · have hp0 : (0 : ℝ) < p := by exact_mod_cast hpj.1.pos
        have hPowEqPolynomial : T < Real.log p := by
          rw [Real.lt_log_iff_exp_lt hp0]
          exact (Nat.floor_lt (Real.exp_pos T).le).1 (not_le.1 coprimeCard)
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hpj.2
        nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hpj.1.one_lt.le)]
    · exact hAevalIdentity_25 p j hpj
  convert hasSum_sum_of_ne_finset_zero hzeroImpl using 1
  rw [Finset.sum_product]
  dsimp only
  unfold iicExp
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpp : p.Prime := (Finset.mem_filter.1 hp).2.1
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (hsub p hpp))
    (fun j hj2 hj => hvan p j (hbig p j hpp (by rw [Finset.mem_Icc] at hj hj2; omega))),
    Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j hj => (inlEqMonomial F sh hpp (Finset.mem_Icc.1 hj).1).symm
  infer_instance

end ArtinLSeries.EVariationOnBoundedVariationOnTheory

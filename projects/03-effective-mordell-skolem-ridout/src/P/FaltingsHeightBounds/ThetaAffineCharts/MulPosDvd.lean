module
public import P.FaltingsHeightBounds.ThetaAffineCharts.ChartDomain
public import P.FaltingsHeightBounds.ThetaAffineCharts.EquivRefl
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.ThetaAffineCharts.EvalNeEq

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory Filter Topology InterSubsetInterComplInterTheory

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
  {hM : 0 < M} {b : CharZeroDerivationRankGermData g M}

private abbrev expInProof_109 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : CharZeroDerivationRankGermData g M)
    (z : Fin g → ℂ) : CharZeroDerivationRankGermData g M → ℂ :=
  fun c => expInProof_2 M τ z c / expInProof_2 M τ z b

private def coordBlowupChartRing_3 (hM : 0 < M) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (b c : CharZeroDerivationRankGermData g M) : coordBlowupChartRing hM ρ b :=
  ⟨expInProof_10 hM ρ c / expInProof_10 hM ρ b, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩

private def coordBlowupChartRing_4 (hM : 0 < M) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (b : CharZeroDerivationRankGermData g M) (Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) : coordBlowupChartRing hM ρ b :=
  aeval (coordBlowupChartRing_3 hM ρ b) Q

private theorem intermediateFieldSubtypeNe (hb : expInProof_10 hM ρ b ≠ 0) :
    ρ (X b) ≠ 0 ∧ ρ (X (arithmeticAbelianHeights_5 hM)) ≠ 0 := by
  have h1 : ((expInProof_10 hM ρ b : intermediateFieldInProof_4 hM ρ) : F) ≠ 0 := fun h =>
    hb (Subtype.ext h)
  exact div_ne_zero_iff.mp h1

private theorem intermediateFieldIdentity_56 (hb : expInProof_10 hM ρ b ≠ 0) (c : CharZeroDerivationRankGermData g M) :
    ((expInProof_10 hM ρ c / expInProof_10 hM ρ b : intermediateFieldInProof_4 hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  have h0 := (intermediateFieldSubtypeNe hb).2
  change (ρ (X c) / ρ (X (arithmeticAbelianHeights_5 hM))) / (ρ (X b) / ρ (X (arithmeticAbelianHeights_5 hM))) = _
  exact div_div_div_cancel_right₀ h0 _ _

private theorem equivReflIdentity_12 (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (hb : expInProof_10 hM ρ b ≠ 0)
    (c : CharZeroDerivationRankGermData g M) :
    ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (expInProof_10 hM ρ c / expInProof_10 hM ρ b) z =
      expInProof_2 M τ z c / expInProof_2 M τ z b := by
  filter_upwards [equivReflDistinct hS (intermediateFieldSubtypeNe hb).1 (intermediateFieldIdentity_56 hb c)]
    with z hz
  change equivRefl_4 i τ ρ
    ((expInProof_10 hM ρ c / expInProof_10 hM ρ b : intermediateFieldInProof_4 hM ρ) : F) z = _
  rw [hz.2]
  simp [integralClosureLocalRing, mvPolynomialEval_3]

private theorem equivReflEqEval (hS : UltrafilterTendstoTendstoCharZero i τ ρ) (hb : expInProof_10 hM ρ b ≠ 0)
    (Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    ∀ᶠ z in filterInProof_15 g,
      equivRefl_2 i τ ((coordBlowupChartRing_4 hM ρ b Q : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) z =
        eval (expInProof_109 M τ b z) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [equivReflIdentity_2 (hM := hM) hS a] with z hz
    simpa [coordBlowupChartRing_4] using hz
  | add p q hp hq =>
    filter_upwards [hp, hq, equivReflIdentity_3 hS (coordBlowupChartRing_4 hM ρ b p : intermediateFieldInProof_4 hM ρ)
      (coordBlowupChartRing_4 hM ρ b q)] with z h1 h2 h3
    have : ((coordBlowupChartRing_4 hM ρ b (p + q) : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) =
        (coordBlowupChartRing_4 hM ρ b p : intermediateFieldInProof_4 hM ρ) + coordBlowupChartRing_4 hM ρ b q := by
      simp [coordBlowupChartRing_4]
    rw [this, h3, h1, h2, map_add, eval_add]
  | mul_X p c hp =>
    filter_upwards [hp, equivReflIdentity_12 hS hb c,
      equivReflIdentity hS (coordBlowupChartRing_4 hM ρ b p : intermediateFieldInProof_4 hM ρ)
        (expInProof_10 hM ρ c / expInProof_10 hM ρ b)] with z h1 h2 h3
    have : ((coordBlowupChartRing_4 hM ρ b (p * X c) : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) =
        (coordBlowupChartRing_4 hM ρ b p : intermediateFieldInProof_4 hM ρ) *
          (expInProof_10 hM ρ c / expInProof_10 hM ρ b) := by
      simp [coordBlowupChartRing_4, coordBlowupChartRing_3]
    rw [this, h3, h1, h2, map_mul, eval_mul, map_X, eval_X]

private theorem evalIdentity_450 (φ : coordBlowupChartRing hM ρ b →+* ℂ) (z₀ : Fin g → ℂ)
    (algebraMapCoordBlowupChartRing : ∀ a : L, φ (algebraMap L (coordBlowupChartRing hM ρ b) a) = i a)
    (huvInProof : ∀ c, φ (coordBlowupChartRing_3 hM ρ b c) = expInProof_2 M τ z₀ c / expInProof_2 M τ z₀ b)
    (Q : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    φ (coordBlowupChartRing_4 hM ρ b Q) = eval (expInProof_109 M τ b z₀) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [coordBlowupChartRing_4, algebraMapCoordBlowupChartRing]
  | add p q hp hq => simp only [coordBlowupChartRing_4, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p c hp =>
    simp only [coordBlowupChartRing_4, map_mul, aeval_X, map_X, eval_X] at hp ⊢
    rw [hp, huvInProof]

private theorem intermediateFieldDistinct_2 (hb : expInProof_10 hM ρ b ≠ 0) (r : intermediateFieldInProof_4 hM ρ) :
    ∃ Qs intermediateFieldInProof_8 : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ((coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) ≠ 0 ∧
      r * (coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : coordBlowupChartRing hM ρ b) = coordBlowupChartRing_4 hM ρ b Qs := by
  have h0 := (intermediateFieldSubtypeNe hb).2
  have honeImpl : expInProof_10 hM ρ (arithmeticAbelianHeights_5 hM) = 1 := Subtype.ext (div_self h0)
  obtain ⟨x, hx⟩ := r
  refine IntermediateField.adjoin_induction (F := L)
    (s := Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))
    (p := fun x hx => ∃ Qs intermediateFieldInProof_8 : MvPolynomial (CharZeroDerivationRankGermData g M) L,
      ((coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) ≠ 0 ∧
      (⟨x, hx⟩ : intermediateFieldInProof_4 hM ρ) * (coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : coordBlowupChartRing hM ρ b) =
        coordBlowupChartRing_4 hM ρ b Qs) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c, rfl⟩
    refine ⟨X c, X (arithmeticAbelianHeights_5 hM), ?_, ?_⟩
    · simp only [coordBlowupChartRing_4, aeval_X, coordBlowupChartRing_3, honeImpl]
      exact div_ne_zero one_ne_zero hb
    · simp only [coordBlowupChartRing_4, aeval_X, coordBlowupChartRing_3, honeImpl]
      change expInProof_10 hM ρ c * (1 / expInProof_10 hM ρ b) = expInProof_10 hM ρ c / expInProof_10 hM ρ b
      rw [mul_one_div]
  · intro a
    refine ⟨C a, 1, by simp [coordBlowupChartRing_4], ?_⟩
    simp only [coordBlowupChartRing_4, map_one, aeval_C, OneMemClass.coe_one, mul_one]
    rfl
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, ?_, ?_⟩
    · simp only [coordBlowupChartRing_4, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [coordBlowupChartRing_4, map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
        at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : intermediateFieldInProof_4 hM ρ) + ⟨y, hy⟩) * _ = _
      linear_combination
        (↑(aeval (coordBlowupChartRing_3 hM ρ b) t₂) : intermediateFieldInProof_4 hM ρ) * h₁ +
        (↑(aeval (coordBlowupChartRing_3 hM ρ b) t₁) : intermediateFieldInProof_4 hM ρ) * h₂
  · rintro x hx ⟨s₁, t₁, ht₁, h₁⟩
    by_cases hs : ((coordBlowupChartRing_4 hM ρ b s₁ : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) = 0
    · refine ⟨0, 1, by simp [coordBlowupChartRing_4], ?_⟩
      have hx0 : (⟨x, hx⟩ : intermediateFieldInProof_4 hM ρ) = 0 := by
        rw [hs] at h₁
        exact (mul_eq_zero.mp h₁).resolve_right ht₁
      change (⟨x, hx⟩ : intermediateFieldInProof_4 hM ρ)⁻¹ * _ = _
      rw [hx0, inv_zero, zero_mul, coordBlowupChartRing_4, map_zero, ZeroMemClass.coe_zero]
    · refine ⟨t₁, s₁, hs, ?_⟩
      have hx0 : (⟨x, hx⟩ : intermediateFieldInProof_4 hM ρ) ≠ 0 := by
        rintro h
        rw [h, zero_mul] at h₁
        exact hs h₁.symm
      change (⟨x, hx⟩ : intermediateFieldInProof_4 hM ρ)⁻¹ * _ = _
      rw [← h₁, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · simp only [coordBlowupChartRing_4, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [coordBlowupChartRing_4, map_mul, MulMemClass.coe_mul] at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : intermediateFieldInProof_4 hM ρ) * ⟨y, hy⟩) * _ = _
      linear_combination
        ((⟨y, hy⟩ : intermediateFieldInProof_4 hM ρ) *
          (↑(aeval (coordBlowupChartRing_3 hM ρ b) t₂) : intermediateFieldInProof_4 hM ρ)) * h₁ +
        (↑(aeval (coordBlowupChartRing_3 hM ρ b) s₁) : intermediateFieldInProof_4 hM ρ) * h₂

private theorem mulDistinct_21 (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    (overIndep_2 : ∀ (n : ℕ) (r : Fin n → intermediateFieldInProof_4 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → intermediateFieldInProof_4 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : coordBlowupChartRing hM ρ b →+* ℂ)
    (hAlg : ∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
      ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldInProof_4 hM ρ)) : F) z = φ k)
    (s t : coordBlowupChartRing hM ρ b) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (x y : Fin n → coordBlowupChartRing hM ρ b),
      (∀ᵐ z, ∑ j, c j *
        equivRefl_2 i τ ((s * x j - t * y j : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) z = 0) →
      ∑ j, c j * φ (x j) ≠ 0 → ∃ u v : coordBlowupChartRing hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  intro n
  induction n with
  | zero => intro c x y _ h; simp at h
  | succ n ih =>
    intro c x y hz hNeInProof
    set w : Fin (n + 1) → coordBlowupChartRing hM ρ b := fun k => s * x k - t * y k with hw
    have hc : c ≠ 0 := by rintro rfl; simp at hNeInProof
    obtain ⟨e, he, hne0, hsum⟩ := overIndep_2 (n + 1) (fun k => (w k : intermediateFieldInProof_4 hM ρ)) c hc hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne0
    have halg : ∀ k, IsAlgebraic L (e k / e j) := fun k =>
      mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (he k))
        (mem_algebraicClosure_iff.mpr (he j)))
    set a : Fin (n + 1) → coordBlowupChartRing hM ρ b :=
      fun k => ⟨e k / e j, Algebra.subset_adjoin (Or.inl (halg k))⟩ with ha
    have haj : a j = 1 := Subtype.ext (div_self hj)
    have hW : ((∑ k, a k * w k : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) = 0 := by
      have : ((∑ k, a k * w k : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) =
          (∑ k, e k * (w k : intermediateFieldInProof_4 hM ρ)) / e j := by
        rw [Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        change e k / e j * _ = _
        ring
      rw [this, hsum, zero_div]
    set X' := ∑ k, a k * x k
    set Y' := ∑ k, a k * y k
    have hrel : s * X' = t * Y' := by
      have h1 : s * X' - t * Y' = ∑ k, a k * w k := by
        simp only [X', Y', hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [← sub_eq_zero, h1]
      exact Subtype.ext hW
    by_cases hX : φ X' = 0
    swap
    · exact ⟨X', Y', hX, hrel⟩
    have hX2 : φ (x j) + ∑ k, φ (a (j.succAbove k)) * φ (x (j.succAbove k)) = 0 := by
      have := hX
      simp only [X', map_sum, map_mul] at this
      rw [Fin.sum_univ_succAbove _ j, haj, map_one, one_mul] at this
      exact this
    have hA : ∀ᵐ z, ∑ k, φ (a k) * equivRefl_2 i τ (w k : intermediateFieldInProof_4 hM ρ) z = 0 := by
      have h0 : ∀ᶠ z in filterInProof_15 g, equivRefl_2 i τ (0 : intermediateFieldInProof_4 hM ρ) z = 0 := by
        filter_upwards [equivReflIdentity_2 (hM := hM) hS 0] with z hz
        simpa using hz
      filter_upwards [measureMonoNull (equivReflIdentity_4 hS Finset.univ
          (fun k => (a k : intermediateFieldInProof_4 hM ρ) * (w k : intermediateFieldInProof_4 hM ρ))),
        measureMonoNull ((Filter.eventually_all (ι := Fin (n + 1))).2 fun k =>
          equivReflIdentity hS (a k : intermediateFieldInProof_4 hM ρ) (w k)),
        ae_all_iff.2 fun k => hAlg (a k) (halg k), measureMonoNull h0] with z h1 h2 h3 h4
      have hW' : (∑ k, (a k : intermediateFieldInProof_4 hM ρ) * (w k : intermediateFieldInProof_4 hM ρ)) = 0 := by
        rw [← hW]
        push_cast
        rfl
      rw [hW', h4] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, show equivRefl_2 i τ (a k : intermediateFieldInProof_4 hM ρ) z = φ (a k) from h3 k]
    refine ih (fun k => c (j.succAbove k) - c j * φ (a (j.succAbove k)))
      (fun k => x (j.succAbove k)) (fun k => y (j.succAbove k)) ?_ ?_
    · filter_upwards [hz, hA] with z h1 h2
      rw [Fin.sum_univ_succAbove _ j] at h1 h2
      rw [haj, map_one, one_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change c j * _ + ∑ k, c (j.succAbove k) * _ = 0 at h1
      linear_combination h1 - c j * h2
    · intro h
      apply hNeInProof
      rw [Fin.sum_univ_succAbove _ j]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linear_combination h + c j * hX2

private theorem mulDistinct_18 (hS : UltrafilterTendstoTendstoCharZero i τ ρ)
    (overIndep_2 : ∀ (n : ℕ) (r : Fin n → intermediateFieldInProof_4 hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → intermediateFieldInProof_4 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : coordBlowupChartRing hM ρ b →+* ℂ)
    (hAlg : ∀ k : coordBlowupChartRing hM ρ b, IsAlgebraic L (k : intermediateFieldInProof_4 hM ρ) →
      ∀ᵐ z, mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldInProof_4 hM ρ)) : F) z = φ k)
    (s t : coordBlowupChartRing hM ρ b) {ι : Type} [Fintype ι] (c : ι → ℂ) (x y : ι → coordBlowupChartRing hM ρ b)
    (hz : ∀ᵐ z, ∑ j, c j *
        equivRefl_2 i τ ((s * x j - t * y j : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) z = 0)
    (hNeInProof : ∑ j, c j * φ (x j) ≠ 0) : ∃ u v : coordBlowupChartRing hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  set e := Fintype.equivFin ι
  refine mulDistinct_21 hS overIndep_2 φ hAlg s t (Fintype.card ι) (c ∘ e.symm) (x ∘ e.symm)
    (y ∘ e.symm) ?_ ?_
  · filter_upwards [hz] with z hz
    rw [← hz]
    exact e.symm.sum_comp (fun j => c j *
      equivRefl_2 i τ ((s * x j - t * y j : coordBlowupChartRing hM ρ b) : intermediateFieldInProof_4 hM ρ) z)
  · rwa [show ∑ k, (c ∘ e.symm) k * φ ((x ∘ e.symm) k) = ∑ j, c j * φ (x j) from
      e.symm.sum_comp (fun j => c j * φ (x j))]

private theorem evalEqSupport_5 {σ : Type} (v : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v P = ∑ d ∈ P.support, P.coeff d * eval v (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, one_mul]

private theorem aevalEqEval_27 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : CharZeroDerivationRankGermData g M) (P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ) (w : chartDomain M τ b) :
    aeval (chartDomain_2 M τ b) P w = eval (expInProof_109 M τ b w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, chartDomain_2, expInProof_109]

theorem mulPosDvd_3 : MatrixSiegelCondition_78 := by
  intro hAn overIndep_2 hDiv g
  obtain ⟨M₁, hM₁, overIndep_2⟩ := overIndep_2 g
  obtain ⟨M₂, hM₂, hDiv⟩ := hDiv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ algebraMapCoordBlowupChartRing hAlg hz₀ huvInProof r hr
  obtain ⟨H, U, hU, hMetricIdentity_8, hHuv_2, hae⟩ := hr
  have hIndepEqHNN := overIndep_2 M hM ((Dvd.intro _ rfl).trans hdvd) τ hτ L i y hy F ρ hρ
  have hDiv' := hDiv M hM ((Dvd.intro_left _ rfl).trans hdvd) τ hτ b
  have hθ : ∀ c, Continuous fun z => expInProof_2 M τ z c := fun c =>
    (differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn).continuous
  have hS : UltrafilterTendstoTendstoCharZero i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn,
      fun Q hQ => evalNeEq hAn arithmeticAbelianHeights_11 g M τ hτ L i Q hQ⟩
  have hHuv : ∀ c, φ (coordBlowupChartRing_3 hM ρ b c) =
      expInProof_2 M τ z₀ c / expInProof_2 M τ z₀ b := huvInProof
  have hb : expInProof_10 hM ρ b ≠ 0 := by
    intro h0
    have h1 := hHuv b
    have h2 : coordBlowupChartRing_3 hM ρ b b = 0 := Subtype.ext (by simp [coordBlowupChartRing_3, h0])
    rw [h2, map_zero, div_self hz₀] at h1
    exact zero_ne_one h1
  obtain ⟨Qs, intermediateFieldInProof_8, elimInProof_170, hrtImpl⟩ := intermediateFieldDistinct_2 hb r
  set Ps := map i Qs
  set Pt := map i intermediateFieldInProof_8
  set V := U ∩ {z | expInProof_2 M τ z b ≠ 0} with hV
  have hVo : IsOpen V := hU.inter (isOpen_ne_fun (hθ b) continuous_const)
  have hcont : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M) ℂ,
      ContinuousOn (fun z => eval (expInProof_109 M τ b z) P)
        {z | expInProof_2 M τ z b ≠ 0} := fun P =>
    (continuous_eval P).comp_continuousOn
      (continuousOn_pi.2 fun c => (hθ c).continuousOn.div (hθ b).continuousOn fun _ hz => hz)
  have hEqImpl : Set.EqOn (fun z => eval (expInProof_109 M τ b z) Ps)
      (fun z => eval (expInProof_109 M τ b z) Pt * H z) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin g → ℂ))) ?_ hVo
      ((hcont Ps).mono Set.inter_subset_right)
      (((hcont Pt).mono Set.inter_subset_right).mul
        (hHuv_2.continuousOn.mono Set.inter_subset_left))
    have h1 : ∀ᵐ z ∂(volume.restrict V), equivRefl_2 i τ r z = H z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae
    filter_upwards [h1, ae_restrict_of_ae (measureMonoNull (equivReflEqEval hS hb Qs)),
      ae_restrict_of_ae (measureMonoNull (equivReflEqEval hS hb intermediateFieldInProof_8)),
      ae_restrict_of_ae (measureMonoNull (equivReflIdentity hS r
        (coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : intermediateFieldInProof_4 hM ρ)))] with z h1 h2 h3 h4
    rw [← h2, ← hrtImpl, h4, h1, h3, mul_comm]
  have hmem : ∀ P, aeval (chartDomain_2 M τ b) P ∈ subalgebraChartDomain M τ b := fun P => by
    rw [subalgebraChartDomain, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨u, v, hu0, huv⟩ := hDiv' ⟨z₀, hz₀⟩ ⟨_, hmem Ps⟩ ⟨_, hmem Pt⟩ ⟨H, hHuv_2 z₀ hMetricIdentity_8, by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds
      (show (⟨z₀, hz₀⟩ : chartDomain M τ b) ∈ Subtype.val ⁻¹' U from hMetricIdentity_8)] with w hw
    rw [aevalEqEval_27, aevalEqEval_27]
    exact hEqImpl ⟨hw, w.2⟩⟩
  have hsurj : ∀ u : subalgebraChartDomain M τ b, ∃ P,
      (u : chartDomain M τ b → ℂ) = aeval (chartDomain_2 M τ b) P := fun u => by
    have : (u : chartDomain M τ b → ℂ) ∈ Algebra.adjoin ℂ (Set.range (chartDomain_2 M τ b)) :=
      u.2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  obtain ⟨ComapIdentityIsGaloisCondition, hAsIdealIff⟩ := hsurj u
  obtain ⟨elimInProof_6, hPv⟩ := hsurj v
  have hfunImpl : ∀ z, expInProof_2 M τ z b ≠ 0 →
      eval (expInProof_109 M τ b z) Ps * eval (expInProof_109 M τ b z) ComapIdentityIsGaloisCondition =
        eval (expInProof_109 M τ b z) Pt * eval (expInProof_109 M τ b z) elimInProof_6 := by
    intro z hz
    have := congrFun (congrArg Subtype.val huv) ⟨z, hz⟩
    simp only [MulMemClass.coe_mul, Pi.mul_apply, hAsIdealIff, hPv] at this
    change aeval (chartDomain_2 M τ b) Ps _ * _ = aeval (chartDomain_2 M τ b) Pt _ * _
      at this
    simpa only [aevalEqEval_27] using this
  have hValueEqZero_27 : eval (expInProof_109 M τ b z₀) ComapIdentityIsGaloisCondition ≠ 0 := by
    have := hu0
    rw [hAsIdealIff, aevalEqEval_27] at this
    exact this
  set ι := ComapIdentityIsGaloisCondition.support ⊕ elimInProof_6.support
  set c : ι → ℂ := Sum.elim (fun d => ComapIdentityIsGaloisCondition.coeff d) (fun d => elimInProof_6.coeff d)
  set tgtInProof : ι → MvPolynomial (CharZeroDerivationRankGermData g M) L :=
    Sum.elim (fun d => monomial (d : CharZeroDerivationRankGermData g M →₀ ℕ) 1) (fun _ => 0)
  set mvPolynomialInProof_1060 : ι → MvPolynomial (CharZeroDerivationRankGermData g M) L :=
    Sum.elim (fun _ => 0) (fun d => monomial (d : CharZeroDerivationRankGermData g M →₀ ℕ) 1)
  have hBStrictBound : ∀ᵐ z, expInProof_2 M τ z b ≠ 0 := by
    have := arithmeticAbelianHeights_11 g (fun z => expInProof_2 M τ z b) (hAn g M τ hτ b)
      ⟨z₀, hz₀⟩
    exact ae_iff.2 (by simpa using this)
  refine (mulDistinct_18 hS hIndepEqHNN φ hAlg (coordBlowupChartRing_4 hM ρ b Qs)
    (coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8) c (fun k => coordBlowupChartRing_4 hM ρ b (tgtInProof k))
    (fun k => coordBlowupChartRing_4 hM ρ b (mvPolynomialInProof_1060 k)) ?_ ?_).elim fun u' huv' => ?_
  · filter_upwards [hBStrictBound, measureMonoNull (equivReflEqEval hS hb Qs),
      measureMonoNull (equivReflEqEval hS hb intermediateFieldInProof_8),
      measureMonoNull ((Filter.eventually_all (ι := ι)).2 fun k =>
        equivReflEqEval hS hb (tgtInProof k)),
      measureMonoNull ((Filter.eventually_all (ι := ι)).2 fun k =>
        equivReflEqEval hS hb (mvPolynomialInProof_1060 k)),
      measureMonoNull ((Filter.eventually_all (ι := ι)).2 fun k =>
        equivReflIdentity_3 hS ((coordBlowupChartRing_4 hM ρ b Qs : intermediateFieldInProof_4 hM ρ) *
          (coordBlowupChartRing_4 hM ρ b (tgtInProof k) : intermediateFieldInProof_4 hM ρ))
          (-((coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : intermediateFieldInProof_4 hM ρ) *
          (coordBlowupChartRing_4 hM ρ b (mvPolynomialInProof_1060 k) : intermediateFieldInProof_4 hM ρ)))),
      measureMonoNull ((Filter.eventually_all (ι := ι)).2 fun k =>
        equivReflIdentity_7 hS ((coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : intermediateFieldInProof_4 hM ρ) *
          (coordBlowupChartRing_4 hM ρ b (mvPolynomialInProof_1060 k) : intermediateFieldInProof_4 hM ρ))),
      measureMonoNull ((Filter.eventually_all (ι := ι)).2 fun k =>
        equivReflIdentity hS (coordBlowupChartRing_4 hM ρ b Qs : intermediateFieldInProof_4 hM ρ)
          (coordBlowupChartRing_4 hM ρ b (tgtInProof k) : intermediateFieldInProof_4 hM ρ)),
      measureMonoNull ((Filter.eventually_all (ι := ι)).2 fun k =>
        equivReflIdentity hS (coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : intermediateFieldInProof_4 hM ρ)
          (coordBlowupChartRing_4 hM ρ b (mvPolynomialInProof_1060 k) : intermediateFieldInProof_4 hM ρ))]
      with z hz hs ht hx hy haddImpl hneg hm1 hm2Impl
    have hk : ∀ k, equivRefl_2 i τ ((coordBlowupChartRing_4 hM ρ b Qs * coordBlowupChartRing_4 hM ρ b (tgtInProof k) -
        coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 * coordBlowupChartRing_4 hM ρ b (mvPolynomialInProof_1060 k) : coordBlowupChartRing hM ρ b) :
          intermediateFieldInProof_4 hM ρ) z =
        eval (expInProof_109 M τ b z) Ps * eval (expInProof_109 M τ b z) (map i (tgtInProof k)) -
        eval (expInProof_109 M τ b z) Pt * eval (expInProof_109 M τ b z) (map i (mvPolynomialInProof_1060 k)) := by
      intro k
      have : ((coordBlowupChartRing_4 hM ρ b Qs * coordBlowupChartRing_4 hM ρ b (tgtInProof k) -
          coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 * coordBlowupChartRing_4 hM ρ b (mvPolynomialInProof_1060 k) : coordBlowupChartRing hM ρ b) :
            intermediateFieldInProof_4 hM ρ) =
          (coordBlowupChartRing_4 hM ρ b Qs : intermediateFieldInProof_4 hM ρ) *
            (coordBlowupChartRing_4 hM ρ b (tgtInProof k) : intermediateFieldInProof_4 hM ρ) +
          -((coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : intermediateFieldInProof_4 hM ρ) *
            (coordBlowupChartRing_4 hM ρ b (mvPolynomialInProof_1060 k) : intermediateFieldInProof_4 hM ρ)) := by
        push_cast
        ring
      rw [this, haddImpl k, hneg k, hm1 k, hm2Impl k, hs, ht, hx k, hy k]
      ring
    simp only [hk]
    rw [Fintype.sum_sum_type]
    simp only [c, tgtInProof, mvPolynomialInProof_1060, Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, zero_sub,
      sub_zero, map_monomial, map_one, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort ComapIdentityIsGaloisCondition.support (fun d => ComapIdentityIsGaloisCondition.coeff d * (eval (expInProof_109 M τ b z) Ps *
        eval (expInProof_109 M τ b z) (monomial d 1))),
      Finset.sum_coe_sort elimInProof_6.support (fun d => elimInProof_6.coeff d * (eval (expInProof_109 M τ b z) Pt *
        eval (expInProof_109 M τ b z) (monomial d 1)))]
    have e1 := evalEqSupport_5 (expInProof_109 M τ b z) ComapIdentityIsGaloisCondition
    have e2 := evalEqSupport_5 (expInProof_109 M τ b z) elimInProof_6
    have h := hfunImpl z hz
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum] at h
    rw [← sub_eq_add_neg, sub_eq_zero]
    convert h using 2 <;> ring
  · rw [Fintype.sum_sum_type]
    simp only [c, tgtInProof, Sum.elim_inl, Sum.elim_inr, evalIdentity_450 φ z₀ algebraMapCoordBlowupChartRing hHuv, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_monomial, map_one]
    rw [Finset.sum_coe_sort ComapIdentityIsGaloisCondition.support (fun d => ComapIdentityIsGaloisCondition.coeff d *
      eval (expInProof_109 M τ b z₀) (monomial d 1)), ← evalEqSupport_5]
    exact hValueEqZero_27
  obtain ⟨v', hu', huv'⟩ := huv'
  refine ⟨v', u', hu', mul_left_cancel₀ elimInProof_170 ?_⟩
  have h := congrArg Subtype.val huv'
  simp only [MulMemClass.coe_mul] at h
  calc _ = (r * (coordBlowupChartRing_4 hM ρ b intermediateFieldInProof_8 : intermediateFieldInProof_4 hM ρ)) * (u' : _) := by ring
    _ = _ := by rw [hrtImpl, h]

end Arithmetic.AbelianHeights

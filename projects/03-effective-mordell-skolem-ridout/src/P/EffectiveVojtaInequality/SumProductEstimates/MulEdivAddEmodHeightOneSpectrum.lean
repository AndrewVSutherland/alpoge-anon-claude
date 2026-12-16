module
public import P.EffectiveVojtaInequality.SumProductEstimates.Count2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.MulEdivAddEmodEmodLtOfPosTheory
open Finset NumberField IsDedekindDomain SubringOrderCondition
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

def addSubgroupInProof_21 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ SubringOrderCondition.addSubgroupInProof_16 q k}

def analyticAtEqEval (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3

def lift (Δ : ℕ) : ℤ := Δ - analyticAtEqEval Δ + 1

def existsLogCard (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + analyticAtEqEval Δ * ((valuationIdentity q c - m c) / analyticAtEqEval Δ)

theorem valuePos_80 {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < analyticAtEqEval Δ := by
  unfold analyticAtEqEval; omega

theorem valuationIdentityBound_2 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : existsLogCard q m Δ c ≤ valuationIdentity q c := by
  have h := valuePos_80 hΔ
  unfold existsLogCard
  have := Int.mul_ediv_add_emod (valuationIdentity q c - m c) (analyticAtEqEval Δ)
  have := Int.emod_nonneg (valuationIdentity q c - m c) h.ne'
  linarith

theorem valuationIdentityLtAdd (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : valuationIdentity q c < existsLogCard q m Δ c + analyticAtEqEval Δ := by
  have h := valuePos_80 hΔ
  unfold existsLogCard
  have := Int.mul_ediv_add_emod (valuationIdentity q c - m c) (analyticAtEqEval Δ)
  have := Int.emod_lt_of_pos (valuationIdentity q c - m c) h
  linarith

theorem valuationIdentityIdentity_44 (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ addSubgroupInProof_16 q (lift Δ + existsLogCard q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * valuationIdentity q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := valuationIdentityBound_10 q h₀ he h
  have := valuationIdentityLtAdd q m hΔ c₀
  unfold lift analyticAtEqEval at *
  omega

theorem subMemAddSubgroup_3 {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : valuationIdentity q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ valuationIdentity q c) (ht₀ : t₀ - t ∈ addSubgroupInProof_16 q (n + g))
    (minimalPeriodInProof : u₀ - t * c ∈ addSubgroupInProof_16 q (n + g + e)) : c - u₀ / t₀ ∈ addSubgroupInProof_16 q (g + e) := by
  have hCastNonnegIdentity_2 : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [valuationIdentityIdentity_6] at h; omega
  have hValuationIdentityIdentity_23 : valuationIdentity q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := minLeValuationIdentity q hd ht (by rw [← h1]; exact hCastNonnegIdentity_2)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have hle2 := minLeValuationIdentity q hCastNonnegIdentity_2 (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, valuationIdentityIdentity_6] at hle2
    omega
  have hnum : c * t₀ - u₀ ∈ addSubgroupInProof_16 q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (addSubgroupInProof_16 q (n + g + e)).sub_mem ?_ minimalPeriodInProof
    exact addSubgroupBound q (by omega) (mulMemAddSubgroup q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := mulMemAddSubgroup q hnum (inv_ne_zero hCastNonnegIdentity_2)
  rw [orderIdentity, hValuationIdentityIdentity_23] at this
  exact addSubgroupBound q (by omega) this

end Corollaries.SumProduct.MulEdivAddEmodEmodLtOfPosTheory

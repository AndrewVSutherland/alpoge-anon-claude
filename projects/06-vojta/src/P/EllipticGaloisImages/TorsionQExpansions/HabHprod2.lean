module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.ZModNeSubring2

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private theorem corollariesInProof_50 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hfg : ∀ τ, f τ = g τ) (h : HasSumPowerSeriesCondition p A f φ) : HasSumPowerSeriesCondition p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem powZeroMulOneGt (p : ℕ) : HasSumPowerSeriesCondition p 0 (fun _ => 1) 1 := fun τ => by
  convert hasSum_single (f := fun n => PowerSeries.coeff n (1 : PowerSeries ℂ) *
    Function.Periodic.qParam p τ ^ n) 0 (fun n hn => by simp [PowerSeries.coeff_one, hn]) using 1
  simp

private theorem cardGtProd {p : ℕ} (hp : 0 < p) {ι : Type*} (t : Finset ι) (A : ι → ℕ)
    (f : ι → ℍ → ℂ) (φ : ι → PowerSeries ℂ) (h : ∀ i ∈ t, HasSumPowerSeriesCondition p (A i) (f i) (φ i)) :
    HasSumPowerSeriesCondition p (∑ i ∈ t, A i) (fun τ => ∏ i ∈ t, f i τ) (∏ i ∈ t, φ i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using powZeroMulOneGt p
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    refine corollariesInProof_50 (fun τ => ?_) ((h a (Finset.mem_insert_self _ _)).mul hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
    simp [Finset.prod_insert ha]

private theorem powerSeriesIff_2 {R : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map R.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ R := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    simp [PowerSeries.coeff_map]
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, ?_⟩
    ext n
    simp [PowerSeries.coeff_map]

private theorem powerSeriesMembership_2 {R : Subring ℂ} {c : ℂ} (hc : c ∈ R) :
    PowerSeries.C c ∈ (PowerSeries.map R.subtype).range := by
  refine powerSeriesIff_2.2 fun n => ?_
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact R.zero_mem

private theorem powerSeriesMembership {R : Subring ℂ} :
    (PowerSeries.X : PowerSeries ℂ) ∈ (PowerSeries.map R.subtype).range :=
  ⟨PowerSeries.X, PowerSeries.map_X _⟩

private theorem subringGtPeriodPair (p E : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p)
    (s : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p))) (k M : ℕ) (c y : ℂ) (hs : (a, b) ∈ s)
    (hk : 0 < k) (hc : c ≠ 0) (hyR : y ∈ subringInProof_6 p) (hcyImpl : c * y = (p : ℂ) ^ M)
    (hprodImpl : ∀ τ, (∏ x ∈ s, (p : ℂ) ^ E * periodPair_9 p x.1 x.2 τ) ^ k = c)
    (hexpImpl : ∀ x ∈ s, ∃ β : PowerSeries ℂ, (∀ n, PowerSeries.coeff n β ∈ subringInProof_6 p) ∧
      HasSumPowerSeriesCondition p (2 * p) (fun τ => (p : ℂ) ^ E * periodPair_9 p x.1 x.2 τ) β) :
    ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ subringInProof_6 p ∧ β' n ∈ subringInProof_6 p) ∧
      SummableExpCondition p A (fun τ => p ^ m * periodPair_9 p a b τ) β ∧
      SummableExpCondition p A (fun τ => p ^ m / periodPair_9 p a b τ) β' := by
  classical
  have hp : 0 < p := (outInProof p).pos
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set R := subringInProof_6 p
  set S := (PowerSeries.map R.subtype).range
  set V : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun x τ => (p : ℂ) ^ E * periodPair_9 p x.1 x.2 τ with hV
  have hRingOfIntegersIdentity : ∀ x, ∃ β : PowerSeries ℂ, x ∈ s → β ∈ S ∧ HasSumPowerSeriesCondition p (2 * p) (V x) β := by
    intro x
    by_cases hx : x ∈ s
    · obtain ⟨β, hMulBound_33, hβ⟩ := hexpImpl x hx
      exact ⟨β, fun _ => ⟨powerSeriesIff_2.2 hMulBound_33, hβ⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose β hβ using hRingOfIntegersIdentity
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h₁ : HasSumPowerSeriesCondition p (2 * p) (fun τ => (p : ℂ) ^ (M + E) * periodPair_9 p a b τ)
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b)) :=
    corollariesInProof_50 (fun τ => by simp only [hV]; ring) (((hβ _ hs).2).algebraMapInProof_6 ((p : ℂ) ^ M))
  set A₂ := j * (2 * p) + ∑ x ∈ s.erase (a, b), (j + 1) * (2 * p)
  set φ₂ := PowerSeries.C ((p : ℂ) ^ (2 * E) * y) *
    (β (a, b) ^ j * ∏ x ∈ s.erase (a, b), β x ^ (j + 1))
  have hP : HasSumPowerSeriesCondition p (∑ x ∈ s.erase (a, b), (j + 1) * (2 * p))
      (fun τ => ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1)) (∏ x ∈ s.erase (a, b), β x ^ (j + 1)) :=
    cardGtProd hp _ (fun _ => (j + 1) * (2 * p)) (fun x τ => V x τ ^ (j + 1)) _
      fun x hx => (hβ x (Finset.mem_of_mem_erase hx)).2.pow hp (j + 1)
  have h₂' : HasSumPowerSeriesCondition p A₂ (fun τ => (p : ℂ) ^ (2 * E) * y *
      (V (a, b) τ ^ j * ∏ x ∈ s.erase (a, b), V x τ ^ (j + 1))) φ₂ :=
    (((hβ _ hs).2.pow hp j).mul hp hP).algebraMapInProof_6 _
  have h₂ : HasSumPowerSeriesCondition p A₂ (fun τ => (p : ℂ) ^ (M + E) / periodPair_9 p a b τ) φ₂ := by
    refine corollariesInProof_50 (fun τ => ?_) h₂'
    have hτ := hprodImpl τ
    rw [← Finset.mul_prod_erase s _ hs] at hτ
    have hAddBound_24 : V (a, b) τ * ∏ x ∈ s.erase (a, b), V x τ ≠ 0 := by
      intro h0
      apply hc
      rw [← hτ]
      simp only [hV] at h0 ⊢
      rw [h0, zero_pow (Nat.succ_ne_zero j)]
    have hU : periodPair_9 p a b τ ≠ 0 := by
      intro h0
      apply hAddBound_24
      simp [hV, h0]
    rw [eq_div_iff hU, Finset.prod_pow]
    apply mul_right_cancel₀ (pow_ne_zero E hp0)
    simp only [hV] at hτ ⊢
    linear_combination ((p : ℂ) ^ (2 * E) * y) * hτ + (p : ℂ) ^ (2 * E) * hcyImpl
  refine ⟨M + E, 2 * p + A₂, fun n => PowerSeries.coeff n (PowerSeries.X ^ A₂ *
      (PowerSeries.C ((p : ℂ) ^ M) * β (a, b))),
    fun n => PowerSeries.coeff n (PowerSeries.X ^ (2 * p) * φ₂), fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine powerSeriesIff_2.1 (S.mul_mem (S.pow_mem powerSeriesMembership _)
      (S.mul_mem (powerSeriesMembership_2 (R.pow_mem (natCast_mem R p) M)) (hβ _ hs).1)) n
  · refine powerSeriesIff_2.1 (S.mul_mem (S.pow_mem powerSeriesMembership _)
      (S.mul_mem (powerSeriesMembership_2 (R.mul_mem (R.pow_mem (natCast_mem R p) _) hyR))
        (S.mul_mem (S.pow_mem (hβ _ hs).1 j)
          (S.prod_mem fun x hx => S.pow_mem (hβ x (Finset.mem_of_mem_erase hx)).1 _)))) n
  · have h := h₁.powerSeries_6 A₂
    exact ⟨h.mDiff hp, h⟩
  · have h := h₂.powerSeries_6 (2 * p)
    rw [add_comm] at h
    exact ⟨h.mDiff hp, h⟩

theorem habHprod (hS : SubringMulActionCondition) (hJImpl : CorollariesCondition) : PrimeZModCondition_3 := by
  intro p _ a b ha hb hab hab'
  refine ⟨negNegNe p a b ha hb hab hab', ?_⟩
  obtain ⟨s, k, M, c, y, hs, hk, hsx, hc, hyR, hcyImpl, hprodImpl⟩ :=
    zModNeSubring hS hJImpl p a b ha hb hab hab'
  refine subringGtPeriodPair p _ a b s k M c y hs hk hc hyR hcyImpl hprodImpl fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hsx x hx
  obtain ⟨β, r, m, y', hMulBound_33, hβ, -⟩ := powerSeriesEqPow p x.1 x.2 h1 h2 h3 h4
  exact ⟨β, hMulBound_33, hβ⟩

end Corollaries.GenElimCondition

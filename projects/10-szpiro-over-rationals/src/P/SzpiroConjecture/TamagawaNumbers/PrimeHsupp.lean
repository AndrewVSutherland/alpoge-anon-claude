module

public import P.SzpiroConjecture.TamagawaNumbers.NonsingularPoints

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private theorem valuationEqPadicValInt {p : ℕ} [Fact p.Prime] (n : ℤ) :
    (n : ℤ_[p]).valuation = padicValInt p n := by
  have h := PadicInt.valuation_coe (n : ℤ_[p])
  rw [PadicInt.coe_intCast, Padic.valuation_intCast] at h
  exact_mod_cast h.symm

private theorem oneLeLocalIndex (hT : WeierstrassCurvePrimeCondition_8) (hA : PrimeWeierstrassCurveCondition_3)
    (hL : PrimeWeierstrassCurveCondition_5) (hAI : PrimeWeierstrassCurveCondition_26) (hN : PrimeWeierstrassCurveCondition)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (p : ℕ) [Fact p.Prime] :
    1 ≤ localIndex (W.baseChange ℤ_[p]) ∧
      localIndex (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ) := by
  obtain ⟨C, κ, hu, hκ⟩ := hT W p hΔ hW
  have hValueNeZero_15 : (C • W.baseChange ℤ_[p]).Δ = (W.Δ : ℤ_[p]) := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have hNeInProof : (W.Δ : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [← hL p (W.baseChange ℤ_[p]) C]
  by_cases hI : ∃ n, κ = .typeI n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h1, h2⟩ := hN p _ n hκ
    have hn : n ≤ padicValInt p W.Δ := by
      rw [← valuationEqPadicValInt, ← PadicInt.mem_span_pow_iff_le_valuation _ hNeInProof,
        Ideal.mem_span_singleton, ← hValueNeZero_15]
      exact hκ.1
    exact ⟨h1, h2.trans (max_le (le_max_of_le_right hn) (le_max_left _ _))⟩
  · push Not at hI
    have hne' : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := hValueNeZero_15 ▸ hNeInProof
    obtain ⟨h1, h2⟩ := hAI p _ κ hne' hκ hI
    have h3 := (hA p _ κ hne' hκ hI).2.1
    rw [hValueNeZero_15, valuationEqPadicValInt] at h3
    exact ⟨h1, h2.trans ((min_le_right _ _).trans (le_max_of_le_right (by omega)))⟩

private noncomputable def primeHaveI_2 (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    localIndex (W.baseChange ℤ_[n])
  else 1

private theorem localIndexIdentity (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    primeHaveI_2 W p = localIndex (W.baseChange ℤ_[p]) := by
  simp [primeHaveI_2, hp.out]

theorem primeHsupp : CorollariesCondition_478 := by
  intro hT hA hL hAI hN W hΔ hW
  have hloc (p : ℕ) [Fact p.Prime] := oneLeLocalIndex hT hA hL hAI hN hΔ hW p
  refine ⟨fun p _ ↦ hloc p, ?_⟩
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ primeHaveI_2 W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h0 : padicValInt p W.Δ = 0 := padicValNat.eq_zero_of_not_dvd hdvd
    have h := hloc p
    rw [h0] at h
    exact hp (by dsimp only; rw [localIndexIdentity]; omega)
  have hfin : tamagawaProduct W = ∏ᶠ p : {p : ℕ // p.Prime}, primeHaveI_2 W p :=
    finprod_congr fun p ↦ by simp [primeHaveI_2, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (primeHaveI_2 W),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
    Nat.card_divisors (Int.natAbs_ne_zero.mpr hΔ)]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  rw [localIndexIdentity, Nat.factorization_def _ hpr]
  exact (hloc p).2.trans (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))

end Corollaries

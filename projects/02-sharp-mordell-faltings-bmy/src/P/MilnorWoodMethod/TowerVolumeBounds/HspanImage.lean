import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated
import Mathlib.RingTheory.Nullstellensatz

noncomputable section

open MvPolynomial

namespace Arithmetic.MilnorWood.Core

private def mvPolynomialInProof_17 {n : ℕ} (ξ η : Hyperbolic.Space n) : MvPolynomial (Fin n) ℂ :=
  open Classical in
  if h : ∃ j, η j ≠ ξ j then X h.choose - C (η h.choose) else 1

private lemma evalNeZero_54 {n : ℕ} (ξ η : Hyperbolic.Space n) : eval ξ (mvPolynomialInProof_17 ξ η) ≠ 0 := by
  unfold mvPolynomialInProof_17
  split_ifs with h
  · simpa [sub_eq_zero] using (h.choose_spec).symm
  · simp

private lemma evalEqZero_119 {n : ℕ} {ξ η : Hyperbolic.Space n} (hNeInProof : η ≠ ξ) :
    eval η (mvPolynomialInProof_17 ξ η) = 0 := by
  have h : ∃ j, η j ≠ ξ j := Function.ne_iff.mp hNeInProof
  simp [mvPolynomialInProof_17, h]

theorem hspanImage : CoreCondition_10 := by
  intro valuationCondition_92 n r Y _ U g hU hg hfin x hx
  classical
  obtain ⟨I, himgImpl, hspanImpl⟩ := valuationCondition_92 n r Y U g hU hg
  set ξ := U.p x
  have hS : (U.p '' {z ∈ U.Ω | ∀ i, g i z = 0}).Finite := hfin.image _
  set s : MvPolynomial (Fin n) ℂ := ∏ η ∈ hS.toFinset, mvPolynomialInProof_17 ξ η with hs
  have hEvalDistinct_6 : eval ξ s ≠ 0 := by
    rw [hs, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun η _ => evalNeZero_54 ξ η
  have hEvalDistinct_14 : eval ξ U.Δ ≠ 0 := hU.2.1 x hx
  have hradImpl : ∀ k, U.Δ * s * (MvPolynomial.X k - C (ξ k)) ∈ I.radical := by
    intro k
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
    intro ζ hζ
    rw [mem_zeroLocus_iff] at hζ
    by_cases hMvPolynomialDistinct_14 : eval ζ U.Δ = 0
    · simp [hMvPolynomialDistinct_14]
    have hmem : ζ ∈ U.p '' {z ∈ U.Ω | ∀ i, g i z = 0} := by
      rw [himgImpl]
      exact ⟨hMvPolynomialDistinct_14, hζ⟩
    by_cases hCase_5 : ζ = ξ
    · simp [hCase_5]
    have : eval ζ s = 0 := by
      rw [hs, map_prod]
      exact Finset.prod_eq_zero (hS.mem_toFinset.mpr hmem) (evalEqZero_119 hCase_5)
    simp [this]
  choose m hm using fun k => (hradImpl k)
  set E := ∑ k, m k
  refine ⟨E, (U.Δ * s) ^ E, ?_, fun k => ?_⟩
  · rw [map_pow, map_mul]
    exact pow_ne_zero _ (mul_ne_zero hEvalDistinct_14 hEvalDistinct_6)
  · have hmemI : (U.Δ * s) ^ E * (MvPolynomial.X k - C (ξ k)) ^ E ∈ I := by
      rw [← mul_pow]
      exact I.pow_mem_of_pow_mem (hm k) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    obtain ⟨a, ha, heq⟩ := hspanImpl _ hmemI
    refine ⟨a, ha, fun z hz => ?_⟩
    rw [← heq z hz]
    simp

end Arithmetic.MilnorWood.Core

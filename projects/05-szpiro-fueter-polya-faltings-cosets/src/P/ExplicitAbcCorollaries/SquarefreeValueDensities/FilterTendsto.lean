module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.CastRingHomSeparableCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace FilterTendstoCondition_2

theorem oneLePrimorial (z : ℕ) : 1 ≤ primorialInProof z :=
  Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (primorial_pos z).ne')

theorem rangeIdentity_291 (f : ℤ[X]) (z X : ℕ) :
    ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorialInProof z ∈ linearMapGt f z}.card : ℝ) =
      ∑ a ∈ linearMapGt f z,
        ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorialInProof z = a % primorialInProof z}.card : ℝ) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := (· % primorialInProof z)) (t := linearMapGt f z)
    (fun p hp => (Finset.mem_filter.mp hp).2.2)]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  have fixInProof_2 : a % primorialInProof z = a :=
    Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  congr 2
  ext p
  simp only [Finset.mem_filter, fixInProof_2]
  constructor
  · rintro ⟨⟨hp, hpr, -⟩, h⟩
    exact ⟨hp, hpr, h⟩
  · rintro ⟨hp, hpr, h⟩
    exact ⟨⟨hp, hpr, by rw [h]; exact ha⟩, h⟩

end FilterTendstoCondition_2

theorem filterTendsto : FilterTendstoCondition_2 := by
  intro separableInProof_21 f z
  have hQ := FilterTendstoCondition_2.oneLePrimorial z
  have hlim : Filter.Tendsto (fun X : ℕ => ∑ a ∈ linearMapGt f z,
      ({p ∈ Finset.range (X + 1) | p.Prime ∧ p % primorialInProof z = a % primorialInProof z}.card : ℝ) *
        Real.log X / X)
      Filter.atTop (nhds (∑ _a ∈ linearMapGt f z, 1 / ((primorialInProof z).totient : ℝ))) :=
    tendsto_finsetSum _ fun a ha => separableInProof_21 _ a hQ (Finset.mem_filter.mp ha).2.1
  have hsum : ∑ _a ∈ linearMapGt f z, 1 / ((primorialInProof z).totient : ℝ) = cardTotient f z := by
    rw [Finset.sum_const, nsmul_eq_mul, cardTotient, mul_one_div]
  rw [← hsum]
  refine hlim.congr fun X => ?_
  rw [FilterTendstoCondition_2.rangeIdentity_291, Finset.sum_mul, Finset.sum_div]

end Arithmetic.PolynomialAbcCorollaries

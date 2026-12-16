module
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialConditionCondition

variable {E : Type} [Field E] (O : ValuationSubring E)

open Classical in
def reduce (a : E) : IsLocalRing.ResidueField O :=
  if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

theorem reduceEqIsLocalRing {a : E} (h : a ∈ O) : reduce O a = IsLocalRing.residue O ⟨a, h⟩ := by
  unfold reduce
  rw [dif_pos h]

theorem reduceEqResidue (a : O) : reduce O a = IsLocalRing.residue O a := reduceEqIsLocalRing O a.2

theorem reduceIdentity_4 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a + b) = reduce O a + reduce O b := by
  rw [reduceEqIsLocalRing O (add_mem ha hb), reduceEqIsLocalRing O ha, reduceEqIsLocalRing O hb, ← map_add]
  rfl

theorem reduceIdentity_6 {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a - b) = reduce O a - reduce O b := by
  rw [reduceEqIsLocalRing O (sub_mem ha hb), reduceEqIsLocalRing O ha, reduceEqIsLocalRing O hb, ← map_sub]
  rfl

theorem reduceIdentity {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a * b) = reduce O a * reduce O b := by
  rw [reduceEqIsLocalRing O (mul_mem ha hb), reduceEqIsLocalRing O ha, reduceEqIsLocalRing O hb, ← map_mul]
  rfl

theorem reduceIdentity_3 {a : E} (ha : a ∈ O) (n : ℕ) : reduce O (a ^ n) = reduce O a ^ n := by
  rw [reduceEqIsLocalRing O (pow_mem ha n), reduceEqIsLocalRing O ha, ← map_pow]
  rfl

theorem reduceIffValuation_2 {a : E} (ha : a ∈ O) : reduce O a = 0 ↔ O.valuation a < 1 := by
  rw [reduceEqIsLocalRing O ha, IsLocalRing.residue_eq_zero_iff]
  exact ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩

theorem reduceIffValuation {a b : E} (ha : a ∈ O) (hb : b ∈ O) :
    reduce O a = reduce O b ↔ O.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← reduceIdentity_6 O ha hb, reduceIffValuation_2 O (sub_mem ha hb)]

theorem valuationEqReduce {c : IsLocalRing.ResidueField O} (hc : c ≠ 0) :
    ∃ u : E, O.valuation u = 1 ∧ reduce O u = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, (ValuationSubring.valuation_eq_one_iff O a).1 ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 hc),
    reduceEqResidue O a⟩

end PolynomialConditionCondition
end Corollaries.LogCotangent

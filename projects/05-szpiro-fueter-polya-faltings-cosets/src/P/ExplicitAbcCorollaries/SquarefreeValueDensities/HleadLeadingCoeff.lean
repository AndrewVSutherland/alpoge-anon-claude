module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

namespace PrimeLeadingCoeffCondition_2

theorem castRingHomNeZero_6 {f : ℤ[X]} {p : ℕ} (hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0) :
    f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h
  apply hlc
  have := congrArg (fun g : (ZMod p)[X] => g.coeff f.natDegree) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact this

theorem castRingHomZMod_5 {f : ℤ[X]} {p : ℕ} {x : ℤ} (hx : (p : ℤ) ∣ f.eval x) :
    (f.map (Int.castRingHom (ZMod p))).IsRoot (x : ZMod p) := by
  rw [IsRoot, eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hx

theorem injOnGtZMod (p : ℕ) : Set.InjOn (fun x : ℕ => (x : ZMod p)) (Finset.range p : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have := (ZMod.natCast_eq_natCast_iff' x y p).1 hxy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

end PrimeLeadingCoeffCondition_2

open PrimeLeadingCoeffCondition_2 in
theorem hleadLeadingCoeff : PrimeLeadingCoeffCondition_2 := by
  intro f p hp hlead
  have := Fact.mk hp
  classical
  have hlc : ((f.leadingCoeff : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set g := f.map (Int.castRingHom (ZMod p))
  have hg0 : g ≠ 0 := castRingHomNeZero_6 hlc
  have hdegImpl : g.natDegree = f.natDegree := natDegree_map_of_leadingCoeff_ne_zero _ hlc
  unfold rootCountMod
  calc _ ≤ g.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_
        · intro x hx
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0]
          have := castRingHomZMod_5 (f := f) (p := p) hx.2
          simpa only [Int.cast_natCast] using this
        · exact (injOnGtZMod p).mono (by intro x hx; simp only [Finset.coe_filter] at hx; simpa using hx.1)
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' _
    _ = f.natDegree := hdegImpl

end Arithmetic.PolynomialAbcCorollaries

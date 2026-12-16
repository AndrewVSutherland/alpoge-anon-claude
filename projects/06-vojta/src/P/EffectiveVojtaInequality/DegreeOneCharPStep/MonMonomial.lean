module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition3

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)

namespace MonInjectiveCondition

theorem valueEqZero_189 {F : Type} [Field F] [NumberField F] : varLocalHeight (0 : 𝓞 F) = 0 := by
  simp [varLocalHeight, NumberField.house]

theorem monomialIdentity_18 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ)
    (hmonImpl : Function.Injective mon) (c : μ → R) (b : μ) :
    (∑ i, monomial (mon i) (c i)).coeff (mon b) = c b := by
  classical
  rw [coeff_sum, Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    simp [coeff_monomial, hmonImpl.ne hi]
  · simp

theorem monomialEqZero_2 {σ μ R : Type} [Fintype μ] [CommSemiring R] (mon : μ → σ →₀ ℕ) (c : μ → R)
    (a : σ →₀ ℕ) (ha : ∀ b, mon b ≠ a) : (∑ i, monomial (mon i) (c i)).coeff a = 0 := by
  classical
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i _ => by simp [coeff_monomial, ha i]

end MonInjectiveCondition

open MonInjectiveCondition in
theorem monMonomial : MonInjectiveCondition := by
  intro σ μ _ κ mon hmonImpl hdegImpl F _ _ y L c hL hc hc0 hrel
  refine ⟨∑ b, monomial (mon b) (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hc0
    intro h
    exact hb (by rw [← monomialIdentity_18 mon hmonImpl c b, h]; simp)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial (c b) (hdegImpl b)
  · intro a
    by_cases ha : ∃ b, mon b = a
    · obtain ⟨b, rfl⟩ := ha
      rw [monomialIdentity_18 mon hmonImpl c b]
      exact hc b
    · push Not at ha
      rw [monomialEqZero_2 mon c a ha, valueEqZero_189]
      exact hL
  · simpa [map_sum, eval_monomial] using hrel

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData

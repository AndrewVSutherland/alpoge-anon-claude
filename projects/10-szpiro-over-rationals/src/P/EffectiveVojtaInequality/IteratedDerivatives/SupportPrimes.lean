module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open NumberField

private lemma primesDistinct_2 (idealNeZero : FinitePlacePrimesCondition) {x : ℚ} (hx : x ≠ 0) :
    {q : Nat.Primes | elimPadicNorm (some q) x ≠ 1}.Finite := by
  obtain ⟨e, he⟩ := idealNeZero
  have h : (Function.mulSupport fun w : FinitePlace ℚ => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsetImpl : {q : Nat.Primes | elimPadicNorm (some q) x ≠ 1} = e.symm ⁻¹' Function.mulSupport fun w : FinitePlace ℚ => w x := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.mem_mulSupport, (he (e.symm q)).2 x,
      Equiv.apply_symm_apply]
  rw [hsetImpl]
  exact h.preimage e.symm.injective.injOn

theorem supportPrimes : ArithmeticCondition_243 := by
  classical
  intro idealNeZero B τ _ _ j u hu b
  obtain ⟨e, he⟩ := idealNeZero
  have hfin : (Function.support fun q : Nat.Primes =>
      Real.log (elimPadicNorm (some q) (j (b (some q)))) - (some q).elim 0 fun q =>
        if ∃ k, elimPadicNorm (some q) (u (b (some q)) k) ≠ 1 then Real.log (q : ℕ) else 0).Finite := by
    have hS : ∀ β : B, {q : Nat.Primes | j β ≠ 0 ∧ elimPadicNorm (some q) (j β) ≠ 1}.Finite := fun β => by
      by_cases h0 : j β = 0
      · simp [h0]
      · exact (primesDistinct_2 ⟨e, he⟩ h0).subset fun q hq => hq.2
    refine (Set.finite_iUnion fun β : B => (hS β).union
      (Set.finite_iUnion fun k : τ => primesDistinct_2 ⟨e, he⟩ (hu β k))).subset ?_
    intro q hq
    by_contra hq'
    apply hq
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_and, not_not] at hq'
    obtain ⟨h1, h2⟩ := hq' (b (some q))
    have differentiableOnEqExp : Real.log (elimPadicNorm (some q) (j (b (some q)))) = 0 := by
      by_cases h0 : j (b (some q)) = 0
      · simp [h0, elimPadicNorm]
      · rw [h1 h0, Real.log_one]
    simp [differentiableOnEqExp, h2]
  have key := finsum_option (M := ℝ) (f := fun w : Option Nat.Primes =>
    Real.log (elimPadicNorm w (j (b w))) - w.elim 0 fun q =>
      if ∃ k, elimPadicNorm w (u (b w) k) ≠ 1 then Real.log (q : ℕ) else 0) hfin
  refine ⟨fun _ => b none, fun w => b (some (e w)), ?_⟩
  rw [key]
  unfold infinitePlaceMult
  congr 1
  · simp [Rat.infinitePlace_apply, elimPadicNorm]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2, Option.elim_some]

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition

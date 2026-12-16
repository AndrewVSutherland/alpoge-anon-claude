module
public import P.ThetaNullHeights.SizedThetaPresentations.Specialise

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open MvPolynomial Arithmetic.V.EffectiveForm

variable {c ι B : Type} [CommRing B] (w : ι → B)

private theorem specialiseGt (s : c ⊕ ι →₀ ℕ) (a : ℤ) :
    (specialiseImpl c w (monomial s a)).IsHomogeneous
      (Finsupp.weight (Sum.elim (fun _ => 1) fun _ => 0) s) := by
  have hvar (i : c ⊕ ι) : (Sum.elim X (fun j => C (w j)) i : MvPolynomial c B).IsHomogeneous
      (Sum.elim (fun _ => 1) (fun _ => 0) i) := by
    cases i with
    | inl j => exact isHomogeneous_X B j
    | inr j => exact isHomogeneous_C c (w j)
  rw [specialiseImpl, coe_eval₂Hom, eval₂_monomial, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum,
    ← zero_add (Finset.sum _ _), eq_intCast, ← map_intCast (C : B →+* MvPolynomial c B)]
  refine (isHomogeneous_C c (a : B)).mul (IsHomogeneous.prod _ _ _ fun i _ => ?_)
  simpa [mul_comm] using (hvar i).pow (s i)

private theorem finsuppLeDegree (s : c ⊕ ι →₀ ℕ) :
    Finsupp.weight (Sum.elim (fun _ => 1) fun _ => 0) s ≤ s.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.degree]
  refine Finset.sum_le_sum fun i _ => ?_
  cases i <;> simp

theorem mvPolynomialInductionOn_7 : MvPolynomialSpecialiseCondition_2 := by
  classical
  intro c ι B _ w n P
  refine ⟨?_, ?_, fun g ⟨hdegImpl, hsum⟩ => ?_⟩
  · induction P using MvPolynomial.induction_on' with
    | monomial s a =>
      rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial _ s a rfl),
        homogeneousComponent_of_mem (specialiseGt w s a)]
      split_ifs <;> simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
  · conv_lhs => rw [P.as_sum, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    exact (specialiseGt w s _).totalDegree_le.trans
      ((finsuppLeDegree s).trans (le_totalDegree hs))
  · have hsub : (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P).support ⊆
        P.support := by
      rw [support_weightedHomogeneousComponent]
      exact Finset.filter_subset _ _
    refine ⟨(totalDegree_le_of_support_subset hsub).trans hdegImpl, le_trans ?_ hsum⟩
    calc _ = ∑ s ∈ (weightedHomogeneousComponent (Sum.elim (fun _ => 1) fun _ => 0) n P).support,
          (P.coeff s).natAbs := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [support_weightedHomogeneousComponent, Finset.mem_filter] at hs
          simp [coeff_weightedHomogeneousComponent, hs.2]
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

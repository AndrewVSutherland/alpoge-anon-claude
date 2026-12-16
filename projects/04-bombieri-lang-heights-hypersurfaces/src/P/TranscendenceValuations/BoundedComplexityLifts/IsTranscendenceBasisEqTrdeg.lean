import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.CharZeroAlgebraicIndependent
set_option autoImplicit false

namespace EffectiveElimination.B.LtRootMultiplicityIffIsRootIterateTheory
open MvPolynomial ProjectiveDynamics EffectiveEliminationInputs.EffectiveForm
open Fintype (card)
theorem isTranscendenceBasisEqTrdeg : MvPolynomialBoundedDegreeCondition_8 := fun σ _ e => by
  classical
  refine (Set.encard_le_encard_of_injOn (f := fun H (μ : σ → Fin (e + 1)) => H.coeff (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)))
    (t := SetLike.coe (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℕ) : ℤ) (2 ^ e : ℕ))) (fun H h => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun μ => ?_))
      fun H h H' h' q => ?_).trans ?_
  · beta_reduce
    generalize (Finsupp.equivFunOnFinite.symm fun i => (μ i : ℕ)) = s
    have : (H.coeff s).natAbs ≤ 2 ^ e := by
      by_cases hs : s ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hs).trans h.2
      · simp [notMem_support_iff.1 hs]
    rw [Finset.mem_Icc]
    constructor <;> omega
  · ext s
    by_cases hs : ∀ i, s i ≤ e
    · simpa using congrFun q fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩
    · have z : ∀ P : MvPolynomial σ ℤ, P.totalDegree ≤ e → P.coeff s = 0 := fun P d => notMem_support_iff.1 fun m =>
        hs fun i => ((monomial_le_degreeOf i m).trans (degreeOf_le_totalDegree P i)).trans d
      rw [z H h.1, z H' h'.1]
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Int.card_Icc, show (((2 ^ e : ℕ) : ℤ) + 1 - -(2 ^ e : ℕ)).toNat = 2 ^ e + 2 ^ e + 1 by generalize 2 ^ e = x; omega, Nat.cast_le]
  have a : e ≤ T 0 (e + card σ) := cardLeMinpoly 0
  have b : card σ ≤ T 0 (e + card σ) := cardLeMinpoly 0
  exact cMFieldProperties 6 0 (Le.pow (Le.add (Le.add (Le.pow (.mvPolynomialOfNat (by decide)) (.subInProof_2 a)) (Le.pow (.mvPolynomialOfNat (by decide)) (.subInProof_2 a))) (.mvPolynomialOfNat (by decide)))
    (Le.pow (Le.add (.subInProof_2 a) (.mvPolynomialOfNat (by decide))) (.subInProof_2 b)))

end EffectiveElimination.B.LtRootMultiplicityIffIsRootIterateTheory

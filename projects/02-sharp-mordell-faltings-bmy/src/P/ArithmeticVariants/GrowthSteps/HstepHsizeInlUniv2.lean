module
public import P.ArithmeticVariants.GrowthSteps.HquotAlgebraMap2
public import P.ArithmeticVariants.GrowthSteps.Specialise
public import P.ArithmeticVariants.GrowthSteps.HstepHsize
public import P.ArithmeticVariants.GrowthSteps.InlUniv
public import P.ArithmeticVariants.GrowthSteps.HcoordInl2

@[expose] public section

namespace Arithmetic.Variants.Toolkit.ParameterDependence
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.GrowthSteps.InverseInverseMulCancelRightTheory Arithmetic.V.GrowthSteps.DegreeMapDomainDegreeDerivativeLtTheory

theorem hstepCharZero (hn : ArithmeticVariantsCondition_9) (hs : MonotoneConditionCondition_11) : MvPolynomialCardCondition_29 := by
  intro a G G' hstepImpl hq hinv γ σ K _ _ _ _ iA s r g 𝒮 ρ c T sumSubtypeAddSumSubtype t ϑ H ha heightLeFinrank hH hc hT hW hminImpl hreg E _ _ z t₀ germInProof_16 h hz
    hr0 hs0
  have : CharZero K := algebraRat.charZero K
  have e : iA = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst e
  have hsq := powBoundInProof_429 hstepImpl.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have h1 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hsq g)
  have h1Impl : (1:ℝ) ≤ G g := by exact_mod_cast h1
  rcases hs a G hstepImpl.1 (hn a G hstepImpl.1 hinv hq) γ σ s r (G g) 𝒮 ρ c t ϑ (G g * H) K T sumSubtypeAddSumSubtype ha heightLeFinrank (by nlinarith) hc
    hreg hT hW hminImpl E z t₀ germInProof_16 h hz hr0 hs0 with ⟨P, h0, hd, hh, hvImpl⟩ | h
  · left
    have a1 : G g ≤ G^[6] (G g) := Function.id_le_iterate_of_id_le (f := G) hle 6 (G g)
    have a2 : G^[6] (G g) * G g ≤ G (G^[6] (G g)) := le_trans (by nlinarith) (hsq _)
    have a3 : G (G^[6] (G g)) ≤ G' g := by
      refine le_trans (hle _) (le_trans (le_of_eq ?_) (hstepImpl.2 g))
      simp [Function.iterate_succ_apply']
    have a4Impl : ((G^[6] (G g) : ℕ) : ℝ) * G g ≤ G' g := by exact_mod_cast a2.trans a3
    refine ⟨P, h0, hd.trans (by nlinarith), fun α => (hh α).trans ?_, hvImpl⟩
    have := abs_nonneg h
    have n : (0:ℝ) ≤ (G^[6] (G g) : ℕ) := Nat.cast_nonneg _
    have b1Impl : G g * H + |h| ≤ G g * (H + |h|) := by nlinarith
    calc _ ≤ ((G^[6] (G g) : ℕ) : ℝ) * (G g * (H + |h|)) := by gcongr
      _ = ((G^[6] (G g) : ℕ) : ℝ) * G g * (H + |h|) := by ring
      _ ≤ _ := by gcongr
  · exact Or.inr h

theorem hstepHsizeInlUniv : HeightTransferCondition_2 :=
  hstepHsize_4 EtaleVarsRenameTheory.inlUniv hcoordInl_2
    (hstepCharZero hquotAlgebraMap hnormHcard)

end Arithmetic.Variants.Toolkit.ParameterDependence

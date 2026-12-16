import P.ArithmeticMiyaokaYau.FunctionDegrees.IntermediateFieldGt
noncomputable section
namespace Arithmetic.EffectiveFormImpl.DegreeOfDegreeOfCTheory
open MvPolynomial FunctionFieldCurves IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem inlInr_121 (P : PlaceImpl ℂ K) {a : K} (h : P.oneLeFinrank 1 a) : P.oneLeFinrank 0 a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem algebraMapInProof_105 (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition ℂ K] (P : PlaceImpl ℂ K) (c : ℂ) :
    P.oneLeFinrank 0 (algebraMap ℂ K c) := by
  by_cases hc : c = 0
  · left; rw [hc, map_zero]
  · right; rw [hC.ratFunc ℂ K P c hc]

theorem aevalAlgebraMap_3 (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition ℂ K] (P : PlaceImpl ℂ K) {u v : K} (hu : P.oneLeFinrank 1 u)
    (hvImpl : P.oneLeFinrank 1 v) (f : MvPolynomial (Fin 2) ℂ) :
    P.oneLeFinrank 1 (aeval ![u, v] f - algebraMap ℂ K (constantCoeff f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => left; simp
  | add p q hp hq =>
    have := hC.addValuationWithTop ℂ K P 1 _ _ hp hq
    convert this using 1
    simp only [map_add]; ring
  | mul_X p n hp =>
    have hw : P.oneLeFinrank 1 (![u, v] n) := by fin_cases n <;> assumption
    have h0 : P.oneLeFinrank 0 (aeval ![u, v] p) := by
      have := hC.addValuationWithTop ℂ K P 0 _ _ (inlInr_121 P hp) (algebraMapInProof_105 hC P (constantCoeff p))
      simpa using this
    simp only [map_mul, aeval_X, constantCoeff_X, mul_zero, map_zero, sub_zero]
    by_cases ha : aeval ![u, v] p = 0
    · left; rw [ha, zero_mul]
    by_cases hw0 : ![u, v] n = 0
    · left; rw [hw0, mul_zero]
    right
    rw [hC.unfoldVAdd ℂ K P _ _ ha hw0]
    rcases h0 with h0 | h0
    · exact absurd h0 ha
    rcases hw with hw | hw
    · exact absurd hw hw0
    omega

theorem maximalIdealMembership_7 (P : PlaceImpl ℂ K) {b : K} (hb : 1 ≤ P.valuationIdentity b) :
    ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ maximalIdeal P.R := by
  unfold PlaceImpl.valuationIdentity at hb
  split_ifs at hb with finiteIndexInProof_16
  · refine ⟨finiteIndexInProof_16, ?_⟩
    set S := {n : ℕ | ∃ h : b ∈ P.R, (⟨b, h⟩ : P.R) ∈ (maximalIdeal P.R) ^ n}
    have hS : 1 ≤ sSup S := by exact_mod_cast hb
    have hNeInProof : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h] at hS
      simp at hS
    have hbdImpl : BddAbove S := by
      by_contra h
      rw [Nat.sSup_of_not_bddAbove h] at hS
      omega
    obtain ⟨h, hm⟩ := Nat.sSup_mem hNeInProof hbdImpl
    exact Ideal.pow_le_self (by omega) hm
  · omega

theorem algebraMapNotMemMaximalIdeal (P : PlaceImpl ℂ K) {c : ℂ} (hc : c ≠ 0) :
    (⟨algebraMap ℂ K c, P.hAlgebraMapMemR c⟩ : P.R) ∉ maximalIdeal P.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]
  refine IsUnit.of_mul_eq_one (⟨algebraMap ℂ K c⁻¹, P.hAlgebraMapMemR _⟩ : P.R) (Subtype.ext ?_)
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_inv₀]
  exact mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap ℂ K).injective).2 hc)

theorem mapZeroSubZero (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition ℂ K] (P : PlaceImpl ℂ K) {w : K}
    (hw : ∃ h : w ∈ P.R, (⟨w, h⟩ : P.R) ∈ maximalIdeal P.R) : P.oneLeFinrank 1 w := by
  obtain ⟨hR, hm⟩ := hw
  have h1 := hC.ratFunc_2 ℂ K P w ((hC.placeCondition_2 ℂ K P w).1 hR)
  by_cases hc : P.val w = 0
  · rwa [hc, map_zero, sub_zero] at h1
  exfalso
  rcases h1 with h1 | h1
  · apply algebraMapNotMemMaximalIdeal P hc
    convert hm using 2
    rw [sub_eq_zero] at h1; exact h1.symm
  · obtain ⟨hb, hbmImpl⟩ := maximalIdealMembership_7 P h1
    apply algebraMapNotMemMaximalIdeal P hc
    have := (maximalIdeal P.R).sub_mem hm hbmImpl
    convert this using 1
    ext; simp

theorem valueEqZero_671 (hC : CardInjectiveSupportMonomialPrimes) [IrreducibleSubmoduleCondition ℂ K] {u v : K} (P : PlaceImpl ℂ K) (hu : P.oneLeFinrank 1 u)
    (hvImpl : P.oneLeFinrank 1 v) (D : ℕ) (y : ℕ × ℕ → ℂ) (h : aeval ![u, v] (mNePolynomial D y) = 0) : y (0, 0) = 0 := by
  have := aevalAlgebraMap_3 hC P hu hvImpl (mNePolynomial D y)
  rw [h, constantCoeff_eq, coeffEqGetD] at this
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_le, and_self, if_true, zero_sub] at this
  by_contra hc
  rcases this with h0 | h0
  · exact hc (by simpa using h0)
  · rw [← map_neg, hC.ratFunc ℂ K P _ (neg_ne_zero.2 hc)] at h0
    omega

end Arithmetic.EffectiveFormImpl.DegreeOfDegreeOfCTheory

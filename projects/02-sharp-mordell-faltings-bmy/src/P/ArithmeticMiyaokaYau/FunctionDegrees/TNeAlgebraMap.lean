import P.ArithmeticMiyaokaYau.FunctionDegrees.ArithmeticEffectiveFormCondition
namespace Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory
open FunctionFieldCurves
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K]

theorem valueEqZero_728 (P : PlaceImpl ℂ K) : P.sSupIsLocalRing 0 = 0 := by
  unfold PlaceImpl.sSupIsLocalRing
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem valuationEqWithZero (P : PlaceImpl ℂ K) : P.valuationIdentity 0 = 0 := by
  unfold PlaceImpl.valuationIdentity
  rw [if_pos P.R.zero_mem, valueEqZero_728, Nat.cast_zero]

theorem valuationIdentityIffExp (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) : P.valuationIdentity 1 = 0 := by
  simpa using L.ratFunc ℂ K P 1 one_ne_zero

theorem orderIdentity_2 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuationIdentity (f * g) = P.valuationIdentity f + P.valuationIdentity g := L.unfoldVAdd ℂ K P f g hf hg

theorem orderIdentity (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {f : K} (hf : f ≠ 0) : P.valuationIdentity f⁻¹ = -P.valuationIdentity f := by
  have := L.unfoldVAdd ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, valuationIdentityIffExp L] at this
  omega

theorem valuationIdentityIdentity_2 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.valuationIdentity (f / g) = P.valuationIdentity f - P.valuationIdentity g := by
  rw [div_eq_mul_inv, orderIdentity_2 L P hf (inv_ne_zero hg), orderIdentity L P hg]
  omega

theorem orderIdentity_3 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.valuationIdentity (f ^ m) = m * P.valuationIdentity f := by
  induction m with
  | zero => simp [valuationIdentityIffExp L]
  | succ m ih =>
    rw [pow_succ, orderIdentity_2 L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem valuationIdentityIdentity (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.valuationIdentity (f ^ m) = m * P.valuationIdentity f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, orderIdentity_3 L P hf]
  · rw [zpow_neg, zpow_natCast, orderIdentity L P (pow_ne_zero _ hf), orderIdentity_3 L P hf]
    ring

theorem algebraMapEqZero (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.valuationIdentity (algebraMap ℂ K c) = 0 := L.ratFunc ℂ K P c hc

theorem valuationIdentityIdentity_6 (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {f : K} (hf : f ≠ 0) : P.valuationIdentity (-f) = P.valuationIdentity f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.unfoldVAdd ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.ratFunc ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem valuationIff_3 (P : PlaceImpl ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.oneLeFinrank n f ↔ n ≤ P.valuationIdentity f := by
  simp [PlaceImpl.oneLeFinrank, hf]

theorem genInProof_2 (P : PlaceImpl ℂ K) (n : ℤ) : P.oneLeFinrank n 0 := Or.inl rfl

theorem unfoldMapNeg (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {n : ℤ} {f : K} (h : P.oneLeFinrank n f) : P.oneLeFinrank n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [valuationIff_3 P hf] at h
    rw [valuationIff_3 P (neg_ne_zero.2 hf), valuationIdentityIdentity_6 L P hf]
    exact h

theorem mapLeAdd (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {n : ℤ} {f g : K} (hf : P.oneLeFinrank n f) (hg : P.oneLeFinrank n g) :
    P.oneLeFinrank n (f + g) := L.addValuationWithTop ℂ K P n f g hf hg

theorem subEqAddNeg (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {n : ℤ} {f g : K} (hf : P.oneLeFinrank n f) (hg : P.oneLeFinrank n g) :
    P.oneLeFinrank n (f - g) := by
  rw [sub_eq_add_neg]
  exact mapLeAdd L P hf (unfoldMapNeg L P hg)

theorem leTransInProof (P : PlaceImpl ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.oneLeFinrank m f) : P.oneLeFinrank n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem notAlgebraMap (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.oneLeFinrank 1 (algebraMap ℂ K c) := by
  rw [valuationIff_3 P ((map_ne_zero (algebraMap ℂ K)).2 hc), algebraMapEqZero L P hc]
  omega

theorem tNeZero_2 (P : PlaceImpl ℂ K) {t : K} (ht : P.valuationIdentity t = 1) : t ≠ 0 := by
  rintro rfl
  rw [valuationEqWithZero] at ht
  omega

theorem tNeAlgebraMap (L : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl ℂ K) {t : K} (ht : P.valuationIdentity t = 1) :
    ∀ c : ℂ, t ≠ algebraMap ℂ K c := by
  intro c hc
  rw [hc] at ht
  by_cases c0 : c = 0
  · rw [c0, map_zero, valuationEqWithZero] at ht
    omega
  · rw [algebraMapEqZero L P c0] at ht
    omega

end Arithmetic.EffectiveFormImpl.ParamUnusedSectionVarsTheory

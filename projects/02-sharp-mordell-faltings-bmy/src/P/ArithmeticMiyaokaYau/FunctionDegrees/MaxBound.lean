import P.ArithmeticMiyaokaYau.FunctionDegrees.ValuationIdentity

noncomputable section
namespace Arithmetic.EffectiveFormImpl.MaxDefFrameTheory
open FunctionFieldCurves MaxDefZifyTheory
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)

omit [IrreducibleSubmoduleCondition k K] in
theorem algebraMapDistinct_12 (X : Frame k K) : ∀ c : k, X.x ≠ algebraMap k K c := by
  intro c h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

omit [IrreducibleSubmoduleCondition k K] in
theorem valueNeZero_67 (X : Frame k K) : X.x ≠ 0 := by
  have := algebraMapDistinct_12 X 0
  rwa [map_zero] at this

include L

theorem valuationIdentityIdentity_81 (X : Frame k K) (P : PlaceImpl k K) : ∃ (z : K) (SizedSubringUnivDescPochhammerClass : Derivation k K K),
    P.valuationIdentity z = 1 ∧ SizedSubringUnivDescPochhammerClass z = 1 ∧ (∀ f, X.D f = X.D z * SizedSubringUnivDescPochhammerClass f) ∧ X.K P = -P.valuationIdentity (X.D z) := by
  obtain ⟨z, hz⟩ := L.ratFunc_3 k K P
  obtain ⟨SizedSubringUnivDescPochhammerClass, hDz⟩ := L.frameCondition k K z (zNeAlgebraMap L hz)
  refine ⟨z, SizedSubringUnivDescPochhammerClass, hz, hDz, fun f => ?_, L.ratFunc_9 k K X P z hz⟩
  have h := L.derivationCondition k K SizedSubringUnivDescPochhammerClass X.D z hDz
  conv_lhs => rw [h]
  rw [Derivation.smul_apply, smul_eq_mul]

theorem valuationIdentityIffExp (P : PlaceImpl k K) : P.valuationIdentity (1 : K) = 0 := by
  have := L.ratFunc k K P 1 one_ne_zero
  rwa [map_one] at this

theorem valuationIdentityStrictBound (X : Frame k K) (P : PlaceImpl k K) :
    max 0 (-X.K P) ≤ 2 * max 0 (-P.valuationIdentity X.x) ∧ (X.K P < 0 → P.valuationIdentity X.x < 0) := by
  obtain ⟨z, SizedSubringUnivDescPochhammerClass, hz, hDz, hfDImpl, hK⟩ := valuationIdentityIdentity_81 L X P
  have h1 : X.D z * SizedSubringUnivDescPochhammerClass X.x = 1 := by rw [← hfDImpl]; exact X.hD
  have ha : X.D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : SizedSubringUnivDescPochhammerClass X.x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := L.unfoldVAdd k K P _ _ ha hb
  rw [h1, valuationIdentityIffExp L] at h2
  have hx := valueNeZero_67 X
  by_cases h0 : 0 ≤ P.valuationIdentity X.x
  · have h3 := supportedMembership_2 L hz SizedSubringUnivDescPochhammerClass hDz (Or.inr h0 : P.oneLeFinrank 0 X.x)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun h => absurd h (by omega)⟩
    simp only [max_def]; split_ifs <;> omega
  · have h3 := valuationIdentity_77 L hz SizedSubringUnivDescPochhammerClass hDz hx
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun _ => by omega⟩
    simp only [max_def]; split_ifs <;> omega

theorem maxBound_22 (X : Frame k K) (P : PlaceImpl k K) {f : K} (hf : f ≠ 0) (hD : X.D f ≠ 0) :
    max 0 (-P.valuationIdentity (X.D f)) ≤ max 0 (X.K P) + 2 * max 0 (-P.valuationIdentity f) := by
  obtain ⟨z, SizedSubringUnivDescPochhammerClass, hz, hDz, hfDImpl, hK⟩ := valuationIdentityIdentity_81 L X P
  rw [hfDImpl] at hD ⊢
  have ha : X.D z ≠ 0 := (mul_ne_zero_iff.mp hD).1
  have hb : SizedSubringUnivDescPochhammerClass f ≠ 0 := (mul_ne_zero_iff.mp hD).2
  rw [L.unfoldVAdd k K P _ _ ha hb]
  by_cases h0 : 0 ≤ P.valuationIdentity f
  · have h3 := supportedMembership_2 L hz SizedSubringUnivDescPochhammerClass hDz (Or.inr h0 : P.oneLeFinrank 0 f)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega
  · have h3 := valuationIdentity_77 L hz SizedSubringUnivDescPochhammerClass hDz hf
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega

end Arithmetic.EffectiveFormImpl.MaxDefFrameTheory

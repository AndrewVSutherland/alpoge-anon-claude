import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

open MvPolynomial

namespace Arithmetic.MilnorWood.Cone

variable {L M : Type} [Field L] [Field M]

private lemma mvPolynomialIdentity_7 {σ : Type} (ρ : L →+* M) (x : σ → L) (P : MvPolynomial σ ℤ) :
    ρ (aeval x P) = aeval (ρ ∘ x) P := by
  exact comp_aeval_apply x ρ.toIntAlgHom P

private lemma valuationSubringIffNorm (O : ValuationSubring M) (a b : M) :
    O.valuation a ≤ O.valuation b ↔ (b = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ a / b ∈ O) := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hvb : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hvb]
    simp [hb]

private lemma comapIffValuation_21 (ρ : L →+* M) (O : ValuationSubring M) (a b : L) :
    (O.comap ρ).valuation a ≤ (O.comap ρ).valuation b ↔ O.valuation (ρ a) ≤ O.valuation (ρ b) := by
  rw [valuationSubringIffNorm, valuationSubringIffNorm, ValuationSubring.mem_comap, map_div₀]
  simp only [map_eq_zero, ne_eq]

private lemma comapIffValuation_23 (ρ : L →+* M) (O : ValuationSubring M) (a : L) :
    (O.comap ρ).valuation a = 1 ↔ O.valuation (ρ a) = 1 := by
  rw [← map_one (O.comap ρ).valuation, ← map_one O.valuation, ← map_one ρ, le_antisymm_iff, le_antisymm_iff,
    comapIffValuation_21, comapIffValuation_21]

namespace System

variable (Q : System)

private lemma isPointIff (ρ : L →+* M) (x : Fin Q.N → L) : Q.IsPointInProof (ρ ∘ x) ↔ Q.IsPointInProof x := by
  simp only [IsPointInProof, ← mvPolynomialIdentity_7, map_eq_zero_iff ρ ρ.injective, ne_eq]

private lemma formsMembership_2 (ρ : L →+* M) (x : Fin Q.N → L) {z : Fin Q.r × (Fin Q.N → L)} (hz : z ∈ Q.formsImpl x) :
    (z.1, ρ ∘ z.2) ∈ Q.formsImpl (ρ ∘ x) := by
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have h : Sum.elim (ρ ∘ x) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) = ρ ∘ Sum.elim x (Sum.elim z.2 b) := by
    funext j
    rcases j with j | j | j <;> rfl
  rw [h, ← mvPolynomialIdentity_7, hb i, map_zero]

private lemma formsGt (ρ : L →+* M) (x : Fin Q.N → L) (hx : Q.LowOrbitRangeActionData x) :
    Q.formsImpl (ρ ∘ x) = (fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2)) '' Q.formsImpl x := by
  ext z
  constructor
  · intro hz
    obtain ⟨z', hz', rfl⟩ := hx M ρ z hz
    exact ⟨z', hz', rfl⟩
  · rintro ⟨z', hz', rfl⟩
    exact Q.formsMembership_2 ρ x hz'

end System

theorem formsMembershipHimage : SystemIsPointCondition := by
  intro Q L M _ _ ρ x
  refine ⟨Q.isPointIff ρ x, fun z hz => Q.formsMembership_2 ρ x hz, fun hx => ?_⟩
  have himage := Q.formsGt ρ x hx
  have hinj : Function.Injective fun z : Fin Q.r × (Fin Q.N → L) => (z.1, ρ ∘ z.2) := by
    rintro ⟨S, z⟩ ⟨S', z'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact Prod.ext rfl (funext fun p => ρ.injective (congrFun h p))
  refine ⟨?_, ?_, fun O => ⟨fun a => ?_, ?_⟩⟩
  · intro L' _ ρ' z hz
    obtain ⟨z', hz', rfl⟩ := hx L' (ρ'.comp ρ) z hz
    exact ⟨(z'.1, ρ ∘ z'.2), Q.formsMembership_2 ρ x hz', rfl⟩
  · rw [himage, hinj.injOn.encard_image]
  · simp only [System.BelowInProof, himage, Set.forall_mem_image, Function.comp_apply, ← map_zpow₀,
      comapIffValuation_21]
  · simp only [System.ValuationCondition, himage, Set.exists_mem_image, Function.comp_apply, ← mvPolynomialIdentity_7,
      comapIffValuation_23, ValuationSubring.mem_comap]

end Arithmetic.MilnorWood.Cone

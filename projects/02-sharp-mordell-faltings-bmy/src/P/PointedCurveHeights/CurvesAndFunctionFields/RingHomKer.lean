import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace ringHomKer_15

theorem valuationIffIsLocalRing_2 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff (x⁻¹), map_inv₀]
  constructor
  · intro h
    refine ⟨?_, h.le, by rw [h, inv_one]⟩
    rintro rfl
    simp at h
  · rintro ⟨h0, h1, h2⟩
    have hpos : 0 < A.valuation x := by
      rw [pos_iff_ne_zero, Ne, map_eq_zero]
      exact h0
    exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem oneIdentity_86 {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (g h : V) (hgh : g.1 * h.1 = 1) : ρ g * ρ h = 1 := by
  rw [← map_mul]
  have : g * h = 1 := Subtype.ext hgh
  rw [this, map_one]

theorem existsValuationLeAntisymm {K L : Type} [Field K] [Field L] {V : ValuationSubring K} (ρ : V →+* L)
    (hkerImpl : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1) (g : V) (hg : ρ g ≠ 0) :
    ∃ h : g.1⁻¹ ∈ V, ρ ⟨g.1⁻¹, h⟩ = (ρ g)⁻¹ := by
  have h1 : V.valuation g.1 = 1 :=
    le_antisymm (V.valuation_le_one g) (not_lt.1 fun h => hg ((hkerImpl g).2 h))
  obtain ⟨h0, -, hinv⟩ := (valuationIffIsLocalRing_2 V g.1).1 h1
  refine ⟨hinv, ?_⟩
  exact eq_inv_of_mul_eq_one_right (oneIdentity_86 ρ g ⟨g.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0))

end ringHomKer_15

theorem ringHomKer_15 : ValuationSubringSurjectiveCondition := by
  intro K L _ _ V ρ Q hρ
  have hm : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
  have hkerImpl : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := by
    intro f
    rw [← V.valuation_lt_one_iff, ← hm, RingHom.mem_ker]
  refine ⟨hkerImpl, ?_⟩
  let S : Subring K := (Q.toSubring.comap ρ).map V.toSubring.subtype
  have hToSubringIff : ∀ x : K, x ∈ S ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨h, hq⟩
      exact ⟨⟨x, h⟩, hq, rfl⟩
  have key : ∀ g : V, g.1 ∈ S ∨ g.1⁻¹ ∈ S := by
    intro g
    by_cases hg : ρ g = 0
    · left
      exact (hToSubringIff g.1).2 ⟨g.2, by rw [hg]; exact Q.zero_mem⟩
    · obtain ⟨hinv, himgImpl⟩ := ringHomKer_15.existsValuationLeAntisymm ρ hkerImpl g hg
      rcases Q.mem_or_inv_mem (ρ g) with hq | hq
      · left
        exact (hToSubringIff g.1).2 ⟨g.2, hq⟩
      · right
        exact (hToSubringIff _).2 ⟨hinv, by rw [himgImpl]; exact hq⟩
  let W : ValuationSubring K := ValuationSubring.ofSubring S fun x => by
    rcases V.mem_or_inv_mem x with hx | hx
    · exact key ⟨x, hx⟩
    · rcases key ⟨x⁻¹, hx⟩ with h | h
      · exact Or.inr h
      · left
        simpa using h
  have hSubmoduleIdentity_19 : ∀ x : K, x ∈ W ↔ ∃ h : x ∈ V, ρ ⟨x, h⟩ ∈ Q := hToSubringIff
  refine ⟨W, fun x hx => ((hSubmoduleIdentity_19 x).1 hx).1, fun f => ⟨?_, ?_⟩⟩
  · rw [hSubmoduleIdentity_19]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨f.2, h⟩⟩
  · rw [ringHomKer_15.valuationIffIsLocalRing_2, ringHomKer_15.valuationIffIsLocalRing_2, hSubmoduleIdentity_19, hSubmoduleIdentity_19]
    constructor
    · rintro ⟨h0, ⟨_, hq⟩, ⟨hinv, hq'⟩⟩
      have hprodImpl := ringHomKer_15.oneIdentity_86 ρ f ⟨f.1⁻¹, hinv⟩ (mul_inv_cancel₀ h0)
      have hNeInProof : ρ f ≠ 0 := left_ne_zero_of_mul_eq_one hprodImpl
      refine ⟨hNeInProof, hq, ?_⟩
      rw [← eq_inv_of_mul_eq_one_right hprodImpl]
      exact hq'
    · rintro ⟨hNeInProof, hq, hq'⟩
      have h0 : f.1 ≠ 0 := by
        intro h
        apply hNeInProof
        have : f = 0 := Subtype.ext h
        rw [this, map_zero]
      obtain ⟨hinv, himgImpl⟩ := ringHomKer_15.existsValuationLeAntisymm ρ hkerImpl f hNeInProof
      exact ⟨h0, ⟨f.2, hq⟩, ⟨hinv, by rw [himgImpl]; exact hq'⟩⟩

end Arithmetic.SmoothCurve

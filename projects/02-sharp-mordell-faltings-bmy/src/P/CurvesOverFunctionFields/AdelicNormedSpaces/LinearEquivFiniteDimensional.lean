import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves

open IntermediateField Module
open scoped NNReal

namespace OfSupportFiniteCoeOfSupportFiniteTheory

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem unfoldEqInProof_14 {N : GenElimCondition L t} {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

def linearEquivFiniteDimensional (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : GenElimCondition L t) : GenElimCondition L t :=
  ⟨N.1.map (γ : Ω →ₐ[L⟮t⟯] Ω), by
    have := N.2
    exact LinearEquiv.finiteDimensional (N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv⟩

theorem iffIntermediateFieldMemMap {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : GenElimCondition L t} {a : Ω} :
    a ∈ (linearEquivFiniteDimensional γ N).1 ↔ ∃ x ∈ N.1, γ x = a := by
  simp [linearEquivFiniteDimensional, IntermediateField.mem_map]

theorem finrankIdentity_72 (γ : Ω ≃ₐ[L⟮t⟯] Ω) (N : GenElimCondition L t) :
    finrank L⟮t⟯ (linearEquivFiniteDimensional γ N).1 = finrank L⟮t⟯ N.1 :=
  ((N.1.equivMap (γ : Ω →ₐ[L⟮t⟯] Ω)).toLinearEquiv.finrank_eq).symm

theorem readConditionIff_2 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : GenElimCondition L t} {c c' b b' : FieldPointAbsoluteValueStrictData L t}
    (hc : c.MatrixAlgCondition γ b) (hc' : c'.MatrixAlgCondition γ b') :
    FieldPointAbsoluteValueStrictData.ReadCondition (linearEquivFiniteDimensional γ N) c c' ↔ FieldPointAbsoluteValueStrictData.ReadCondition N b b' := by
  constructor
  · intro h x hx
    rw [hc x, hc' x]
    exact h _ (iffIntermediateFieldMemMap.mpr ⟨x, hx, rfl⟩)
  · intro h a ha
    obtain ⟨x, hx, rfl⟩ := iffIntermediateFieldMemMap.mp ha
    rw [← hc x, ← hc' x]
    exact h x hx

theorem unfoldEqInProof_46 {γ : Ω ≃ₐ[L⟮t⟯] Ω} {N : GenElimCondition L t} {c b : FieldPointAbsoluteValueStrictData L t} (hc : c.MatrixAlgCondition γ b) :
    c.mvPolynomialIdentity (linearEquivFiniteDimensional γ N) = b.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    obtain ⟨x, hx, rfl⟩ := iffIntermediateFieldMemMap.mp hw
    exact ⟨hs, x, hx, by rw [hc x]; exact hl⟩
  · rintro ⟨hs, x, hx, hl⟩
    exact ⟨hs, γ x, iffIntermediateFieldMemMap.mpr ⟨x, hx, rfl⟩, by rw [← hc x]; exact hl⟩

theorem idealBound_2 {N : GenElimCondition L t} {π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1} (hπ : SurjectiveReadConditionCondition N π)
    (hpos : ∀ b : FieldPointAbsoluteValueStrictData L t, 0 < b.mvPolynomialIdentity N)
    (hfin : ∀ p : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p →
      ∃ s : Finset (FieldPointAbsoluteValueStrictData L t), ∀ b, p b ∨ ∃ b' ∈ s, FieldPointAbsoluteValueStrictData.ReadCondition N b b')
    {φ : FieldPointAbsoluteValueStrictData L t → ℝ} (hN : ∀ b b', FieldPointAbsoluteValueStrictData.ReadCondition N b b' → φ b = φ b')
    (h0 : CharZeroIsHomogeneousCondition fun b => φ b = 0) :
    ∃ Φ : PlaceImpl L N.1 →₀ ℝ, ∀ b, φ b = Φ (π b) * b.mvPolynomialIdentity N := by
  classical
  obtain ⟨hsurj, hValuationIff, -⟩ := hπ
  have hσ : ∀ P, π (Function.surjInv hsurj P) = P := Function.surjInv_eq hsurj
  obtain ⟨s, hs⟩ := hfin _ h0
  let f : PlaceImpl L N.1 → ℝ := fun P =>
    φ (Function.surjInv hsurj P) / (Function.surjInv hsurj P).mvPolynomialIdentity N
  have hf : (Function.support f).Finite := by
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    rcases hs (Function.surjInv hsurj P) with h | ⟨b', hb', hS⟩
    · exact (Function.mem_support.mp hP (by simp [f, h])).elim
    · rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨b', hb', ((hσ P).symm.trans ((hValuationIff _ _).mpr hS)).symm⟩
  refine ⟨Finsupp.ofSupportFinite f hf, fun b => ?_⟩
  have hS : FieldPointAbsoluteValueStrictData.ReadCondition N (Function.surjInv hsurj (π b)) b := (hValuationIff _ _).mp (hσ _)
  rw [Finsupp.ofSupportFinite_coe]
  simp only [f]
  rw [hN _ _ hS, unfoldEqInProof_14 hS, div_mul_cancel₀ _ (hpos b).ne']

end OfSupportFiniteCoeOfSupportFiniteTheory

theorem idealBoundHsurj : PlaceConditionCondition_11 := by
  intro _ _ hR hU lamInProof_85 _ onePointData _ hclosedInProof L Ω _ _ _ t hb γ φ ψ hφ hψ
  classical
  obtain ⟨⟨N, hN⟩, h0⟩ := hφ
  obtain ⟨-, π, hπ⟩ := hR L Ω t hb N
  obtain ⟨-, π', hπ'⟩ := hR L Ω t hb (OfSupportFiniteCoeOfSupportFiniteTheory.linearEquivFiniteDimensional γ N)
  obtain ⟨Φ, hΦ⟩ := OfSupportFiniteCoeOfSupportFiniteTheory.idealBound_2 hπ (fun b => (hU L Ω t hb N b).1) (onePointData L Ω t hb N) hN h0
  have hsurj := hπ.1
  have hValuationIff := hπ.2.1
  have hback : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ c : FieldPointAbsoluteValueStrictData L t, c.MatrixAlgCondition γ b := by
    intro b
    obtain ⟨c, hc⟩ := lamInProof_85 L Ω t hb γ.symm b
    exact ⟨c, fun a => by rw [hc (γ a), AlgEquiv.symm_apply_apply]⟩
  choose back hbkImpl using hback
  let τ : PlaceImpl L N.1 → PlaceImpl L (OfSupportFiniteCoeOfSupportFiniteTheory.linearEquivFiniteDimensional γ N).1 := fun P =>
    π' (back (Function.surjInv hsurj P))
  have hτ : ∀ c b, c.MatrixAlgCondition γ b → π' c = τ (π b) := by
    intro c b hc
    apply (hπ'.2.1 _ _).mpr
    rw [OfSupportFiniteCoeOfSupportFiniteTheory.readConditionIff_2 hc (hbkImpl _)]
    exact (hValuationIff _ _).mp (Function.surjInv_eq hsurj _).symm
  have hτi : Function.Injective τ := by
    intro P Q h
    have h' := (OfSupportFiniteCoeOfSupportFiniteTheory.readConditionIff_2 (N := N) (hbkImpl _) (hbkImpl _)).mp ((hπ'.2.1 _ _).mp h)
    calc P = π (Function.surjInv hsurj P) := (Function.surjInv_eq hsurj P).symm
      _ = π (Function.surjInv hsurj Q) := (hValuationIff _ _).mpr h'
      _ = Q := Function.surjInv_eq hsurj Q
  have hMapDomainIdentity : ψ = fun c => (Φ.mapDomain τ) (π' c) * c.mvPolynomialIdentity (OfSupportFiniteCoeOfSupportFiniteTheory.linearEquivFiniteDimensional γ N) := by
    funext c
    obtain ⟨b, hc⟩ := lamInProof_85 L Ω t hb γ c
    rw [hψ c b hc, hΦ b, hτ c b hc, Finsupp.mapDomain_apply_of_injective hτi, OfSupportFiniteCoeOfSupportFiniteTheory.unfoldEqInProof_46 hc]
  have hMulIdentity_379 : φ = fun b => Φ (π b) * b.mvPolynomialIdentity N := funext hΦ
  obtain ⟨hs1, hm1⟩ := hclosedInProof L Ω t hb _ π' hπ' (Φ.mapDomain τ)
  obtain ⟨-, hm2Impl⟩ := hclosedInProof L Ω t hb N π hπ Φ
  refine ⟨by rw [hMapDomainIdentity]; exact hs1, ?_⟩
  rw [hMapDomainIdentity, hm1, hMulIdentity_379, hm2Impl, OfSupportFiniteCoeOfSupportFiniteTheory.finrankIdentity_72,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end Arithmetic.FunctionFieldCurves

import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace genericPointGenericPoint
open KaehlerDifferential

variable {E K : Type} [Field E] [Field K] [Algebra E K]

def ValuationCondition (R : Subring K) (κ : K) (ϑ : Ω[K⁄E]) (g : K) : Prop :=
  ∃ e ∈ R, D E K g = (e * κ) • ϑ

theorem valuationCondition_4 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g h : K} (hg : g ∈ R) (hh : h ∈ R)
    (hg' : ValuationCondition R κ ϑ g) (hh' : ValuationCondition R κ ϑ h) : ValuationCondition R κ ϑ (g * h) := by
  obtain ⟨e₁, he₁, h₁⟩ := hg'
  obtain ⟨e₂, he₂, h₂⟩ := hh'
  refine ⟨g * e₂ + h * e₁, add_mem (mul_mem hg he₂) (mul_mem hh he₁), ?_⟩
  rw [Derivation.leibniz, h₁, h₂, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem valuationCondition_9 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {g : K} (hg : g⁻¹ ∈ R)
    (hg' : ValuationCondition R κ ϑ g) : ValuationCondition R κ ϑ g⁻¹ := by
  obtain ⟨e, he, h⟩ := hg'
  refine ⟨-(g⁻¹ ^ 2 * e), neg_mem (mul_mem (pow_mem hg 2) he), ?_⟩
  rw [Derivation.leibniz_inv, h, smul_smul]
  congr 1
  ring

theorem valuationCondition_72 {R : Subring K} {κ : K} {ϑ : Ω[K⁄E]} {S : Set K}
    (hR : (Algebra.adjoin E S : Set K) ⊆ R) (hS : ∀ s ∈ S, ValuationCondition R κ ϑ s) {g : K}
    (hg : g ∈ Algebra.adjoin E S) : ValuationCondition R κ ϑ g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e₁, he₁, h₁⟩ := hx
    obtain ⟨e₂, he₂, h₂⟩ := hy
    exact ⟨e₁ + e₂, add_mem he₁ he₂, by rw [map_add, h₁, h₂, ← add_smul, add_mul]⟩
  | mul x y hx' hy' hx hy => exact valuationCondition_4 (hR hx') (hR hy') hx hy

end genericPointGenericPoint

theorem genericPointGenericPoint : IntegralPointsCondition_2 := by
  intro hG hU hV hR hP hS hF hN Φ E _ _ φ ϑ hValuePos_4 z
  have hη : comapAlgebraMap φ.q = φ.i (genericPoint φ.C.X) := (hR φ.C.X Φ.X φ.i).1
  have hspImpl : comapAlgebraMap φ.q ⤳ φ.i z := hη ▸ (genericPoint_specializes z).map φ.i.continuous
  have hCoeToNNRealIdentity_2 : Φ.c (comapAlgebraMap φ.q) ≠ 0 := (hS Φ (comapAlgebraMap φ.q)).1
  have hunit : IsUnitAt (comapAlgebraMap φ.q) (Φ.c (φ.i z) / Φ.c (comapAlgebraMap φ.q)) := (hS Φ (φ.i z)).2.2.1 _ hspImpl
  obtain ⟨⟨v, hvImpl, hv0Impl⟩, -, -⟩ := hV Φ.X φ.C.field φ.q
  have valuationLtOne_18 : ∀ a b α β, Value φ.q a α → Value φ.q b β → Value φ.q (a * b) (α * β) := by
    intro a b α β ha hb
    obtain ⟨ha1Impl, rfl⟩ := (hvImpl _ _).1 ha
    obtain ⟨hb1, rfl⟩ := (hvImpl _ _).1 hb
    exact (hvImpl _ _).2 ⟨mul_mem ha1Impl hb1, by rw [← map_mul]; rfl⟩
  set κ := v ⟨_, hunit.2.1⟩ with hκ
  have hValueNonneg_22 : κ ≠ 0 := (hv0Impl _).2 hunit
  have hAlgebraMapEqZeroLtIff : Value φ.q (Φ.c (φ.i z) / Φ.c (comapAlgebraMap φ.q)) κ := (hvImpl _ _).2 ⟨_, rfl⟩
  have step : ∀ F e, Φ.SubgroupEquivBoxPminData (Φ.c (φ.i z)) F e → e ∈ SmoothCurve.localRing (φ.i z) → ∀ f',
      Value φ.q F f' → ∃ e' ∈ SmoothCurve.localRing z, (IsUnitAt z e' ↔ IsUnitAt (φ.i z) e) ∧
        KaehlerDifferential.D E φ.C.field f' = (e' * κ) • ϑ := by
    intro F e hslImpl he f' hf'
    obtain ⟨e', hPowEqBy_287, hObj_5, hObj_4, -⟩ := (hR φ.C.X Φ.X φ.i).2 z e he
    refine ⟨e', hObj_5, hObj_4, hValuePos_4.2 F (e * (Φ.c (φ.i z) / Φ.c (comapAlgebraMap φ.q))) f' (e' * κ) ?_ hf'
      (valuationLtOne_18 _ _ _ _ hPowEqBy_287 hAlgebraMapEqZeroLtIff)⟩
    unfold NodalFamily.SubgroupEquivBoxPminData at hslImpl ⊢
    rw [hslImpl]
    congr 1
    field_simp
  refine ⟨κ, hValueNonneg_22, hAlgebraMapEqZeroLtIff, ?_, ?_⟩
  · intro f hf
    obtain ⟨χ, hScale_3⟩ := Φ.exists_etaleChart (φ.i z)
    have hMemOpenIdentity : comapAlgebraMap φ.q ∈ χ.U := hspImpl.mem_open χ.U.isOpen hScale_3
    obtain ⟨t, ρ, hres⟩ := ((hF Φ E φ) χ.tocardCharZero).1 hMemOpenIdentity
    obtain ⟨-, hW, hadj, -⟩ := ((hF Φ E φ) χ.tocardCharZero).2 t ρ hres
    have hgW : genericPoint φ.C.X ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := by
      show φ.i (genericPoint φ.C.X) ∈ χ.U
      rw [← hη]
      exact hMemOpenIdentity
    have hzWImpl : z ∈ (TopologicalSpace.Opens.map φ.i.base).obj χ.U := hScale_3
    have midInProof_2 := hG.sections' E φ.C.X φ.C.hom ((TopologicalSpace.Opens.map φ.i.base).obj χ.U) hgW
    have hsub : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) ⊆ SmoothCurve.localRing z := by
      intro g hg
      rw [hadj] at hg
      exact (midInProof_2.2.1 g).1 hg z hzWImpl
    have hgen : ∀ s ∈ Set.range ρ, genericPointGenericPoint.ValuationCondition (SmoothCurve.localRing z) κ ϑ s := by
      rintro _ ⟨a, rfl⟩
      have hMvPolynomialEqZero_3 := ((hU Φ.X).2.2 χ.U χ.mem a (φ.i z) hScale_3).1
      obtain ⟨e, he, hslImpl⟩ := (hS Φ (φ.i z)).2.2.2 _ hMvPolynomialEqZero_3
      obtain ⟨e', heImpl, -, hD⟩ := step _ e hslImpl he (ρ a) (hres.2.2 a)
      exact ⟨e', heImpl, hD⟩
    obtain ⟨s, hsWImpl, hs0, hLeSupRightIdentity, hObj_3⟩ := (midInProof_2.2.2 hW).1 z hzWImpl f hf
    rw [← hadj] at hsWImpl hObj_3
    have hgs := genericPointGenericPoint.valuationCondition_72 hsub hgen hsWImpl
    have hValuationConditionIdentity_11 := genericPointGenericPoint.valuationCondition_72 hsub hgen hObj_3
    have hfe : f = s * f * s⁻¹ := by field_simp
    rw [hfe]
    exact genericPointGenericPoint.valuationCondition_4 (hsub hObj_3) hLeSupRightIdentity hValuationConditionIdentity_11 (genericPointGenericPoint.valuationCondition_9 hLeSupRightIdentity hgs)
  · obtain ⟨F, hF', e, hslImpl, heuImpl⟩ := (hN Φ E φ).1 z
    obtain ⟨f', hHFInProof_7, hHFInProof_12, -, -⟩ := (hR φ.C.X Φ.X φ.i).2 z F hF'
    obtain ⟨e', -, hObj_4, hD⟩ := step F e hslImpl heuImpl.2.1 f' hHFInProof_7
    exact ⟨f', hHFInProof_12, e', hObj_4.2 heuImpl, hD⟩

end Arithmetic.SmoothCurve.NodalFamilyLemmas

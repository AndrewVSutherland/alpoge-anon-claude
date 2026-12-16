import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] {t : Ω}

private def toRingEquivComm (C : MvPolynomialDenCondition L F t) (γ : Ω ≃ₐ[C.N.1] Ω) : CommAlgebraMapNeTopData Ω F F where
  σ := C.ρ γ
  τ := γ.toRingEquiv
  comm c := C.heightConjectureIffRoot γ c

private theorem injectiveIdentityFix (hC : CardInjectiveSupportMonomialPrimes) (hD : FramePlaceCondition) (C : MvPolynomialDenCondition L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (y : PlaceImpl Ω F) (hy : y.oneLeFinrank 0 C.X.x) (hK : C.X.K y ≠ 0) :
    let y' := y.injectiveIdentity_2 (toRingEquivComm C γ)
    y'.oneLeFinrank 0 C.X.x ∧ C.X.K y' ≠ 0 ∧ y'.val C.X.x = γ (y.val C.X.x) := by
  intro y'
  have hT := hC.ratFunc_12 Ω F F (toRingEquivComm C γ) y
  have hσ : ∀ f, (toRingEquivComm C γ).σ f = C.ρ γ f := fun _ => rfl
  have hτ : ∀ c, (toRingEquivComm C γ).τ c = γ c := fun _ => rfl
  have hfix := C.fix γ
  obtain ⟨hx, -, hIsIntegralIdentity_5⟩ := hD Ω F C.X y
  obtain ⟨-, -, hHKInProof_3⟩ := hD Ω F C.X y'
  have hx0 : C.X.x ≠ 0 := by simpa using hx 0
  refine ⟨?_, ?_, ?_⟩
  · right
    have h1 := (hT C.X.x).1
    rw [hσ, hfix] at h1
    rw [show y' = y.injectiveIdentity_2 (toRingEquivComm C γ) from rfl, h1]
    exact (y.valuationIdentityIff hx0).1 hy
  · set v := y.val C.X.x
    have he : y.oneLeFinrank 1 (C.X.x - algebraMap Ω F v) := y.algebraMapInProof_8 hC.ratFunc_2 hy
    have hNeInProof : C.X.x - algebraMap Ω F v ≠ 0 := sub_ne_zero.mpr (hx v)
    have hordImpl : 1 ≤ y.valuationIdentity (C.X.x - algebraMap Ω F v) := (y.valuationIdentityIff hNeInProof).1 he
    have hform : ∀ c : Ω, C.X.x - algebraMap Ω F c = (1 : Ω) • C.X.x + algebraMap Ω F (-c) := by
      intro c; rw [one_smul, map_neg, sub_eq_add_neg]
    have h0 : y.valuationIdentity ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) ≠ 0 := by
      rw [← hform]; omega
    have homogeneousComponentMemMove : C.ρ γ ((1 : Ω) • C.X.x + algebraMap Ω F (-v)) =
        (1 : Ω) • C.X.x + algebraMap Ω F (-γ v) := by
      simp only [one_smul]
      rw [map_add, hfix, C.heightConjectureIffRoot, map_neg]
    have h2 := (hT ((1 : Ω) • C.X.x + algebraMap Ω F (-v))).1
    rw [hσ, homogeneousComponentMemMove] at h2
    have h3 : y'.valuationIdentity ((1 : Ω) • C.X.x + algebraMap Ω F (-γ v)) ≠ 0 := by
      rw [show y' = y.injectiveIdentity_2 (toRingEquivComm C γ) from rfl, h2]; exact h0
    rw [hHKInProof_3 1 (-γ v) one_ne_zero h3, show y' = y.injectiveIdentity_2 (toRingEquivComm C γ) from rfl, h2,
      ← hIsIntegralIdentity_5 1 (-v) one_ne_zero h0]
    exact hK
  · have h1 := (hT C.X.x).2
    rw [hσ, hfix, hτ] at h1
    exact h1

theorem supportFilter_5 : ArithmeticCondition_224 := by
  intro hC hD L Ω F _ _ _ _ _ _ t _ C
  let B₀ : Finset Ω := ((C.X.K).support.filter fun y => y.oneLeFinrank 0 C.X.x).image fun y => y.val C.X.x
  refine ⟨insert 0 (insert 1 B₀), ⟨(0, 1), by simp [Finset.mem_offDiag]⟩, ?_, ?_⟩
  · intro y hy hK
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK, hy⟩, rfl⟩
  · intro γ a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hIsIntegralIdentity, hy0⟩ := Finset.mem_filter.mp hy
    obtain ⟨h0Impl, hK', hv'⟩ := injectiveIdentityFix hC hD C γ y hy0 (Finsupp.mem_support_iff.mp hIsIntegralIdentity)
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    rw [← hv']
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hK', h0Impl⟩, rfl⟩

end Arithmetic.FunctionFieldCurves.NodalReduction

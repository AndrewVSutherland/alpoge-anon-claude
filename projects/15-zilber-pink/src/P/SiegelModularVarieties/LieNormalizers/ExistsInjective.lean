import Mathlib
import P.SiegelModularVarieties.LieNormalizers.TU

set_option autoImplicit false

namespace OptimalSubvarieties.K

open Topology Filter

theorem existsInjective : OptimalSubvarieties.ElimPushCondition := by
  intro κ _ D 𝓕 hIsOpenEqIsOpenBall hDrestrict h𝓕 hA
  classical
  let W : ((κ → ℂ) → ℂ) → Set (κ → ℂ) := fun f =>
    if ∀ w ∈ D, f w = 0 then Set.univ else (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ
  have isOpenInProof_31 : ∀ f ∈ 𝓕, IsOpen (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact isOpen_univ
    · simp only [W, if_neg h]
      exact ((hA f hf).continuousOn.isOpen_inter_preimage hIsOpenEqIsOpenBall isOpen_compl_singleton).union
        isClosed_closure.isOpen_compl
  have hWEqPolynomial : ∀ f ∈ 𝓕, Dense (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact dense_univ
    · simp only [W, if_neg h]
      rw [dense_iff_inter_open]
      intro V hVo hVneImpl
      by_cases hV : (V ∩ (closure D)ᶜ).Nonempty
      · obtain ⟨v, hv1, hv2Impl⟩ := hV
        exact ⟨v, hv1, Or.inr hv2Impl⟩
      · obtain ⟨v, hvImpl⟩ := hVneImpl
        have hvc : v ∈ closure D := by
          by_contra hc
          exact hV ⟨v, hvImpl, hc⟩
        obtain ⟨z, hzV, hzDImpl⟩ := (mem_closure_iff.mp hvc) V hVo hvImpl
        by_contra hno
        have hValuationEqNotLt : ∀ x ∈ V, x ∉ (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ := fun x hx hx' => hno ⟨x, hx, hx'⟩
        have hzeroImpl : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(hVo.inter hIsOpenEqIsOpenBall).mem_nhds ⟨hzV, hzDImpl⟩] with w hw
          by_contra hfw
          exact hValuationEqNotLt w hw.1 (Or.inl ⟨hw.2, hfw⟩)
        exact h fun w hw => (hA f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hDrestrict.isPreconnected hzDImpl hzeroImpl hw
  have hS : (W '' 𝓕).Countable := h𝓕.image _
  have hden := dense_sInter_of_isOpen (S := W '' 𝓕) (by rintro _ ⟨f, hf, rfl⟩; exact isOpenInProof_31 f hf) hS
    (by rintro _ ⟨f, hf, rfl⟩; exact hWEqPolynomial f hf)
  obtain ⟨w, hDerivativeEqPos, hwS⟩ := hden.inter_open_nonempty D hIsOpenEqIsOpenBall hDrestrict.nonempty
  refine ⟨w, hDerivativeEqPos, fun f hf hfw w' hw' => ?_⟩
  have hWBound : w ∈ W f := Set.mem_sInter.mp hwS _ ⟨f, hf, rfl⟩
  by_contra hNeInProof
  have h : ¬ ∀ w ∈ D, f w = 0 := fun h => hNeInProof (h w' hw')
  simp only [W, if_neg h] at hWBound
  rcases hWBound with ⟨_, hfne⟩ | hc
  · exact hfne hfw
  · exact hc (subset_closure hDerivativeEqPos)

end OptimalSubvarieties.K

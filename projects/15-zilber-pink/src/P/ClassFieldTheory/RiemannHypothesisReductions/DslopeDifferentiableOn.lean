import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.DslopeIdentity
import P.ClassFieldTheory.RiemannHypothesisReductions.MvPolynomialIff
import P.ClassFieldTheory.RiemannHypothesisReductions.IsOpenIsOpenLtEq
import P.ClassFieldTheory.RiemannHypothesisReductions.HasZeroFreeRegularizedZetaContinuation

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem dslopeDifferentiableOn (hFE : NumberFieldDifferentiableCondition_2) (h : ZeroFreeHalfPlane.AllRegularizedZetaZeroFreeRightOfHalf) : NumberFieldDifferentiableCondition_3 := by
  intro K _ _
  obtain ⟨W, hWEqPolynomial, hWeq, hWne⟩ := h K
  have hZIdentity := differentiableDslope hFE K
  have hA : ∀ w : ℂ, 1 / 2 < w.re → dslopeInProof hFE K w ≠ 0 := by
    intro w hw
    have hEqImpl : dslopeInProof hFE K w = W w :=
      isOpenIsOpenLtEq_2 (σ := 1 / 2) hZIdentity.differentiableOn hWEqPolynomial
        (fun s hs => by rw [dslopeEqDedekindZeta hFE K hs, hWeq s hs]) hw
    rw [hEqImpl]
    exact hWne w hw
  have hB : ∀ w : ℂ, 0 < w.re → (dslopeInProof hFE K w = 0 ↔ InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K w = 0) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [dslopeIdentity hFE K hw0, div_eq_zero_iff, ← mvPolynomialIff_17 hFE K hw]
    exact ⟨fun h' => h'.resolve_right hw0, fun h' => Or.inl h'⟩
  refine ⟨dslopeInProof hFE K, hZIdentity, fun s hs => dslopeEqDedekindZeta hFE K hs, ?_⟩
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K s = 0 := (hB s hs).1 hz
    have hxiImpl : InfinitePlaceIsDedekindDomainTheory.mvPolynomialInProof_38 hFE K (1 - s) = 0 := by
      rw [InfinitePlaceIsDedekindDomainTheory.mvPolynomialIdentity_98]
      exact hxi
    have hreImpl : (1 - s).re = 1 - s.re := by simp [Complex.sub_re, Complex.one_re]
    have h1 : 1 / 2 < (1 - s).re := by rw [hreImpl]; linarith
    have h2 : 0 < (1 - s).re := by linarith
    exact hA (1 - s) h1 ((hB (1 - s) h2).2 hxiImpl)
  · exact heq
  · exact absurd hz (hA s hgt)

end SchemeSettingImpl

end DeductionImpl

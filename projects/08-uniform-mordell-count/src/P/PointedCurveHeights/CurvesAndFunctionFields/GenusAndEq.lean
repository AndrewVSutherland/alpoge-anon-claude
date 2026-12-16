import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace ArithmeticSmoothCurveCondition_6
open NumberField IsDedekindDomain

theorem finitePlaceEqImage {F : Type} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    (S : Finset (FinitePlace F)) :
    primeSum (S : Set (FinitePlace F)) =
      ∑ l ∈ S.image FinitePlace.maximalIdeal, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [primeSum, finsum_mem_coe_finset, Finset.sum_image]
  intro a _ b _ h
  exact FinitePlace.maximalIdeal_injective h

theorem imageEqLog {F : Type} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))] [DecidableEq (FinitePlace F)]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeSum ((S.image FinitePlace.mk : Finset (FinitePlace F)) : Set (FinitePlace F)) =
      ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := by
  rw [finitePlaceEqImage, Finset.image_image]
  have h : (FinitePlace.maximalIdeal ∘ FinitePlace.mk : HeightOneSpectrum (𝓞 F) → _) = id :=
    funext FinitePlace.maximalIdeal_mk
  rw [h, Finset.image_id]

theorem andEq (hF : PerfectFieldIsFunctionFieldCondition) {k K : Type} [Field k] [PerfectField k] [Field K]
    [Algebra k K] {g g' : ℕ} (h : AlgebraMapRangeCondition k K g) (h' : AlgebraMapRangeCondition k K g') : g = g' :=
  (((hF k K).1 g).1 h).2.symm.trans (((hF k K).1 g').1 h').2

end ArithmeticSmoothCurveCondition_6

theorem genusAndEq : MatrixConditionCMFieldProperties := by
  classical
  intro hFG hTr hW cardCondition_61 hCE hDe hPR g r ε B
  constructor
  · intro hI F E K _ _ _ _ _ _ _ j S hr hK ht hred m hm
    obtain ⟨C, ⟨e⟩⟩ := hCE F K (((hFG F K).1 g).1 hK).1
    have hExpSymNonneg : C.genus = g :=
      ArithmeticSmoothCurveCondition_6.andEq hFG (hW F C).2.2.1 ((hTr F C.field K e g).1 hK)
    obtain ⟨t, ht⟩ := ht
    obtain ⟨x, hx⟩ :=
      (cardCondition_61 F C).2.1 (j.comp (e : C.field →ₐ[F] K)) ⟨e.symm t, by simpa using ht⟩
    have hgood : C.PrimeIsDedekindDomainCondition (S.image NumberField.FinitePlace.maximalIdeal) := by
      intro l hl
      have hw : NumberField.FinitePlace.mk l ∉ S := fun h =>
        hl (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.maximalIdeal_mk l⟩)
      have hr' := (hTr F C.field K e g).2.1 _ (hred _ hw)
      rw [← hExpSymNonneg] at hr'
      exact (hDe F C (NumberField.FinitePlace.mk l) _ (hPR F l)).2 hr'
    have h := hI F E C x (j.comp (e : C.field →ₐ[F] K)) _ hr hExpSymNonneg hx hgood m hm
    rwa [(hTr F C.field K e g).2.2 j, ← ArithmeticSmoothCurveCondition_6.finitePlaceEqImage] at h
  · intro hP F E _ _ _ _ _ C x j S hr hg hx hgood m hm
    have hW' := (hW F C).2.2.1
    rw [hg] at hW'
    have h := hP F E C.field j (S.image NumberField.FinitePlace.mk) hr hW' hx.1 ?_ m hm
    · rwa [ArithmeticSmoothCurveCondition_6.imageEqLog] at h
    · intro w hw
      have hl : w.maximalIdeal ∉ S := fun h =>
        hw (Finset.mem_image.2 ⟨_, h, NumberField.FinitePlace.mk_maximalIdeal w⟩)
      have hr' := (hDe F C (NumberField.FinitePlace.mk w.maximalIdeal) _ (hPR F _)).1 (hgood _ hl)
      rwa [NumberField.FinitePlace.mk_maximalIdeal, hg] at hr'

end Arithmetic.SmoothCurve

import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.IntegralClosures.ExistsEtaleChart
import P.FunctionFieldValuations.LaurentExpansions.SmoothSmoothBijContDiffOnData

namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing AevalAevalCImageSubsetNonunitsTheory AevalAevalCTranscendentalIffTheory
open scoped Classical
namespace NegPartEqZeroDeriveTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}
  {d : Derivation K L L} {C : Dv K L} {f η specCommRingCat_9 : L}
  [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : GenerateGenerateContractData) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem placeIdentity_3 (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) (ν : ValuationSubringTranscendentalPair W f Q) (hν : ν.MatrixCondition_4) (ht : ν.ContinuousOnClosedBallCondition) :
    ∃ f' η, isReducedCompleteOrthogonal W f' = isReducedCompleteOrthogonal W f ∧ SmoothSmoothBijContDiffOnData W Q d C f' η := by
  obtain ⟨-, ⟨c, hD, hc⟩, -⟩ := h.valuationConditionIff K L W hW f m Q ν ht d C hd hC
  obtain ⟨c', -, hD', hc'⟩ := (h.sections K L W hW f ν.tr).2.2 c c 7
  have deg : ∀ V ∈ isReducedCompleteOrthogonal W f, (c'.E V).degree = 8 * (2 * V.g - 2 + ν.formallySmoothIsLocalRing V) := fun V hf => by
    rw [hc', map_add, map_zsmul, smul_eq_mul, hc V hf]; ring
  obtain ⟨η, f', ν', div, e, e₁, e₂, t, hV⟩ := h.adjoinIdentity K L W hW f m Q ν c' fun V hf => by
    have := hν V hf
    have : 0 ≤ V.g := Int.natCast_nonneg _
    rw [deg V hf]; omega
  obtain ⟨V₀, locInl⟩ := (h.closure K L W hW f ν.tr).2.1
  have hValuePos_3 : η ≠ 0 := fun z => by simpa [z] using (hV V₀ locInl).1
  have d0 := evalNeZero_4 hd ν.tr
  refine ⟨f', η * η * d f ^ 16, e, ⟨ν', t, fun V hf => ?_⟩, by simp [hValuePos_3, d0], ?_, fun V hf => ?_⟩
  · rw [e] at hf
    have := hν V hf
    have : ν.rangeBound V ≤ ν.formallySmoothIsLocalRing V := le_add_of_nonneg_right (Int.natCast_nonneg _)
    rw [(hV V hf).2, deg V hf, (rangeBoundIdentity_7 e₁ e₂ V).1]; omega
  · rw [← div, hD', hD, mulEqEval (mul_ne_zero hValuePos_3 hValuePos_3) (pow_ne_zero _ d0), mulEqEval hValuePos_3 hValuePos_3, ← zpow_natCast, powIdentity_28]
    module
  · rw [mul_div_assoc, ← div_pow, map_mul, map_mul, map_pow, valuationEqOne_76 h hW hd V (e ▸ hf :) hf, (hV V (e ▸ hf)).1]
    simp

theorem powMembership_59 (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) (H : SmoothSmoothBijContDiffOnData W Q d C f specCommRingCat_9) (hη : η ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (Q j))))
    (hV : ∀ V ∈ isReducedCompleteOrthogonal W f, ∀ t, MatrixAlgCondition K V.V t → η / d t ^ 16 ∈ V.V) (V : OrderEmbOfFinCondition L W) (hf : f ∈ V.V) {t : L}
    (ht : MatrixAlgCondition K V.V t) : η / d t ^ 16 ∈ V.V := by
  by_cases c : MatrixAlgCondition K V.V f
  · exact hV V c t ht
  obtain ⟨ν, powDvdIdeal, -⟩ := H.powDvdIdeal
  have ord : ∀ P : valuationSubringInProof K L, P.1 f ≤ 1 → P.valuationIdentity specCommRingCat_9 = -(16 • (C + ∑ j, mvPolynomialEqAeval (Q j))) P := fun P hP => by
    have := DFunLike.congr_fun H.div P
    rw [Finsupp.add_apply, valuationIdentityIdentity_3, Finsupp.smul_apply 2, show (natDegreeBound K f)⁻ P = (natDegreeBound K f P)⁻ from rfl, valuationIdentityIdentity_3,
      negPart_eq_zero.2 ((P.vAddIffValuation f).2 hP), smul_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  obtain ⟨c, -, ⟨-, -, le⟩, g, u0, hu, -⟩ :=
    (h.valuationConditionIff K L W hW f m Q ν powDvdIdeal d C hd hC).2.2 16 specCommRingCat_9 ⟨H.unit, ord⟩ V.V V.above c hf
  obtain ⟨-, -, -, c0, c1, -⟩ := h.closure K L W hW f ν.tr
  have d0 := pow_ne_zero 16 (evalNeZero_4 hd ν.tr)
  have q : η / specCommRingCat_9 ∈ V.V := subringLeToSubring V.above hf ((c1 _).2 ⟨(c0 _).2 fun P hP => by
    rw [map_div₀, P.subtypeIdentity H.ne, ord P hP, neg_neg, div_le_one₀ WithZero.exp_pos]
    exact hη P, fun V' hV' => by
    rw [← div_div_div_cancel_right₀ d0, ← V'.V.valuation_le_one_iff, map_div₀, H.unit V' hV', div_one,
      V'.V.valuation_le_one_iff]
    exact hV V' hV' f hV'⟩)
  have := logMemIco g (h.univErase_3 K L m Q _ c g).2.1 (U := V.V) (fun _ a => le a) (h.derive K L W hW d hd V t ht).2.1
  have := mul_mem (mul_mem q (show _ ∈ V.V from le hu)) (pow_mem this 16)
  obtain ⟨u1, primrecGtUnpair⟩ := div_ne_zero_iff.1 u0
  rwa [div_pow, div_mul_div_cancel₀ u1, div_mul_div_cancel₀ primrecGtUnpair] at this

end NegPartEqZeroDeriveTheory
open NegPartEqZeroDeriveTheory

theorem szpiro (h : ValuationSubringData_6) : LaurentExpansions.ForAllDataInProof := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht hs d C hd hC η hη hV V t hm
  have g : GenerateGenerateContractData := h.toGenerateGenerateContractData
  obtain ⟨φ, specCommRingCat_9, e, H⟩ := placeIdentity_3 g hW hd hC ν hs ht
  have hV' : ∀ V ∈ isReducedCompleteOrthogonal W φ, ∀ t, MatrixAlgCondition K V.V t → η / d t ^ 16 ∈ V.V := fun V a t b => by
    rw [e] at a
    have := mul_mem (hV V a) (pow_mem ((V.V.valuation_le_one_iff _).1 (valuationEqOne_76 g hW hd V a b).le) 16)
    rwa [div_pow, div_mul_div_cancel₀ (pow_ne_zero 16 (evalNeZero_4 hd ν.tr))] at this
  rcases V.V.mem_or_inv_mem φ with c | c
  · exact powMembership_59 g hW hd hC H hη hV' V c hm
  · obtain ⟨ν', -⟩ := H.powDvdIdeal
    exact powMembership_59 g hW hd hC (H.fderivIdentity g hW hd hC) hη ((g.closure K L W hW φ ν'.tr).2.2.1 ▸ hV') V c hm

end Arithmetic.FunctionFieldValuations.LaurentExpansions

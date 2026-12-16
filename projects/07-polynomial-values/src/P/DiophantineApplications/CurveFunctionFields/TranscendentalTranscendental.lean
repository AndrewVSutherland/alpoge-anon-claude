module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition3
public import P.DiophantineApplications.CurveFunctionFields.MvPolynomialAeval
public import P.DiophantineApplications.CurveFunctionFields.HderivTranscendental
public import P.DiophantineApplications.CurveFunctionFields.ValuationSubringValuation

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
namespace ArithmeticCondition_575

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem transcendentalInProof_61 (hK : Corollaries.Curves.IsCurveFunctionField k K) {D : Derivation k K K} {t : K}
    (ht : D t = 1) : Transcendental k t := by
  intro halg
  obtain ⟨c, hc⟩ := hK.2 t halg
  rw [← hc, Derivation.map_algebraMap] at ht
  exact zero_ne_one ht

theorem mvPolynomialIdentity_622 [CharZero k] (hK : IntermediateFieldTrdegClosedTrdeg k K) {w : K} (hw : Transcendental k w)
    (D : Derivation k K K) (u : K) : D u = mvPolynomialInProof_99 k K w u * D w := by
  have := ArithmeticCondition_132.finiteDimensionalIntermediateField_6 hK w hw
  obtain ⟨hNeInProof, -⟩ := CharZeroValuationSubringCondition_15.kaehlerDifferentialDistinct hw
  have h := congrArg D.liftKaehlerDifferential (CharZeroValuationSubringCondition_15.kaehlerDifferentialEqMvPolynomial hw hNeInProof u)
  simpa [Derivation.liftKaehlerDifferential_comp_D] using h

theorem addMemV {V : ValuationSubring K} {x : K} (hx : V.valuation x < 1) : (1 + x)⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, map_inv₀, Valuation.map_one_add_of_lt _ hx, inv_one]

end ArithmeticCondition_575

open ArithmeticCondition_575 in
theorem transcendentalTranscendental : ArithmeticCondition_575 := by
  intro hU valuationSubringInProof_116 indepInProof_39 hCF k K _ _ _ _ hK D t hDt A _ s hs V hV
  have hCK := hCF k K hK
  have ht : Transcendental k t := transcendentalInProof_61 hK hDt
  have hfin := ArithmeticCondition_132.finiteDimensionalIntermediateField_6 hCK t ht
  by_cases hx : ∃ x : K, x ∉ V
  · obtain ⟨π, hπ⟩ := hU k K t ht hfin V hV hx
    have hValuationBound_3 := CharZeroTranscendentalCondition_4.transcendentalInProof_8 hV hπ
    have integerInProof_25 : D π ≠ 0 := by
      intro h0
      have h := mvPolynomialIdentity_622 hCK hValuationBound_3 D t
      rw [h0, mul_zero, hDt] at h
      exact one_ne_zero h
    have hu : D (1 + π) = D π := by simp
    have hlt : V.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, V.one_mem, (mul_one π).symm⟩
    have hcVImpl : ∀ a, s a / D π ∈ V := by
      intro a
      have hreg : SubmoduleSpanCondition_27 k K V (s a • KaehlerDifferential.D k K t) :=
        (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hs a) V) hV
      have h := (indepInProof_39 valuationSubringInProof_116 k K t ht hfin V π hV hπ (s a)).1 hreg
      rwa [mvPolynomialIdentity_622 hCK ht D π, hDt, mul_one]
    obtain ⟨c, hcVImpl, hscImpl⟩ : ∃ c : A → K, (∀ a, c a ∈ V) ∧ ∀ a, s a = c a * D π :=
      ⟨fun a => s a / D π, hcVImpl, fun a => (div_mul_cancel₀ _ integerInProof_25).symm⟩
    refine ⟨1 + π, V.add_mem _ _ V.one_mem hπ.1, addMemV hlt, hu ▸ integerInProof_25, fun a => ?_, ?_⟩
    · rw [hu, hscImpl a, mul_div_cancel_right₀ _ integerInProof_25]
      exact hcVImpl a
    · intro a b
      have he : ∀ a, mvPolynomialInProof_99 k K π (c a) ∈ V := fun a => valuationSubringInProof_116 k K t ht hfin V π hV hπ (c a) (hcVImpl a)
      have hW : s a * D (s b) - s b * D (s a) =
          D π ^ 3 * (c a * mvPolynomialInProof_99 k K π (c b) - c b * mvPolynomialInProof_99 k K π (c a)) := by
        simp only [hscImpl, Derivation.leibniz, smul_eq_mul, mvPolynomialIdentity_622 hCK hValuationBound_3 D (c a),
          mvPolynomialIdentity_622 hCK hValuationBound_3 D (c b)]
        ring
      rw [hu, hW, mul_div_cancel_left₀ _ (pow_ne_zero 3 integerInProof_25)]
      exact V.sub_mem (V.mul_mem _ _ (hcVImpl a) (he b)) (V.mul_mem _ _ (hcVImpl b) (he a))
  · push Not at hx
    exact ⟨t, hx t, hx _, by rw [hDt]; exact one_ne_zero, fun _ => hx _, fun _ _ => hx _⟩

end Arithmetic.CurveFunctionFields

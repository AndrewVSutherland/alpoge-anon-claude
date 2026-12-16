module
public import P.DiophantineApplications.PowerSeriesAtPoints.Base

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Polynomial IntermediateField

namespace ArithmeticCondition_22

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem transcendentalInProof_13 (hPolynomialMembership : IsCurveFunctionField k K) {s₁ s₂ : K}
    (hli : LinearIndependent k ![s₁, s₂]) : Transcendental k (s₂ / s₁) := by
  intro halg
  obtain ⟨c, hc⟩ := hPolynomialMembership.2 _ halg
  have hs₁ : s₁ ≠ 0 := hli.ne_zero 0
  have h := (LinearIndependent.pair_iff.mp hli) c (-1) (by
    rw [Algebra.smul_def, hc, div_mul_cancel₀ _ hs₁, neg_one_smul, add_neg_cancel])
  exact one_ne_zero (neg_eq_zero.mp h.2)

theorem evalEqDerivative (hsmooth : CharZeroTranscendentalCondition_2) (hspanImpl : CharZeroLinearIndependentCondition) (hPolynomialMembership : IsCurveFunctionField k K)
    (hg : 2 ≤ functionFieldGenus k K) : ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ RelIndexCondition k t s ∧ RelIndexCondition k t (t * s) := by
  obtain ⟨t₀, ht₀, -⟩ := hPolynomialMembership.1
  obtain ⟨𝓑, hcoverHstep_2, memUnivPi⟩ := hsmooth k K hPolynomialMembership t₀ ht₀
  obtain ⟨hli, -, -, hcard, hBijectiveEqBy_2⟩ := hspanImpl k K 𝓑
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by rw [← hcard memUnivPi]; omega)
  have pairInProof_27 : LinearIndependent k ![𝓑.s a, 𝓑.s b] := by
    have := hli.comp ![a, b] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    convert this using 1
    ext i; fin_cases i <;> rfl
  have hs₁ : 𝓑.s a ≠ 0 := pairInProof_27.ne_zero 0
  set t := 𝓑.s b / 𝓑.s a with ht
  have htrImpl : Transcendental k t := transcendentalInProof_13 hPolynomialMembership pairInProof_27
  obtain ⟨𝓒, hHsmooth_7, hHsmooth_4⟩ := hsmooth k K hPolynomialMembership t htrImpl
  obtain ⟨-, -, -, -, hbij⟩ := hspanImpl k K 𝓒
  obtain ⟨s, hs⟩ := hbij.2 (𝓑.s a • KaehlerDifferential.D k K t₀)
  simp only [hHsmooth_7] at hs
  refine ⟨t, s, htrImpl, ?_, ?_, ?_⟩
  · rintro rfl
    refine hs₁ (hBijectiveEqBy_2.1 ?_)
    simp only [hcoverHstep_2, ← hs, zero_smul]
  · unfold RelIndexCondition; rw [hs, ← hcoverHstep_2]; exact memUnivPi a
  · unfold RelIndexCondition
    rw [mul_smul, hs, smul_smul, ht, div_mul_cancel₀ _ hs₁, ← hcoverHstep_2]
    exact memUnivPi b

end ArithmeticCondition_22

open ArithmeticCondition_22 in
theorem finiteGenerator : ArithmeticCondition_22 := by
  intro hsmooth hspanImpl n hsmoothHspan_2 k K _ _ _ _ hPolynomialMembership hg
  obtain ⟨t, s, htrImpl, hs, hreg, hIdealEqBy_3⟩ := evalEqDerivative hsmooth hspanImpl hPolynomialMembership hg
  obtain ⟨𝓑, hcoverHstep_2, memUnivPi⟩ := hsmooth k K hPolynomialMembership t htrImpl
  obtain ⟨hli, -, -, hcard, -⟩ := hspanImpl k K 𝓑
  let e : Fin (functionFieldGenus k K) ≃ 𝓑.CardCarrier := (Fintype.equivFinOfCardEq (hcard memUnivPi).symm).symm
  obtain ⟨_, G, -, hBaseChangeIdentity_3, hdegImpl, -⟩ := hsmoothHspan_2 k K hPolynomialMembership t s htrImpl hs hreg hIdealEqBy_3 (𝓑.s ∘ e)
    (hli.comp e e.injective) (fun a => hcoverHstep_2 ▸ memUnivPi (e a))
  exact ⟨G, t, _, hBaseChangeIdentity_3, hdegImpl⟩

end Corollaries.Curves

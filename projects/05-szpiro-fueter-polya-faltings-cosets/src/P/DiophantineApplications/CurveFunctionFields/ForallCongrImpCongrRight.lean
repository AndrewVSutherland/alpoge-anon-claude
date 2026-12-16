module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition
public import P.DiophantineApplications.CurveFunctionFields.Basis
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
open Polynomial IntermediateField

namespace ArithmeticCondition_539

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuationIff_36 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (hvImpl : O.valuation x < 1) : x⁻¹ ∉ O := by
  intro h
  have h1 : 1 < O.valuation x⁻¹ := (Valuation.one_lt_val_iff _ (inv_ne_zero hx)).2 (by rwa [inv_inv])
  exact absurd ((O.valuation_le_one_iff x⁻¹).2 h) (not_le.2 h1)

theorem trdegEqOne {t : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hi : AlgebraicIndependent k (fun _ : Unit => t) := (algebraicIndependent_singleton_iff ()).2 ht
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]
    exact IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have hb := (hi.isTranscendenceBasis_iff_isAlgebraic).2 this
  simpa using hb.lift_cardinalMk_eq_trdeg.symm

theorem transcendentalInProof_43 {O : ValuationSubring K} (hO : AlgebraMapCondition_8 k K O) {π : K} (hValueNeZero : π ≠ 0)
    (hvImpl : O.valuation π < 1) : Transcendental k π := by
  intro halg
  have hint : IsIntegral k π⁻¹ := (halg.inv).isIntegral
  let f : k →+* O := (algebraMap k K).codRestrict O.toSubring hO
  have hIntegrableOnEqBy_5 : IsIntegral O π⁻¹ := by
    refine ⟨(minpoly k π⁻¹).map f, (minpoly.monic hint).map f, ?_⟩
    rw [eval₂_map]
    exact minpoly.aeval k π⁻¹
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hIntegrableOnEqBy_5
  exact valuationIff_36 hValueNeZero hvImpl (hy ▸ y.2)

theorem mvPolynomialNeZero_41 [CharZero k] (htrImpl : Algebra.trdeg k K = 1) {t π : K} (ht : Transcendental k t)
    (hπ : Transcendental k π) : mvPolynomialInProof_99 k K t π ≠ 0 := by
  obtain ⟨b, hb⟩ := CharZeroTranscendentalCondition_5.submoduleEqLinearMap htrImpl t ht
  obtain ⟨c, hc⟩ := CharZeroTranscendentalCondition_5.submoduleEqLinearMap htrImpl π hπ
  have h : ∃ s : K, KaehlerDifferential.D k K π = s • KaehlerDifferential.D k K t := by
    refine ⟨b.repr (KaehlerDifferential.D k K π) (), ?_⟩
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K π)]
    simp [hb]
  have hs := h.choose_spec
  intro h0
  simp only [mvPolynomialInProof_99, h, ↓reduceDIte] at h0
  rw [h0, zero_smul, ← hc] at hs
  exact c.ne_zero () hs

theorem kaehlerDifferentialIffAeval [CharZero k] (hD : CharZeroTranscendentalCondition_7) (indepInProof_39 : CharZeroTranscendentalCondition_4) (hRD : CharZeroValuationSubringCondition_15)
    {t : K} {P : k[X]} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) (hP : Irreducible P)
    {O : ValuationSubring K} (hO : ArithmeticHeightTransferCondition k K t P O) {π : K} (hπ : ValuationCondition_13 K O π) (s : K) :
    SubmoduleSpanCondition_27 k K O (s • KaehlerDifferential.D k K t) ↔ s * aeval t P / π ∈ O := by
  have hValuationLtOne : O.valuation π < 1 := (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩
  have hd : mvPolynomialInProof_99 k K t π ≠ 0 := mvPolynomialNeZero_41 (trdegEqOne ht hfin) ht
    (transcendentalInProof_43 hO.1 hπ.2.1 hValuationLtOne)
  have hEvalGtElim : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
  have hValueNeZero := hπ.2.1
  obtain ⟨hu, hu'⟩ := hRD hD k K t P O π ht hfin hP hO hπ
  rw [indepInProof_39 hD k K t ht hfin O π hO.1 hπ s]
  constructor
  · intro h
    have := mul_mem h hu
    convert this using 1
    field_simp
  · intro h
    have := mul_mem h hu'
    convert this using 1
    field_simp

end ArithmeticCondition_539

open ArithmeticCondition_539 in
theorem forallCongrImpCongrRight : ArithmeticCondition_539 := by
  intro hU hD indepInProof_39 hRD conjInProof_3 conjInProof_138 k K _ _ _ _ t P ht hfin hP s
  rw [conjInProof_138 conjInProof_3 hU k K t P ht hfin hP s]
  refine forall_congr' fun O => imp_congr_right fun hO => ⟨fun hreg π hπ => ?_, fun h => ?_⟩
  · exact (kaehlerDifferentialIffAeval hD indepInProof_39 hRD ht hfin hP hO hπ s).1 hreg
  · have hEvalGtElim : aeval t P ≠ 0 := fun h => ht ⟨P, hP.ne_zero, h⟩
    obtain ⟨π, hπ⟩ := hU k K t ht hfin O hO.1 ⟨_, valuationIff_36 hEvalGtElim hO.2.2⟩
    exact (kaehlerDifferentialIffAeval hD indepInProof_39 hRD ht hfin hP hO hπ s).2 (h π hπ)

end Arithmetic.CurveFunctionFields

module
public import P.DiophantineApplications.CurveFunctionFields.ArithmeticCondition
public import P.DiophantineApplications.CurveFunctionFields.Basis

@[expose] public section

noncomputable section
namespace Arithmetic.CurveFunctionFields
namespace CharZeroTranscendentalCondition_4

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem trdegEqOne (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem transcendentalInProof_8 {O : ValuationSubring K} {π : K} (hO : AlgebraMapCondition_8 k K O)
    (hπ : ValuationCondition_13 K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem kaehlerDifferentialEqMvPolynomial {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = mvPolynomialInProof_99 k K t u • KaehlerDifferential.D k K t := by
  simp only [mvPolynomialInProof_99, h, ↓reduceDIte]
  exact h.choose_spec

theorem wEqRepr_2 (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp

end CharZeroTranscendentalCondition_4

open CharZeroTranscendentalCondition_4 in
theorem hderivTranscendental : CharZeroTranscendentalCondition_4 := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have htrImpl := trdegEqOne t ht hfin
  obtain ⟨prodEvalIdentity, hbt⟩ := CharZeroTranscendentalCondition_5.submoduleEqLinearMap htrImpl t ht
  obtain ⟨matrixInProof_966, hValuationDistinct_10⟩ := CharZeroTranscendentalCondition_5.submoduleEqLinearMap htrImpl π (transcendentalInProof_8 hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ prodEvalIdentity.ne_zero ()
  have hLeAntisymmIdentity_5 : KaehlerDifferential.D k K π ≠ 0 := hValuationDistinct_10 ▸ matrixInProof_966.ne_zero ()
  have hq : KaehlerDifferential.D k K π = mvPolynomialInProof_99 k K t π • KaehlerDifferential.D k K t :=
    kaehlerDifferentialEqMvPolynomial ⟨prodEvalIdentity.repr _ (), hbt ▸ wEqRepr_2 prodEvalIdentity _⟩
  have hq0Impl : mvPolynomialInProof_99 k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact hLeAntisymmIdentity_5 hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = mvPolynomialInProof_99 k K π u • KaehlerDifferential.D k K π :=
    fun u => kaehlerDifferentialEqMvPolynomial ⟨matrixInProof_966.repr _ (), hValuationDistinct_10 ▸ wEqRepr_2 matrixInProof_966 _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * mvPolynomialInProof_99 k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ hq0Impl]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / mvPolynomialInProof_99 k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ hq0Impl]

end Arithmetic.CurveFunctionFields

import P.SmallPlaneModels.PlaneModelReduction.OverModel
import P.NumberFieldHouses.PlaneModels.SingleNonnegWithZero

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private theorem submoduleAlgebraicNumbers (C : MvPolynomialPolynomialConstBallData Ω) : AlgebraicFunctionFields.V.submoduleInProof_4 AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩

private theorem intermediateFieldSubsetE (C : MvPolynomialPolynomialConstBallData Ω) (b : AlgebraicNumbers) : AlgebraicNumbers⟮C.t - algebraMap AlgebraicNumbers Ω b⟯ = AlgebraicNumbers⟮C.t⟯ := by
  apply le_antisymm <;> rw [adjoin_simple_le_iff]
  · exact sub_mem (mem_adjoin_simple_self AlgebraicNumbers C.t) (IntermediateField.algebraMap_mem _ b)
  · simpa using add_mem (mem_adjoin_simple_self AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))
      (IntermediateField.algebraMap_mem AlgebraicNumbers⟮C.t - algebraMap AlgebraicNumbers Ω b⟯ b)

private theorem transcendentalAlgebraicNumbers (C : MvPolynomialPolynomialConstBallData Ω) (b : AlgebraicNumbers) :
    Transcendental AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b) := by
  have := submoduleAlgebraicNumbers C
  rw [AlgebraicFunctionFields.V.transcendentalIffRange]
  rintro ⟨a, h⟩
  exact (AlgebraicFunctionFields.V.transcendentalIffRange.1 C.transcendental) ⟨a + b, by rw [map_add, h, sub_add_cancel]⟩

private theorem algebraicNumbersIdentity_8 (C : MvPolynomialPolynomialConstBallData Ω) (b : AlgebraicNumbers) :
    (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))⁺.degree = C.transcendentalEqFinrank := by
  have := submoduleAlgebraicNumbers C
  rw [AlgebraicFunctionFields.V.degreeEqFinrank_2 (transcendentalAlgebraicNumbers C b)]
  exact_mod_cast congrArg (fun L : IntermediateField AlgebraicNumbers Ω => finrank L Ω) (intermediateFieldSubsetE C b)

private theorem algebraicNumbersEqE (C : MvPolynomialPolynomialConstBallData Ω) {v : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω} {b : AlgebraicNumbers} {e : ℕ} (h : C.Over v b e) :
    (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))⁺ v = e := by
  have := submoduleAlgebraicNumbers C
  change (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b) v)⁺ = e
  rw [AlgebraicFunctionFields.V.valuationIdentityIdentity_3, AlgebraicFunctionFields.V.valuationIdentityIdentity_10 h.2, neg_neg, posPart_eq_self.2 (Int.natCast_nonneg e)]

private theorem sumLeDegree {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) (S : Finset X) :
    ∑ x ∈ S, D x ≤ D.degree := by
  rw [← Finset.sum_filter_ne_zero, Finsupp.degree]
  exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hx).2)
    fun x _ _ => hD x

theorem valuationSubringAlgebraicNumbers : AlgebraicNumbersPlaceCondition_2 := by
  intro Ω _ _ C
  have := submoduleAlgebraicNumbers C
  change (∀ v : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω, v.1 C.t ≤ 1 → ∃ b e, C.Over v b e) ∧
    (∀ (v : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω) b e, C.Over v b e → e ≤ C.transcendentalEqFinrank) ∧
    (∀ b, {v : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω | ∃ e, C.Over v b e}.encard ≤ C.transcendentalEqFinrank) ∧
    ∀ w : Ω, (∀ v : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω, v.1 C.t ≤ 1 → v.1 w ≤ 1) → IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w
  refine ⟨fun P hvImpl => ?_, fun v b e h => ?_, fun b => ?_, fun w hw => ?_⟩
  · have hb := P.specMapIdentity (f := C.t) hvImpl
    have h0 : C.t - algebraMap AlgebraicNumbers Ω (P.ev C.t) ≠ 0 := fun e =>
      transcendentalAlgebraicNumbers C (P.ev C.t) (e ▸ isAlgebraic_zero)
    have hpos := (P.valuationIdentityPos h0).2 hb
    refine ⟨P.ev C.t, (P.valuationIdentity (C.t - algebraMap AlgebraicNumbers Ω (P.ev C.t))).toNat, by omega, ?_⟩
    rw [P.subtypeIdentity h0, Int.toNat_of_nonneg hpos.le]
  · have hle := sumLeDegree (posPart_nonneg (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))) {v}
    rw [Finset.sum_singleton, algebraicNumbersEqE C h, algebraicNumbersIdentity_8] at hle
    exact_mod_cast hle
  · set D := (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))⁺ with hD
    have hsub : {v : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω | ∃ e, C.Over v b e} ⊆ (D.support : Set (AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω)) := by
      rintro v ⟨e, h⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hD, algebraicNumbersEqE C h]
      exact_mod_cast h.1.ne'
    have hfin := D.support.finite_toSet.subset hsub
    rw [hfin.encard_eq_coe_toFinset_card]
    have hle := sumLeDegree (posPart_nonneg (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers (C.t - algebraMap AlgebraicNumbers Ω b))) hfin.toFinset
    rw [algebraicNumbersIdentity_8] at hle
    have hcard : (hfin.toFinset.card : ℤ) ≤ ∑ v ∈ hfin.toFinset, D v := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      refine Finset.sum_le_sum fun v hvImpl => ?_
      obtain ⟨e, h⟩ := hfin.mem_toFinset.1 hvImpl
      rw [hD, algebraicNumbersEqE C h]
      exact_mod_cast h.1
    exact_mod_cast hcard.trans hle
  · exact AlgebraicFunctionFields.V.isIntegralInProof_8 _ (fun P hP =>
        hw P (hP _ (Algebra.self_mem_adjoin_singleton AlgebraicNumbers C.t)))
      ⟨C.t, Algebra.self_mem_adjoin_singleton AlgebraicNumbers C.t, C.transcendental⟩

end ExplicitBounds.PlaneModelReduction

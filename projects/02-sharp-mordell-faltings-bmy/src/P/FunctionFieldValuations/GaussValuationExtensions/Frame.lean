import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData
import P.FunctionFieldValuations.GaussValuationExtensions.ValuationEqOne

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module CoeAevalGenApplyValuationLeOneIffTheory

theorem frameInProof_73 (h : ClosureContractData) : Frame := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have cl := h.closure K L W hW f hf
  haveI : Fintype (isReducedCompleteOrthogonal W f) := cl.1.fintype
  haveI : FiniteDimensional K⟮f⟯ L := finiteDimensionalInProof hf
  obtain ⟨Λ⟩ := basicClosure h hW hf
  have hcard := cardEqIdeal h hW hf Λ
  let hValuePos_27 := Basis.mk (pEqZero h hW hf Λ) (submoduleEqTop_2 h hW hf Λ).ge
  let e := Fintype.equivFinOfCardEq hcard
  let β := hValuePos_27.reindex e
  have hβ : ∀ a, β a = Λ.b (e.symm a) := fun a => by simp [β, hValuePos_27]
  have hSubringMembership_2 : ∀ a, β a ∈ subringInProof_23 W.toSubring f := fun a => hβ a ▸ Λ.mem _
  have hcoImpl : ∀ x, (∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) → ∀ a, ∀ V ∈ isReducedCompleteOrthogonal W f, (β.repr x a : L) ∈ V.V := by
    intro x hx a V hV
    rw [Basis.repr_reindex_apply]
    have ex : ∑ i, (hValuePos_27.repr x i : L) * Λ.b i = x := by
      conv_rhs => rw [← hValuePos_27.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Basis.mk_apply]
    exact imLmEqReLm h hW hf Λ (a := fun i => (hValuePos_27.repr x i : L)) (fun i => (hValuePos_27.repr x i).2)
      (fun V hV => by rw [ex]; exact hx V hV) _ V hV
  refine ⟨?_, valuationLtOne_42 h hW hf, ?_⟩
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← hcard, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun V _ => by rw [Fintype.card_fin, Λ.rank]
  choose p hp hpW using fun a a' => cl.2.2.2.2.2.1 _ (mul_mem (hSubringMembership_2 a) (hSubringMembership_2 a'))
  let P : Matrix (Fin (finrank K⟮f⟯ L)) (Fin (finrank K⟮f⟯ L)) K[X] := Matrix.of p
  have hdetImpl : aeval f P.det = ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) := by
    rw [AlgHom.map_det, ← IntermediateField.algebraMap_apply, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a c => ?_
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      IntermediateField.algebraMap_apply, P]
    exact (hp a c).symm
  obtain ⟨valueEqZero_27, hV0⟩ := cl.2.1
  have u := valuationEqOne_91 h hW hf β hSubringMembership_2 hcoImpl valueEqZero_27 hV0
  rw [← hdetImpl] at u
  have hW' := (aevalMemValuationSubring h hW hV0 _).1 ((valueEqZero_27.V.valuation_le_one_iff _).1 u.le)
  obtain ⟨i, hi⟩ : ∃ i, ¬ W.valuation (P.det.coeff i) < 1 := by
    by_contra hc
    push_neg at hc
    exact ((valuationIff_27 h hW hf hV0 hW').2 hc).ne u
  have v1 : W.valuation (P.det.coeff i) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (hW' i)) (not_lt.1 hi)
  have c0 : P.det.coeff i ≠ 0 := fun z => by rw [z, map_zero] at v1; exact zero_ne_one v1
  exact ⟨β, P, i, hSubringMembership_2, fun a a' => hp a a', ⟨c0, (valuationIffIsLocalRing_2 W c0).1 v1⟩, hcoImpl⟩

end Arithmetic.FunctionFieldValuations

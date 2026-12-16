import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace ExistsOfLtFinrankEqZeroTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

theorem degreeBoundInProof_3 (D : EqnLocallyOpensToBaseData L K) (h : ∀ Q, 0 ≤ D Q) (P : PlaceImpl L K) : D P ≤ D.asIdealEqP := by
  classical
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem onePointLeMax (hC : CardInjectiveSupportMonomialPrimes) (D : EqnLocallyOpensToBaseData L K) (P : PlaceImpl L K) (h : 2 * (genusImpl L K : ℤ) ≤ D.asIdealEqP) :
    ∃ q ∈ pImpl L D, q ≠ 0 ∧ P.valuationIdentity q = -(D P) := by
  have hI := hC.placeCondition
  have hnb := hC.ratFunc_14 L K D P h
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : pImpl L (D - Finsupp.single P 1) < pImpl L D := by
    refine lt_of_le_of_ne (withZeroExpLeExpLe hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra hNeInProof
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hNeInProof), sub_zero]
  rw [hQP] at hQ
  have hq0Impl : q ≠ 0 := fun h => hQ (Or.inl h)
  have hlt2 : P.valuationIdentity q < -((D - Finsupp.single P 1 : EqnLocallyOpensToBaseData L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have hgeImpl := (P.valuationIdentityIff hq0Impl).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at hlt2
  exact ⟨q, hqm, hq0Impl, by omega⟩

end ExistsOfLtFinrankEqZeroTheory

theorem hordBoundTorsionPoints : CardConditionSchemeSettingCondition := by
  classical
  intro hC hordBound subfieldInvFun L K _ _ _ _ X E φ e ζ d s hP P numInProof_6
  have hI := hC.placeCondition
  have hM := hC.unfoldVAdd
  have hfr := (subfieldInvFun L K X E φ e ζ d s hP).2.1
  have torsionPoints := (subfieldInvFun L K X E φ e ζ d s hP).2.2.1
  have : Module.Finite L (X.R 2 E) := hC.ratFunc_5 L K _
  obtain ⟨O', hHordBound_2, hHordBound⟩ := (hordBound L K P).2 (X.R 2 E) inferInstance
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : PlaceImpl L K, Q.oneLeFinrank (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hpos : ∀ q ∈ X.R 2 E, q ≠ 0 → 1 ≤ P.valuationIdentity q + 2 * X.K P + 2 := by
    intro q hq hq0Impl
    have := (P.valuationIdentityIff hq0Impl).1 ((hmem q).1 hq P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, numInProof_6] at this
    omega
  have hImageIff : ∀ n : ℕ, n ∈ O'.image (fun j => (j + 2 * X.K P + 2).toNat) ↔
      ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.valuationIdentity q + 2 * X.K P + 2 = n := by
    intro n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, hq0Impl, rfl⟩ := (hHordBound j).1 hj
      exact ⟨q, hq, hq0Impl, (Int.toNat_of_nonneg (by linarith [hpos q hq hq0Impl])).symm⟩
    · rintro ⟨q, hq, hq0Impl, hqnImpl⟩
      exact ⟨P.valuationIdentity q, (hHordBound _).2 ⟨q, hq, hq0Impl, rfl⟩, by rw [hqnImpl]; simp⟩
  have hinj : Set.InjOn (fun j => (j + 2 * X.K P + 2).toNat) O' := by
    intro a ha b hb hab
    obtain ⟨q, hq, hq0Impl, rfl⟩ := (hHordBound a).1 ha
    obtain ⟨q', hq', hConstantCoeffEqZero_2, rfl⟩ := (hHordBound b).1 hb
    have h1 := hpos q hq hq0Impl
    have h2 := hpos q' hq' hConstantCoeffEqZero_2
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.valuationIdentity q + 2 * X.K P + 2 by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.valuationIdentity q' + 2 * X.K P + 2 by omega)
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only at this
    rw [e1, e2] at this
    linarith
  refine ⟨O'.image (fun j => (j + 2 * X.K P + 2).toNat), ?_, ?_, ?_, ?_, fun j hj => (hImageIff j).1 hj⟩
  · rw [Finset.card_image_of_injOn hinj, hHordBound_2, hfr]
  · intro n hn
    obtain ⟨q, hq, hq0Impl, hqnImpl⟩ := (hImageIff n).1 hn
    have h1 := hpos q hq hq0Impl
    have hdivImpl := hC.arithmeticCondition_2 L K q hq0Impl
    have hle := ExistsOfLtFinrankEqZeroTheory.degreeBoundInProof_3 (evalLePow L q + ((2 : ℤ) • X.K + E)) (fun Q => by
        have := (Q.valuationIdentityIff hq0Impl).1 ((hmem q).1 hq Q)
        rw [Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hq0Impl]
        linarith) P
    rw [EqnLocallyOpensToBaseData.mLeAdd, hdivImpl, zero_add, Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hq0Impl] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, numInProof_6] at hle
    constructor <;> omega
  · intro j hj1 hjd
    rw [hImageIff]
    have hs1 : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P (1 : ℤ) : EqnLocallyOpensToBaseData L K) = 1 := by simp [EqnLocallyOpensToBaseData.asIdealEqP]
    have hNatDegreeEqComputeDegree := hP.deg
    obtain ⟨q, hq, hq0Impl, hQMembership_3⟩ := ExistsOfLtFinrankEqZeroTheory.onePointLeMax hC ((2 : ℤ) • X.K + E - ((j : ℤ) - 1) • Finsupp.single P 1) P
      (by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hs1]; omega)
    refine ⟨q, ?_, hq0Impl, ?_⟩
    · refine withZeroExpLeExpLe hI ?_ hq
      intro Q
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · rw [hQMembership_3]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, numInProof_6]
      ring
  · intro hg1
    rw [hImageIff]
    have h0 : (pImpl L (0 : EqnLocallyOpensToBaseData L K)) ≠ ⊥ := by
      intro h
      have := algebraMapMembership_4 (F := K) hI hC.ratFunc (1 : L)
      rw [h, map_one] at this
      exact one_ne_zero ((Submodule.mem_bot L).1 this)
    have hK0 : pImpl L X.K ≠ ⊥ := by
      intro h
      have hCardLeR := hC.saturationInProof L K X 0
      rw [sub_zero, h, hg1] at hCardLeR
      simp [EqnLocallyOpensToBaseData.asIdealEqP] at hCardLeR
      have := hC.ratFunc_5 L K 0
      exact h0 (Submodule.finrank_eq_zero.1 hCardLeR)
    obtain ⟨ω, hω, hValueNeZero_18⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have hFormsOnIdentity_2 := (hI L K X.K ω).1 hω
    have hdivImpl := hC.arithmeticCondition_2 L K ω hValueNeZero_18
    have hle := ExistsOfLtFinrankEqZeroTheory.degreeBoundInProof_3 (evalLePow L ω + X.K) (fun Q => by
        have := (Q.valuationIdentityIff hValueNeZero_18).1 (hFormsOnIdentity_2 Q)
        rw [Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hValueNeZero_18]
        linarith) P
    rw [EqnLocallyOpensToBaseData.mLeAdd, hdivImpl, zero_add, hC.ratFunc_7 L K X, hg1, Finsupp.add_apply,
      valuationIdentityIdentity_4 hC.ratFunc_4 hValueNeZero_18] at hle
    have hFinsupp := (P.valuationIdentityIff hValueNeZero_18).1 (hFormsOnIdentity_2 P)
    refine ⟨ω ^ 2, ?_, pow_ne_zero _ hValueNeZero_18, ?_⟩
    · rw [hmem]
      intro Q
      rw [Q.valuationIdentityIff (pow_ne_zero _ hValueNeZero_18), Q.orderIdentity_3 hM hValueNeZero_18]
      have := (Q.valuationIdentityIff hValueNeZero_18).1 (hFormsOnIdentity_2 Q)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases hP.red Q with h | h <;> rw [h] <;> push_cast <;> linarith
    · rw [P.orderIdentity_3 hM hValueNeZero_18]
      push_cast at hle ⊢
      linarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge

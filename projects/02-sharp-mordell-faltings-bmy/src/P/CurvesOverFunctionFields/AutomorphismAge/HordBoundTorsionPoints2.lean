import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace IterateEqIterateIffOfLtMinimalTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

theorem sumBound_198 (D : EqnLocallyOpensToBaseData L K) (h : ∀ Q, 0 ≤ D Q) (S : Finset (PlaceImpl L K)) :
    ∑ Q ∈ S, D Q ≤ D.asIdealEqP := by
  classical
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  rw [← Finset.sum_filter_ne_zero]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro Q hQ
    exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hQ).2
  · intro Q _ _
    exact h Q

end IterateEqIterateIffOfLtMinimalTheory

theorem hordBoundTorsionPoints_2 : CardConditionCondition_14 := by
  classical
  intro hC arithmeticSubmoduleMatrix_87 toBlocksInProof_3 valuationAeval hordBound subfieldInvFun L K _ _ _ _ X E φ e ζ d s hP j
  have hI := hC.placeCondition
  have hM := hC.unfoldVAdd
  have hfr := (subfieldInvFun L K X E φ e ζ d s hP).2.1
  have torsionPoints := (subfieldInvFun L K X E φ e ζ d s hP).2.2.1
  unfold finInf
  by_cases hm : finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) = 0
  · rw [hm]; simp
  have hfo : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, hP.pos, hP.pow⟩
  obtain ⟨h, Z, hZImpl, -⟩ := valuationAeval L K φ hfo
  have := hC.ratFunc_8 L K
  obtain ⟨P, hAddLeZ⟩ := Infinite.exists_notMem_finset Z
  have hper : Function.minimalPeriod (arithmeticActionImpl φ) P = orderOf φ := by
    by_contra hc
    exact hAddLeZ ((hZImpl P).2 hc)
  have hWfImpl : FiniteDimensional L (X.R 2 E) := hC.ratFunc_5 L K _
  have hVfImpl : FiniteDimensional L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨O, hAlgebraMapIffValuation_2, submoduleInProof_682⟩ := (hordBound L K P).2 _ hVfImpl
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : PlaceImpl L K, Q.oneLeFinrank (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hlowImpl : ∀ i ∈ O, -(2 * X.K P + E P) ≤ i := by
    intro i hi
    obtain ⟨q, hq, hq0Impl, rfl⟩ := (submoduleInProof_682 i).1 hi
    have := (P.valuationIdentityIff hq0Impl).1 ((hmem q).1 (Submodule.mem_inf.1 hq).1 P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have hOne : O.Nonempty := by
    rw [← Finset.card_pos, hAlgebraMapIffValuation_2]
    exact Nat.pos_of_ne_zero hm
  have hMaxEqMax'Mem : O.max' hOne ∈ O := O.max'_mem hOne
  have hcard : (O.card : ℤ) ≤ O.max' hOne + (2 * X.K P + E P) + 1 := by
    have hsub : O ⊆ Finset.Icc (-(2 * X.K P + E P)) (O.max' hOne) :=
      fun i hi => Finset.mem_Icc.2 ⟨hlowImpl i hi, O.le_max' i hi⟩
    have := Finset.card_le_card hsub
    rw [Int.card_Icc] at this
    omega
  obtain ⟨q, hq, hq0Impl, hQMembership_3⟩ := (submoduleInProof_682 _).1 hMaxEqMax'Mem
  have hqW := (Submodule.mem_inf.1 hq).1
  have hLogLePow_13 : pull X φ q = ζ ^ j • q := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 hq).2
  have hζ : ζ ^ j ≠ 0 := pow_ne_zero _ (hP.prim.ne_zero (Nat.pos_iff_ne_zero.1 hP.pos))
  have hD : ∀ Q, (evalLePow L q + ((2 : ℤ) • X.K + E)) Q = Q.valuationIdentity q + 2 * X.K Q + E Q := by
    intro Q
    rw [Finsupp.add_apply, valuationIdentityIdentity_4 hC.ratFunc_4 hq0Impl]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    ring
  have hinv : ∀ Q : PlaceImpl L K, (evalLePow L q + ((2 : ℤ) • X.K + E)) (arithmeticActionImpl φ Q) =
      (evalLePow L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q
    have h1 := ((arithmeticSubmoduleMatrix_87 L K K X X φ).2.2 Q (arithmeticActionImpl φ Q) rfl).1 q hq0Impl
    have h2 : φ q * X.D (φ X.x) ^ 2 = algebraMap L K (ζ ^ j) * q := by
      show pull X φ q = _
      rw [hLogLePow_13, Algebra.smul_def]
    rw [h2, (arithmeticActionImpl φ Q).valuationIdentityIdentity_7 hM hC.ratFunc hζ] at h1
    rw [hD, hD, hP.inv Q]
    linarith
  have hitImpl : ∀ i : ℕ, (evalLePow L q + ((2 : ℤ) • X.K + E)) ((arithmeticActionImpl φ)^[i] P) =
      (evalLePow L q + ((2 : ℤ) • X.K + E)) P := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hinv, ih]
  have hInjOnEqBy_4 : Set.InjOn (fun i => (arithmeticActionImpl φ)^[i] P) (Finset.range (orderOf φ) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < Function.minimalPeriod (arithmeticActionImpl φ) P := by rw [hper]; exact Finset.mem_range.1 ha
    have hb' : b < Function.minimalPeriod (arithmeticActionImpl φ) P := by rw [hper]; exact Finset.mem_range.1 hb
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod ha' hb').1 hab
  have hD0 : ∀ Q, 0 ≤ (evalLePow L q + ((2 : ℤ) • X.K + E)) Q := fun Q => by
    have := (Q.valuationIdentityIff hq0Impl).1 ((hmem q).1 hqW Q)
    rw [hD]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  have hSumLeN := IterateEqIterateIffOfLtMinimalTheory.sumBound_198 _ hD0 ((Finset.range (orderOf φ)).image fun i => (arithmeticActionImpl φ)^[i] P)
  rw [EqnLocallyOpensToBaseData.mLeAdd, hC.arithmeticCondition_2 L K q hq0Impl, zero_add] at hSumLeN
  have hRangeOrderOf : ∀ Q ∈ (Finset.range (orderOf φ)).image (fun i => (arithmeticActionImpl φ)^[i] P),
      ((finrank L ↥(X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j)) : ℤ) - 1) ≤
        (evalLePow L q + ((2 : ℤ) • X.K + E)) Q := by
    intro Q hQ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hQ
    rw [hitImpl i, hD, hQMembership_3]
    omega
  have hsum2 := Finset.card_nsmul_le_sum _ _ _ hRangeOrderOf
  rw [Finset.card_image_of_injOn hInjOnEqBy_4, Finset.card_range, nsmul_eq_mul] at hsum2
  have hdegImpl := hP.deg
  zify at hfr hdegImpl ⊢
  nlinarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge

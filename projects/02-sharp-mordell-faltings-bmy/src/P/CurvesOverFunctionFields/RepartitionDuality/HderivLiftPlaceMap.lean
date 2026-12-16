import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem valuationIdentity_155 (P : PlaceImpl k F) (a : F) : P.oneLeFinrank (P.valuationIdentity a) a := Or.inr le_rfl

private theorem finsuppEqMul (P : PlaceImpl k F) (m : ℤ) :
    EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P m : EqnLocallyOpensToBaseData k F) = m := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_single_index rfl

private theorem finsuppEqCard_2 [IrreducibleSubmoduleCondition k F] (s : Finset (PlaceImpl k F)) (c : PlaceImpl k F → ℤ) :
    EqnLocallyOpensToBaseData.asIdealEqP (∑ P ∈ s, Finsupp.single P (c P) : EqnLocallyOpensToBaseData k F) = ∑ P ∈ s, c P := by
  induction s using Finset.induction_on with
  | empty => simp [EqnLocallyOpensToBaseData.asIdealEqP]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, EqnLocallyOpensToBaseData.mLeAdd, finsuppEqMul, ih]

private theorem finsuppIdentity_20 (s : Finset (PlaceImpl k F)) (c : PlaceImpl k F → ℤ) (R : PlaceImpl k F) :
    (∑ P ∈ s, Finsupp.single P (c P) : EqnLocallyOpensToBaseData k F) R = if R ∈ s then c R else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem existsGenusCastNonneg [IrreducibleSubmoduleCondition k F] (hderivLift : GenusFinrankCondition) (hI : PlaceCondition_2) (hM : PlaceValuationIdentityCondition_2)
    (hC : PlaceValuationIdentityCondition_3) (Q : PlaceImpl k F) (S T : Finset (PlaceImpl k F)) (hAddLeS : Q ∉ S) (hLogLePow_11 : Q ∉ T)
    (hST : Disjoint S T) (N : ℕ) (c : PlaceImpl k F → ℕ) :
    ∃ u : F, (∀ P ∈ S, P.oneLeFinrank N (u - 1)) ∧ (∀ P ∈ T, P.oneLeFinrank (c P) u) ∧ ∀ P, P ≠ Q → P.oneLeFinrank 0 u := by
  set g : ℤ := (genusImpl k F : ℤ) with hg
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  set K : ℤ := (N : ℤ) * S.card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set C : ℤ := ∑ P ∈ T, (c P : ℤ) with hC'
  have hC0Impl : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set m : ℤ := 2 * g + K + C with hm
  set SubfieldCountableCondition_3 : EqnLocallyOpensToBaseData k F := Finsupp.single Q m with finsuppSingle_57
  set subringMvPowerSeries : EqnLocallyOpensToBaseData k F := ∑ P ∈ S, Finsupp.single P (N : ℤ) with hPowIdentity_242
  set DualSubmoduleDepCarrier : EqnLocallyOpensToBaseData k F := ∑ P ∈ T, Finsupp.single P (c P : ℤ) with hDualIdentity_2
  have hQMembership_2 : ∀ R, SubfieldCountableCondition_3 R = if R = Q then m else 0 := by
    intro R
    simp [SubfieldCountableCondition_3, Finsupp.single_apply, eq_comm]
  have hDS : ∀ R, subringMvPowerSeries R = if R ∈ S then (N : ℤ) else 0 := fun R =>
    finsuppIdentity_20 S (fun _ => (N : ℤ)) R
  have hbalanced : ∀ R, DualSubmoduleDepCarrier R = if R ∈ T then (c R : ℤ) else 0 := fun R =>
    finsuppIdentity_20 T (fun P => (c P : ℤ)) R
  have hHbalancedIdentity : ∀ R, 0 ≤ DualSubmoduleDepCarrier R := fun R => by rw [hbalanced]; split_ifs <;> simp
  have hSqNonnegIdentity_3 : ∀ R, 0 ≤ subringMvPowerSeries R := fun R => by rw [hDS]; split_ifs <;> simp
  have matrixLog_2 : SubfieldCountableCondition_3.asIdealEqP = m := finsuppEqMul Q m
  have zMod_16 : subringMvPowerSeries.asIdealEqP = K := by
    rw [hPowIdentity_242, finsuppEqCard_2, Finset.sum_const, nsmul_eq_mul, hK, mul_comm]
  have natDegreeLeIffCoeffEqZeroCoeffEq : DualSubmoduleDepCarrier.asIdealEqP = C := finsuppEqCard_2 T _
  have pairIdentity := hderivLift k F SubfieldCountableCondition_3 (by rw [matrixLog_2]; linarith)
  have f1 := hderivLift k F (SubfieldCountableCondition_3 - subringMvPowerSeries) (by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, matrixLog_2, zMod_16]; linarith)
  have f2 := hderivLift k F (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier) (by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, matrixLog_2, natDegreeLeIffCoeffEqZeroCoeffEq]; linarith)
  have f3Impl := hderivLift k F (SubfieldCountableCondition_3 - subringMvPowerSeries - DualSubmoduleDepCarrier) (by rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.aevalLeTotalDegree, matrixLog_2, zMod_16, natDegreeLeIffCoeffEqZeroCoeffEq]; linarith)
  rw [matrixLog_2] at pairIdentity
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, matrixLog_2, zMod_16] at f1
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, matrixLog_2, natDegreeLeIffCoeffEqZeroCoeffEq] at f2
  rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.aevalLeTotalDegree, matrixLog_2, zMod_16, natDegreeLeIffCoeffEqZeroCoeffEq] at f3Impl
  have tLeFinrank : (0 : ℤ) < Module.finrank k (pImpl k SubfieldCountableCondition_3) := by rw [pairIdentity]; linarith
  have : FiniteDimensional k (pImpl k SubfieldCountableCondition_3) := Module.finite_of_finrank_pos (by exact_mod_cast tLeFinrank)
  have pf1Impl : (0 : ℤ) < Module.finrank k (pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries)) := by rw [f1]; linarith
  have : FiniteDimensional k (pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries)) := Module.finite_of_finrank_pos (by exact_mod_cast pf1Impl)
  have pf2 : (0 : ℤ) < Module.finrank k (pImpl k (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier)) := by rw [f2]; linarith
  have : FiniteDimensional k (pImpl k (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier)) := Module.finite_of_finrank_pos (by exact_mod_cast pf2)
  have hinf : pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries) ⊓ pImpl k (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier) = pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries - DualSubmoduleDepCarrier) := by
    ext f
    rw [Submodule.mem_inf, hI k F, hI k F, hI k F]
    constructor
    · rintro ⟨h1, h2⟩ R
      by_cases hRS : R ∈ S
      · have hRT : R ∉ T := Finset.disjoint_left.mp hST hRS
        have e : (SubfieldCountableCondition_3 - subringMvPowerSeries - DualSubmoduleDepCarrier) R = (SubfieldCountableCondition_3 - subringMvPowerSeries) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, hbalanced R, hRT, ite_false, sub_zero]
        rw [e]
        exact h1 R
      · have e : (SubfieldCountableCondition_3 - subringMvPowerSeries - DualSubmoduleDepCarrier) R = (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, hDS R, hRS, ite_false, sub_zero]
        rw [e]
        exact h2 R
    · intro h3
      refine ⟨fun R => R.leTransInProof ?_ (h3 R), fun R => R.leTransInProof ?_ (h3 R)⟩
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [hHbalancedIdentity R]
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [hSqNonnegIdentity_3 R]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries)) (pImpl k (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier))
  rw [hinf] at hsum
  have hPrimrecSuccEqTotalDegree_2 := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast at hPrimrecSuccEqTotalDegree_2
  have hle : pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries) ⊔ pImpl k (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier) ≤ pImpl k SubfieldCountableCondition_3 :=
    sup_le (withZeroExpLeExpLe hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [hSqNonnegIdentity_3 R])
      (withZeroExpLeExpLe hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [hHbalancedIdentity R])
  have heq : pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries) ⊔ pImpl k (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier) = pImpl k SubfieldCountableCondition_3 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have : (Module.finrank k (pImpl k (SubfieldCountableCondition_3 - subringMvPowerSeries) ⊔ pImpl k (SubfieldCountableCondition_3 - DualSubmoduleDepCarrier) : Submodule k F) : ℤ) =
        Module.finrank k (pImpl k SubfieldCountableCondition_3) := by linarith
    exact_mod_cast this
  have h1 : (1 : F) ∈ pImpl k SubfieldCountableCondition_3 := by
    refine withZeroExpLeExpLe hI (fun R => ?_) (by simpa using algebraMapMembership_4 (F := F) hI hC (1 : k))
    rw [hQMembership_2]
    split_ifs
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · simp
  rw [← heq] at h1
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp h1
  refine ⟨u, fun P hP => ?_, fun P hP => ?_, fun P hPQ => ?_⟩
  · have hPQ : P ≠ Q := fun h => hAddLeS (h ▸ hP)
    have hP' := (hI k F _ a).mp ha P
    have hua : u - 1 = -a := by rw [← hau]; ring
    rw [hua]
    refine P.unfoldMapNeg hM (P.leTransInProof (le_of_eq ?_) hP')
    simp only [Finsupp.coe_sub, Pi.sub_apply, hQMembership_2 P, hDS P, hP, hPQ, ite_true, ite_false]
    ring
  · have hPQ : P ≠ Q := fun h => hLogLePow_11 (h ▸ hP)
    refine P.leTransInProof (le_of_eq ?_) ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, hQMembership_2 P, hbalanced P, hP, hPQ, ite_true, ite_false]
    ring
  · refine P.leTransInProof ?_ ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, hQMembership_2 P, hPQ, ite_false]
    linarith [hHbalancedIdentity P]

theorem hderivLiftPlaceMap : PlaceValuationIdentityCondition_6 → PlaceConditionFrameCondition_2 := by
  intro hZImpl _ hderivLift hAMembership hI _ hM hA hC _ _ k F _ _ _ _ S Q h n hQ
  obtain ⟨y, hy⟩ := hAMembership k F S h n
  have hfin : {P : PlaceImpl k F | P.valuationIdentity y ≠ 0}.Finite := by
    by_cases hy0 : y = 0
    · simp [hy0, PlaceImpl.valuationEqWithZero]
    · exact hZImpl k F y hy0
  set T := hfin.toFinset.filter (fun P => P ∉ S ∧ P ≠ Q) with hT
  have hmemT : ∀ P, P ∈ T ↔ P.valuationIdentity y ≠ 0 ∧ P ∉ S ∧ P ≠ Q := by
    intro P
    simp [T]
  set N : ℕ := ∑ P ∈ S, (n P - P.valuationIdentity y).toNat with hN
  obtain ⟨u, hPMemS, logNumberField_3, hCastRingHomEqMvPolynomial⟩ := existsGenusCastNonneg hderivLift hI hM hC Q S T hQ
    (fun hLogLePow_11 => ((hmemT Q).mp hLogLePow_11).2.2 rfl)
    (Finset.disjoint_right.mpr fun P hP => ((hmemT P).mp hP).2.1) N
    (fun P => (-P.valuationIdentity y).toNat)
  refine ⟨y * u, fun P hP => ?_, fun P errInProof_14 hPQ => ?_⟩
  · have wittVector_115 : n P - P.valuationIdentity y ≤ N := by
      have h1 : (n P - P.valuationIdentity y).toNat ≤ N :=
        Finset.single_le_sum (f := fun P => (n P - P.valuationIdentity y).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 := Int.self_le_toNat (n P - P.valuationIdentity y)
      omega
    have e : y * u - h P = (y - h P) + y * (u - 1) := by ring
    rw [e]
    exact hA k F P (n P) _ _ (hy P hP)
      (P.leTransInProof (by omega) (P.algebraMapInProof_3 hM (valuationIdentity_155 P y) (hPMemS P hP)))
  · by_cases hyP : P.valuationIdentity y < 0
    · have hPdimT : P ∈ T := (hmemT P).mpr ⟨hyP.ne, errInProof_14, hPQ⟩
      have hc : ((-P.valuationIdentity y).toNat : ℤ) = -P.valuationIdentity y := Int.toNat_of_nonneg (by omega)
      have := P.algebraMapInProof_3 hM (valuationIdentity_155 P y) (logNumberField_3 P hPdimT)
      exact P.leTransInProof (by simp only [hc]; omega) this
    · have := P.algebraMapInProof_3 hM (Or.inr (not_lt.mp hyP) : P.oneLeFinrank 0 y) (hCastRingHomEqMvPolynomial P hPQ)
      simpa using this

end Arithmetic.FunctionFieldCurves

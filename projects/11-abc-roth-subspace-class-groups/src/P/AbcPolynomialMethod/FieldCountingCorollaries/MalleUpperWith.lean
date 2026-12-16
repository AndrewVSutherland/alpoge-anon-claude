import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWith2
import P.AbcPolynomialMethod.FieldCountingCorollaries.MapDvdIdeal
import P.AbcPolynomialMethod.FieldCountingCorollaries.MLePow
import P.AbcPolynomialMethod.FieldCountingCorollaries.UnramifiedOutsideWithLamIdentity
import P.AbcPolynomialMethod.FieldCountingCorollaries.CountingFieldsCondition
import P.AbcPolynomialMethod.FieldCountingCorollaries.DiscrLeFinrank

section

namespace ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3
open CountingFields
open _root_.NumberField Module

theorem atMost {S T : Set Subfields} {x y : ℝ} (hT : AtMost T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : AtMost S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem atMost_3 {S : Set Subfields} {T : ℕ → Set Subfields} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → AtMost (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : AtMost S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have htermImpl : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have realInProof_58 : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) realInProof_58 hε) hC)
  refine atMost ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum htermImpl
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem unramifiedOutsideWithLamIdentity {C : ℕ → ℕ} (core : AtMostFinrankCondition C) : UnramifiedOutsideWith
    (lamIdentity_6 C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine atMost (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition.discrLeFinrank
        CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.mapDvdIdeal K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem discriminantMultiplicityWith {C : ℕ → ℕ} (h : UnramifiedOutsideWith C) :
    DiscriminantMultiplicityWith C :=
  fun g d hd D hD => atMost (h g d hd D hD)
      (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_4.subfieldsInclusion d D) le_rfl

theorem nearlyLinearWith {C : ℕ → ℕ} (h : UnramifiedOutsideWith C) : NearlyLinearWith C := by
  intro g d hd X hX
  have hClosedBallMembership : 0 < X := by linarith
  refine atMost (atMost_3 (T := CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_4.subfieldsInProof_3 d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (discriminantMultiplicityWith h g d hd) hClosedBallMembership.le le_rfl
        (CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_4.subfieldsSubsetIcc d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add hClosedBallMembership, Real.rpow_one]
  ring

theorem malleUpperWith {C : ℕ → ℕ} (index : CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.SubfieldsPrimeCondition) (h :
    UnramifiedOutsideWith C) :
    MalleUpperWith C := by
  intro g d a hd ha X hX
  have hClosedBallMembership : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine atMost (atMost_3 (T :=
      CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_4.unramifiedOutsideWithLamIdentity d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, uniformPoints_20, hidx⟩
    obtain ⟨hm0, hMLeD, hprimes⟩ := CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_3.pDvdDiscr index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_3.mLePow_2 ha (le_trans ?_ uniformPoints_20)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hMLeD
  · rw [Real.rpow_add hClosedBallMembership]
    ring

end ExplicitBounds.CountingFieldsBounds.ArithmeticCondition_3

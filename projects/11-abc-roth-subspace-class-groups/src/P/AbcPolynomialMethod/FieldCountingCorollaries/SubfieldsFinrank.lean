import P.AbcPolynomialMethod.FieldCountingCorollaries.ClassGroupTorsionWithCondition
import P.AbcPolynomialMethod.FieldCountingCorollaries.MLePow

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6
open NumberField Module CountingFields

theorem subfieldsFinrank : UnramifiedOutsideWithMalleUpper := by
  intro C hdvd hC d a g ha X hX
  have hClosedBallMembership : 0 < X := by linarith
  set ε : ℝ := 1 / (g + 1 : ℝ)
  have hε : 0 ≤ ε := by positivity
  set N := ⌊X ^ (1 / (a : ℝ))⌋₊
  let T : ℕ → Set Subfields := fun m => {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime →
      (p : ℤ) ∣ discr K.1 → p ∣ m}
  have hsub : {K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤
      index K σ} ⊆
      ⋃ m ∈ Finset.Icc 1 N, T m := by
    rintro K ⟨hd, uniformPoints_20, hidx⟩
    obtain ⟨hm0, hMLeD, hprimes⟩ := CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_3.pDvdDiscr hdvd
        K hidx
    have realInProof_58 : ((∏ p ∈ (discr K.1).natAbs.primeFactors, p : ℕ) : ℝ) ^ a ≤ X := by
      have h2 : (((∏ p ∈ (discr K.1).natAbs.primeFactors, p) ^ a : ℕ) : ℝ) ≤
          ((discr K.1).natAbs : ℝ) :=
        Nat.cast_le.mpr hMLeD
      have hDX : ((discr K.1).natAbs : ℝ) = |(discr K.1 : ℝ)| := by
        rw [← Int.cast_natCast (R := ℝ) (discr K.1).natAbs, Int.natCast_natAbs, Int.cast_abs]
      rw [Nat.cast_pow, hDX] at h2
      exact h2.trans uniformPoints_20
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hd, hprimes⟩
    exact CycleTypeRingOfIntegersTheory.CycleTypeUnderTheory.CountingFieldsCondition_3.mLePow_2 ha realInProof_58
  have hfin : (⋃ m ∈ Finset.Icc 1 N, T m).Finite :=
    (Finset.Icc 1 N).finite_toSet.biUnion fun m hm => (hC d g m (Finset.mem_Icc.mp hm).1).1
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  have htermImpl : ∀ m ∈ Finset.Icc 1 N, ((T m).ncard : ℝ) ≤ (C d g : ℝ) * X ^ ε := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hmN : (m : ℝ) ≤ X ^ (1 / (a : ℝ)) :=
        (Nat.cast_le.mpr hm.2).trans (Nat.floor_le (by positivity))
    calc ((T m).ncard : ℝ) ≤ C d g * (m : ℝ) ^ ε := (hC d g m hm.1).2
      _ ≤ C d g * X ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hmN.trans hY) hε)
            (by positivity)
  refine ⟨hfin.subset hsub, ?_⟩
  have hcard : (({K : Subfields | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧
      ∀ σ, index K σ = 0 ∨ a ≤ index K σ}).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 N,
          ((T m).ncard : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((Set.ncard_le_ncard hsub hfin).trans
        ((Finset.Icc 1 N).set_ncard_biUnion_le T))
  calc _ ≤ ∑ m ∈ Finset.Icc 1 N, ((T m).ncard : ℝ) := hcard
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, (C d g : ℝ) * X ^ ε := Finset.sum_le_sum htermImpl
    _ = (N : ℝ) * ((C d g : ℝ) * X ^ ε) := by simp
    _ ≤ X ^ (1 / (a : ℝ)) * ((C d g : ℝ) * X ^ ε) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)) := by rw [Real.rpow_add hClosedBallMembership]; ring

end ExplicitBounds.CountingFieldsBounds.IsAlgClosedCharZeroCondition_6

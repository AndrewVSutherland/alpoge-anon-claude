module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.ArithmeticSubmoduleMatrixCondition2

@[expose] public section

open scoped BigOperators

namespace Arithmetic.WittVectorMethod.ModelSubmoduleCondition

open Arithmetic.WittVectorMethod.Core

def addSubgroupInProof_74 {ι : Type} (y : ι → ℤ) (U : ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {v | ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w}
  add_mem' := by
    rintro _ _ ⟨s, w, rfl⟩ ⟨s', w', rfl⟩
    exact ⟨s + s', w + w', by rw [add_smul, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨s, w, rfl⟩
    exact ⟨-s, -w, by rw [neg_smul, smul_neg, neg_add]⟩

theorem addIdentity_1239 {ι : Type} (y : ι → ℤ) (U : ℤ) (v : ι → ℤ) :
    v ∈ addSubgroupInProof_74 y U ↔ ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w :=
  Iff.rfl

theorem addSubgroupInProof_52 {ι : Type} [Fintype ι] (y : ι → ℤ) (U B : ℕ)
    (hU : (B : ℤ) * ∑ i, |y i| < U)
    (hy : ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) :
    ArithmeticSubmoduleMatrixCondition_5 (addSubgroupInProof_74 y U) U B := by
  intro μ hμ hSpanGtWithLp
  apply hy μ hμ
  have hmem : y ∈ addSubgroupInProof_74 y U := (addIdentity_1239 _ _ _).2 ⟨1, 0, by simp⟩
  refine Int.eq_zero_of_abs_lt_dvd (hSpanGtWithLp y hmem) ?_
  calc |∑ i, μ i * y i| ≤ ∑ i, |μ i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (B : ℤ) * |y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
    _ = (B : ℤ) * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
    _ < U := hU

theorem addBound_592 (M B : ℕ) (hB : 0 < B) : √((M : ℝ) / B) ≤ M + 1 := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have extInProof_2 : (M : ℝ) / B ≤ ((M : ℝ) + 1) ^ 2 :=
    calc (M : ℝ) / B ≤ M := div_le_self hM hB1
      _ ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
  calc √((M : ℝ) / B) ≤ √(((M : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt extInProof_2
    _ = M + 1 := Real.sqrt_sq (by positivity)

theorem ltOfLeOfLtMulNonneg : ArithmeticSubmoduleMatrixCondition_25 := by
  intro hind ι _ _ y U B hB hU hy
  have hU0Impl : (0 : ℤ) < U :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)) hU
  have hUn : 0 < U := by exact_mod_cast hU0Impl
  obtain ⟨v, hNInProof_3, hdetImpl, hbound⟩ := hind ι (addSubgroupInProof_74 y U) U B hUn hB
    (fun w => (addIdentity_1239 _ _ _).2 ⟨0, w, by simp⟩)
    (addSubgroupInProof_52 y U B hU hy)
  choose s w' hMulMemAdjoin using fun b => (addIdentity_1239 _ _ _).1 (hNInProof_3 b)
  have hrem : ∀ b, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) = s b % U := fun b =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hU0Impl.ne')
  have hkeyImpl : ∀ b i, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) * y i + (U : ℤ) * (s b / U * y i + w' b i) =
      v b i := by
    intro b i
    rw [hrem b, hMulMemAdjoin b]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y i) * Int.mul_ediv_add_emod (s b) U
  refine ⟨fun b => (s b % (U : ℤ)).toNat, fun b i => s b / U * y i + w' b i, ?_, ?_, ?_, ?_⟩
  · intro b
    beta_reduce
    have h1 := hrem b
    have h2 := Int.emod_lt_of_pos (s b) hU0Impl
    generalize s b % (U : ℤ) = r at h1 h2 ⊢
    omega
  · convert hdetImpl using 2
    funext b i
    exact hkeyImpl b i
  · intro b i
    beta_reduce
    rw [hkeyImpl b i]
    exact hbound b i
  · intro b i
    beta_reduce
    have hk := hkeyImpl b i
    have hT0Impl : (0 : ℤ) ≤ ((s b % (U : ℤ)).toNat : ℤ) := Int.natCast_nonneg _
    have hTU : ((s b % (U : ℤ)).toNat : ℤ) ≤ U := by
      rw [hrem b]; exact (Int.emod_lt_of_pos (s b) hU0Impl).le
    generalize ((s b % (U : ℤ)).toNat : ℤ) = T at hk hT0Impl hTU
    generalize s b / (U : ℤ) * y i + w' b i = W at hk ⊢
    have unitInProof_4 : (0 : ℝ) < U := by exact_mod_cast hUn
    have hToNat_2 : (0 : ℝ) ≤ T := by exact_mod_cast hT0Impl
    have hToNat_3 : (T : ℝ) ≤ U := by exact_mod_cast hTU
    have hWr : (U : ℝ) * W = v b i - T * y i := by
      have h : (U : ℤ) * W = v b i - T * y i := by linarith
      exact_mod_cast h
    have hsq := addBound_592 (Fintype.card ι) B hB
    have h1 : (U : ℝ) * |(W : ℝ)| ≤ U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) :=
      calc (U : ℝ) * |(W : ℝ)| = |(U : ℝ) * W| := by rw [abs_mul, abs_of_pos unitInProof_4]
        _ = |(v b i : ℝ) - T * y i| := by rw [hWr]
        _ ≤ |(v b i : ℝ)| + |(T : ℝ) * y i| := abs_sub _ _
        _ = |(v b i : ℝ)| + T * |(y i : ℝ)| := by rw [abs_mul, abs_of_nonneg hToNat_2]
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * √((Fintype.card ι : ℝ) / B)) + U * |(y i : ℝ)| :=
            add_le_add (hbound b i) (mul_le_mul_of_nonneg_right hToNat_3 (abs_nonneg _))
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1)) + U * |(y i : ℝ)| := by
            gcongr
        _ = U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) := by ring
    have h2 : |(W : ℝ)| ≤ |(y i : ℝ)| + ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      have := le_of_mul_le_mul_left h1 unitInProof_4
      linarith
    exact_mod_cast h2

end Arithmetic.WittVectorMethod.ModelSubmoduleCondition

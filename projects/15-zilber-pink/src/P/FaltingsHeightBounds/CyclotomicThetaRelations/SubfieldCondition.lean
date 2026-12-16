module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

private theorem powIdentity_465 (M k : ℕ) :
    expInProof_17 M k = expInProof_17 M 1 ^ k := by
  unfold expInProof_17
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem isPrimitiveRoot_14 {M : ℕ} (hM : 0 < M) :
    IsPrimitiveRoot (expInProof_17 M 1) (M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM.ne')
  unfold expInProof_17
  convert h using 2
  push_cast
  ring

private theorem subfieldSubsetClosureMem_4 (M : ℕ) :
    expInProof_17 M 1 ∈ subfieldInProof_15 M :=
  Subfield.subset_closure rfl

private theorem neZeroPowNeZeroMem {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) :
    ψ (expInProof_17 M 1) ∈ subfieldInProof_15 M := by
  have hω := isPrimitiveRoot_14 hM
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hpowImpl : ψ (expInProof_17 M 1) ^ (M ^ 2) = 1 := by
    rw [← map_pow, hω.pow_eq_one, map_one]
  obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one hpowImpl
  rw [← hi]
  exact Subfield.pow_mem _ (subfieldSubsetClosureMem_4 M) i

private theorem comapSubfieldMem {M : ℕ} (hM : 0 < M) (ψ : ℂ →+* ℂ) {x : ℂ}
    (hx : x ∈ subfieldInProof_15 M) : ψ x ∈ subfieldInProof_15 M := by
  have hle : subfieldInProof_15 M ≤ (subfieldInProof_15 M).comap ψ := by
    refine Subfield.closure_le.mpr ?_
    rintro y rfl
    exact neZeroPowNeZeroMem hM ψ
  exact hle hx

private theorem sumIdentity_767 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : CharZeroDerivationRankGermData g M) :
    expInProof_14 M k c = expInProof_17 M 1 ^
      (M * ∑ j, (c.1 j : ℕ) * (k * (c.2 j : ℕ) / M)) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold expInProof_14 expInProof_17
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.mul_sum]
  field_simp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem sumIdentitySubfieldMem_2 {g M : ℕ} (hM : 0 < M) (k : ℕ) (c : CharZeroDerivationRankGermData g M) :
    expInProof_14 M k c ∈ subfieldInProof_15 M := by
  rw [sumIdentity_767 hM]
  exact Subfield.pow_mem _ (subfieldSubsetClosureMem_4 M) _

theorem subfieldCondition : SubfieldCondition_3 := fun _ _ hM =>
  ⟨fun ψ _ hx => comapSubfieldMem hM ψ hx, fun k c => sumIdentitySubfieldMem_2 hM k c⟩

end Arithmetic.AbelianHeights

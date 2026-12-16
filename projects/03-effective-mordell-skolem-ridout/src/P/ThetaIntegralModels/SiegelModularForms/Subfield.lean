module
public import P.ThetaIntegralModels.SiegelModularForms.TsumEqHm
public import P.ThetaIntegralModels.SiegelModularForms.SubalgebraSubalgebraOpens

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

private theorem subfieldMembership_11 (M : ℕ) : expInProof_7 M ∈ subfieldInProof_32 M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def arithmeticAbelianHeights_153 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def arithmeticAbelianHeights_213 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (p : arithmeticAbelianHeights g) : ℤ :=
  arithmeticAbelianHeights_153 M c n p.1.1 * arithmeticAbelianHeights_153 M c n p.1.2

private def prodExp (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) : ℂ :=
  prodInProof s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    expInProof_7 M ^ (8 * ∑ j, arithmeticAbelianHeights_153 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem addIdentity_586 {M : ℕ} (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) :
    (arithmeticAbelianHeights_153 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [arithmeticAbelianHeights_153]
  push_cast
  field_simp

private theorem subfieldMembership_14 {M : ℕ} (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    prodExp s M c n ∈ subfieldInProof_32 M := by
  refine mul_mem ?_ (zpow_mem (subfieldMembership_11 M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [prodInProof, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [prodIdentity_46]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem absMulTwoMulLeAddSq (M : ℕ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) :
    LeRflCondition (arithmeticAbelianHeights_213 M c n) := by
  intro p
  simp only [arithmeticAbelianHeights_213, leRfl_7, abs_mul]
  have h := two_mul_le_add_sq |arithmeticAbelianHeights_153 M c n p.1.1| |arithmeticAbelianHeights_153 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem finiteIccSubsetLe {M : ℕ} (hM : 0 < M) (c : CharZeroDerivationRankGermData g M) (B : ℕ) :
    {n : Fin g → ℤ | leRfl_4 (arithmeticAbelianHeights_213 M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : leRfl_4 (arithmeticAbelianHeights_213 M c n) ≤ B := hn
  simp only [leRfl_4, arithmeticAbelianHeights_213, leRfl_7] at hn
  have hj : ∀ j, arithmeticAbelianHeights_153 M c n j * arithmeticAbelianHeights_153 M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => arithmeticAbelianHeights_153 M c n i * arithmeticAbelianHeights_153 M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (arithmeticAbelianHeights_153 M c n j)
    have h2 := Int.le_self_sq (-arithmeticAbelianHeights_153 M c n j)
    simp only [arithmeticAbelianHeights_153] at h h1 h2
    rcases le_or_gt 0 (n j) with hn0Impl | hn0Impl
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hn0Impl]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hn0Impl.le]

private theorem addGt_89 {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M)
    (n : Fin g → ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    prodExp s M c n * expInProof_22 M 0 (arithmeticAbelianHeights_213 M c n) x =
      prodInProof s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        cexpInProof (matrixInProof_68 x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := addIdentity_586 hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (arithmeticAbelianHeights_213 M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [arithmeticAbelianHeights_213, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, arithmeticAbelianHeights_153 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [prodExp, expInProof_22, cexpInProof, matrixInProof_68, matrixEqSum_9, pow_zero, one_mul,
    Complex.exp_add, expInProof_7, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem subfieldSubalgebraOpens {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : CharZeroDerivationRankGermData g M) :
    LeRflOpensCondition (subfieldInProof_32 M) M (subalgebraOpens_9 s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, arithmeticAbelianHeights_213 M c, prodExp s M c, subfieldMembership_14 s c,
    absMulTwoMulLeAddSq M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact finiteIccSubsetLe hM c B
  · have hs := prodGt_4 s (τ := matrixInProof_68 x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [addGt_89 hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem subfieldInProof_55 {M : ℕ} (hM : 0 < M) {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens_2 g M) :
    LeRflOpensCondition (subfieldInProof_32 M) M F := by
  unfold subalgebraSubalgebraOpens_2 at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact algebraMapSubalgebraOpens_4 M (subfieldMembership_11 M)
    · exact subalgebraOpens_26 _ M
    · exact subfieldSubalgebraOpens hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (subalgebraOpens g) r = algebraMap ℂ (subalgebraOpens g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (subalgebraOpens g)) ((algebraMap ℂ (subalgebraOpens g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact algebraMapSubalgebraOpens_4 M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end Arithmetic.AbelianHeights

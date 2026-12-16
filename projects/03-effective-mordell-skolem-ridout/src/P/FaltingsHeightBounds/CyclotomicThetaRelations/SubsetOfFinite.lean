module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition12

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

variable {g M : ℕ}

private theorem subfieldMembership_15 (hM : 0 < M) {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) : expElim_2 n ∈ subfieldInProof_15 M := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hq : (∑ s, ∑ j, elimInProof_85 n s j *
        (((elimInProof_68 s.1).2 j : ℕ) : ℚ) / M : ℚ) =
      ((∑ s, ∑ j, (n s j * M + ((elimInProof_68 s.1).1 j : ℕ)) *
        ((elimInProof_68 s.1).2 j : ℕ) : ℤ) : ℚ) / ((M ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [elimInProof_85]
    field_simp
  rw [expElim_2, hq]
  set r : ℤ := ∑ s, ∑ j, (n s j * M + ((elimInProof_68 s.1).1 j : ℕ)) *
    ((elimInProof_68 s.1).2 j : ℕ)
  have complexInProof_22 : Complex.exp (2 * Real.pi * Complex.I * (((r : ℚ) / ((M ^ 2 : ℕ) : ℚ) : ℚ) : ℂ)) =
      expInProof_17 M 1 ^ r := by
    rw [expInProof_17, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  rw [complexInProof_22]
  exact Subfield.zpow_mem _ (Subfield.subset_closure (Set.mem_singleton _)) r

private theorem univIccEq (hM : 0 < M) (m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    Set.Finite {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ | matrixInProof_396 n = A} := by
  refine (Set.Finite.pi (t := fun _ : ArithmeticAbelianHeightsCarrier_3 m => Set.pi Set.univ
      fun j : Fin g => Set.Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2))
    fun _ => Set.Finite.pi fun j => Set.finite_Icc _ _).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc]
  intro s j
  have hsq : elimInProof_85 n s j * elimInProof_85 n s j ≤ A j j := by
    rw [← hn, matrixInProof_396, Matrix.sum_apply]
    simp only [Matrix.of_apply]
    exact Finset.single_le_sum (f := fun s => elimInProof_85 n s j * elimInProof_85 n s j)
      (fun s _ => mul_self_nonneg _) (Finset.mem_univ s)
  have ha0 : (0 : ℚ) ≤ (((elimInProof_68 s.1).1 j : ℕ) : ℚ) / M := by positivity
  have ha1Impl : (((elimInProof_68 s.1).1 j : ℕ) : ℚ) / M < 1 := by
    rw [div_lt_one (by exact_mod_cast hM)]
    exact_mod_cast ((elimInProof_68 s.1).1 j).isLt
  have hu : elimInProof_85 n s j =
      n s j + (((elimInProof_68 s.1).1 j : ℕ) : ℚ) / M := rfl
  have hc := Int.le_ceil (A j j)
  have habs : |elimInProof_85 n s j| ≤ A j j + 1 := by
    nlinarith [abs_mul_abs_self (elimInProof_85 n s j), abs_nonneg (elimInProof_85 n s j),
      sq_nonneg (|elimInProof_85 n s j| - 1)]
  have h1 := le_abs_self (elimInProof_85 n s j)
  have h2 := neg_abs_le (elimInProof_85 n s j)
  constructor
  · have : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ n s j := by push_cast; linarith
    exact_mod_cast this
  · have : (n s j : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this

private theorem isSymmInProof_21 {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) : (matrixInProof_396 n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [matrixInProof_396, Matrix.sum_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem denEqOne_7 (hM : 0 < M) {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) (j k : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * matrixInProof_396 n j k).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * matrixInProof_396 n j k =
      ((∑ s, (n s j * M + ((elimInProof_68 s.1).1 j : ℕ)) *
        (n s k * M + ((elimInProof_68 s.1).1 k : ℕ)) : ℤ) : ℚ) := by
    simp only [matrixInProof_396, Matrix.sum_apply, Matrix.of_apply, elimInProof_85]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
  rw [h]
  exact Rat.den_intCast _

private theorem denEqOne_8 (hM : 0 < M) {m : ArithmeticAbelianHeightsCarrier_2 g M →₀ ℕ}
    (n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ) (j : Fin g) :
    (((M ^ 2 : ℕ) : ℚ) * elimInProof_65 n j).den = 1 := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M ^ 2 : ℕ) : ℚ) * elimInProof_65 n j =
      ((∑ s, if elimInProof_76 s.1 then
        (M : ℤ) * (n s j * M + ((elimInProof_68 s.1).1 j : ℕ)) else 0 : ℤ) : ℚ) := by
    simp only [elimInProof_65, Finset.sum_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · simp only [elimInProof_85]
      field_simp
    · simp
  rw [h]
  exact Rat.den_intCast _

theorem subsetOfFinite (g M : ℕ) : MatrixMatrixElimCondition g M := by
  intro hM m A v
  have hfin : Set.Finite {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ |
      matrixInProof_396 n = A ∧ elimInProof_65 n = v} :=
    (univIccEq hM m A).subset fun n hn => hn.1
  refine ⟨?_, fun hNeInProof => ?_⟩
  · have : Finite {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ //
        matrixInProof_396 n = A ∧ elimInProof_65 n = v} := hfin
    have := Fintype.ofFinite {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ //
        matrixInProof_396 n = A ∧ elimInProof_65 n = v}
    rw [matrixElim_6, tsum_fintype]
    refine Subfield.sum_mem _ fun n _ => Subfield.mul_mem _ ?_ (subfieldMembership_15 hM n.1)
    exact SubfieldClass.ratCast_mem _ _
  · obtain ⟨⟨n, hA, hvImpl⟩⟩ : Nonempty {n : ArithmeticAbelianHeightsCarrier_3 m → Fin g → ℤ //
        matrixInProof_396 n = A ∧ elimInProof_65 n = v} := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hNeInProof (by rw [matrixElim_6, tsum_empty])
    subst hA hvImpl
    exact ⟨isSymmInProof_21 n, denEqOne_7 hM n,
      denEqOne_8 hM n⟩

end Arithmetic.AbelianHeights

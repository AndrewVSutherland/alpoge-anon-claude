module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.IntegralSubmoduleSystems.IntegralModelReduction.MatrixAddApplyLe
public import P.IntegralSubmoduleSystems.IntegralModelReduction.SubgroupEquivProd
public import P.IntegralSubmoduleSystems.IntegralModelReduction.AddBound

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem valuationEqUnder {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  have h1 : B.val (1 : O) = 0 := by
    have h := B.algebraMapInProof_2 (one_ne_zero (α := O)) (one_ne_zero (α := O))
    rw [mul_one] at h
    omega
  induction n with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, B.algebraMapInProof_2 (pow_ne_zero k ha) ha, ih]
    ring

theorem powDvdSupportMonomial_2 (a : O) (e n : ℕ) (k : Unit) (i : Fin e) :
    a ^ n ∣ BinaryForms.monomialRow (a, 1) e k i - (BinaryForms.monomialRow (a, 1) n * BinaryForms.trunc O n e) k i := by
  simp only [BinaryForms.monomialRow, BinaryForms.trunc, Matrix.mul_apply, one_pow, mul_one, mul_ite, mul_zero]
  by_cases h : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (Fin.ext hji) hj
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow a (not_lt.1 h)
    · intro j _
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (hji ▸ j.2) h

theorem grpOverBound {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (hJImpl : Γ.map (BinaryForms.trunc 𝔽 n e) ≤ H) :
    B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (a, 1) e) (B.grpOver Γ) ≤
      B.optionEquivLeftEqAeval_3 (BinaryForms.monomialRow (a, 1) n) (B.grpOver H) ⊔ B.T.scale ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have hY := B.hGrpOverIdentity Γ
  have h1 := B.matrixAddApplyLe (pow_ne_zero n ha) (powDvdSupportMonomial_2 a e n) hY.1.1 hY.1.2.1
  rw [valuationEqUnder B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.xIdentity_19]
  apply (B.galoisConnectionInProof _).monotone_l
  have htrImpl : toF (𝔽 := 𝔽) (BinaryForms.trunc O n e) = BinaryForms.trunc 𝔽 n e := by
    ext i j
    simp only [toF, Matrix.map_apply, BinaryForms.trunc]
    split_ifs <;> simp
  calc B.optionEquivLeftEqAeval_3 (BinaryForms.trunc O n e) (B.grpOver Γ) ≤ B.grpOver (Γ.map (toF (𝔽 := 𝔽) (BinaryForms.trunc O n e))) := B.toLinearMapIdentity _ Γ
    _ = B.grpOver (Γ.map (BinaryForms.trunc 𝔽 n e)) := by rw [htrImpl]
    _ ≤ B.grpOver H := B.grpOver.monotone hJImpl

end ZeroFreeHalfPlane.Field.PairCondition

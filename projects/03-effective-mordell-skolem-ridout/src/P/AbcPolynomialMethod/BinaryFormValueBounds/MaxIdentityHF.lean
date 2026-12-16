module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtConditionCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.UnfoldMaxIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

theorem oneBound_353 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousSquarefreeCondition d F) : 1 ≤ IsOpenIsConnectedCondition F := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    have h := hF.2
    rw [map_zero] at h
    exact not_squarefree_zero h
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hF0)
  have h0 : F.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem maxIdentityHF : MvPolynomialCondition_28 := by
  intro n d C κ β _ hPos F hF x y hxy hNeInProof hFieldTermLeMul
  obtain ⟨G, u, v, hG, monicInProof_37, hu, huv, hvImpl, hcop, logHeightLeFinrank⟩ := maxIdentity_25 hF hxy
  obtain ⟨j, hj1, hjd, hj⟩ := addNeZero hG
  have hF' : IsHomogeneousSquarefreeCondition d (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) := mvPolynomialInProof_267 (Or.inr (by ring)) hG
  have h10Impl : optionEquivLeftEqAeval_2 (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [mvPolynomialEqAdd]
    simpa using hj
  have hxv : |x| ≤ v := hvImpl ▸ le_max_left _ _
  have hyv : |y| ≤ v := hvImpl ▸ le_max_right _ _
  have hv0Impl : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have hCardEqMulLeMul_2 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hFinrankIdentity_13 : (j : ℤ) ≤ d + 1 := by exact_mod_cast hjd
  have hd0Impl : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have hIsCoprimeEqPowLeft : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have hvalImpl : optionEquivLeftEqAeval_2 (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = optionEquivLeftEqAeval_2 F x y := by
    rw [mvPolynomialEqAdd, ← logHeightLeFinrank]
    congr 1 <;> ring
  have hLF : 1 ≤ IsOpenIsConnectedCondition F := oneBound_353 hF
  have hLocIdentity_5 : 0 < IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (oneBound_353 hF')
  have hSumNonnegIdentity_19 : 0 ≤ IsOpenIsConnectedCondition G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have logDiscr_23 : IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * IsOpenIsConnectedCondition F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have hMaxEqDivNonneg : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast hMaxEqDivNonneg
    calc IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * IsOpenIsConnectedCondition G := mvPolynomialLeMax_2 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * IsOpenIsConnectedCondition F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) monicInProof_37 hSumNonnegIdentity_19 (by positivity)
  have hMaxIdentity_13 : maxInProof_14 x y = (v : ℝ) := by
    simp only [maxInProof_14, hvImpl, Int.cast_max, Int.cast_abs]
  have hsh : ((arithmeticRoth_20 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold arithmeticRoth_20
    push_cast
    ring
  rw [hsh, hMaxIdentity_13] at hFieldTermLeMul
  rw [hMaxIdentity_13]
  have hLogLeR : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have hminImpl : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left hLogLeR
  have hC : (C : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [hminImpl]
    exact logLeH_2 hLF hLocIdentity_5 logDiscr_23 hFieldTermLeMul
  have key := hPos (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) hF' h10Impl v (u + j * v) hv0Impl (by linarith) hIsCoprimeEqPowLeft
    (by nlinarith) hw' (by rw [hvalImpl]; exact hNeInProof) hC
  rw [hminImpl, hvalImpl] at key
  exact key

end Arithmetic.Roth

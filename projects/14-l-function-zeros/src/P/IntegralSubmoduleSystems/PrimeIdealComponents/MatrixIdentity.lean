module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubFib

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework.BinaryForms Polynomial

theorem pEqRange_4 (p : ℤ[X]) (N : ℕ) (hp : p.degree < N) :
    p = ∑ s ∈ Finset.range N, C (p.coeff s) * X ^ s := by
  rcases eq_or_ne p 0 with h0 | h0
  · subst h0; simp
  · conv_lhs => rw [p.as_sum_range' N ((natDegree_lt_iff_degree_lt h0).2 hp)]
    exact Finset.sum_congr rfl fun s _ => (C_mul_X_pow_eq_monomial).symm

theorem coeffIdentity_223 (b p : ℤ[X]) (k r : ℕ) (hp : p.degree < k) :
    ∑ s : Fin k, (b * X ^ (s : ℕ)).coeff r * p.coeff s = (b * p).coeff r := by
  conv_rhs => rw [pEqRange_4 p k hp, Finset.mul_sum, finsetSum_coeff, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]

theorem coeffIdentity_290 (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) %ₘ b).coeff r * p.coeff s = (p %ₘ b).coeff r := by
  conv_rhs => rw [pEqRange_4 p N hp]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff,
    Fin.sum_univ_eq_sum_range (fun s => (X ^ s %ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← smul_eq_C_mul, map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul, mul_comm]

theorem coeffIdentity_333 (b p : ℤ[X]) (N r : ℕ) (hp : p.degree < N) :
    ∑ s : Fin N, (X ^ (s : ℕ) /ₘ b).coeff r * p.coeff s = (p /ₘ b).coeff r := by
  let F : ℤ[X] →+ ℤ[X] := AddMonoidHom.mk' (fun q => q /ₘ b) (fun q₁ q₂ => add_divByMonic q₁ q₂)
  have hF : ∀ q, F q = q /ₘ b := fun q => rfl
  conv_rhs => rw [pEqRange_4 p N hp, ← hF, map_sum, finsetSum_coeff]
  rw [Fin.sum_univ_eq_sum_range (fun s => (X ^ s /ₘ b).coeff r * p.coeff s) N]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hF, ← smul_eq_C_mul, smul_divByMonic, coeff_smul, smul_eq_mul, mul_comm]

theorem elimSplitEqJ (v : ℤ) (P J : ℕ) : (elimSplit v P J).Monic ∧ (elimSplit v P J).natDegree = J := by
  refine ⟨monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _, ?_⟩
  unfold elimSplit
  rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
  simp

theorem elimSplitEqJ_2 (v : ℤ) (P J : ℕ) : (elimSplit v P J).degree = J := by
  rw [degree_eq_natDegree (elimSplitEqJ v P J).1.ne_zero, (elimSplitEqJ v P J).2]

theorem matrixIdentity_478 (v : ℤ) (P J k : ℕ) :
    matrixInProof_442 J (k + J) * matrixInProof_330 (elimSplit v P J) J (k + J) +
        polyMulMatrix (elimSplit v P J) k (k + J) * matrixInProof_500 (elimSplit v P J) k (k + J) = 1 ∧
      matrixInProof_330 (elimSplit v P J) J (k + J) * matrixInProof_442 J (k + J) = 1 ∧
      matrixInProof_500 (elimSplit v P J) k (k + J) * polyMulMatrix (elimSplit v P J) k (k + J) = 1 ∧
      matrixInProof_330 (elimSplit v P J) J (k + J) * polyMulMatrix (elimSplit v P J) k (k + J) = 0 := by
  set b := elimSplit v P J with hBEqMatrix
  have hb : b.Monic := (elimSplitEqJ v P J).1
  have hbdImpl : b.degree = J := elimSplitEqJ_2 v P J
  have hbmImpl : ∀ p : ℤ[X], (b * p).degree = (J : WithBot ℕ) + p.degree := fun p => by
    rw [degree_mul, hbdImpl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r i
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply]
    have hmodImpl : (X ^ (i : ℕ) %ₘ b).degree < J := hbdImpl ▸ degree_modByMonic_lt _ hb
    have hQuotOfSizeGtAlgebraMap : (X ^ (i : ℕ) /ₘ b).degree < k := by
      by_cases hIMemRange : (i : ℕ) < J
      · rw [(divByMonic_eq_zero_iff hb).2 (by rw [degree_X_pow, hbdImpl]; exact_mod_cast hIMemRange), degree_zero]
        exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        rw [natDegree_divByMonic _ hb, natDegree_X_pow, (elimSplitEqJ v P J).2]
        exact_mod_cast (show (i : ℕ) - J < k by omega)
    have h1 : ∑ s : Fin J, matrixInProof_442 J (k + J) r s * matrixInProof_330 b J (k + J) s i = (X ^ (i : ℕ) %ₘ b).coeff r := by
      simp only [matrixInProof_442, matrixInProof_330, ite_mul, one_mul, zero_mul]
      by_cases hr : (r : ℕ) < J
      · rw [Finset.sum_eq_single ⟨r, hr⟩]
        · simp
        · intro s _ hs
          have hNeInProof : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hs (Fin.ext h.symm)
          simp [hNeInProof]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hmodImpl (by exact_mod_cast (not_lt.1 hr)))).symm
        · intro s _
          have hNeInProof : ¬ ((r : ℕ) = (s : ℕ)) := fun h => hr (h ▸ s.2)
          simp [hNeInProof]
    have h2 : ∑ s : Fin k, polyMulMatrix b k (k + J) r s * matrixInProof_500 b k (k + J) s i = (b * (X ^ (i : ℕ) /ₘ b)).coeff r :=
      coeffIdentity_223 b _ k r hQuotOfSizeGtAlgebraMap
    rw [h1, h2, ← coeff_add, modByMonic_add_div, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hX : ((X : ℤ[X]) ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [degree_X_pow]; exact_mod_cast (show (i : ℕ) < k + J by omega)
    have h := coeffIdentity_290 b (X ^ (i : ℕ)) (k + J) r hX
    have hs : ∀ s : Fin (k + J), matrixInProof_330 b J (k + J) r s * matrixInProof_442 J (k + J) s i =
        (X ^ (s : ℕ) %ₘ b).coeff r * (X ^ (i : ℕ) : ℤ[X]).coeff s := fun s => by
      simp only [matrixInProof_330, matrixInProof_442, coeff_X_pow]
    rw [Finset.sum_congr rfl fun s _ => hs s, h,
      (modByMonic_eq_self_iff hb).2 (by rw [degree_X_pow, hbdImpl]; exact_mod_cast i.2), coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [hbmImpl, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), matrixInProof_500 b k (k + J) r s * polyMulMatrix b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) /ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeffIdentity_333 b _ (k + J) r hd, mul_divByMonic_cancel_left _ hb, coeff_X_pow]
    simp only [Fin.ext_iff]
  · ext r i
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hd : (b * X ^ (i : ℕ)).degree < ((k + J : ℕ) : WithBot ℕ) := by
      rw [hbmImpl, degree_X_pow]; exact_mod_cast (show J + (i : ℕ) < k + J by omega)
    rw [show (∑ s : Fin (k + J), matrixInProof_330 b J (k + J) r s * polyMulMatrix b k (k + J) s i) =
        ∑ s : Fin (k + J), (X ^ (s : ℕ) %ₘ b).coeff r * (b * X ^ (i : ℕ)).coeff s from rfl,
      coeffIdentity_290 b _ (k + J) r hd,
      (modByMonic_eq_zero_iff_dvd hb).2 (dvd_mul_right _ _), coeff_zero]

theorem matrixIdentity_810 (v : ℤ) (P J k : ℕ) :
    matrixInProof_417 v P J (k + J) = matrixInProof_417 v P J J * matrixInProof_330 (elimSplit v P J) J (k + J) := by
  set b := elimSplit v P J with hBEqMatrix
  have hb : b.Monic := (elimSplitEqJ v P J).1
  ext j i
  rw [Matrix.mul_apply]
  set u : ℤ := v + (P : ℤ) * (j : ℕ) with hu
  have oneLeExpExp : b.eval u = 0 := by
    rw [hBEqMatrix, elimSplit, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu])
  have h := congrArg (eval u) (modByMonic_add_div (X ^ (i : ℕ)) b)
  rw [eval_add, eval_mul, oneLeExpExp, zero_mul, add_zero, eval_pow, eval_X] at h
  have hJImpl : 0 < J := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hb1 : b ≠ 1 := by
    intro h1
    have := (elimSplitEqJ v P J).2
    rw [← hBEqMatrix, h1, natDegree_one] at this
    omega
  have hlt : (X ^ (i : ℕ) %ₘ b).natDegree < J := by
    have := natDegree_modByMonic_lt (X ^ (i : ℕ)) hb hb1
    rwa [(elimSplitEqJ v P J).2] at this
  show u ^ (i : ℕ) = _
  rw [← h, eval_eq_sum_range' hlt,
    ← Fin.sum_univ_eq_sum_range (fun s => (X ^ (i : ℕ) %ₘ b).coeff s * u ^ s) J]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [matrixInProof_417, matrixInProof_330, ← hu]
  ring

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory

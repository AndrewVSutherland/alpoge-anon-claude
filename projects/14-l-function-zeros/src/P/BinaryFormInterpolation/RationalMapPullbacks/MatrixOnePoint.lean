module
public import P.BinaryFormInterpolation.RationalMapPullbacks.GenFam
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinLSeries.SubalgebraAbsoluteValueCondition.LeIInfIffHikTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.SubalgebraAbsoluteValueCondition

section Poly
variable {K : Type} [Field K]

private def matrixInProof_926 (w : K[X]) (e R N : ℕ) : Matrix (Fin N) (Fin (2 * R) × Fin e) K :=
  fun k p => (X ^ (p.2 : ℕ) * w ^ (p.1 : ℕ)).coeff k

private theorem coeffEqZero_17 {w : K[X]} {e : ℕ} (hw : X ^ e ∣ w) (r j k : ℕ) (hk : k < e * j + r) :
    (X ^ r * w ^ j).coeff k = 0 := by
  have h : X ^ (e * j + r) ∣ X ^ r * w ^ j := by
    rw [pow_add, pow_mul, mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw j)
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

private theorem coeffIdentity_400 (w₀ : K[X]) (e r j : ℕ) :
    (X ^ r * (X ^ e * w₀) ^ j).coeff (e * j + r) = w₀.coeff 0 ^ j := by
  have : X ^ r * (X ^ e * w₀) ^ j = w₀ ^ j * X ^ (e * j + r) := by ring
  have h := Polynomial.coeff_mul_X_pow (w₀ ^ j) (e * j + r) 0
  rw [zero_add] at h
  rw [this, h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private theorem polynomialEqCoeff_3 (u p : K[X]) {d : ℕ} (hp : p.natDegree < d) (l : ℕ) :
    ∑ m : Fin d, (u * X ^ (m : ℕ)).coeff l * p.coeff m = (u * p).coeff l := by
  conv_rhs => rw [p.as_sum_range' d hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

private theorem powDivisibility_42 {F G powDivisibility_110 : K[X]} {N : ℕ} (hinv : X ^ N ∣ powDivisibility_110 * F - 1) (r n i : ℕ) (hi : i < n) :
    X ^ N ∣ X ^ r * powDivisibility_110 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * powDivisibility_110) ^ i := by
  obtain ⟨m, hm, hn⟩ : ∃ m, n - 1 - i = m ∧ n - 1 = i + m := ⟨n - 1 - i, rfl, by omega⟩
  have : X ^ r * powDivisibility_110 ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * powDivisibility_110) ^ i =
      X ^ r * G ^ i * powDivisibility_110 ^ i * ((powDivisibility_110 * F) ^ m - 1 ^ m) := by
    rw [hm, hn]; ring
  rw [this]
  exact Dvd.dvd.mul_left (hinv.trans (sub_dvd_pow_sub_pow _ _ _)) _

end Poly

section Inv
variable {K : Type} [Field K]

private def finProdFinEquivFinCongr (e R : ℕ) : Fin (2 * R) × Fin e ≃ Fin (2 * (e * R)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem mulEqAdd_165 (e R : ℕ) (p : Fin (2 * R) × Fin e) :
    ((finProdFinEquivFinCongr e R p : Fin (2 * (e * R))) : ℕ) = e * p.1 + p.2 := by
  simp [finProdFinEquivFinCongr, finProdFinEquiv]
  ring

private theorem submoduleSystemEqOne (w₀ : K[X]) (hw₀ : w₀.coeff 0 ≠ 0) (e R : ℕ) :
    ∃ Ψ : Matrix (Fin (2 * R) × Fin e) (Fin (2 * (e * R))) K,
      Ψ * matrixInProof_926 (X ^ e * w₀) e R (2 * (e * R)) = 1 := by
  classical
  set σ := finProdFinEquivFinCongr e R
  set Φ' : Matrix (Fin (2 * (e * R))) (Fin (2 * (e * R))) K :=
    (matrixInProof_926 (X ^ e * w₀) e R (2 * (e * R))).submatrix id σ.symm with latticeInProof_18
  have htriImpl : Φ'.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < e * (σ.symm k).1 + (σ.symm k).2 := by
      have := mulEqAdd_165 e R (σ.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hik
    exact coeffEqZero_17 (dvd_mul_right _ _) _ _ _ hik'
  have hdetImpl : IsUnit Φ'.det := by
    rw [Matrix.det_of_isLowerTriangular _ htriImpl, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hi := mulEqAdd_165 e R (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    show (X ^ ((σ.symm i).2 : ℕ) * (X ^ e * w₀) ^ ((σ.symm i).1 : ℕ)).coeff i ≠ 0
    rw [hi, coeffIdentity_400]
    exact pow_ne_zero _ hw₀
  refine ⟨Φ'⁻¹.submatrix σ (Equiv.refl _), ?_⟩
  have hΦ : matrixInProof_926 (X ^ e * w₀) e R (2 * (e * R)) = Φ'.submatrix (Equiv.refl _) σ := by
    ext k p; simp [latticeInProof_18]
  rw [hΦ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ hdetImpl, Matrix.submatrix_one_equiv]

end Inv

section Lattice
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem iffUnfoldLeIInfIff {J : Type} [Fintype J] (A : J → M.Sub Unit) (B : M.Sub J) :
    B ≤ piSubspace A ↔ ∀ j, ∀ y ∈ B.1, (fun _ : Unit => y j) ∈ (A j).1 := by
  unfold piSubspace
  rw [le_iInf_iff]
  refine forall_congr' fun j => ?_
  constructor
  · intro h y hy
    have := SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mp (SubmoduleSystem.Sub.iffIffConst.mp h hy)
    convert this using 1
    funext u
    erw [arithmeticActionEqSum]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp
  · intro h
    refine SubmoduleSystem.Sub.iffIffConst.mpr fun y hy => SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.mpr ?_
    convert h y hy using 1
    funext u
    erw [arithmeticActionEqSum]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp

private theorem submoduleSystemLeMul {w : K[X]} {e R : ℕ} (hw : X ^ e ∣ w) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ)))
    (A : Fin e → M.Sub (Fin (2 * R))) (hA : ∀ r, A r ≤ mulEqPrime (v r) R) :
    (SubmoduleSystem.Sub.pi A).map (matrixInProof_926 w e R (2 * (e * R))) ≤ mulEqPrime u (e * R) := by
  unfold mulEqPrime
  rw [iffUnfoldLeIInfIff]
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy
  have hxs : ∀ p : Fin (2 * R) × Fin e, (fun _ : Unit => x p) ∈ ((v p.2).step ((R : ℝ) - ((p.1 : ℕ) : ℝ))).1 := by
    intro p
    have h1 := SubmoduleSystem.Sub.submoduleSystemIff.mp hx p.2
    have h2 := (iffUnfoldLeIInfIff _ _).mp (hA p.2) p.1 _ h1
    simpa using h2
  have : (fun _ : Unit => arithmeticAction M.W (matrixInProof_926 w e R (2 * (e * R))) x k) =
      ∑ p, matrixInProof_926 w e R (2 * (e * R)) k p • (fun _ : Unit => x p) := by
    funext t
    rw [arithmeticActionEqSum, Finset.sum_apply]
    rfl
  rw [this]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : (k : ℕ) < e * p.1 + p.2
  · have : matrixInProof_926 w e R (2 * (e * R)) k p = 0 := coeffEqZero_17 hw _ _ _ hp
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    exact SubmoduleSystem.Sub.iffIffConst.mp (hvu p.1 p.1.2 p.2 k k.2 (not_lt.mp hp)) (hxs p)

end Lattice

section ExpSymSubmoduleValuationSubringData
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem matrixEqOne_144 : toZeroMatrix ((0 : K) : OnePoint K) = 1 := by
  simp [toZeroMatrix, Matrix.one_fin_two]

private theorem matrixEqOne_3 (n : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) K) n = 1 := by
  ext i j
  simp [symPowMatrix, rowPolynomial, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem oneIdentity_11 (n : ℕ) : polyMulMatrix (1 : K[X]) n n = 1 := by
  ext i j
  simp [polyMulMatrix, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem famBound_2 (a : GradedFamily M) (n : ℕ) : a n ≤ a.famInProof_9 n := by
  unfold GradedFamily.famInProof_9
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun i => i.elim0) (le_iSup_of_le (fun i => i.elim0) le_rfl)))
  simp [oneIdentity_11]

private def matrixInProof_707 (w : K[X]) (e R : ℕ) (r : Fin e) : Matrix (Fin (2 * (e * R))) (Fin (2 * R)) K :=
  fun k j => (X ^ (r : ℕ) * w ^ (j : ℕ)).coeff k

private theorem matrixEqCoeff_10 (w : K[X]) {e R : ℕ} (hw : X ^ e ∣ w) (r : Fin e) (n : ℕ)
    (k : Fin (2 * (e * R))) (i : Fin n) :
    (matrixInProof_707 w e R r * trunc K (2 * R) n) k i =
      (X ^ (r : ℕ) * w ^ (i : ℕ)).coeff k := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * R
  · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj => by
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [trunc, this])]
    simp [trunc, matrixInProof_707]
  · rw [Fintype.sum_eq_zero _ (fun j => by
      have : (j : ℕ) ≠ i := by omega
      simp [trunc, this])]
    refine (coeffEqZero_17 hw _ _ _ ?_).symm
    have := k.2
    nlinarith

end ExpSymSubmoduleValuationSubringData

section truncInProof_3
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem truncEqCoeff_3 {F G powDivisibility_110 : K[X]} {N : ℕ} (hinv : X ^ N ∣ powDivisibility_110 * F - 1) (r n : ℕ)
    (k : Fin N) (i : Fin n) :
    (trunc K N ((X ^ r * powDivisibility_110 ^ (n - 1)).natDegree + (maxNatDegree F G * (n - 1) + 1)) *
      (polyMulMatrix (X ^ r * powDivisibility_110 ^ (n - 1)) (maxNatDegree F G * (n - 1) + 1)
        ((X ^ r * powDivisibility_110 ^ (n - 1)).natDegree + (maxNatDegree F G * (n - 1) + 1)) * matrixInProof_367 F G (maxNatDegree F G) n)) k i =
      (X ^ r * (G * powDivisibility_110) ^ (i : ℕ)).coeff k := by
  set u := X ^ r * powDivisibility_110 ^ (n - 1) with hu
  set d := maxNatDegree F G * (n - 1) + 1 with hd
  set p := G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) with hp
  have hpd : p.natDegree < d := by
    have hG : G.natDegree ≤ maxNatDegree F G := le_max_right _ _
    have hF : F.natDegree ≤ maxNatDegree F G := le_max_left _ _
    have hi : (i : ℕ) + (n - 1 - i) = n - 1 := by omega
    calc p.natDegree ≤ (i : ℕ) * G.natDegree + (n - 1 - i) * F.natDegree :=
          Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
      _ ≤ (i : ℕ) * maxNatDegree F G + (n - 1 - i) * maxNatDegree F G :=
          add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hF)
      _ = maxNatDegree F G * (n - 1) := by rw [← add_mul, hi, mul_comm]
      _ < d := Nat.lt_succ_self _
  have hcong : (u * p).coeff k = (X ^ r * (G * powDivisibility_110) ^ (i : ℕ)).coeff k := by
    have h := Polynomial.X_pow_dvd_iff.mp (powDivisibility_42 (G := G) hinv r n i i.2) k k.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    exact h
  rw [← hcong, Matrix.mul_apply]
  by_cases hk : (k : ℕ) < u.natDegree + d
  · rw [Fintype.sum_eq_single ⟨k, hk⟩ (fun l hl => by
      have : (k : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [trunc, this])]
    simp only [trunc, ite_true, one_mul, Matrix.mul_apply]
    rw [← polynomialEqCoeff_3 u p hpd]
    rfl
  · rw [Fintype.sum_eq_zero _ (fun l => by
      have : (k : ℕ) ≠ l := by omega
      simp [trunc, this])]
    refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    calc (u * p).natDegree ≤ u.natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ < u.natDegree + d := by omega
      _ ≤ k := not_lt.mp hk

end truncInProof_3

section truncInProof_2
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem matrixBound_256 (𝔟 : SaturatedFamily M) {F G powDivisibility_110 : K[X]} {e R : ℕ} (hw : X ^ e ∣ G * powDivisibility_110)
    (hinv : X ^ (2 * (e * R)) ∣ powDivisibility_110 * F - 1) (r : Fin e) :
    (𝔟.supportMemIdeal (toZeroMatrix ((0 : K) : OnePoint K)) (2 * R)).map (matrixInProof_707 (G * powDivisibility_110) e R r) ≤
      (genFam F G (maxNatDegree F G) 𝔟).supportMemIdeal (toZeroMatrix ((0 : K) : OnePoint K)) (2 * (e * R)) := by
  simp only [SaturatedFamily.supportMemIdeal, matrixEqOne_144, matrixEqOne_3, SubmoduleSystem.Sub.comapIffValuation_4]
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_le fun n => ?_
  rw [SubmoduleSystem.Sub.hIdentity]
  set u := X ^ (r : ℕ) * powDivisibility_110 ^ (n - 1) with hu
  set d := maxNatDegree F G * (n - 1) + 1 with hd
  refine le_trans ?_ (le_iSup _ (u.natDegree + d))
  have h1 : ((𝔟.b n).map (matrixInProof_367 F G (maxNatDegree F G) n)).map (polyMulMatrix u d (u.natDegree + d)) ≤
      (genFam F G (maxNatDegree F G) 𝔟).b (u.natDegree + d) := by
    refine le_trans ?_ (famBound_2 (famInProof_20 F G (maxNatDegree F G) 𝔟.b) _)
    unfold famInProof_20
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl))
  refine le_trans ?_ (SubmoduleSystem.Sub.monoIdentity _ h1)
  rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity]
  rw [Matrix.mul_assoc]
  refine le_of_eq (congrArg (fun t => SubmoduleSystem.Sub.map t (𝔟.b n)) ?_)
  ext k i
  rw [matrixEqCoeff_10 _ hw]
  exact (truncEqCoeff_3 (G := G) hinv (r : ℕ) n k i).symm

end truncInProof_2

section Main
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem submoduleSystemLeUniv (w : K[X]) {e R : ℕ} (A : Fin e → M.Sub (Fin (2 * R))) :
    (SubmoduleSystem.Sub.pi A).map (matrixInProof_926 w e R (2 * (e * R))) ≤
      Finset.univ.sup fun r => (A r).map (matrixInProof_707 w e R r) := by
  refine SubmoduleSystem.Sub.iffIffConst.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy
  have hsum : arithmeticAction M.W (matrixInProof_926 w e R (2 * (e * R))) x =
      ∑ r, arithmeticAction M.W (matrixInProof_707 w e R r) (fun j => x (j, r)) := by
    funext k
    rw [arithmeticActionEqSum, Finset.sum_apply]
    simp only [arithmeticActionEqSum]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hle : (A r).map (matrixInProof_707 w e R r) ≤ Finset.univ.sup fun r => (A r).map (matrixInProof_707 w e R r) :=
    Finset.le_sup (f := fun r => (A r).map (matrixInProof_707 w e R r)) (Finset.mem_univ r)
  exact SubmoduleSystem.Sub.iffIffConst.mp hle (SubmoduleSystem.Sub.specIffTop.mpr ⟨_, SubmoduleSystem.Sub.submoduleSystemIff.mp hx r, rfl⟩)

private theorem algebraMapMapRingHom {F G : K[X]} {e : ℕ}
    (hψ : onePoint_4 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (he : vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) = e)
    (he0 : e ≠ 0) :
    F.coeff 0 ≠ 0 ∧ ∃ G' : K[X], G = X ^ e * G' ∧ G'.coeff 0 ≠ 0 := by
  have hF : F.eval 0 ≠ 0 := by
    intro h
    simp [onePoint_4, matrixIdentity_3, h] at hψ
  rw [hψ] at he
  simp [vAdd, elimVAdd] at he
  refine ⟨by rwa [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have hG : G ≠ 0 := by
    rintro rfl
    simp at he
    exact he0 he.symm
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  simp only [map_zero, sub_zero, he] at hq hnd
  exact ⟨q, hq, fun h => hnd (Polynomial.X_dvd_iff.mpr h)⟩

private theorem matrixEqMul_5 {F : K[X]} (hF : F.coeff 0 ≠ 0) (N : ℕ) : ∃ powDivisibility_110 : K[X], X ^ N ∣ powDivisibility_110 * F - 1 := by
  have h : IsCoprime (X : K[X]) F :=
    (Polynomial.irreducible_X).coprime_iff_not_dvd.mpr fun h => hF (Polynomial.X_dvd_iff.mp h)
  obtain ⟨a, b, hab⟩ := h.pow_left (m := N)
  exact ⟨b, -a, by linear_combination hab⟩

end Main

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {F G : K[X]} {𝔟 : SaturatedFamily M}

theorem matrixOnePoint (hFG : IsCoprime F G) (hδ : 1 ≤ maxNatDegree F G) (hψ : onePoint_4 F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    {e : ℕ} (he : vAdd ((0 : K) : OnePoint K) (maxNatDegree F G) (elimVAdd (onePoint_4 F G ((0 : K) : OnePoint K)) F G) = e) (R : ℕ) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ))) :
    ∑ r : Fin e, FiniteMassSubmoduleSystem.rank (M := M) (𝔟.supportMemIdeal (toZeroMatrix ((0 : K) : OnePoint K)) (2 * R) ⊓ mulEqPrime (v r) R) ≤
      FiniteMassSubmoduleSystem.rank (M := M) ((genFam F G (maxNatDegree F G) 𝔟).supportMemIdeal (toZeroMatrix ((0 : K) : OnePoint K)) (2 * (e * R)) ⊓ mulEqPrime u (e * R)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ENNReal.toReal_nonneg
  obtain ⟨hF, G', hG', hMulZeroDistinct⟩ := algebraMapMapRingHom hψ he he0.ne'
  obtain ⟨powDivisibility_110, hinv⟩ := matrixEqMul_5 hF (2 * (e * R) + 1)
  have hinv' : X ^ (2 * (e * R)) ∣ powDivisibility_110 * F - 1 := (pow_dvd_pow X (Nat.le_succ _)).trans hinv
  have hCoeffDistinct_10 : powDivisibility_110.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff.mp hinv 0 (Nat.succ_pos _)
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one h
  set w₀ := G' * powDivisibility_110 with ofComplexInProof_10
  have hw : G * powDivisibility_110 = X ^ e * w₀ := by rw [hG', ofComplexInProof_10]; ring
  have hw₀ : w₀.coeff 0 ≠ 0 := by
    rw [ofComplexInProof_10, Polynomial.mul_coeff_zero]
    exact mul_ne_zero hMulZeroDistinct hCoeffDistinct_10
  obtain ⟨Ψ, hΨ⟩ := submoduleSystemEqOne w₀ hw₀ e R
  set A : Fin e → M.Sub (Fin (2 * R)) := fun r => 𝔟.supportMemIdeal (toZeroMatrix ((0 : K) : OnePoint K)) (2 * R) ⊓ mulEqPrime (v r) R
    with hA
  set Φ := matrixInProof_926 (X ^ e * w₀) e R (2 * (e * R)) with hΦ
  have submoduleSpanInProof_52 : (SubmoduleSystem.Sub.pi A).map Φ ≤ mulEqPrime u (e * R) :=
    submoduleSystemLeMul (dvd_mul_right _ _) v u hvu A fun r => inf_le_right
  have matrixInProof_954 : (SubmoduleSystem.Sub.pi A).map Φ ≤
      (genFam F G (maxNatDegree F G) 𝔟).supportMemIdeal (toZeroMatrix ((0 : K) : OnePoint K)) (2 * (e * R)) := by
    refine (submoduleSystemLeUniv _ A).trans (Finset.sup_le fun r _ => ?_)
    refine (SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans ?_
    have := matrixBound_256 𝔟 (powDivisibility_110 := powDivisibility_110) (by rw [hw]; exact dvd_mul_right _ _) hinv' r
    rwa [hw] at this
  calc ∑ r, FiniteMassSubmoduleSystem.rank (M := M) (A r) = FiniteMassSubmoduleSystem.rank (SubmoduleSystem.Sub.pi A : M.Sub (Fin (2 * R) × Fin e)) := (FiniteMassSubmoduleSystem.submoduleSystemEqSum A).symm
    _ = FiniteMassSubmoduleSystem.rank (M := M) (((SubmoduleSystem.Sub.pi A).map Φ).map Ψ) := by rw [SubmoduleSystem.Sub.hIdentity, hΨ, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ FiniteMassSubmoduleSystem.rank (M := M) ((SubmoduleSystem.Sub.pi A).map Φ) := FiniteMassSubmoduleSystem.subBound_3 _ _
    _ ≤ _ := FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_inf matrixInProof_954 submoduleSpanInProof_52)

end ArtinLSeries.SubalgebraAbsoluteValueCondition.LeIInfIffHikTheory

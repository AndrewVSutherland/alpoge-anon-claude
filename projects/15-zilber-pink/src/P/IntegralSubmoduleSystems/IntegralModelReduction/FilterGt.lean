module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ValuationLamCondition

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem truncIdentity_3 {K : Type} [Field K] {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) :
    trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem sumEqMul_16 {K : Type} [Field K] (e i : ℕ) (b : K) (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if i = k then b else 0) * f k) e]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem matrixIdentity_1347 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    symPowMatrix g (e + 1) * trunc K (e + 1) e = linearMulMatrix (g 1 0) (g 1 1) e * symPowMatrix g e := by
  ext i j
  have hj : (j : ℕ) < e := j.2
  set p : Polynomial K := rowPolynomial g 0 ^ (j : ℕ) * rowPolynomial g 1 ^ (e - 1 - j) with hp
  have hL : (symPowMatrix g (e + 1) * trunc K (e + 1) e) i j = (rowPolynomial g 1 * p).coeff i := by
    simp only [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [symPowMatrix, Fin.val_castSucc, ite_true, mul_one, he, pow_succ, hp]
      ring_nf
    · intro k _ hk
      have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  have hdegImpl : p.natDegree ≤ e - 1 := by
    have h0 : (rowPolynomial g 0).natDegree ≤ 1 := by
      unfold rowPolynomial; compute_degree
    have h1 : (rowPolynomial g 1).natDegree ≤ 1 := by
      unfold rowPolynomial; compute_degree
    calc p.natDegree ≤ (rowPolynomial g 0 ^ (j : ℕ)).natDegree + (rowPolynomial g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ h0) (Polynomial.natDegree_pow_le_of_le _ h1)
      _ = e - 1 := by omega
  have hR : (linearMulMatrix (g 1 0) (g 1 1) e * symPowMatrix g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp only [Matrix.mul_apply, linearMulMatrix, symPowMatrix, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, sumEqMul_16 e i (g 1 1) (fun k => p.coeff k)]
  have hlinImpl : rowPolynomial g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [hlinImpl, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hOneBound_31 : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hOneBound_31]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0Impl | hiposImpl
  · rw [hi0Impl, Polynomial.coeff_X_mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun k _ => by simp).symm
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    rw [hn, Polynomial.coeff_X_mul]
    have hNeInProof : n < e := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨n, hNeInProof⟩]
    · simp
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp

theorem matrixIdentity_907 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q e : ℕ) :
    matrixInProof_66 g q (e + 1) * linearMulMatrix (g 1 0) (g 1 1) e = matrixInProof_66 g q e := by
  have h1 : IsUnit (symPowMatrix g (e + 1)).det := isUnit_iff_ne_zero.2 (matrixNeZero_2 hg (e + 1))
  have h0 : IsUnit (symPowMatrix g e).det := isUnit_iff_ne_zero.2 (matrixNeZero_2 hg e)
  have key : (symPowMatrix g (e + 1))⁻¹ * linearMulMatrix (g 1 0) (g 1 1) e = trunc K (e + 1) e * (symPowMatrix g e)⁻¹ := by
    calc (symPowMatrix g (e + 1))⁻¹ * linearMulMatrix (g 1 0) (g 1 1) e
        = (symPowMatrix g (e + 1))⁻¹ * linearMulMatrix (g 1 0) (g 1 1) e * (symPowMatrix g e * (symPowMatrix g e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (symPowMatrix g (e + 1))⁻¹ * (linearMulMatrix (g 1 0) (g 1 1) e * symPowMatrix g e) * (symPowMatrix g e)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (symPowMatrix g (e + 1))⁻¹ * (symPowMatrix g (e + 1) * trunc K (e + 1) e) * (symPowMatrix g e)⁻¹ := by
          rw [matrixIdentity_1347]
      _ = trunc K (e + 1) e * (symPowMatrix g e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold matrixInProof_66
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, truncIdentity_3 (Or.inr (Nat.le_succ e))]

theorem matrixEqComapSubmodule_3 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (matrixInProof_66 (toZeroMatrix s) q e) = (S.comap (symPowMatrix (toZeroMatrix s) e)).map (trunc K q e) := by
  have hu : IsUnit (symPowMatrix (toZeroMatrix s) e).det :=
    isUnit_iff_ne_zero.2 (matrixNeZero_2 (by rw [matrixEqOne_2]; exact one_ne_zero) e)
  unfold matrixInProof_66
  rw [← SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem monotoneGtFamRes (𝔟 : SaturatedFamily M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) :
    Monotone fun e => (Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) q e) := by
  have hg : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := Z.famRes_2 𝔟 ((toZeroMatrix x) 1 0) ((toZeroMatrix x) 1 1) e
  calc (Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) q e)
      = ((Z.famRes 𝔟 e).map (linearMulMatrix ((toZeroMatrix x) 1 0) ((toZeroMatrix x) 1 1) e)).map
          (matrixInProof_66 (toZeroMatrix x) q (e + 1)) := by
        rw [SubmoduleSystem.Sub.hIdentity, matrixIdentity_907 hg]
    _ ≤ (Z.famRes 𝔟 (e + 1)).map (matrixInProof_66 (toZeroMatrix x) q (e + 1)) := SubmoduleSystem.Sub.monoIdentity _ hmul

theorem resSubLeRes {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) :
    Z.resSub_2 𝔟 x q ≤ (Z.resInProof_4 𝔟).supportMemIdeal (toZeroMatrix x) q := by
  refine iSup_le fun e => ?_
  rw [matrixEqComapSubmodule_3]
  unfold SaturatedFamily.supportMemIdeal
  exact le_iSup_of_le e (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.monotoneSetoid _ ((Z.resIdentity_11 h).2.2.2 e)))

theorem filterGt (𝔟 : SaturatedFamily M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) :
    Filter.Tendsto (fun e => FiniteMassSubmoduleSystem.rank (M := R) ((Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) q e)))
      Filter.atTop (nhds (FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q))) := by
  have hmono := Z.monotoneGtFamRes 𝔟 x q
  have hle : ∀ e, (Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) q e) ≤ Z.resSub_2 𝔟 x q :=
    fun e => le_iSup (fun e => (Z.famRes 𝔟 e).map (matrixInProof_66 (toZeroMatrix x) q e)) e
  obtain ⟨b, hb, ht⟩ := FiniteMassSubmoduleSystem.tendstoBound_6 _ hmono ⟨FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q), by
    rintro _ ⟨e, rfl⟩; exact FiniteMassSubmoduleSystem.strictMono_rank.monotone (hle e)⟩
  have h1 : FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q) ≤ FiniteMassSubmoduleSystem.rank b := FiniteMassSubmoduleSystem.strictMono_rank.monotone (iSup_le hb)
  have h2 : FiniteMassSubmoduleSystem.rank b ≤ FiniteMassSubmoduleSystem.rank (Z.resSub_2 𝔟 x q) :=
    le_of_tendsto' ht fun e => FiniteMassSubmoduleSystem.strictMono_rank.monotone (hle e)
  rwa [le_antisymm h2 h1] at ht

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field

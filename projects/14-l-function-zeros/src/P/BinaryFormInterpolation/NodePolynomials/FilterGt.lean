module

public import P.BinaryFormInterpolation.NodePolynomials.NodeSub
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.ResRed
public import P.RationalPointApproximation.TruncationBounds.ValuationLamCondition

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodePrimesTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

theorem matrixEqPolynomial_5 {K : Type} [Field K] (c : K) (e : ℕ) (i j : Fin e) :
    symPowMatrix !![1, -c; 0, 1] e i j = ((Polynomial.X - Polynomial.C c) ^ (j : ℕ)).coeff i := by
  have h0 : rowPolynomial !![1, -c; 0, 1] 0 = Polynomial.X - Polynomial.C c := by
    simp [rowPolynomial, sub_eq_add_neg]
  have h1 : rowPolynomial !![1, -c; 0, 1] 1 = 1 := by
    simp [rowPolynomial]
  simp only [symPowMatrix, h0, h1, one_pow, mul_one]

theorem rangeIdentity_293 {K : Type} [Field K] (c : K) (n i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((Polynomial.X - Polynomial.C c) ^ j).coeff i * ((n.choose j : K) * c ^ (n - j)) =
      if i = n then 1 else 0 := by
  have submoduleDep_17 : (Polynomial.X : K[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C c) ^ j * Polynomial.C ((n.choose j : K) * c ^ (n - j)) := by
    have hX : (Polynomial.X : K[X]) = (Polynomial.X - Polynomial.C c) + Polynomial.C c := by ring
    conv_lhs => rw [hX]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, C_pow, map_natCast]
    ring
  have h := congrArg (fun p : K[X] => p.coeff i) submoduleDep_17
  simp only [coeff_X_pow, finset_sum_coeff, coeff_mul_C] at h
  exact h.symm

theorem matrixEqOne_87 {K : Type} [Field K] (c : ℤ) (e : ℕ) :
    symPowMatrix !![1, -(c : K); 0, 1] e * intMatrixCast K (matrixInProof_304 c e e) = 1 := by
  ext i n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [matrixEqPolynomial_5, intMatrixCast, Matrix.map_apply, matrixInProof_304, Matrix.of_apply]
  push_cast
  let g : ℕ → K := fun j =>
    ((Polynomial.X - Polynomial.C (c : K)) ^ j).coeff (i : ℕ) * (((n : ℕ).choose j : K) * (c : K) ^ ((n : ℕ) - j))
  have hsum : ∑ j : Fin e, g j = ∑ j ∈ Finset.range (n + 1), g j := by
    rw [(Finset.sum_range g).symm]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
    · simp only [Finset.mem_range] at hj ⊢
      omega
    · simp only [Finset.mem_range, not_lt] at hj
      simp only [g]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  refine (hsum.trans (rangeIdentity_293 (c : K) (n : ℕ) (i : ℕ))).trans ?_
  simp [Fin.ext_iff]

theorem matrixIdentity_409 {K : Type} [Field K] (c : ℤ) (b e : ℕ) :
    intMatrixCast K (matrixInProof_304 c b e) = matrixInProof_66 !![1, -(c : K); 0, 1] b e := by
  have hinv : (symPowMatrix !![1, -(c : K); 0, 1] e)⁻¹ = intMatrixCast K (matrixInProof_304 c e e) :=
    Matrix.inv_eq_right_inv (matrixEqOne_87 c e)
  rw [matrixInProof_66, hinv]
  ext j n
  rw [Matrix.mul_apply]
  simp only [trunc, intMatrixCast, Matrix.map_apply, matrixInProof_304, Matrix.of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have : (j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · have hc : (n : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz : ∀ k : Fin e, (if (j : ℕ) = k then (1 : K) else 0) = 0 := fun k => by
      have : (j : ℕ) ≠ k := by omega
      simp [this]
    simp [hz, hc]

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem filterGt_6 (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hConstBound : 𝔟.HasFiniteDegree) (b : ℕ) (m : Fin k) :
    Filter.Tendsto (fun e => (A.pl ℓ).T.localRank (subInProof_127 F ℓ 𝔟 b e m)) Filter.atTop
      (nhds (b * 𝔟.rank - ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b)) := by
  have hkv : ZeroFreeHalfPlane.submatrixEqMul ℓ (F.node m : ZMod ℓ) = ((F.node m : ℤ) : AlgebraicClosureZMod ℓ) := by
    rw [ZeroFreeHalfPlane.submatrixEqMul, ZMod.natCast_val, ZMod.cast_intCast]
    exact dvd_refl _
  have hvImpl : toZeroMatrix (ZeroFreeHalfPlane.onePoint_9 ℓ (F.node m : ZMod ℓ)) = !![1, -((F.node m : ℤ) : AlgebraicClosureZMod ℓ); 0, 1] := by
    simp only [toZeroMatrix, ZeroFreeHalfPlane.onePoint_9, OnePoint.elim_some, hkv]
  have hrk : ∀ e, FiniteMassSubmoduleSystem.rank (M := (A.res ℓ).M) ((ZeroFreeHalfPlane.famRes ℓ 𝔟 e).map
      (matrixInProof_66 (toZeroMatrix (ZeroFreeHalfPlane.onePoint_9 ℓ (F.node m : ZMod ℓ))) b e)) = (A.pl ℓ).T.localRank (subInProof_127 F ℓ 𝔟 b e m) := by
    intro e
    rw [subInProof_127, ← ZeroFreeHalfPlane.resRed ℓ (matrixInProof_304 (F.node m) b e) (𝔟.b e), hvImpl, matrixIdentity_409]
    rfl
  have hlim : (b : ℝ) * 𝔟.rank - ZeroFreeHalfPlane.valuationIdentity ℓ 𝔟 (F.node m : ZMod ℓ) b =
      FiniteMassSubmoduleSystem.rank (ZeroFreeHalfPlane.resSub_2 ℓ 𝔟 (F.node m : ZMod ℓ) b) := by
    unfold ZeroFreeHalfPlane.valuationIdentity
    ring
  rw [hlim]
  exact (ZeroFreeHalfPlane.filterGt ℓ 𝔟 (F.node m : ZMod ℓ) b).congr hrk

end ArtinLSeries.NodeInterpolation.NodePrimesTheory

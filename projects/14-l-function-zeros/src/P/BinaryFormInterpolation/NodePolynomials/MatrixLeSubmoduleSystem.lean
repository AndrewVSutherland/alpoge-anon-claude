module
public import P.BinaryFormInterpolation.NodePolynomials.FilterGt
public import P.BinaryFormInterpolation.NodePolynomials.PadicValIntDistinct
public import P.BinaryFormInterpolation.NodePolynomials.UnivFilter
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SupportMonomialEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqFam
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.WithBotHomogenize

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodePrimesTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

namespace SumAntidiagonalEqSumRangeSuccCoeffTheory

theorem polynomialEqCoeff_3 {K : Type} [CommRing K] (Q G : K[X]) {n r : ℕ} (hr : r < n) :
    ∑ j : Fin n, (Q * Polynomial.X ^ (j : ℕ)).coeff r * G.coeff j = (Q * G).coeff r := by
  rw [mul_comm Q G, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => G.coeff a * Q.coeff c)]
  simp only [Fin.sum_univ_eq_sum_range (fun j => (Q * Polynomial.X ^ j).coeff r * G.coeff j) n]
  simp_rw [coeff_mul_X_pow', ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun j => j ≤ r) = Finset.range (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem supportMonomialIdentity_9 {K : Type} [CommRing K] (Q R : K[X]) (n : ℕ) :
    polyMulMatrix Q n n * polyMulMatrix R n n = polyMulMatrix (Q * R) n n := by
  ext r i
  simp only [Matrix.mul_apply, polyMulMatrix]
  rw [polynomialEqCoeff_3 Q (R * Polynomial.X ^ (i : ℕ)) r.2, mul_assoc]

theorem matrixIdentity_871 (q : ℤ[X]) (e e' : ℕ) :
    intMatrixCast ℚ (polyMulMatrix q e e') = polyMulMatrix (q.map (Int.castRingHom ℚ)) e e' := by
  rw [← BinaryForms.matrixIdentity_66]
  rfl

theorem matrixLeSubmoduleSystem {R : Type} [CommRing R] {N : SubmoduleSystem R} {ι J : Type} [Fintype ι] [Fintype J]
    [DecidableEq ι] [DecidableEq J] (v : J) (T : J → N.Sub ι) :
    (T v).map (selImpl R (fun i : ι => (i, v)))ᵀ ≤ SubmoduleSystem.Sub.pi T := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [arithmeticActionEqSum, Finset.sum_eq_single i]
    · simp [selImpl, Matrix.transpose_apply]
    · intro c _ hc
      simp [selImpl, Matrix.transpose_apply, Ne.symm hc]
    · simp
  · have h0 : (fun i => arithmeticAction N.W (selImpl R (fun i : ι => (i, v)))ᵀ x (i, j)) = 0 := by
      funext i
      rw [arithmeticActionEqSum]
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [selImpl, Matrix.transpose_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem selEqOne_5 {b k : ℕ} (m : Fin k) :
    matrixInProof_358 (Fin b) m * (selImpl ℤ (fun i : Fin b => (i, m)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, m)]
  · by_cases h : i = i' <;> simp [matrixInProof_358, selImpl, Matrix.transpose_apply, h]
  · intro c _ hc
    simp [matrixInProof_358, selImpl, Matrix.transpose_apply, hc]
  · simp

theorem lowEqZero_6 {b k : ℕ} (m : Fin k) :
    low (Fin b) m * (selImpl ℤ (fun i : Fin b => (i, m)))ᵀ = 0 := by
  ext p i
  rw [low, Matrix.diagonal_mul]
  by_cases h : p = (i, m)
  · subst h
    simp
  · simp [selImpl, Matrix.transpose_apply, h]

theorem selEqNode {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k) (b e : ℕ) (v : Fin k) :
    selImpl ℤ (fun i : Fin b => (i, v)) * F.matrixInProof_231 b e = matrixInProof_304 (F.node v) b e := by
  ext j n
  rw [Matrix.mul_apply, Finset.sum_eq_single (j, v)]
  · simp [selImpl, NodeInjInjectiveNodeData.matrixInProof_231, matrixInProof_304]
  · intro c _ hc
    simp [selImpl, hc]
  · simp

end SumAntidiagonalEqSumRangeSuccCoeffTheory

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

namespace SumAntidiagonalEqSumRangeSuccCoeffTheory

theorem aevalIdentityIdentity_6 (m : Fin k) : F.E.g m = !![1, -(F.node m : ℚ); 0, 1] := by
  rw [F.E.cast m, F.hZModIdentity_3 m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ArtinLSeries.NodeInterpolation.zMod_9, intMatrixCast]

theorem matrixBound_234 (𝔟 : SaturatedFamily A.M) (b e : ℕ) (m : Fin k) :
    (𝔟.b e).map (intMatrixCast ℚ (matrixInProof_304 (F.node m) b e)) ≤ 𝔟.supportMemIdeal (F.E.g m) b := by
  rw [matrixIdentity_409, ← aevalIdentityIdentity_6 F m, matrixInProof_66, ← SubmoduleSystem.Sub.hIdentity]
  have hu : IsUnit (symPowMatrix (F.E.g m) e).det :=
    isUnit_iff_ne_zero.mpr (BinaryForms.ValInjValAddNatTheory.matrixNeZero_2 (F.E.det m) e)
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]
  unfold SaturatedFamily.supportMemIdeal
  exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (F.E.g m) e)).map (trunc ℚ b e)) e

end SumAntidiagonalEqSumRangeSuccCoeffTheory

open SumAntidiagonalEqSumRangeSuccCoeffTheory in
theorem grpOverMonotoneLe (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) (m : Fin k) :
    subInProof_127 F ℓ 𝔟 b e m ≤ subInProof_130 F ℓ 𝔟 b m :=
  (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone (matrixBound_234 F 𝔟 b e m))

open SumAntidiagonalEqSumRangeSuccCoeffTheory in
theorem submoduleSystemBound_11 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b e : ℕ) :
    subInProof_133 F ℓ 𝔟 b e ≤ SubmoduleSystem.Sub.pi (subInProof_130 F ℓ 𝔟 b) := by
  rw [SubmoduleSystem.Sub.subEqUniv]
  refine Finset.le_inf fun v _ => ?_
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff]
  unfold subInProof_133
  rw [SubmoduleSystem.Sub.hIdentity, selEqNode]
  exact grpOverMonotoneLe F ℓ 𝔟 b e v

open SumAntidiagonalEqSumRangeSuccCoeffTheory in
theorem submoduleSystemBound_14 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) (b i : ℕ) :
    subInProof_15 F ℓ 𝔟 b i ≤ SubmoduleSystem.Sub.pi (subInProof_130 F ℓ 𝔟 b) := by
  unfold subInProof_15
  refine SubmoduleSystem.Sub.subBound_5 fun v => ?_
  unfold subInProof_130
  refine (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone ?_)
  rw [matrixIdentity_871]
  exact 𝔟.chartMatrixLe (F.E.det v) _ b

open SumAntidiagonalEqSumRangeSuccCoeffTheory CompEqSumLeftXPowCompTheory in
theorem matrixLeSubmoduleSystem_2 (ℓ : Nat.Primes) (𝔟 : SaturatedFamily A.M) {b i : ℕ} (hbiImpl : b ≤ i) {e' e : ℕ}
    (he : e' + k * b ≤ e) (m : Fin k) :
    (subInProof_127 F ℓ 𝔟 b e' m ⊔ (subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix (univErase_5 F b i m) b b)).map
        (polyMulMatrix (univFilter_17 F b m) b b) ≤
      ((subInProof_133 F ℓ 𝔟 b e ⊔ subInProof_15 F ℓ 𝔟 b i) ⊓ SubmoduleSystem.Sub.comap (low (Fin b) m) ⊥).map
        (matrixInProof_358 (Fin b) m) := by
  have hB : (A.realize ℓ (𝔟.b e')).map (polyMulMatrix (univFilter_50 F b m) e' e) ≤ A.realize ℓ (𝔟.b e) := by
    refine (A.map_realize_le ℓ _ _).trans ((A.realize ℓ).monotone ?_)
    rw [matrixIdentity_871]
    refine BinaryForms.ComapEqTruncTheory.eqZeroOrPosSubsingletonLe 𝔟.sat.mul fun j hj => ?_
    exact lt_of_le_of_lt (by simpa using Polynomial.natDegree_map_le)
      (univFilterLtE F b he m j hj)
  rw [SubmoduleSystem.Sub.subDirectSumSubmodules]
  refine sup_le ?_ ?_
  · have h1 : (A.realize ℓ (𝔟.b e')).map (F.matrixInProof_231 b e * polyMulMatrix (univFilter_50 F b m) e' e) ≤ subInProof_133 F ℓ 𝔟 b e := by
      unfold subInProof_133
      rw [← SubmoduleSystem.Sub.hIdentity]
      exact SubmoduleSystem.Sub.monoIdentity _ hB
    have h2 : (A.realize ℓ (𝔟.b e')).map (F.matrixInProof_231 b e * polyMulMatrix (univFilter_50 F b m) e' e) ≤
        SubmoduleSystem.Sub.comap (low (Fin b) m) ⊥ := by
      rw [← SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.hIdentity, ← Matrix.mul_assoc,
        lowEqZero_5 F b he m, SubmoduleSystem.Sub.matrixEqBot]
    calc (subInProof_127 F ℓ 𝔟 b e' m).map (polyMulMatrix (univFilter_17 F b m) b b) =
          ((A.realize ℓ (𝔟.b e')).map (F.matrixInProof_231 b e * polyMulMatrix (univFilter_50 F b m) e' e)).map (matrixInProof_358 (Fin b) m) := by
          unfold subInProof_127
          rw [SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.hIdentity, ← Matrix.mul_assoc, matrixIdentity_795 F b he m]
      _ ≤ _ := SubmoduleSystem.Sub.monoIdentity _ (le_inf (h1.trans le_sup_left) h2)
  · have h1 : ((subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix (polynomialNode F i m) b b)).map (selImpl ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        subInProof_15 F ℓ 𝔟 b i :=
      matrixLeSubmoduleSystem m (fun v => (subInProof_130 F ℓ 𝔟 b v).map (polyMulMatrix (polynomialNode F i v) b b))
    have h2 : ((subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix (polynomialNode F i m) b b)).map (selImpl ℤ (fun j : Fin b => (j, m)))ᵀ ≤
        SubmoduleSystem.Sub.comap (low (Fin b) m) ⊥ := by
      rw [← SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.hIdentity, lowEqZero_6, SubmoduleSystem.Sub.matrixEqBot]
    calc ((subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix (univErase_5 F b i m) b b)).map (polyMulMatrix (univFilter_17 F b m) b b) =
          (((subInProof_130 F ℓ 𝔟 b m).map (polyMulMatrix (polynomialNode F i m) b b)).map
            (selImpl ℤ (fun j : Fin b => (j, m)))ᵀ).map (matrixInProof_358 (Fin b) m) := by
          have hM : matrixInProof_358 (Fin b) m * ((selImpl ℤ (fun j : Fin b => (j, m)))ᵀ * polyMulMatrix (polynomialNode F i m) b b) =
              polyMulMatrix (univFilter_17 F b m) b b * polyMulMatrix (univErase_5 F b i m) b b := by
            rw [← Matrix.mul_assoc, selEqOne_5, Matrix.one_mul, supportMonomialIdentity_9, polynomialNodeEqMul F hbiImpl m]
          simp only [SubmoduleSystem.Sub.hIdentity]
          rw [hM]
      _ ≤ _ := SubmoduleSystem.Sub.monoIdentity _ (le_inf (h1.trans le_sup_right) h2)

end ArtinLSeries.NodeInterpolation.NodePrimesTheory

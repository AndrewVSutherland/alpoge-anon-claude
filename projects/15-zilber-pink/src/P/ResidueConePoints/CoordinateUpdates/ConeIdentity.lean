module

public import P.ResidueConePoints.CoordinateUpdates.MatrixCard
public import P.LogMeasureWeights.ConePointAverages.CardIdentity
public import P.GaloisReductionEstimates.RationalBoxSums.InsertIdentity
public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.CoordinateUpdates.PowLeDist
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.OnePointForallMemMap
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.ECoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem coneIdentity_13 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (r : OnePoint (ZMod p)) : radius (fibZMod p N z r) = radius (Cone.subfieldInvFun N z) := by
  unfold fibZMod Cone.subfieldInvFun
  rw [submoduleIdentity_7 p _ _ (onePointEmbedding p r)]


open Classical in
theorem coneBound_3 (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (hMatrixNonneg_2 : 0 ≤ matrixInProof_20)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    (E E'' : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω)
    (hE'' : IsUniformLocal fun ω α => E'' α ω)
    (hsh : ∀ (s : ZMod (p ^ n)) α, eventProbability (fun ω => submoduleZMod_3 E none (some (.inr j)) s α ω ≠
      submoduleZMod_3 E'' none (some (.inr j)) s α ω) ≤ 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ)
    (N' : Finset (OnePoint (ZMod p))) (u : W.M.F) (hu : radius u ≤ 2 * matrixInProof_20 * T) :
    radius (Cone.subfieldInvFun N' (Function.update (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) OnePoint.infty u)) ^ 2 ≤
      radius (Cone.subfieldInvFun N' (Function.update (onePoint_5 (coneSubmoduleZMod S n b E'' none (some (.inr j)))) OnePoint.infty u))
              ^ 2 + 16 * N'.card ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * binEntropyBound (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * τ with hε
  set φ := binEntropyBound ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have hConstantCoeffEqZero : 0 ≤ φ := Real.sqrt_nonneg _
  have hT0Impl : 0 ≤ T := by linarith
  have hLamBound_3 : ∀ α, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, b α 0 μ ≤ matrixInProof_20.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMatrixNonneg_2]; exact hMatrixBound_2 α 0 μ
  have hCardEqBy : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * binEntropyBound ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T := by
      rw [Real.sqrt_le_left hT0Impl]; nlinarith
    have h2 : binEntropyBound ε (n * Real.log p) ≤ φ := by
      simp only [hφ, binEntropyBound]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) hT0Impl
  have hdist : ∀ s : ℤ, dist (coneSubmoduleZMod S n b E none (some (.inr j)) s) (coneSubmoduleZMod S n b E'' none (some (.inr j)) s) ≤
      4 * matrixInProof_20 * T * φ := by
    intro s
    have := distLeCard_2 S b hb hLamBound_3 (i := none) (j := some (.inr j)) (by simp) hE hE'' hε0 (by linarith) hsh s
    rw [Real.coe_toNNReal _ hMatrixNonneg_2] at this
    calc _ ≤ _ := this
      _ ≤ 4 * matrixInProof_20 * (T * φ) := by gcongr
      _ = _ := by ring
  have sqrtLog_7 : ∀ (E₀ : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod (p ^ n)), (IsUniformLocal fun ω α => E₀ α ω) → ∀ s : ℤ,
      radius (coneSubmoduleZMod S n b E₀ none (some (.inr j)) s) ≤ matrixInProof_20 * T := by
    intro E₀ distInProof_12 s
    have hu := zModToFunGt (i := none) (j := some (.inr j)) (by simp) distInProof_12 (s : ZMod (p ^ n))
    have := Cone.sqrtBound_2 S hb hLamBound_3 hu
    rw [Real.coe_toNNReal _ hMatrixNonneg_2] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hMatrixNonneg_2)
    rw [Real.sqrt_le_left hT0Impl]
    have : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) hT0Impl
    nlinarith
  set z := Function.update (onePoint_5 (coneSubmoduleZMod S n b E none (some (.inr j)))) OnePoint.infty u with hz
  set kInProof_2 := Function.update (onePoint_5 (coneSubmoduleZMod S n b E'' none (some (.inr j)))) OnePoint.infty u with complexInProof_12
  have distMvPolynomial : ∀ v, dist (z v) (kInProof_2 v) ≤ 4 * matrixInProof_20 * T * φ := by
    intro v
    cases v with
    | infty => simp [hz, complexInProof_12]; positivity
    | coe w =>
      simp only [hz, complexInProof_12, Function.update_of_ne (OnePoint.coe_ne_infty w), onePoint_5]
      exact hdist _
  have hznImpl : ∀ v, radius (z v) + radius (kInProof_2 v) ≤ 4 * matrixInProof_20 * T := by
    intro v
    cases v with
    | infty => simp [hz, complexInProof_12]; linarith
    | coe w =>
      simp only [hz, complexInProof_12, Function.update_of_ne (OnePoint.coe_ne_infty w), onePoint_5]
      change radius (coneSubmoduleZMod S n b E none (some (.inr j)) (w.val : ℤ)) +
        radius (coneSubmoduleZMod S n b E'' none (some (.inr j)) (w.val : ℤ)) ≤ _
      have := sqrtLog_7 E hE (w.val : ℤ)
      have := sqrtLog_7 E'' hE'' (w.val : ℤ)
      have : 0 ≤ matrixInProof_20 * T := mul_nonneg hMatrixNonneg_2 hT0Impl
      linarith
  have key := powLeDist_3 N' z kInProof_2 OnePoint.infty
  rw [coneIdentity_13, coneIdentity_13] at key
  have hs1 : ∑ v ∈ N', dist (z v) (kInProof_2 v) ≤ N'.card * (4 * matrixInProof_20 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => distMvPolynomial v
  have hs2Impl : ∑ v ∈ N', (radius (z v) + radius (kInProof_2 v)) ≤ N'.card * (4 * matrixInProof_20 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hznImpl v
  have hValueNeZero_23 : 0 ≤ ∑ v ∈ N', dist (z v) (kInProof_2 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hprodImpl := mul_le_mul hs1 hs2Impl (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [hprodImpl, key]

open Classical in
theorem coneIdentity_15 {N : Finset (OnePoint (ZMod p))} {w : OnePoint (ZMod p)} (hw : w ∉ N)
    (z : OnePoint (ZMod p) → W.M.F) {Γ₁ Γ Θ : Type} [Fintype Γ] {T : MixedSampleSpace → Γ₁} {R : MixedSampleSpace → Γ} {Z₀ : MixedSampleSpace → Θ}
    (hT : Loc T) (aevalInProof_82 : IsUniformLocal R) (hi : Indep Z₀ R) (hTR : Indep T R) (hfix : ∀ v ∈ N, IsFixedByStabilizer Z₀ (z v))
    (updateInProof_20 : IsDeterminedBy T Z₀) (t : ℝ≥0) :
    radius (Cone.subfieldInvFun (insert w N) (Function.update z w (t • entropyFiltration W T))) ^ 2 + (t : ℝ) ^ 2 * H R =
      radius (Cone.subfieldInvFun (insert w N) (Function.update z w (t • entropyFiltration W (pairVariables T R)))) ^ 2 := by
  rw [← coneIdentity_13 _ _ w, ← coneIdentity_13 _ _ w]
  unfold fibZMod
  have hNBound_6 : onePointEmbedding (K := PrimeFieldClosure p) p w ∉ N.map (onePointEmbedding p) := by rw [Finset.mem_map']; exact hw
  have hCastToBlocks : ∀ v ∈ N.map (onePointEmbedding (K := PrimeFieldClosure p) p), IsFixedByStabilizer Z₀ (z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) := by
    intro v hvImpl
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hvImpl
    rw [OnePointMeasurableRealToNNRealTheory.invFunEqU]; exact hfix v' hv'
  have key := insertIdentity_2 p (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))
    hNBound_6 hT aevalInProof_82 hi hCastToBlocks updateInProof_20 t (onePointEmbedding p w)
  have hmapImpl : (insert w N).map (onePointEmbedding (K := PrimeFieldClosure p) p) = insert (onePointEmbedding p w) (N.map (onePointEmbedding p)) := Finset.map_insert _ w N
  have hlab : ∀ u : W.M.F, ∀ v ∈ insert (onePointEmbedding (K := PrimeFieldClosure p) p w) (N.map (onePointEmbedding p)),
      Function.update z w u (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v) =
        Function.update (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) (onePointEmbedding p w) u v := by
    intro u v hvImpl
    rcases Finset.mem_insert.1 hvImpl with rfl | hvImpl
    · simp [OnePointMeasurableRealToNNRealTheory.invFunEqU]
    · obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hvImpl
      have hNeInProof : v' ≠ w := by rintro rfl; exact hw hv'
      rw [OnePointMeasurableRealToNNRealTheory.invFunEqU, Function.update_of_ne hNeInProof, Function.update_of_ne, OnePointMeasurableRealToNNRealTheory.invFunEqU]
      exact fun h => hNeInProof ((onePointEmbedding (K := PrimeFieldClosure p) p).injective h)
  rw [hmapImpl, rangeConditionOnePointEq p _ _ _ _ (hlab _), rangeConditionOnePointEq p _ _ _ _ (hlab _), ← key]
  rw [(entropyFiltration_pair_and_orthogonal_of_indep (W := W) hTR).1, boxIdentity]

end ZeroFreeHalfPlane.ECoeToNNRealTheory

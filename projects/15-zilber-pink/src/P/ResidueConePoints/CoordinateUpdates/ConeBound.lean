module
public import P.ResidueConePoints.CoordinateUpdates.ConeRange
public import P.ResidueConePoints.CoordinateUpdates.Submodule
public import P.ResidueConePoints.CoordinateUpdates.OnePointLeInsert
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant


@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction BinaryForms ZeroFreeHalfPlane.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D)
  {n : ℕ} {T matrixInProof_20 : ℝ} {I : Type} [Fintype I] [DecidableEq I] (b : I → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))
  {i j : I}

namespace ENatCastValTheory

theorem updateOfNeEq_2 {σ : Type} [DecidableEq σ] {m : ℕ} {X Y : σ → MixedSampleSpace → ZMod m} {ω ω' : MixedSampleSpace}
    (h : ∀ α, X α ω = Y α ω') (i j : σ) (c : ZMod m) (α : σ) :
    submoduleZMod_3 X i j c α ω = submoduleZMod_3 Y i j c α ω' := by
  by_cases hα : α = i
  · rw [hα]; simp [submoduleZMod_3, h]
  · simp [submoduleZMod_3, Function.update_of_ne hα, h]

theorem updateOfNeEq {σ : Type} [DecidableEq σ] {m : ℕ} (X : σ → MixedSampleSpace → ZMod m) {i j : σ} (hij : i ≠ j)
    (c : ZMod m) (α : σ) (ω : MixedSampleSpace) : submoduleZMod_3 (submoduleZMod_3 X i j c) i j (-c) α ω = X α ω := by
  by_cases hα : α = i
  · rw [hα]; simp [submoduleZMod_3, Function.update_of_ne hij.symm]
  · simp [submoduleZMod_3, Function.update_of_ne hα]

theorem sumBound_4 {ι : Type} (s : Finset ι) (A : ι → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, eventProbability (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (ExportDependsOnTheory.valueEqZero_26 fun ω ⟨k, hk, _⟩ => by simp at hk)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := A a) (C := fun ω => ∃ k ∈ s, A k ω) fun ω h1 h2 h3 => ?_).trans
      (add_le_add le_rfl ih)
    obtain ⟨k, hk, hA⟩ := h3
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h1 hA
    · exact h2 ⟨k, hk, hA⟩

theorem elimEqSubmoduleZMod (hij : i ≠ j) (E : I → MixedSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    submoduleZMod_3 E i j (s.elim 0 fun s => (s : ZMod (p ^ n))) (s.elim j fun _ => i) = submoduleZMod_31 E i j s := by
  rcases s with _ | s
  · funext ω; simp [submoduleZMod_3, submoduleZMod_31, Function.update_of_ne hij.symm]
  · funext ω; simp [submoduleZMod_3, submoduleZMod_31]

theorem elimIdentity_31 (s : Option ℤ) :
    ((s.elim j fun _ => i) = i ∨ (s.elim j fun _ => i) = j) ∧
      ((s.elim i fun _ => j) = i ∨ (s.elim i fun _ => j) = j) := by
  rcases s with _ | s <;> simp

theorem elimDistinct_3 (hij : i ≠ j) (s : Option ℤ) : (s.elim i fun _ => j) ≠ (s.elim j fun _ => i) := by
  rcases s with _ | s
  · exact hij
  · exact hij.symm

theorem matrixConditionGtElim (hij : i ≠ j) (G : I → MixedSampleSpace → ZMod (p ^ n)) (s : Option ℤ) :
    MatrixCondition_2 (submoduleZMod_3 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) i)
      (submoduleZMod_3 G i j (-(s.elim 0 fun s => (s : ZMod (p ^ n)))) j) (onePointZMod_18 p s)
      (G (s.elim j fun _ => i)) (G (s.elim i fun _ => j)) := by
  rcases s with _ | s
  · refine ⟨!![0, 1; 1, 0], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, submoduleZMod_3, Function.update_of_ne hij.symm]
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, submoduleZMod_3]
    · simp [onePointZMod, onePointZMod_18, submoduleZMod_3, Function.update_of_ne hij.symm]
  · refine ⟨!![1, (s : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, submoduleZMod_3, Function.update_of_ne hij.symm]
    · funext ω; simp [natDegreeNeEval, Fin.sum_univ_two, submoduleZMod_3, Function.update_of_ne hij.symm]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Units.val_one, one_mul]; exact congrArg (digitAt p 0) (Subsingleton.elim _ _)
      · rw [zModIdentity_12, zModIdentity_12, Units.val_one, one_mul]
        simp [onePointZMod, onePointZMod_18, submoduleZMod_3, Function.update_of_ne hij.symm, map_add, map_mul, map_intCast,
          ZMod.natCast_val]

open Classical in
theorem coneBound_4 (hij : i ≠ j) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T) (hcard : (Fintype.card I : ℝ) ≤ T)
    (hb : ∀ α, MeasurableCondition n (b α)) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20) (hMatrixNonneg_2 : 0 ≤ matrixInProof_20)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCardLeG : 8 * Fintype.card I * τ ≤ 1 / 2)
    (E E'' : I → MixedSampleSpace → ZMod (p ^ n)) (hE : IsUniformLocal fun ω α => E α ω) (hE'' : IsUniformLocal fun ω α => E'' α ω)
    (hsh : ∀ (s : ZMod (p ^ n)) α, eventProbability (fun ω => submoduleZMod_3 E i j s α ω ≠ submoduleZMod_3 E'' i j s α ω) ≤
      8 * Fintype.card I * τ)
    (N' : Finset (OnePoint (ZMod p))) (w : OnePoint (ZMod p)) (u : W.M.F) (hu : radius u ≤ 2 * matrixInProof_20 * T) :
    radius (Cone.subfieldInvFun N' (Function.update (onePoint_5 (coneSubmoduleZMod S n b E i j)) w u)) ^ 2 ≤
      radius (Cone.subfieldInvFun N' (Function.update (onePoint_5 (coneSubmoduleZMod S n b E'' i j)) w u)) ^ 2 +
        16 * N'.card ^ 2 * matrixInProof_20 ^ 2 * T ^ 2 * binEntropyBound (8 * Fintype.card I * τ) (3 * T ^ 2) := by
  set ε := 8 * (Fintype.card I : ℝ) * τ with hε
  set φ := binEntropyBound ε (3 * T ^ 2) with hφ
  have hε0 : 0 ≤ ε := by positivity
  have hConstantCoeffEqZero : 0 ≤ φ := Real.sqrt_nonneg _
  have hT0Impl : 0 ≤ T := by linarith
  have hLamBound_3 : ∀ α, ∀ μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange p, b α 0 μ ≤ matrixInProof_20.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hMatrixNonneg_2]; exact hMatrixBound_2 α 0 μ
  have hCardEqBy : √(Fintype.card I : ℝ) * binEntropyBound ε (n * Real.log p) ≤ T * φ := by
    have h1 : √(Fintype.card I : ℝ) ≤ T := by
      rw [Real.sqrt_le_left hT0Impl]; nlinarith
    have h2 : binEntropyBound ε (n * Real.log p) ≤ φ := by
      simp only [hφ, binEntropyBound]
      apply Real.sqrt_le_sqrt
      have : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) hT0Impl
  have hdist : ∀ s : ℤ, dist (coneSubmoduleZMod S n b E i j s) (coneSubmoduleZMod S n b E'' i j s) ≤ 4 * matrixInProof_20 * T * φ := by
    intro s
    have := distLeCard_2 S b hb hLamBound_3 hij hE hE'' hε0 (by linarith) hsh s
    rw [Real.coe_toNNReal _ hMatrixNonneg_2] at this
    calc _ ≤ _ := this
      _ ≤ 4 * matrixInProof_20 * (T * φ) := by gcongr
      _ = _ := by ring
  have sqrtLog_7 : ∀ (E₀ : I → MixedSampleSpace → ZMod (p ^ n)), (IsUniformLocal fun ω α => E₀ α ω) → ∀ s : ℤ,
      radius (coneSubmoduleZMod S n b E₀ i j s) ≤ matrixInProof_20 * T := by
    intro E₀ distInProof_12 s
    have hu := zModToFunGt hij distInProof_12 (s : ZMod (p ^ n))
    have := Cone.sqrtBound_2 S hb hLamBound_3 hu
    rw [Real.coe_toNNReal _ hMatrixNonneg_2] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hMatrixNonneg_2)
    rw [Real.sqrt_le_left hT0Impl]
    have : (Fintype.card I : ℝ) * n * Real.log p ≤ T * T := by
      rw [mul_assoc]; exact mul_le_mul hcard hn (by positivity) hT0Impl
    nlinarith
  set z := Function.update (onePoint_5 (coneSubmoduleZMod S n b E i j)) w u with hz
  set kInProof_2 := Function.update (onePoint_5 (coneSubmoduleZMod S n b E'' i j)) w u with complexInProof_12
  have distMvPolynomial : ∀ v, dist (z v) (kInProof_2 v) ≤ 4 * matrixInProof_20 * T * φ := by
    intro v
    by_cases hvImpl : v = w
    · rw [hvImpl, hz, complexInProof_12, Function.update_self, Function.update_self, dist_self]; positivity
    rw [hz, complexInProof_12, Function.update_of_ne hvImpl, Function.update_of_ne hvImpl]
    cases v with
    | infty => show dist (0 : W.M.F) 0 ≤ _; rw [dist_self]; positivity
    | coe v0 => exact hdist _
  have hznImpl : ∀ v, radius (z v) + radius (kInProof_2 v) ≤ 4 * matrixInProof_20 * T := by
    intro v
    by_cases hvImpl : v = w
    · rw [hvImpl, hz, complexInProof_12, Function.update_self, Function.update_self]; linarith
    rw [hz, complexInProof_12, Function.update_of_ne hvImpl, Function.update_of_ne hvImpl]
    cases v with
    | infty =>
      have h0 : radius (0 : W.M.F) = 0 := dist_self _
      show radius (0 : W.M.F) + radius (0 : W.M.F) ≤ _
      rw [h0]; nlinarith [mul_nonneg hMatrixNonneg_2 hT0Impl]
    | coe v0 =>
      change radius (coneSubmoduleZMod S n b E i j (v0.val : ℤ)) + radius (coneSubmoduleZMod S n b E'' i j (v0.val : ℤ)) ≤ _
      have := sqrtLog_7 E hE (v0.val : ℤ)
      have := sqrtLog_7 E'' hE'' (v0.val : ℤ)
      have : 0 ≤ matrixInProof_20 * T := mul_nonneg hMatrixNonneg_2 hT0Impl
      linarith
  have key := powLeDist_3 N' z kInProof_2 OnePoint.infty
  rw [ECoeToNNRealTheory.coneIdentity_13, ECoeToNNRealTheory.coneIdentity_13] at key
  have hs1 : ∑ v ∈ N', dist (z v) (kInProof_2 v) ≤ N'.card * (4 * matrixInProof_20 * T * φ) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => distMvPolynomial v
  have hs2Impl : ∑ v ∈ N', (radius (z v) + radius (kInProof_2 v)) ≤ N'.card * (4 * matrixInProof_20 * T) := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ N') => hznImpl v
  have hValueNeZero_23 : 0 ≤ ∑ v ∈ N', dist (z v) (kInProof_2 v) := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hprodImpl := mul_le_mul hs1 hs2Impl (Finset.sum_nonneg fun v _ => add_nonneg dist_nonneg dist_nonneg)
    (by positivity)
  nlinarith [hprodImpl, key]

end ENatCastValTheory

end ZeroFreeHalfPlane.Field

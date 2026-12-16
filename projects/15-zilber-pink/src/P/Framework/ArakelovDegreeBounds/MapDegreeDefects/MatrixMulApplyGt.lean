module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Count

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace NestShrinkNestData
universe u
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

section Action
variable {R : Type} [CommRing R]

theorem arithmeticActionEqSum {W : Type u} [AddCommGroup W] [Module R W] {κ : Type} (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    arithmeticAction W t x k = ∑ i, t k i • x i := rfl

theorem arithmeticActionIdentity {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} (s : Matrix μ κ R) (t : Matrix κ ι R)
    (x : ι → W) : arithmeticAction W (s * t) x = arithmeticAction W s (arithmeticAction W t x) := ArithmeticProofFramework.arithmeticActionIdentity s t x

theorem arithmeticActionEqEval {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x : ι → W) :
    arithmeticAction W (1 : Matrix ι ι R) x = x := ArithmeticProofFramework.arithmeticActionEqEval x

variable {M : SubmoduleSystem.{u} R}

theorem specIffTop {t : Matrix κ ι R} {S : M.Sub ι} {y : κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arithmeticAction M.W t x = y := Iff.rfl

theorem submoduleSystemIffArithmeticAction {t : Matrix κ ι R} {S : M.Sub κ} {x : ι → M.W} :
    x ∈ (S.comap t).1 ↔ arithmeticAction M.W t x ∈ S.1 := Iff.rfl

theorem iffIff {S S' : M.Sub ι} {x : ι → M.W} : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

theorem subIff_3 {x : ι → M.W} : x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R

theorem directSumSubmodulesIffInl {S : M.Sub ι} {S' : M.Sub κ} {x : ι ⊕ κ → M.W} :
    x ∈ (S.directSum S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

omit [Fintype ι] in
theorem sIdentity_6 {S S' : M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := SubmoduleSystem.Sub.ext h

theorem hIdentity (s : Matrix μ κ R) (t : Matrix κ ι R) (S : M.Sub ι) : (S.map t).map s = S.map (s * t) := SubmoduleSystem.Sub.hIdentity s t S

theorem matrixEqS [DecidableEq ι] (S : M.Sub ι) : S.map (1 : Matrix ι ι R) = S := SubmoduleSystem.Sub.matrixEqS S

theorem submoduleSystemEqBot_6 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : M.Sub ι) : S ⊓ SubmoduleSystem.Sub.comap t ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot R).2 ?_
  have h0 : arithmeticAction M.W t x = 0 := (Submodule.mem_bot R).1 hx.2
  calc x = arithmeticAction M.W (s * t) x := by rw [h, ArithmeticProofFramework.arithmeticActionEqEval]
    _ = 0 := by rw [ArithmeticProofFramework.arithmeticActionIdentity, h0, map_zero]

theorem sEqBot [IsEmpty ι] (S : M.Sub ι) : S = ⊥ :=
  SubmoduleSystem.Sub.ext fun x => by rw [Subsingleton.elim x 0]; exact iff_of_true (zero_mem _) (zero_mem _)

theorem relBound_54 (N : MeasuredSubmoduleSystem.{u} R) [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (X Y : N.toSubmoduleSystem.Sub ι) : N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  classical
  have hk : (⊥ : N.toSubmoduleSystem.Sub κ).comap t = ⊥ := by
    simpa using submoduleSystemEqBot_6 (M := N.toSubmoduleSystem) h (⊤ : N.toSubmoduleSystem.Sub ι)
  have hY : (Y.map t).comap t = Y := by rw [SubmoduleSystem.Sub.algebraMapEqI, hk, sup_bot_eq]
  have h1 := N.rel_map t X (Y.map t)
  have h2 := N.rel_map (1 : Matrix κ κ R) (X.map t) (Y.map t)
  rw [SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.comapIffValuation_4] at h2
  rw [← h2, h1, hY]

theorem valueNonneg_5 {N : FiniteMassSubmoduleSystem.{u} R} (S : N.Sub ι) : 0 ≤ FiniteMassSubmoduleSystem.rank S := ENNReal.toReal_nonneg

theorem subBound_3 {N : FiniteMassSubmoduleSystem.{u} R} (t : Matrix κ ι R) (S : N.Sub ι) : FiniteMassSubmoduleSystem.rank (M := N) (S.map t) ≤ FiniteMassSubmoduleSystem.rank S := FiniteMassSubmoduleSystem.subBound_3 t S

theorem addZero {N : FiniteMassSubmoduleSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (S : N.Sub ι) : FiniteMassSubmoduleSystem.rank (M := N) (S.map t) = FiniteMassSubmoduleSystem.rank S := by
  have e := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t S
  rw [submoduleSystemEqBot_6 (M := N.toSubmoduleSystem) h S, FiniteMassSubmoduleSystem.rank_bot, add_zero] at e
  exact e.symm

end Action

omit [Fintype ι] [Fintype μ] in
theorem mulIdentity_45 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

omit [Fintype ι] in
theorem matrixEqOne_10 [DecidableEq ι] : intMatrixCast ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrixEqOne_24 [DecidableEq ι] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ s : Matrix ι κ ℚ, s * intMatrixCast ℚ g = 1 := by
  classical
  have hZImpl : LinearIndependent ℤ (intMatrixCast ℚ g).col := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : g.mulVec c = g.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext k
      have hk := congrFun hc k
      simp only [Finset.sum_apply, intMatrixCast, zsmul_eq_mul, Pi.zero_apply] at hk
      exact_mod_cast
        (by simpa [Matrix.mulVec, dotProduct, mul_comm] using hk : ((g.mulVec c k : ℤ) : ℚ) = 0)
    exact fun i => congrFun (hg h0) i
  have hQ : Function.Injective (intMatrixCast ℚ g).mulVec :=
    Matrix.mulVec_injective_iff.2 ((LinearIndependent.iff_fractionRing ℤ ℚ).1 hZImpl)
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' (intMatrixCast ℚ g))
    (LinearMap.ker_eq_bot.2 fun x y hxy => hQ (by simpa [Matrix.toLin'_apply] using hxy))
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (intMatrixCast ℚ g), ← LinearMap.toMatrix'_comp, hf, LinearMap.toMatrix'_id]

variable {A : ArithmeticGaussianGeometry}
open ArithmeticGaussianGeometry

theorem mulIdentity_204 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : rationalImage s (rationalImage t S) = rationalImage (s * t) S := by
  simp only [ArithmeticGaussianGeometry.rationalImage, SubmoduleSystem.Sub.hIdentity, mulIdentity_45]

theorem addZeroEq {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteMassSubmoduleSystem.rank (rationalImage g S) = FiniteMassSubmoduleSystem.rank S := by
  classical exact (matrixEqOne_24 hg).elim fun _ hs => addZero hs S

theorem primesENNRealEqZero [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal t S = 0 := by simp [ArithmeticGaussianGeometry.globalImageDefectENNReal, ArithmeticGaussianGeometry.localImageDefectENNReal_eq_zero_of_leftInverse _ h S]

theorem primesBound {f₁ f₂ g₁ g₂ : Nat.Primes → ℝ≥0∞} (h : ∀ ℓ, f₁ ℓ + f₂ ℓ ≤ g₁ ℓ + g₂ ℓ) :
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f₂ ℓ ≤
    ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₁ ℓ + ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * g₂ ℓ := by
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h ℓ) zero_le

theorem mulLeAdd_21 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal (s * t) S ≤ A.globalImageDefectENNReal s (rationalImage t S) + A.globalImageDefectENNReal t S := by
  unfold ArithmeticGaussianGeometry.globalImageDefectENNReal
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (ArithmeticGaussianGeometry.localImageDefectENNReal_mul_le ℓ s t S) zero_le

private theorem mulEqOne_17 (R : Type) [CommRing R] {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : κ ≃ ι) :
    reindexMatrix R e * reindexMatrix R e.symm = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i')]
  · simp [reindexMatrix, Matrix.one_apply, eq_comm]
  · intro k _ hk; simp [reindexMatrix, Ne.symm hk]
  · simp

theorem matrixMulApplyGt (e : κ ≃ ι) {t : Matrix κ ι ℤ} (ht : t = reindexMatrix ℤ e.symm) {S : A.M.Sub ι}
    {a : κ → ℝ} {c : κ → ℕ} {X y} (h : A.SubNilIsEmptyNilCases κ (rationalImage t S) a c X y) :
    A.globalImageDefectENNReal t S = 0 ∧ A.SubNilIsEmptyNilCases ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  subst ht
  refine ⟨primesENNRealEqZero (mulEqOne_17 ℤ e) S, ?_⟩
  have hc : intMatrixCast ℚ (reindexMatrix ℤ e.symm) = reindexMatrix ℚ e.symm := by
    ext k i; simp only [intMatrixCast, reindexMatrix, Matrix.map_apply]; split_ifs <;> simp
  have hS : ArithmeticGaussianGeometry.reindexSubspace e (rationalImage (reindexMatrix ℤ e.symm) S) = S := by
    show SubmoduleSystem.Sub.map (reindexMatrix ℚ e) (SubmoduleSystem.Sub.map (intMatrixCast ℚ (reindexMatrix ℤ e.symm)) S) = S
    rw [SubmoduleSystem.Sub.hIdentity, hc, mulEqOne_17, SubmoduleSystem.Sub.matrixEqS]
  exact hS ▸ h.cardLeFactorial e

end NestShrinkNestData
end ArithmeticProofFramework

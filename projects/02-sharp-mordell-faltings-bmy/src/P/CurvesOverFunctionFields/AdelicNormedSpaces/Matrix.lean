import P.CurvesOverFunctionFields.AdelicNormedSpaces.BotTopBound

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'} {w : Ω}

def matrixInProof_252 (r : ℕ) (w : Ω) : Matrix (Fin (r + r)) (Fin (r + r)) Ω :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 1 1 0 (w • 1))

theorem matrixEqDet_10 (w : Ω) : (matrixInProof_252 r w).det = w ^ r := by
  simp [matrixInProof_252, Matrix.det_fromBlocks_zero₂₁]

theorem botTopEqMatrix (f : Fin r → V) (f' : Fin r → V') (w : Ω) (k : Fin (r + r)) :
    botTop f f' w k = ∑ l, matrixInProof_252 r w k l • appendInProof_4 f f' l := by
  rw [appendEqNatAdd]
  induction k using Fin.addCases with
  | left i =>
    simp only [botTop, matrixInProof_252, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_left,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    simp [Matrix.one_apply]
  | right i =>
    simp only [botTop, matrixInProof_252, Matrix.reindex_apply, Matrix.submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    simp [Matrix.one_apply]

theorem integralIdentityEqDet_3 (hN : ContinuousEtaleCoordinatesCondition Ω (V × V') (V × V') b) {μ : V × V' → ℝ≥0}
    (appendInProof_8 : UnivSupCondition b μ (botTop f f' w)) (hf : UnivSupCondition b ν f) (hf' : UnivSupCondition b ν' f') (hw0 : w ≠ 0) (n : ℕ)
    (u : Fin n → V × V') (hu : LinearIndependent Ω u)
    (hmem : ∀ i, u i ∈ Submodule.span Ω (Set.range (botTop f f' w))) (hn : n = r + r) :
    logLeNatAbs (integralIdentity Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u) - logLeNatAbs (integralIdentity Ω μ u) = r * logLeNatAbs (b w) := by
  subst hn
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).mp (hmem i)
  have hu' : u = fun i => ∑ k, M i k • botTop f f' w k := funext fun i => (hM i).symm
  have h1 : integralIdentity Ω μ u = b (Matrix.of M).det := by
    rw [hu', ← hN.integralIdentityEqProd μ (r + r) _ (Matrix.of M) appendInProof_8]
    rfl
  have h2 : integralIdentity Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) u = b (Matrix.of M * matrixInProof_252 r w).det := by
    rw [← hN.integralIdentityEqProd _ (r + r) _ _ (appendGt_3 hf hf')]
    congr 1
    rw [hu']
    funext i
    simp only [botTopEqMatrix, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul, Matrix.of_apply]
    exact Finset.sum_comm
  have hdetImpl : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hv0Impl
    funext i
    refine Fintype.linearIndependent_iff.mp hu v ?_ i
    rw [hu']
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hvImpl k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [this, zero_smul]
  rw [h1, h2, Matrix.det_mul, matrixEqDet_10, map_mul, map_pow,
    mulBoundInProof_5 ((b.ne_zero_iff).mpr hdetImpl) (pow_ne_zero _ ((b.ne_zero_iff).mpr hw0)), subEqCard_2]
  ring

theorem submoduleIdentity_125 (hG : ProjectiveVarietiesCondition_2) (hN : ContinuousEtaleCoordinatesCondition Ω (V × V') (V × V') b) (hf : UnivSupCondition b ν f)
    (hf' : UnivSupCondition b ν' f') (hw0 : w ≠ 0) (hw : b w ≤ 1) {A : Set (V × V')}
    (hA₁ : ∀ k, botTop f f' w k ∈ A)
    (hA₂ : A ⊆ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')))
    (hSumIdentity_5 : ∀ p ∈ A, ∃ a x : Fin r → Ω, p = (∑ i, a i • f i, ∑ i, x i • f' i) ∧
      ∀ i, b (x i) ≤ 1 ∧ b (a i - x i) ≤ b w) :
    Submodule.span Ω A = (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')) ∧
      PeriodPairMatrixPrimData b (expLen b A) ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) ∧
      drop (fun p : V × V' => ν p.1 ⊔ ν' p.2) (expLen b A)
        ((Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f'))) = r * logLeNatAbs (b w) ∧
      ∀ p ∈ (Submodule.span Ω (Set.range f)).prod (Submodule.span Ω (Set.range f')),
        ν p.1 ⊔ ν' p.2 ≤ expLen b A p ∧ b w * expLen b A p ≤ ν p.1 ⊔ ν' p.2 := by
  have appendInProof_8 := expLenBotTop hG hf hf' hw0 hA₁ hSumIdentity_5
  have hspanImpl := submoduleIdentity_176 f f' hw0
  rw [← hspanImpl]
  refine ⟨le_antisymm ((Submodule.span_le.mpr hA₂).trans hspanImpl.ge)
    (Submodule.span_mono (Set.range_subset_iff.mpr hA₁)), ⟨r + r, _, rfl, appendInProof_8⟩, ?_, ?_⟩
  · have : FiniteDimensional Ω (Submodule.span Ω (Set.range (botTop f f' w))) :=
      FiniteDimensional.span_of_finite Ω (Set.finite_range _)
    unfold drop
    exact integralIdentityEqDet_3 hN appendInProof_8 hf hf' hw0 _ _ (linearIndependentEqW _).1 (framePreMembership _) (PeriodPairMatrixPrimData.finrankIdentity_3 appendInProof_8 rfl)
  · intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
    exact botTopBound appendInProof_8 hf hf' hw c

end Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory

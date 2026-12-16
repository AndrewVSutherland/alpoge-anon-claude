module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Index
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ToFunElim

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable (A : ArithmeticGaussianGeometry)

open Classical in
def matrixInProof_280 {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive SubNilIsEmptyNilCases : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : SubNilIsEmptyNilCases ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι)
      (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      SubNilIsEmptyNilCases ι' (rationalImage (matrixInProof_280 e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      SubNilIsEmptyNilCases ι S a c (A.globalImageDefectENNReal (matrixInProof_280 e v) S + X)
        (y + a (e none) * (FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (rationalImage (matrixInProof_280 e v) S)) - Real.log (1 + c (e none)))

def binEntropyInProof {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * FiniteMassSubmoduleSystem.rank (U j) + Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ}
  {X : ℝ≥0∞} {y : ℝ}

private theorem subringConditionMatrix [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    SubringCondition_2.ArithmeticCondition (matrixInProof_280 e v) (SubringCondition_2.matrixInProof_419 e) (SubringCondition_2.elimMatrix_4 e v) (SubringCondition_2.matrixInProof_336 e) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i k
  · simp [Matrix.mul_apply, matrixInProof_280, SubringCondition_2.matrixInProof_419, Matrix.one_apply, ← e.sum_comp,
      Fintype.sum_option]
  · simp [Matrix.mul_apply, matrixInProof_280, SubringCondition_2.matrixInProof_287, SubringCondition_2.elimMatrix_4, ← e.sum_comp, Fintype.sum_option]
  · obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨k, rfl⟩ := e.surjective k
    cases i <;> cases k <;>
      simp [Matrix.mul_apply, matrixInProof_280, SubringCondition_2.matrixInProof_419, SubringCondition_2.matrixInProof_287, SubringCondition_2.elimMatrix_4, SubringCondition_2.matrixInProof_336,
        Matrix.one_apply]

private theorem SubNilIsEmptyNilCases.unfold (h : A.SubNilIsEmptyNilCases ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ),
      SubringCondition_2.SubMatrixLamScoreData S a c X y v T lam := by
  classical
  induction h with
  | nil ι S a c => exact ⟨0, 0, fun _ => S, 0, SubringCondition_2.SubMatrixLamScoreData.aevalEqZero_2 S a c⟩
  | step e v S a c X y hvImpl _ ih =>
    obtain ⟨n, w, T, lam, hT⟩ := ih
    exact ⟨_, _, _, _, SubringCondition_2.SubMatrixLamScoreData.logGtRec e (subringConditionMatrix e v) hvImpl hT⟩

theorem SubNilIsEmptyNilCases.logBound_24 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.stepSubspaces)
    (h : A.SubNilIsEmptyNilCases ι (BinaryForms.piSubspace U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.binEntropyInProof U a := by
  obtain ⟨n, v, T, lam, hT⟩ := h.unfold
  exact hT.logBound_24 hU

omit [Fintype ι] in
private theorem matrixEqSubmatrix_5 {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * reindexMatrix R e = t.submatrix id e := by
  classical
  ext i j
  simp [Matrix.mul_apply, reindexMatrix]

private theorem subMatrixEq_3 (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (reindexSubspace e S) = FiniteMassSubmoduleSystem.rank S := by
  refine le_antisymm (FiniteMassSubmoduleSystem.subBound_3 _ _) ?_
  simpa only [AnalyticOnNhdBallMapsToKroneckerData.sIdentity_14 rfl] using FiniteMassSubmoduleSystem.subBound_3 (reindexMatrix ℚ e.symm) (reindexSubspace e S)

theorem SubNilIsEmptyNilCases.cardLeFactorial (h : A.SubNilIsEmptyNilCases ι S a c X y) (e : ι ≃ κ) :
    A.SubNilIsEmptyNilCases κ (reindexSubspace e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  cases h with
  | nil => haveI := e.symm.isEmpty; exact SubNilIsEmptyNilCases.nil κ _ _ _
  | step p v S a c X y hvImpl hX =>
    have h₁ : rationalImage (matrixInProof_280 (p.trans e) v) (reindexSubspace e S) = rationalImage (matrixInProof_280 p v) S := by
      simp only [rationalImage, reindexSubspace, SubmoduleSystem.Sub.hIdentity]
      congr 1
      rw [matrixEqSubmatrix_5]
      ext j k
      simp [intMatrixCast, matrixInProof_280]
    have h₂ : A.globalImageDefectENNReal (matrixInProof_280 (p.trans e) v) (reindexSubspace e S) = A.globalImageDefectENNReal (matrixInProof_280 p v) S := by
      simp only [globalImageDefectENNReal]
      congr 1
      funext ℓ
      rw [← A.submatrixIdentity_4 ℓ e (Equiv.refl _) (matrixInProof_280 p v) S]
      rfl
    have := SubNilIsEmptyNilCases.step (p.trans e) v (reindexSubspace e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using hvImpl) (by rw [h₁]; simpa using hX)
    rw [h₁, h₂, subMatrixEq_3] at this
    simpa using this

theorem SubNilIsEmptyNilCases.shift (h : A.SubNilIsEmptyNilCases ι S a c X y) (α : ℝ) :
    A.SubNilIsEmptyNilCases ι S (fun j => a j + α) c X (y + α * FiniteMassSubmoduleSystem.rank S) := by
  induction h with
  | nil ι S a c =>
    rw [AnalyticOnNhdBallMapsToKroneckerData.sIdentity_2 S ⊥, FiniteMassSubmoduleSystem.rank_bot, mul_zero, add_zero]
    exact SubNilIsEmptyNilCases.nil ι _ _ _
  | step e v S a c X y hvImpl _ ih =>
    convert SubNilIsEmptyNilCases.step e v S (fun j => a j + α) c X _ (fun j hj => by linarith [hvImpl j hj]) ih
      using 1
    ring

private theorem logBound_31 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity)
    (by push_cast; nlinarith [m.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)])

theorem SubNilIsEmptyNilCases.countImpl (h : A.SubNilIsEmptyNilCases ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.SubNilIsEmptyNilCases ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, SubNilIsEmptyNilCases.nil ι _ _ _⟩
  | step e v S a c X y hvImpl _ ih =>
    obtain ⟨y', hy', hC⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, SubNilIsEmptyNilCases.step e v S a (fun j => c j + c' j) X y' hvImpl ?_⟩
    · have := logBound_31 (c (e none)) (c' (e none))
      rw [SubringCondition_2.inlEqSum_2 e]
      linarith
    · convert hC using 2
      dsimp only
      ring

end ArithmeticGaussianGeometry
end ArithmeticProofFramework

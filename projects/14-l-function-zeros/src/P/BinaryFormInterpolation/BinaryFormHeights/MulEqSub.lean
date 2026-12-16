module

public import P.BinaryFormInterpolation.BinaryFormHeights.SigToF

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open DetOfLowerTriangularToDualLtToDualTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem mulEqSub_8 {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (u : Fin k → h.W.M.F) (b : ℕ)
    (hu : ∀ v, BinaryForms.IsIntegerStepWithin (u v) b) :
    ∃ σ : Fin (k * b) ⊕ (Fin (evalIdentity k b) ⊕ Fin (k * b)) ≃ Fin (evalIdentity k (2 * b)),
      subEvalIdentity h E u (2 * b) =
        ((⊤ : h.W.M.Sub (Fin (k * b))).directSum ((subEvalIdentity h E u b).directSum (⊥ : h.W.M.Sub (Fin (k * b))))).map
          (reindexMatrix L σ) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨sig 0 b, ?_⟩
    apply SubmoduleSystem.Sub.ext
    intro x
    have hx : x = 0 := funext fun i => absurd i.2 (by simp [evalIdentity])
    subst hx
    exact ⟨fun _ => Submodule.zero_mem _, fun _ => Submodule.zero_mem _⟩
  refine ⟨sig k b, ?_⟩
  have hbot : ∀ v (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ v (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hb0Impl : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hu2 : ∀ v, BinaryForms.IsIntegerStepWithin (u v) (2 * b) := fun v =>
    ⟨(hu v).1, htop v _ (by push_cast; linarith), hbot v _ (by push_cast; linarith)⟩
  have hG : ∀ c, (∀ v, BinaryForms.IsIntegerStepWithin (u v) c) →
      subEvalIdentity h E u c = SubmoduleSystem.Sub.comap (toF (bbImpl E c)) (⨅ v, subInProof_90 E u v (c : ℤ) (evalIdentity k c)) := fun c hc => by
    unfold subEvalIdentity
    rw [gamEqEvalIdentity h E u c hc]
  let Z : ℕ → h.W.M.Sub Unit := fun j => if j < b then ⊥ else ⊤
  have complexInProof_15 : Monotone Z := by
    intro i j hij
    by_cases hj : j < b
    · have hi : i < b := lt_of_le_of_lt hij hj
      simp only [Z, hi, hj, if_true, le_refl]
    · simp only [Z, hj, if_false]
      exact le_top
  have hCsubN : ∀ v, subInProof_90 E u v ((2 * b : ℕ) : ℤ) (evalIdentity k (2 * b)) ≤ BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) Z (evalIdentity k (2 * b)) :=
    fun v => supportMonomialBound_3 (E.g v) (U := fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ))) (U' := Z)
      (fun j => by
        by_cases hj : j < b
        · simp only [Z, hj, if_true]
          refine le_of_eq (hbot v _ ?_)
          have : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
          push_cast
          linarith
        · simp only [Z, hj, if_false]
          exact le_top) _
  have hA1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixEvalIdentity_3 E b) y ∈ (subInProof_90 E u v ((2 * b : ℕ) : ℤ) (evalIdentity k (2 * b))).1 := fun v y => by
    rw [supportMonomialIdentity_18 E hk, arithmeticActionIdentity]
    have hle := subLeSupportMonomial E hk b v (fun j : ℕ => (u v).step ((((2 * b : ℕ) : ℤ) : ℝ) - (j : ℝ)))
      (fun j => htop v _ (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    exact SubmoduleSystem.Sub.iffIffConst.mp hle (SubmoduleSystem.Sub.specIffTop.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ1 : ∀ v (y : Fin (k * b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixEvalIdentity_3 E b) y ∈ (BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) Z (evalIdentity k (2 * b))).1 := fun v y => by
    rw [supportMonomialIdentity_18 E hk, arithmeticActionIdentity]
    have hle := subLeSupportMonomial E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact SubmoduleSystem.Sub.iffIffConst.mp hle (SubmoduleSystem.Sub.specIffTop.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hZ2 : ∀ v (y : Fin (evalIdentity k b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixInProof_287 E b) y ∈ (BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) Z (evalIdentity k (2 * b))).1 := fun v y => by
    rw [matrixEqSupportMonomial_4 E hk, arithmeticActionIdentity]
    have hle := subLeSupportMonomial_2 E hk b v Z (fun j => by simp only [Z]; rw [if_neg (by omega)])
    exact SubmoduleSystem.Sub.iffIffConst.mp hle (SubmoduleSystem.Sub.specIffTop.mpr ⟨_, Submodule.mem_top, rfl⟩)
  have hA2 : ∀ v (y : Fin (evalIdentity k b) → h.W.M.W),
      arithmeticAction h.W.M.W (matrixInProof_287 E b) y ∈ (subInProof_90 E u v ((2 * b : ℕ) : ℤ) (evalIdentity k (2 * b))).1 ↔
        arithmeticAction h.W.M.W (toF (bbImpl E b) : Matrix (Fin (evalIdentity k b)) (Fin (evalIdentity k b)) L) y ∈ (subInProof_90 E u v (b : ℤ) (evalIdentity k b)).1 :=
    fun v y => by
      rw [matrixEqSupportMonomial_4 E hk, arithmeticActionIdentity, ← submoduleSystemEqEvalIdentity E hk h₀ u b v, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
  have hA3 : ∀ y : Fin (k * b) → h.W.M.W,
      (∀ v, arithmeticAction h.W.M.W (matrixEvalIdentity_4 E b) y ∈ (BinaryForms.DetFinTwoValSuccTheory.existsIdealMvPolynomial (E.g v) Z (evalIdentity k (2 * b))).1) → y = 0 := by
    intro y H
    let MatrixDetCondition : Matrix (Fin (k * b)) (Fin (k * b)) L :=
      BinaryForms.ComapEqTruncTheory.detNeZero_2 (fun m : Fin (k * b) => supportMonomialMatrixMatrix_4 E ^ ((k * b - 1 - m) / k) * X ^ (m : ℕ)) (k * b)
    have hJImpl : ∀ v, arithmeticAction h.W.M.W (BinaryForms.matrixInProof_66 (E.g v) b (k * b)) (arithmeticAction h.W.M.W MatrixDetCondition y) = 0 := fun v => by
      have h1 := H v
      rw [supportMonomialIdentity_16 E hk, arithmeticActionIdentity, ← SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, submoduleSystemEqSupportMonomial E h₀ b v complexInProof_15,
        BinaryForms.DetFinTwoValSuccTheory.comapSubmoduleIdentity_28 (E.det v) complexInProof_15 (q := b) (by simp [Z]) (k * b),
        supportMonomialEqBot_2 (U := Z) (q := b) (fun j hj => by simp [Z, hj]), SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3,
        Submodule.mem_bot] at h1
      exact h1
    have hB0 := xEqZero_41 E.g E.det E.pairwise_point_ne b (k * b) (by simp [mul_comm]) _ hJImpl
    refine xEqZero_29 MatrixDetCondition (fun i j hij => ?_) (fun i => ?_) y hB0
    · simp only [MatrixDetCondition, BinaryForms.ComapEqTruncTheory.detNeZero_2]
      rw [coeff_mul_X_pow', if_neg (by have := Fin.lt_def.mp hij; omega)]
    · simp only [MatrixDetCondition, BinaryForms.ComapEqTruncTheory.detNeZero_2]
      rw [coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ (coeffNeZero_14 E h₀)
  have key : ∀ y : Fin (k * b) ⊕ (Fin (evalIdentity k b) ⊕ Fin (k * b)) → h.W.M.W,
      (∀ v, arithmeticAction h.W.M.W (toF (bbImpl E (2 * b)) : Matrix (Fin (evalIdentity k (2 * b))) (Fin (evalIdentity k (2 * b))) L)
        (y ∘ (sig k b).symm) ∈ (subInProof_90 E u v ((2 * b : ℕ) : ℤ) (evalIdentity k (2 * b))).1) ↔
      y ∈ ((⊤ : h.W.M.Sub (Fin (k * b))).directSum ((SubmoduleSystem.Sub.comap (toF (bbImpl E b))
        (⨅ v, subInProof_90 E u v (b : ℤ) (evalIdentity k b))).directSum (⊥ : h.W.M.Sub (Fin (k * b))))).1 := by
    intro y
    rw [arithmeticActionIdentity_106, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.directSumSubmodulesIffInl, SubmoduleSystem.Sub.subEqTop_6, SubmoduleSystem.Sub.subEqBot_3, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction,
      BinaryForms.ComapEqTruncTheory.iffKeyInf, Submodule.mem_bot]
    simp only [Submodule.mem_top, true_and]
    constructor
    · intro H
      have h3 : (fun m => y (Sum.inr (Sum.inr m))) = 0 := hA3 _ fun v => by
        have hs := SubmoduleSystem.Sub.iffIffConst.mp (hCsubN v) (H v)
        have := Submodule.sub_mem _ (Submodule.sub_mem _ hs (hZ1 v (fun m => y (Sum.inl m))))
          (hZ2 v (fun m => y (Sum.inr (Sum.inl m))))
        convert this using 1
        abel
      refine ⟨fun v => (hA2 v _).mp ?_, h3⟩
      have := Submodule.sub_mem _ (H v) (hA1 v (fun m => y (Sum.inl m)))
      rw [h3, map_zero, add_zero, add_sub_cancel_left] at this
      exact this
    · rintro ⟨h2, h3⟩ v
      rw [h3, map_zero, add_zero]
      exact Submodule.add_mem _ (hA1 v _) ((hA2 v _).mpr (h2 v))
  rw [ZeroFreeHalfPlane.Field.EMapSumProdDistribTheory.matrixEqSel, hG (2 * b) hu2, hG b hu]
  apply SubmoduleSystem.Sub.ext
  intro x
  rw [SubmoduleSystem.Sub.selIff, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, BinaryForms.ComapEqTruncTheory.iffKeyInf]
  constructor
  · intro hx
    refine ⟨x ∘ sig k b, (key _).mp ?_, ?_⟩
    · have e : (x ∘ sig k b) ∘ (sig k b).symm = x := by funext i; simp
      rw [e]
      exact hx
    · funext i
      simp
  · rintro ⟨y, hy, rfl⟩
    exact (key y).mpr hy

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.LeBotIffAntiTheory

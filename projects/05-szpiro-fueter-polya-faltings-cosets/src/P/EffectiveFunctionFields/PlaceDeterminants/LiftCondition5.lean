module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.EffectiveFunctionFields.PlaceDeterminants.Matrix2

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open Matrix Module Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.Hf2FromColsMulVecSumElimTheory

private theorem matrixIdentity_1237 (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]
    [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F)
    (hvol : 0 < addLeCard w A) :
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ evalNeTop w ((Fintype.card κ : ℝ) + 1)) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ addLeCard w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ addLeCard w A * (w P.det * w R.det) := by
  classical
  let matrixInl_4 : Matrix ι κ F := Matrix.of fun α a => A α (.inl a)
  let matrixInr_4 : Matrix ι μ F := Matrix.of fun α b => A α (.inr b)
  have hX : Matrix.of A = fromCols matrixInl_4 matrixInr_4 := by ext α (a | b) <;> rfl
  obtain ⟨g, hg⟩ := submatrixNeZero_4 w (Matrix.of A) hvol
  have hA : ∀ x, Matrix.of A *ᵥ x = 0 → x = 0 := fun x hx =>
    eq_zero_of_mulVec_eq_zero hg (by ext i; exact congrFun hx (g i))
  have hκ : ∀ y, matrixInl_4 *ᵥ y = 0 → y = 0 := fun y hy => by
    have h0 := hA (Sum.elim y 0) (by rw [hX, fromCols_mulVec_sumElim, hy, mulVec_zero, add_zero])
    funext a
    exact congrFun h0 (.inl a)
  obtain ⟨pairIdentity, rEqZero⟩ := submatrixNeZero matrixInl_4 hκ
  have : Nonempty (κ → ι) := ⟨pairIdentity⟩
  obtain ⟨f1, hf1⟩ := Finite.exists_max fun f : κ → ι => w (matrixInl_4.submatrix f id).det
  have hM1 : (matrixInl_4.submatrix f1 id).det ≠ 0 := w.pos_iff.mp ((w.pos rEqZero).trans_le (hf1 pairIdentity))
  set P := (matrixInl_4.submatrix f1 id)⁻¹ with hPdef
  have hP : ∀ α a, w ((matrixInl_4 * P) α a) ≤ 1 := submatrixLeOne w matrixInl_4 f1 hf1 hM1
  have hI1 : (matrixInl_4 * P).submatrix f1 id = 1 := by
    rw [submatrixIdentity_19, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM1)]
  set C := matrixInr_4.submatrix f1 id with hCdef
  set B := matrixInr_4 - matrixInl_4 * P * C with hBdefImpl
  have hB : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
    have h0 := hA (Sum.elim (-((P * C) *ᵥ x)) x) (by
      rw [hX, fromCols_mulVec_sumElim, mulVec_neg, mulVec_mulVec, neg_add_eq_sub, ← Matrix.mul_assoc,
        ← sub_mulVec]
      exact hx)
    funext b
    exact congrFun h0 (.inr b)
  have hB1 : B.submatrix f1 id = 0 := by
    have hsplit : B.submatrix f1 id = C - (matrixInl_4 * P).submatrix f1 id * C := by
      ext i j
      rfl
    rw [hsplit, hI1, Matrix.one_mul, sub_self]
  obtain ⟨hLogEqLogNatCastNonneg_2, hf2'⟩ := submatrixNeZero B hB
  have : Nonempty (μ → ι) := ⟨hLogEqLogNatCastNonneg_2⟩
  obtain ⟨f2, hf2⟩ := Finite.exists_max fun f : μ → ι => w (B.submatrix f id).det
  have hM2 : (B.submatrix f2 id).det ≠ 0 := w.pos_iff.mp ((w.pos hf2').trans_le (hf2 hLogEqLogNatCastNonneg_2))
  set R := (B.submatrix f2 id)⁻¹ with hSubmoduleConditionEqMaxSubmodule
  have hR : ∀ α b, w ((B * R) α b) ≤ 1 := submatrixLeOne w B f2 hf2 hM2
  have hI2 : (B * R).submatrix f2 id = 1 := by
    rw [submatrixIdentity_19, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM2)]
  have hZ1 : (B * R).submatrix f1 id = 0 := by rw [submatrixIdentity_19, hB1, Matrix.zero_mul]
  have hU : Matrix.of A * fromBlocks P (-(P * C * R)) 0 R = fromCols (matrixInl_4 * P) (B * R) := by
    rw [hX, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, hBdefImpl, Matrix.sub_mul, Matrix.mul_neg,
      Matrix.mul_assoc (matrixInl_4 * P) C R, Matrix.mul_assoc matrixInl_4 P (C * R), Matrix.mul_assoc P C R]
    abel_nf
  let c : Matrix μ ι F := matrixInProof_655 F f2 - (matrixInl_4 * P).submatrix f2 id * matrixInProof_655 F f1
  refine ⟨P, -(P * C * R), R, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro α a
    rw [hU]
    rcases a with a | b
    · exact hP α a
    · exact hR α b
  · intro b α
    have hInrIdentity : ∀ (ν : Type) (f : ν → ι) i, w (matrixInProof_655 F f i α) ≤ 1 := fun ν f i => by
      simp only [matrixInProof_655, Matrix.of_apply]
      split_ifs <;> simp
    have ht : ∀ a, w ((matrixInl_4 * P) (f2 b) a * matrixInProof_655 F f1 a α) ≤ 1 := fun a => by
      rw [map_mul]
      exact (mul_le_mul (hP _ _) (hInrIdentity _ _ _) (w.nonneg _) zero_le_one).trans (le_of_eq (one_mul 1))
    have hc : c b α = matrixInProof_655 F f2 b α - ∑ a, (matrixInl_4 * P) (f2 b) a * matrixInProof_655 F f1 a α := by
      simp only [c, Matrix.sub_apply, Matrix.mul_apply, submatrix_apply, id_eq]
    rw [hc, sub_eq_add_neg]
    unfold evalNeTop
    split_ifs with hna
    · refine (hna _ _).trans (max_le (hInrIdentity _ _ _) ?_)
      rw [w.map_neg]
      rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
      · simp [h]
      · exact (hna.apply_sum_le_sup h).trans (Finset.sup'_le h _ fun a _ => ht a)
    · refine (w.add_le _ _).trans ?_
      rw [w.map_neg]
      have hs : w (∑ a, (matrixInl_4 * P) (f2 b) a * matrixInProof_655 F f1 a α) ≤ Fintype.card κ :=
        (w.sum_le _ _).trans ((Finset.sum_le_sum fun a _ => ht a).trans (by simp))
      linarith [hInrIdentity _ f2 b]
  · rw [hU, Matrix.sub_mul, Matrix.mul_assoc, matrixEqSubmatrix_3, matrixEqSubmatrix_3, fromColsIdentity_6,
      fromColsIdentity_6, hI1, hZ1, hI2, mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
    ext b (a | a) <;> simp
  · have hvImpl := submatrixBound w matrixInl_4 f1
    have hpos := w.pos hM1
    rw [hPdef, det_nonsing_inv, Ring.inverse_eq_inv', map_inv₀, ← div_eq_mul_inv, one_le_div hpos]
    exact hvImpl
  · have hSumEqZero : (Matrix.of A).submatrix (Sum.elim f1 f2) id * fromBlocks P (-(P * C * R)) 0 R =
        fromBlocks 1 0 ((matrixInl_4 * P).submatrix f2 id) 1 := by
      rw [← submatrixIdentity_19, hU, ← hI1, ← hZ1, ← hI2]
      ext (i | i) (j | j) <;> rfl
    have hdetImpl := congrArg (fun M => w M.det) hSumEqZero
    simp only [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, mul_one, map_mul, map_one]
      at hdetImpl
    have hvImpl : w ((Matrix.of A).submatrix (Sum.elim f1 f2) id).det ≤ addLeCard w A :=
      submatrixBound w (Matrix.of A) _
    rw [← hdetImpl]
    exact mul_le_mul_of_nonneg_right hvImpl (mul_nonneg (w.nonneg _) (w.nonneg _))

private theorem unfoldLeRflLe_2 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {N N' : ℝ} (h : N ≤ N') :
    evalNeTop w N ≤ evalNeTop w N' := by
  unfold evalNeTop
  split_ifs
  · exact le_rfl
  · exact h

private theorem addBound_502 {G G' : ℕ → ℕ} (hL : Lift G G') (b : ℕ) : b + 1 ≤ G' b := by
  have hG : ∀ x, x + 2 ≤ G x := fun x => (Nat.le_self_pow (by omega) (x + 2)).trans (hL.1.2 x)
  have hitImpl : ∀ n, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := hG (G^[n] b)
      omega
  have hPowEqLeTrans_5 : G^[99] b = G (G^[98] b) := Function.iterate_succ_apply' G 98 b
  have := hG (G^[98] b)
  have := hitImpl 98
  have := hL.2 b
  omega

theorem liftCondition_83 : LiftCondition_110 := by
  intro G G' hL ι κ μ _ _ _ _ _ F _ w A hvol
  obtain ⟨P, Q, R, c, h1, h2, h3, h4, h5⟩ := matrixIdentity_1237 ι κ μ F w A hvol
  refine ⟨P, Q, R, c, h1, fun b α => (h2 b α).trans (unfoldLeRflLe_2 w ?_), h3, h4, h5⟩
  have := addBound_502 hL (Fintype.card ι + Fintype.card κ + Fintype.card μ)
  have hk : Fintype.card κ + 1 ≤ G' (Fintype.card ι + Fintype.card κ + Fintype.card μ) := by omega
  exact_mod_cast hk

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants

module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound
public import P.EffectiveFunctionFields.PlaceDeterminants.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.Hf2FromColsMulVecSumElimTheory
open Matrix Module

theorem submatrixBound {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι) : w (X.submatrix f id).det ≤ addLeCard w X :=
  le_ciSup (f := fun f : κ → ι => w (Matrix.of fun b a => X (f b) a).det) (Set.finite_range _).bddAbove f

theorem submatrixNeZero_4 {F ι κ : Type} [Field F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (h : 0 < addLeCard w X) :
    ∃ f : κ → ι, (X.submatrix f id).det ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : addLeCard w X = 0 := by
    have hf : ∀ f : κ → ι, w (Matrix.of fun b a => X (f b) a).det = 0 := fun f => by
      rw [show (Matrix.of fun b a => X (f b) a) = X.submatrix f id from rfl, hc f, map_zero]
    simp only [addLeCard, hf, Real.iSup_const_zero]
  linarith

theorem submatrixNeZero {F ι μ : Type} [Field F] [Fintype ι] [Fintype μ] [DecidableEq μ]
    (X : Matrix ι μ F) (hX : ∀ x, X *ᵥ x = 0 → x = 0) : ∃ f : μ → ι, (X.submatrix f id).det ≠ 0 := by
  have hinj : Function.Injective X.mulVecLin :=
    (injective_iff_map_eq_zero X.mulVecLin).mpr fun x hx => hX x hx
  have hrank : finrank F (Submodule.span F (Set.range X.row)) = finrank F (μ → F) := by
    rw [← rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj]
  have htop : Submodule.span F (Set.range X.row) = ⊤ := Submodule.eq_top_of_finrank_eq hrank
  obtain ⟨κ', a, -, hspanImpl, hli⟩ := exists_linearIndependent' F X.row
  let b : Basis κ' F (μ → F) := Basis.mk hli (hspanImpl.trans htop).ge
  let e : κ' ≃ μ := b.indexEquiv (Pi.basisFun F μ)
  refine ⟨a ∘ e.symm, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent F fun i => (X.submatrix (a ∘ e.symm) id) i := hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp linearIndependentInProof_54)).ne_zero

theorem mulEqUpdateRow {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ F)
    (M : Matrix κ κ F) (α : ι) (a : κ) : (X * M⁻¹) α a = (M.updateRow a (X α)).det / M.det := by
  have h1 : (X * M.adjugate) α a = (M.updateRow a (X α)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1,
    div_eq_inv_mul]

theorem submatrixLeOne {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ]
    (w : AbsoluteValue F ℝ) (X : Matrix ι κ F) (f : κ → ι)
    (hmax : ∀ g : κ → ι, w (X.submatrix g id).det ≤ w (X.submatrix f id).det)
    (hNeInProof : (X.submatrix f id).det ≠ 0) (α : ι) (a : κ) : w ((X * (X.submatrix f id)⁻¹) α a) ≤ 1 := by
  have hupImpl : (X.submatrix f id).updateRow a (X α) = X.submatrix (Function.update f a α) id := by
    ext i j
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [mulEqUpdateRow, map_div₀, hupImpl, div_le_one (w.pos hNeInProof)]
  exact hmax _

theorem submatrixIdentity_19 {F ι κ μ ν : Type} [Field F] [Fintype κ] (X : Matrix ι κ F) (Y : Matrix κ μ F)
    (f : ν → ι) : (X * Y).submatrix f id = X.submatrix f id * Y := by
  ext i j
  rfl

theorem fromColsIdentity_6 {F ι κ μ ν : Type} (X : Matrix ι κ F) (Y : Matrix ι μ F) (f : ν → ι) :
    (fromCols X Y).submatrix f id = fromCols (X.submatrix f id) (Y.submatrix f id) := by
  ext i (j | j) <;> rfl

def matrixInProof_655 (F : Type) {ι ν : Type} [Field F] [DecidableEq ι] (f : ν → ι) : Matrix ν ι F :=
  Matrix.of fun i α => if α = f i then 1 else 0

theorem matrixEqSubmatrix_3 {F ι κ ν : Type} [Field F] [Fintype ι] [DecidableEq ι] (f : ν → ι)
    (Y : Matrix ι κ F) : matrixInProof_655 F f * Y = Y.submatrix f id := by
  ext i j
  simp [matrixInProof_655, Matrix.mul_apply, ite_mul]

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.Hf2FromColsMulVecSumElimTheory

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Matrix Module Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.Hf2FromColsMulVecSumElimTheory

theorem cardMatrix_5 : AbsoluteValueMatrixCondition_6 := by
  intro ι κ μ _ _ _ _ _
  refine ⟨Fintype.card κ + 1, ?_⟩
  intro F _ w A hvol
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

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants

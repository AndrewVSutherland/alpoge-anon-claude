import Mathlib
import P.SiegelModularVarieties.UniformizingMaps.IsWeightedHomogeneousCondition
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps.submoduleInProof_31
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
variable {G g r : ℕ}

def ixImpl (i j : Fin G) : matrixInProof_34 G := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem symIdentity_31 (v : submoduleInProof_9 G) (i j : Fin G) : sym v i j = v (ixImpl i j) := by
  unfold sym ixImpl; rw [of_apply]; split_ifs <;> rfl
theorem symIdentity_12 (v : submoduleInProof_9 G) : (sym v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.2 h]
  · rfl
  · simp [sym, h.le, not_le.2 h]
theorem symIdentity_2 {τ : Pt G} (h : τ.IsSymm) : sym (isTranscendenceBasisEqTrdeg τ) = τ := by
  ext i j
  unfold sym; rw [of_apply]; split_ifs
  · rfl
  · exact h.apply i j
theorem symIdentity_22 (v w : submoduleInProof_9 G) (c : ℂ) : sym (v + c • w) = sym v + c • sym w := by
  ext i j; simp [symIdentity_31]

section maxInProof_9
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def AnalyticAtFderivCondition_3 (f : E → Matrix m n ℝ) (x : E) (f' : E → Matrix m n ℝ) : Prop := AnalyticOnNhdMatrixCondition ℝ f {x} ∧ ∀ z, matrixInProof_35 ℝ f x z = f' z
theorem AnalyticAtFderivCondition_3.mk' {f f' : E → Matrix m n ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j) : AnalyticAtFderivCondition_3 f x f' :=
  ⟨fun i j _ hy => hy ▸ (h i j).1, fun z => by ext i j; exact (h i j).2 z⟩
theorem AnalyticAtFderivCondition_3.analyticAtIdentity {f f' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') (i j) : AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j := ⟨h.1 i j x rfl, fun z => congrFun₂ (h.2 z) i j⟩
theorem AnalyticAtFderivCondition_3.add {f f' k k' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') (h' : AnalyticAtFderivCondition_3 k x k') :
    AnalyticAtFderivCondition_3 (fun y => f y + k y) x fun z => f' z + k' z := AnalyticAtFderivCondition_3.mk' fun i j =>
  ⟨(h.analyticAtIdentity i j).1.add (h'.analyticAtIdentity i j).1, fun z => by
    rw [Matrix.add_apply, ← (h.analyticAtIdentity i j).2, ← (h'.analyticAtIdentity i j).2]
    exact congrArg (· z) (fderiv_fun_add (h.analyticAtIdentity i j).1.differentiableAt (h'.analyticAtIdentity i j).1.differentiableAt)⟩
theorem AnalyticAtFderivCondition_3.smul {f f' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') (c : ℝ) : AnalyticAtFderivCondition_3 (fun y => c • f y) x fun z => c • f' z :=
  AnalyticAtFderivCondition_3.mk' fun i j => ⟨(analyticAt_const (v := c)).mul (h.analyticAtIdentity i j).1, fun z => by
    rw [Matrix.smul_apply, ← (h.analyticAtIdentity i j).2]
    exact congrArg (· z) (fderiv_fun_const_smul (h.analyticAtIdentity i j).1.differentiableAt c)⟩
theorem AnalyticAtFderivCondition_3.existsCharZeroIsAlgClosed {f f' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') : AnalyticAtFderivCondition_3 (fun y => -f y) x fun z => -f' z := by
  simpa using h.smul (-1)
theorem AnalyticAtFderivCondition_3.intermediateFieldGt {f f' k k' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') (h' : AnalyticAtFderivCondition_3 k x k') :
    AnalyticAtFderivCondition_3 (fun y => f y - k y) x fun z => f' z - k' z := by simpa only [sub_eq_add_neg] using h.add h'.existsCharZeroIsAlgClosed
theorem AnalyticAtFderivCondition_3.algebraicIndependentEqZero {f f' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') : AnalyticAtFderivCondition_3 (fun y => (f y)ᵀ) x fun z => (f' z)ᵀ :=
  AnalyticAtFderivCondition_3.mk' fun i j => h.analyticAtIdentity j i
theorem AnalyticAtFderivCondition_3.mvPolynomialIffEval {f f' : E → Matrix l n ℝ} {k k' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') (h' : AnalyticAtFderivCondition_3 k x k') :
    AnalyticAtFderivCondition_3 (fun y => fromRows (f y) (k y)) x fun z => fromRows (f' z) (k' z) := AnalyticAtFderivCondition_3.mk' fun i j => by
  rcases i with i | i
  exacts [h.analyticAtIdentity i j, h'.analyticAtIdentity i j]
theorem AnalyticAtFderivCondition_3.mul (u1 : U1Impl) [Fintype m] {f f' : E → Matrix l m ℝ} {k k' : E → Matrix m n ℝ} (h : AnalyticAtFderivCondition_3 f x f') (h' : AnalyticAtFderivCondition_3 k x k') :
    AnalyticAtFderivCondition_3 (fun y => f y * k y) x fun z => f' z * k x + f x * k' z :=
  have a := (u1 ℝ E {x}).1 l m n f k h.1 h'.1
  ⟨a.1, fun z => by rw [a.2 x rfl, h.2, h'.2]⟩
theorem AnalyticAtFderivCondition_3.fderivIdentity (u1 : U1Impl) (primrecGtUnpair : U2Impl) [Fintype n] [DecidableEq n] {f f' : E → Matrix n n ℝ} (h : AnalyticAtFderivCondition_3 f x f')
    (h0 : (f x).det ≠ 0) : AnalyticAtFderivCondition_3 (fun y => (f y)⁻¹) x fun z => -((f x)⁻¹ * f' z * (f x)⁻¹) :=
  ⟨((u1 ℝ E {x}).2.2 n f h.1).2.2 fun _ hy => hy ▸ h0, fun z => by rw [(primrecGtUnpair ℝ E n f x z h.1 h0).1, h.2]⟩
end maxInProof_9

theorem submoduleGtSym_2 {m n : Type} (a : m → Fin G) (b : n → Fin G) (φ : ℂ →L[ℝ] ℝ) (x : submoduleInProof_9 G) :
    AnalyticAtFderivCondition_3 (fun y : submoduleInProof_9 G => ((sym y).submatrix a b).map φ) x fun y => ((sym y).submatrix a b).map φ := AnalyticAtFderivCondition_3.mk' fun i j => by
  have e : (fun y : submoduleInProof_9 G => ((sym y).submatrix a b).map φ i j) =
      φ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : matrixInProof_34 G => ℂ) (ixImpl (a i) (b j))) :=
    funext fun y => congrArg φ (symIdentity_31 y _ _)
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ x, fun z => ?_⟩
  rw [e, ContinuousLinearMap.fderiv]; exact (congrFun e z).symm
theorem symIdentity_56 {m n : Type} (a : m → Fin G) (b : n → Fin G) (z : submoduleInProof_9 G) :
    ((sym (I • z)).submatrix a b).map re = -((sym z).submatrix a b).map im ∧
      ((sym (I • z)).submatrix a b).map im = ((sym z).submatrix a b).map re := by
  constructor <;> ext i j <;> simp [symIdentity_31]
theorem submatrixIdentity_47 (T : Pt (g + r)) :
    (ssImpl T).map re = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map re + (2 : ℝ)⁻¹ •
      ((-(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im))ᵀ * (zzImpl T).map re +
        ((zzImpl T).map re)ᵀ * (-(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im))) ∧
    (ssImpl T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im + (2 : ℝ)⁻¹ •
      ((-(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im))ᵀ * (zzImpl T).map im +
        ((zzImpl T).map im)ᵀ * (-(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im))) := by
  unfold ssImpl morGt
  rw [toRows₂_fromRows, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp]
  generalize -(((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im) = u
  constructor <;> ext i j <;>
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, matrixInProof_12, smul_eq_mul, add_re, add_im, re_ofReal_mul,
      im_ofReal_mul, re_sum, im_sum, re_mul_ofReal, im_mul_ofReal]

theorem vanishingIdealIff {X Y hLeOfSuccLe X' Y' : Matrix (Fin g) (Fin g) ℝ} {A B A' B' : Matrix (Fin g) (Fin r) ℝ} (P' : subalgebraInProof_3 r ℝ)
    (h : ∀ M : Matrix (Fin g) (Fin r) ℝ, Y * (hLeOfSuccLe * M) = M) (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hY : hLeOfSuccLeᵀ = hLeOfSuccLe) :
    fromRows (-B' - (-Y' * (hLeOfSuccLe * B) + X * (-(hLeOfSuccLe * X' * hLeOfSuccLe) * B + hLeOfSuccLe * A'))) (-(-(hLeOfSuccLe * X' * hLeOfSuccLe) * B + hLeOfSuccLe * A')) =
      -(fromBlocks (X * hLeOfSuccLe) (-(Y + X * hLeOfSuccLe * X)) hLeOfSuccLe (-(hLeOfSuccLe * X)) *
        fromRows (A' - (X' * (hLeOfSuccLe * B) + X * (-(hLeOfSuccLe * Y' * hLeOfSuccLe) * B + hLeOfSuccLe * B'))) (-(-(hLeOfSuccLe * Y' * hLeOfSuccLe) * B + hLeOfSuccLe * B'))) ∧
    P' + (2 : ℝ)⁻¹ • ((-(-(hLeOfSuccLe * X' * hLeOfSuccLe) * B + hLeOfSuccLe * A'))ᵀ * B + (-(hLeOfSuccLe * B))ᵀ * A' +
        (A'ᵀ * -(hLeOfSuccLe * B) + Bᵀ * -(-(hLeOfSuccLe * X' * hLeOfSuccLe) * B + hLeOfSuccLe * A'))) =
      P' + (2 : ℝ)⁻¹ • ((-(-(hLeOfSuccLe * Y' * hLeOfSuccLe) * B + hLeOfSuccLe * B'))ᵀ * A + (-(hLeOfSuccLe * B))ᵀ * A' +
        (A'ᵀ * -(hLeOfSuccLe * B) + Aᵀ * -(-(hLeOfSuccLe * Y' * hLeOfSuccLe) * B + hLeOfSuccLe * B'))) - (2 : ℝ)⁻¹ • bkImpl (fromRows (A - X * (hLeOfSuccLe * B)) (-(hLeOfSuccLe * B)))
        (fromRows (A' - (X' * (hLeOfSuccLe * B) + X * (-(hLeOfSuccLe * Y' * hLeOfSuccLe) * B + hLeOfSuccLe * B'))) (-(-(hLeOfSuccLe * Y' * hLeOfSuccLe) * B + hLeOfSuccLe * B'))) := by
  constructor
  · rw [fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff]
    constructor <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h] <;> abel
  · generalize -(hLeOfSuccLe * Y' * hLeOfSuccLe) * B + hLeOfSuccLe * B' = d
    rw [add_sub_assoc, ← smul_sub]
    refine congrArg (fun M => P' + (2 : ℝ)⁻¹ • M) ?_
    simp only [bkImpl, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_add, transpose_sub, transpose_mul, hX, hX', hY, neg_neg,
      neg_zero, Matrix.mul_zero]
    abel

theorem symIsSymm (y : submoduleInProof_9 (g + r)) : (rankLeMinpoly (sym y)).IsSymm := (symIdentity_12 y).submatrix _
theorem analyticAtGtSym_3 (x : submoduleInProof_9 (g + r)) : AnalyticAt ℂ (fun y => isTranscendenceBasisEqTrdeg (rankLeMinpoly (sym y))) x := AnalyticAt.pi fun p => by
  simp only [isTranscendenceBasisEqTrdeg, rankLeMinpoly, submatrix_apply, symIdentity_31]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : matrixInProof_34 (g + r) => ℂ) _).analyticAt x

theorem symDet : MatrixMorGtCondition_2 := by
  intro u1 primrecGtUnpair g r x hx
  have hd : ((rankLeMinpoly (sym x)).map im).det ≠ 0 := hx.2.2.det_pos.ne'
  have hX := submoduleGtSym_2 (Fin.castAdd r) (Fin.castAdd r) reCLM x
  have hY := submoduleGtSym_2 (Fin.castAdd r) (Fin.castAdd r) imCLM x
  have hA := submoduleGtSym_2 (Fin.castAdd r) (Fin.natAdd g) reCLM x
  have hB := submoduleGtSym_2 (Fin.castAdd r) (Fin.natAdd g) imCLM x
  have hP := submoduleGtSym_2 (Fin.natAdd g) (Fin.natAdd g) reCLM x
  have hQ := submoduleGtSym_2 (Fin.natAdd g) (Fin.natAdd g) imCLM x
  rw [show (⇑reCLM : ℂ → ℝ) = re from rfl] at hX hA hP
  rw [show (⇑imCLM : ℂ → ℝ) = im from rfl] at hY hB hQ
  have hu := (hY.fderivIdentity u1 primrecGtUnpair hd).mul u1 hB
  have hvImpl : AnalyticAtFderivCondition_3 (fun y => morGt (sym y)) x _ := (hA.intermediateFieldGt (hX.mul u1 hu)).mvPolynomialIffEval hu.existsCharZeroIsAlgClosed
  have h1 := hP.add (((hu.existsCharZeroIsAlgClosed.algebraicIndependentEqZero.mul u1 hA).add (hA.algebraicIndependentEqZero.mul u1 hu.existsCharZeroIsAlgClosed)).smul 2⁻¹)
  have h2 := hQ.add (((hu.existsCharZeroIsAlgClosed.algebraicIndependentEqZero.mul u1 hB).add (hB.algebraicIndependentEqZero.mul u1 hu.existsCharZeroIsAlgClosed)).smul 2⁻¹)
  rw [funext fun y => (submatrixIdentity_47 (sym y)).1, funext fun y => (submatrixIdentity_47 (sym y)).2]
  refine ⟨analyticAtGtSym_3 x, hvImpl.1, h1.1, h2.1, fun z => ?_⟩
  rw [hvImpl.2, hvImpl.2]
  erw [h1.2, h2.2]
  simp only [(symIdentity_56 _ _ z).1, (symIdentity_56 _ _ z).2]
  refine vanishingIdealIff _ (fun M => mul_nonsing_inv_cancel_left _ _ hd.isUnit) ((symIsSymm x).map re) ((symIsSymm z).map re) ?_
  rw [transpose_nonsing_inv]
  exact congrArg _ ((symIsSymm x).map im)

theorem submatrixLeTrace {Y : Matrix (Fin (g + r)) (Fin (g + r)) ℝ} (hY : Y.PosDef) (N : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) :
    ((N.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ * (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ *
      N.submatrix (Fin.castAdd r) (Fin.natAdd g)).trace ≤ (Nᵀ * Y⁻¹ * N).trace := by
  have h0 : (Y.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := hY.submatrix (Fin.castAdd_injective g r)
  obtain ⟨E, e1⟩ : ∃ E : Matrix (Fin g) (Fin (g + r)) ℝ, ∀ {n : Type} (M : Matrix (Fin (g + r)) n ℝ),
      E * M = M.submatrix (Fin.castAdd r) id :=
    ⟨(1 : Matrix _ _ ℝ).submatrix (Fin.castAdd r) id, fun M => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have hs : Yᵀ = Y := hY.1
  have e2 : E * (Y * Eᵀ) = Y.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
    conv_lhs => rw [← hs, ← transpose_mul, e1, e1]
    ext i j; exact congrFun₂ hs _ _
  have h1 := h0.inv
  have h2 : ∀ M : Matrix (Fin g) (Fin (g + r)) ℝ, E * (Y * (Eᵀ * ((Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ * M))) = M :=
    fun M => by rw [← Matrix.mul_assoc Y, ← Matrix.mul_assoc E, e2, mul_nonsing_inv_cancel_left _ _ h0.det_pos.ne'.isUnit]
  generalize (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ = K at h1 h2
  have hK : Kᵀ = K := h1.1
  have hi : Y⁻¹ᵀ = Y⁻¹ := hY.inv.1
  have a1 := (hY.posSemidef.conjTranspose_mul_mul_same ((Y⁻¹ - Eᵀ * K * E) * N)).trace_nonneg
  have a2 := h1.posSemidef.conjTranspose_mul_mul_same (E * N)
  rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
  rw [show ((Y⁻¹ - Eᵀ * K * E) * N)ᵀ * Y * ((Y⁻¹ - Eᵀ * K * E) * N) = Nᵀ * Y⁻¹ * N - (E * N)ᵀ * K * (E * N) by
    simp only [transpose_mul, transpose_sub, transpose_transpose, hK, hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2,
      mul_nonsing_inv_cancel_left _ _ hY.det_pos.ne'.isUnit, nonsing_inv_mul_cancel_left _ _ hY.det_pos.ne'.isUnit]
    abel, trace_sub, sub_nonneg] at a1
  refine le_trans ?_ a1
  rw [trace, trace, Fin.sum_univ_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => a2.diag_nonneg) (le_of_eq ?_)
  rw [e1]; rfl

theorem posDefSubmatrix : MatrixMorGtCondition := by
  intro g r T hT
  have h0 : ((rankLeMinpoly T).map im).PosDef := hT.2.submatrix (Fin.castAdd_injective g r)
  have a1 := submatrixLeTrace hT.2 (T.map re)
  have a2 := submatrixLeTrace hT.2 (T.map im)
  rw [show (T.map re)ᵀ = T.map re from hT.1.map re] at a1
  rw [show (T.map im)ᵀ = T.map im from hT.1.map im, mul_nonsing_inv _ hT.2.det_pos.ne'.isUnit, Matrix.one_mul] at a2
  rw [ofRealIdentity, toBlocks_fromBlocks₁₂, trace_neg, neg_neg, trace_add]
  refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
  rw [← trace_add]
  have hX : ((rankLeMinpoly T).map re)ᵀ = (rankLeMinpoly T).map re := (hT.1.submatrix _).map re
  have hK : ((rankLeMinpoly T).map im)⁻¹ᵀ = ((rankLeMinpoly T).map im)⁻¹ := h0.inv.1
  have h := fun M : Matrix (Fin g) (Fin r) ℝ => mul_nonsing_inv_cancel_left _ M h0.det_pos.ne'.isUnit
  refine congrArg trace (show _ = ((zzImpl T).map im)ᵀ * ((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map im +
    ((zzImpl T).map re)ᵀ * ((rankLeMinpoly T).map im)⁻¹ * (zzImpl T).map re from ?_)
  simp only [matrixInProof_17, ofRealIdentity, morGt, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_sub, transpose_mul, hX, hK, h, neg_neg]
  abel

end OptimalSubvarieties.UniformizingMaps.submoduleInProof_31

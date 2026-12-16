import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

set_option linter.unusedSectionVars false
open Module Matrix AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def matrixInProof_799 {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ := U.map Int.cast

def frameInProof_95 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ Y *ᵥ x

theorem matrixIdentity_1191 {n : ℕ} (U W : Matrix (Fin n) (Fin n) ℤ) : matrixInProof_799 (U * W) = matrixInProof_799 U * matrixInProof_799 W := by
  ext i j
  simp [matrixInProof_799, Matrix.mul_apply]

theorem mulIdentity_1477 {n : ℕ} (Y A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    frameInProof_95 (Aᵀ * Y * A) x = frameInProof_95 Y (A *ᵥ x) := by
  unfold frameInProof_95
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem singleIdentity_167 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    frameInProof_95 Y (Pi.single i 1) = Y i i := by
  simp [frameInProof_95]

def MatrixIsUnitCondition_7 {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Prop :=
  ∀ U : Matrix (Fin n) (Fin n) ℤ, IsUnit U → ∀ i, μ ≤ frameInProof_95 Y (matrixInProof_799 U *ᵥ Pi.single i 1)

def matrixInProof_746 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  Matrix.of (Fin.cons (Fin.cons 1 s) fun i => Fin.cons 0 (W i))

theorem isUnitMatrix_23 (s : Fin g → ℤ) {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) : IsUnit (matrixInProof_746 s W) := by
  rw [Matrix.isUnit_iff_isUnit_det] at w ⊢
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have e : (matrixInProof_746 s W).submatrix (Fin.succAbove 0) Fin.succ = W := by
    ext i j
    simp [matrixInProof_746]
  rw [e]
  simpa [matrixInProof_746] using w

theorem consIdentity_4 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (a : ℝ) (y : Fin g → ℝ) :
    matrixInProof_799 (matrixInProof_746 s W) *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ) =
      Fin.cons (a + (fun j => (s j : ℝ)) ⬝ᵥ y) (matrixInProof_799 W *ᵥ y) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [matrixInProof_799, matrixInProof_746, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def succInProof_8 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Fin g → ℝ := fun j => Y 0 j.succ / Y 0 0

def matrixInProof_722 (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  Y.submatrix Fin.succ Fin.succ - Y 0 0 • Matrix.vecMulVec (succInProof_8 Y) (succInProof_8 Y)

theorem matrixIsSymm_15 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) : (matrixInProof_722 Y).IsSymm := by
  ext i j
  simp [matrixInProof_722, Matrix.vecMulVec_apply, s.apply, mul_comm]

theorem consEqSucc_3 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0) (a : ℝ)
    (y : Fin g → ℝ) : frameInProof_95 Y (Fin.cons a y) = Y 0 0 * (a + succInProof_8 Y ⬝ᵥ y) ^ 2 + frameInProof_95 (matrixInProof_722 Y) y := by
  have e₁ : frameInProof_95 (matrixInProof_722 Y) y = frameInProof_95 (Y.submatrix Fin.succ Fin.succ) y - Y 0 0 * (succInProof_8 Y ⬝ᵥ y) ^ 2 := by
    unfold frameInProof_95 matrixInProof_722
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, dotProduct_smul,
      op_smul_eq_smul, dotProduct_smul, dotProduct_comm y (succInProof_8 Y)]
    simp only [smul_eq_mul]
    ring
  have e₂ : Y 0 0 * (succInProof_8 Y ⬝ᵥ y) = ∑ j, Y 0 j.succ * y j := by
    unfold dotProduct succInProof_8
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have e₃ : frameInProof_95 Y (Fin.cons a y) = Y 0 0 * a ^ 2 + 2 * a * (∑ j, Y 0 j.succ * y j) +
      frameInProof_95 (Y.submatrix Fin.succ Fin.succ) y := by
    have : ∑ j, y j * (Y j.succ 0 * a) = a * ∑ j, Y 0 j.succ * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [s.apply 0 j.succ]
      ring
    simp only [frameInProof_95, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Matrix.submatrix_apply, mul_add, Finset.sum_add_distrib]
    rw [this]
    ring
  rw [e₁, e₃, ← e₂]
  ring

theorem matrixIdentity_1051 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) (m : Y 0 0 ≠ 0)
    {W : Matrix (Fin g) (Fin g) ℤ} (w : IsUnit W) :
    ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (t : Fin g → ℝ), IsUnit U ∧ (∀ j, |t j| ≤ 1 / 2) ∧
      ∀ a y, frameInProof_95 Y (matrixInProof_799 U *ᵥ (Fin.cons a y : Fin (g + 1) → ℝ)) =
        Y 0 0 * (a + t ⬝ᵥ y) ^ 2 + frameInProof_95 (matrixInProof_722 Y) (matrixInProof_799 W *ᵥ y) := by
  refine ⟨matrixInProof_746 (fun j => -round ((succInProof_8 Y ᵥ* matrixInProof_799 W) j)) W,
    (fun j => ((-round ((succInProof_8 Y ᵥ* matrixInProof_799 W) j) : ℤ) : ℝ)) + succInProof_8 Y ᵥ* matrixInProof_799 W, isUnitMatrix_23 _ w, fun j => ?_,
    fun a y => ?_⟩
  · have := abs_sub_round ((succInProof_8 Y ᵥ* matrixInProof_799 W) j)
    simpa [sub_eq_neg_add] using this
  · rw [consIdentity_4, consEqSucc_3 s m, add_dotProduct, Matrix.dotProduct_mulVec, add_assoc]

theorem powLeMul_71 {t : Fin g → ℝ} (h : ∀ j, |t j| ≤ 1 / 2) (y : Fin g → ℝ) :
    (t ⬝ᵥ y) ^ 2 ≤ g / 4 * y ⬝ᵥ y := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ t y
  have b : ∑ j, t j ^ 2 ≤ (g : ℝ) / 4 := by
    calc ∑ j, t j ^ 2 ≤ ∑ _j : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := h j
          nlinarith [abs_nonneg (t j), sq_abs (t j)]
      _ = g / 4 := by simp; ring
  have c : y ⬝ᵥ y = ∑ j, y j ^ 2 := by simp [dotProduct, sq]
  rw [c]
  exact a.trans (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem isUnitLeMatrix (ih : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → MatrixIsUnitCondition_7 Y μ →
      ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * frameInProof_95 Y (matrixInProof_799 U *ᵥ x))
    {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (s : Y.IsSymm) {μ : ℝ} (p : 0 < μ) (h : MatrixIsUnitCondition_7 Y μ)
    (a : μ ≤ Y 0 0) (b : Y 0 0 ≤ 2 * μ) :
    ∃ U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit U ∧
      ∀ x, μ * x ⬝ᵥ x ≤ (g + 2) ^ (g + 1) * frameInProof_95 Y (matrixInProof_799 U *ᵥ x) := by
  have m : Y 0 0 ≠ 0 := (p.trans_le a).ne'
  have h' : MatrixIsUnitCondition_7 (matrixInProof_722 Y) (μ / 2) := fun W w i => by
    obtain ⟨U, t, u, ht, e⟩ := matrixIdentity_1051 s m w
    have k := h U u i.succ
    have : (Pi.single i.succ 1 : Fin (g + 1) → ℝ) = Fin.cons 0 (Pi.single i 1) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
    rw [this, e] at k
    simp only [dotProduct_single, zero_add, mul_one] at k
    have t2 : t i ^ 2 ≤ 1 / 4 := by
      have := ht i
      nlinarith [abs_nonneg (t i), sq_abs (t i)]
    nlinarith [mul_le_mul_of_nonneg_left t2 (p.trans_le a).le]
  obtain ⟨W, w, k⟩ := ih _ (matrixIsSymm_15 s) _ (half_pos p) h'
  obtain ⟨U, t, u, ht, e⟩ := matrixIdentity_1051 s m w
  refine ⟨U, u, fun x => ?_⟩
  rw [← Fin.cons_self_tail x, e]
  generalize x 0 = c
  generalize Fin.tail x = y
  have d : (Fin.cons c y : Fin (g + 1) → ℝ) ⬝ᵥ Fin.cons c y = c ^ 2 + y ⬝ᵥ y := by
    simp [dotProduct, Fin.sum_univ_succ, sq]
  rw [d]
  have k := k y
  have cs := powLeMul_71 ht y
  have y0Impl : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have g0Impl : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have C1 : (1 : ℝ) ≤ (g + 1) ^ g := one_le_pow₀ (by linarith)
  have C2Impl : ((g : ℝ) + 1) ^ g ≤ (g + 2) ^ g := pow_le_pow_left₀ (by linarith) (by linarith) g
  generalize frameInProof_95 (matrixInProof_722 Y) (matrixInProof_799 W *ᵥ y) = q at k ⊢
  generalize y ⬝ᵥ y = n at *
  generalize t ⬝ᵥ y = z at *
  have q0 : 0 ≤ q := by
    by_contra hq
    have := mul_neg_of_pos_of_neg (lt_of_lt_of_le one_pos C1) (not_le.1 hq)
    nlinarith [mul_nonneg (half_pos p).le y0Impl]
  have A : c ^ 2 ≤ 2 * (c + z) ^ 2 + g / 2 * n := by nlinarith [sq_nonneg (c + 2 * z)]
  have B : μ * (c + z) ^ 2 ≤ Y 0 0 * (c + z) ^ 2 := mul_le_mul_of_nonneg_right a (sq_nonneg _)
  have constantZeroImpl : 0 ≤ Y 0 0 * (c + z) ^ 2 := mul_nonneg (p.trans_le a).le (sq_nonneg _)
  have D : μ / 2 * n ≤ (g + 2) ^ g * q := k.trans (mul_le_mul_of_nonneg_right C2Impl q0)
  have D' := mul_le_mul_of_nonneg_left D (by linarith : (0 : ℝ) ≤ g + 2)
  have E : (2 : ℝ) ≤ (g + 2) ^ g * (g + 2) := by nlinarith
  have E' := mul_le_mul_of_nonneg_right E constantZeroImpl
  have A' := mul_le_mul_of_nonneg_left A p.le
  rw [pow_succ ((g : ℝ) + 2)]
  nlinarith

theorem matrixBound_280 (g : ℕ) : ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm → ∀ μ, 0 < μ → MatrixIsUnitCondition_7 Y μ →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x, μ * x ⬝ᵥ x ≤ (g + 1) ^ g * frameInProof_95 Y (matrixInProof_799 U *ᵥ x) := by
  induction g with
  | zero => exact fun Y _ μ _ _ => ⟨1, isUnit_one, fun x => by simp [frameInProof_95, dotProduct]⟩
  | succ g ih =>
    intro Y s μ p h
    let S : Set ℝ := {v | ∃ (U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ) (i : _), IsUnit U ∧
      v = frameInProof_95 Y (matrixInProof_799 U *ᵥ Pi.single i 1)}
    have ne : S.Nonempty := ⟨_, 1, 0, isUnit_one, rfl⟩
    have lb : ∀ v ∈ S, μ ≤ v := by
      rintro _ ⟨U, i, u, rfl⟩
      exact h U u i
    have l : μ ≤ sInf S := le_csInf ne lb
    have h₀ : MatrixIsUnitCondition_7 Y (sInf S) := fun U u i => csInf_le ⟨μ, lb⟩ ⟨U, i, u, rfl⟩
    obtain ⟨_, ⟨U, i, u, rfl⟩, lt⟩ := exists_lt_of_csInf_lt ne (by linarith : sInf S < 2 * sInf S)
    let U₁ := U.submatrix id (Equiv.swap 0 i)
    have u₁ : IsUnit U₁ := by
      rw [Matrix.isUnit_iff_isUnit_det] at u ⊢
      rw [Matrix.det_permute']
      exact (Units.isUnit _).mul u
    have e : matrixInProof_799 U₁ *ᵥ Pi.single 0 1 = matrixInProof_799 U *ᵥ Pi.single i 1 := by
      funext j
      simp [matrixInProof_799, U₁]
    have e₀ : ((matrixInProof_799 U₁)ᵀ * Y * matrixInProof_799 U₁) 0 0 = frameInProof_95 Y (matrixInProof_799 U *ᵥ Pi.single i 1) := by
      rw [← e, ← mulIdentity_1477, singleIdentity_167]
    have s₁ : ((matrixInProof_799 U₁)ᵀ * Y * matrixInProof_799 U₁).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s.eq, Matrix.mul_assoc]
    have h₁ : MatrixIsUnitCondition_7 ((matrixInProof_799 U₁)ᵀ * Y * matrixInProof_799 U₁) (sInf S) := fun W w j => by
      rw [mulIdentity_1477, Matrix.mulVec_mulVec, ← matrixIdentity_1191]
      exact h₀ _ (u₁.mul w) j
    obtain ⟨W, w, k⟩ := isUnitLeMatrix ih s₁ (p.trans_le l) h₁ (by rw [e₀]; exact h₀ U u i) (by rw [e₀]; exact lt.le)
    refine ⟨U₁ * W, u₁.mul w, fun x => ?_⟩
    have k := k x
    rw [mulIdentity_1477, Matrix.mulVec_mulVec, ← matrixIdentity_1191] at k
    have x0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have c : ((g + 1 : ℕ) : ℝ) + 1 = g + 2 := by push_cast; ring
    rw [c]
    exact (mul_le_mul_of_nonneg_right l x0).trans k

theorem mulLeCast (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ) (s : Y.IsSymm) (μ : ℝ) (m : 0 < μ)
    (h : ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U → ∀ i,
      μ ≤ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) i i) :
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U ∧ ∀ x : Fin g → ℝ,
      μ * x ⬝ᵥ x ≤ (g + 1) ^ g * x ⬝ᵥ ((U.map Int.cast)ᵀ * Y * U.map Int.cast : Matrix _ _ ℝ) *ᵥ x := by
  obtain ⟨U, u, k⟩ := matrixBound_280 g Y s μ m fun U u i => by
    rw [← mulIdentity_1477, singleIdentity_167]
    exact h U u i
  refine ⟨U, u, fun x => ?_⟩
  have k := k x
  rw [← mulIdentity_1477] at k
  exact k

end ThetaConstants.K.frameInProof

end

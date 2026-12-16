import P.NumberFieldAbc.FixedDegreeInequality.First
import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition
import P.NumberFieldAbc.RelativeForm.ExistsEtaleChart

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)

namespace NumberFieldRelativeInequalityAt_2

theorem monotoneInProof_53 : Monotone (arithmeticInProof 0) := fun a b h => by
  unfold arithmeticInProof
  exact Nat.pow_le_pow_left (by omega) _

theorem bBound_19 (b : ℕ) : b ≤ arithmeticInProof 0 b := by
  unfold arithmeticInProof
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem powBoundInProof_6 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (arithmeticInProof 0)^[i] b ≤ (arithmeticInProof 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map monotoneInProof_53 (bBound_19 b) h

theorem powBoundInProof_641 (g : ℕ) : (g + 1) ^ 3 ≤ arithmeticInProof 0 g := by
  unfold arithmeticInProof
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem powBoundInProof_792 (g : ℕ) : existsLogCard 0 1 ((g + 1) ^ 3) ≤ (arithmeticInProof 0)^[10] g := by
  unfold existsLogCard
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact monotoneInProof_53.iterate 9 (powBoundInProof_641 g)

theorem addBound_397 (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ arithmeticInProof 0 X := by
  unfold arithmeticInProof
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem powBoundInProof_670 {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (existsLogCard 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ existsLogCard 0 2 g := by
  set X := (arithmeticInProof 0)^[10] g with hX
  have hSubmoduleSubfieldIdentity_2 : g ≤ X := powBoundInProof_6 (i := 0) g (Nat.zero_le 10)
  have h₁ : existsLogCard 0 1 ((g + 1) ^ 3) ≤ X := powBoundInProof_792 g
  calc k * (N * (existsLogCard 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ arithmeticInProof 0 X := addBound_397 X
    _ = (arithmeticInProof 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ existsLogCard 0 2 g := powBoundInProof_6 g (by norm_num)

theorem oneBound_43 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem expBound_149 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (modularFormCard.varLocalHeight t) := by
  unfold modularFormCard.varLocalHeight
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem logBound_11 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold AbcStatement.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem valueNonneg_47 (F : Type) [Field F] [NumberField F] : 0 ≤ cfInProof_2 F := by
  unfold cfInProof_2
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ cfInProof F := by
    unfold cfInProof
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold AbcStatement.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end NumberFieldRelativeInequalityAt_2

open NumberFieldRelativeInequalityAt_2 in
theorem notExistsNotLe : NumberFieldRelativeInequalityAt_2 := by
  intro _ finitePlace_29 quotInProof_4 F _ _ k s r g 𝓛 c x V A J hk hs hKLeG hsr _ hV hJImpl finsuppSingle_53
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply finsuppSingle_53
  have coreInProof : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((existsLogCard 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (existsLogCard 0 2 g : ℕ) := by exact_mod_cast powBoundInProof_670 hKLeG hsr
  have hMatrixIdentity_2 : 0 < ((existsLogCard 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < arithmeticInProof 0 g := by unfold arithmeticInProof; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (powBoundInProof_6 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((existsLogCard 0 2 g : ℕ) : ℝ) with hGdef
  set G₁ : ℝ := ((existsLogCard 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with finitePlace_30
  set N : ℝ := ((s + r : ℕ) : ℝ) with hXIdentity_2
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := valueNonneg_47 F
  have hContDiffOnIdentity : 1 ≤ heightImpl c := by
    unfold heightImpl
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valueNonneg_2 (c k)]
  rw [mul_add] at hJImpl
  have hHeightIdentity_7 : G * heightImpl c ≤ J := by nlinarith
  have hMulLeJ_2 : G * cfInProof_2 F ≤ J := by nlinarith
  have hJ0Impl : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [hXIdentity_2]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (heightImpl c + ∑ l, ht (x l)) := by
    intro l
    have h := quotInProof_4 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← finitePlace_30] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (heightImpl c + ∑ l, ht (x l)) := by unfold heightImpl; ring
  have uniformPoints_2 : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := logBound_11 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (heightImpl c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * heightImpl c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => uniformPoints_2 l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [hXIdentity_2]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * cfInProof_2 F) ≤ J := by
    have branchInProof_26 : G * (∑ l, ht (V i₀ l / x l) + 2 * cfInProof_2 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * cfInProof_2 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * cfInProof_2 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ hMatrixIdentity_2
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * cfInProof_2 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * cfInProof_2 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have topInProof_63 : ∑ l, ht (V i₀ l / x l) + 2 * cfInProof_2 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := finitePlace_29 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have hcoord : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [hcoord, zero_mul, sub_zero]
    exact oneBound_43 w _
  · intro w l
    rw [hcoord]
    exact le_trans (expBound_149 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 topInProof_63))

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)

private theorem valueNonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem heightNonneg {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valueNonneg_2 (c j)]

private theorem valueNonneg_11 (K : Type) [Field K] [NumberField K] : 0 ≤ cfInProof K := by
  unfold cfInProof
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem valueNonneg_47 (K : Type) [Field K] [NumberField K] : 0 ≤ cfInProof_2 K := by
  unfold cfInProof_2
  linarith [Real.log_natCast_nonneg (finrank ℚ K), valueNonneg_11 K]

private theorem nLePow_15 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem kLeFactorial (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem mulNonnegCastNonneg : NumberFieldFactorialCondition := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK hTSubsetIcc hKW hT hTotalDegreeLeG hJImpl
  refine ⟨(kLeFactorial k K s y).trans (hT.trans (hTSubsetIcc.trans hTotalDegreeLeG)),
    hK.trans ((nLePow_15 K).trans (hKW.trans hTotalDegreeLeG)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (heightNonneg c) (valueNonneg_47 F))).trans hJImpl

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open Matrix

namespace NumberFieldMatrixCondition_19
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem fieldIdentityNeZero (d : NumberFieldMatrixInfinitePlaceData F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = matrixInProof_153 d.x V * C) :
    ((d.fieldIdentity finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have hSumEqZero : ((d.fieldIdentity finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [NumberFieldMatrixInfinitePlaceData.fieldIdentity, hν, matrixInProof_153, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [NumberFieldMatrixInfinitePlaceData.fieldIdentity]
    · simp [NumberFieldMatrixInfinitePlaceData.fieldIdentity]
    · simp [NumberFieldMatrixInfinitePlaceData.fieldIdentity, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, hSumEqZero, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem fieldIdentityNeZero_2 (d : NumberFieldMatrixInfinitePlaceData F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.fieldIdentity π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.fieldIdentity π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.fieldIdentity π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.fieldIdentity (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, NumberFieldMatrixInfinitePlaceData.fieldIdentity, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, NumberFieldMatrixInfinitePlaceData.fieldIdentity, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end NumberFieldMatrixCondition_19

open NumberFieldMatrixCondition_19 in
theorem keyFieldIdentity : NumberFieldMatrixCondition_19 := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.fieldIdentity π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using fieldIdentityNeZero d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact fieldIdentityNeZero_2 d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.RelativeForm Arithmetic.RelativeForm.NumberFieldMatrixCondition_4

namespace NumberFieldInfinitePlaceCondition_6
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def matrixInProof_286 (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem matrixEqAdd_14 (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem matrixEqOne_25 {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * matrixInProof_286 i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => matrixInProof_286 i₀ e u k j) i = _
  rw [matrixEqAdd_14]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [matrixInProof_286]
      field_simp
    · simp [matrixInProof_286, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [matrixInProof_286, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem orderEqK {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (onePosFinrank : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := logIdealPos w
  have pyImpl : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul pyImpl.ne' (by positivity), Real.log_zpow, logEqVAdd w hy, logEqVAdd w hu, onePosFinrank] at a₁
  rw [Real.log_div (by positivity) pyImpl.ne', Real.log_zpow, logEqVAdd w hy, logEqVAdd w hu, onePosFinrank] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem idealIdentity_62 {w : FinitePlace F} {u : F} (hu : u ≠ 0) (onePosFinrank : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have filterIdentity : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := logEqVAdd w hu
  rw [onePosFinrank, Int.cast_one, one_mul, logIdeal_10, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 filterIdentity) h

end NumberFieldInfinitePlaceCondition_6
open NumberFieldInfinitePlaceCondition_6

theorem infinitePlaceKind : NumberFieldInfinitePlaceCondition_6 := by
  intro F ι _ _ _ _ K D W x J u infinitePlaceInProof κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, hValueNeZero_21⟩, -, hS, huw, hexpImpl, honeImpl⟩ := h₁ w
  have minimalPeriodInProof := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (hValueNeZero_21 hk)
    obtain ⟨onePosFinrank, hwe⟩ := honeImpl hk
    have hM := matrixEqOne_25 he minimalPeriodInProof
    show (matrixInProof_138 (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v hvImpl => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [matrixInProof_286, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact oneBound_27 w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (matrixInProof_286 (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← matrixEqAdd_14 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, idealIdentity_62 minimalPeriodInProof onePosFinrank, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (hvImpl _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          orderEqK (hx l) minimalPeriodInProof onePosFinrank (hexpImpl l).1 (by simpa [hk] using (hexpImpl l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact hvImpl l
  · have h1 : matrixInProof_138 (κ₁ w) (u false) = 1 := by simp [matrixInProof_138, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v hvImpl =>
        ⟨0, by simp, fun l => by simpa using hvImpl l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.RelativeForm
open AbcStatement (ht)

theorem finrankCondition_2 : FinrankCondition_4 := by
  intro hend F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isIntegralInProof_181, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have hshapeImpl : ∀ κ, κ.ShiftCondition d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := hend F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.infinitePlaceInProof d.κ₁ S ch.shape
    (d.clsInfinitePlace ch) (d.clsMatrix ch) ch.l₁ e d.t isIntegralInProof_181.ne_zero hK
    (fun w => hshapeImpl _ (hK.2.1 w).1 _) (fun w => hshapeImpl _ (hK.2.2.1 w).1 _)
  have hJImpl : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left hJImpl hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end Arithmetic.FixedDegree

end

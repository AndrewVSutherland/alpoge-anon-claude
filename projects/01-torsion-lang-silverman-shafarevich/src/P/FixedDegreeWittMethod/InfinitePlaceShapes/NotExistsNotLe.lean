import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition3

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

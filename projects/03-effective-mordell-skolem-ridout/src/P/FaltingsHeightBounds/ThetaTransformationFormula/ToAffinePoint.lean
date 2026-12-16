module
public import P.FaltingsHeightBounds.ThetaTransformationFormula.ArithmeticAbelianHeightsCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SuccAboveCasesInsertNthTheory

open Matrix Complex MvPolynomial Filter Topology

def matrixInProof_542 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (j : Fin g) (y : ℝ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ + Matrix.single j j ((y : ℂ) * I)

def succAboveInProof {g M : ℕ} (j : Fin (g + 1)) (c : CharZeroDerivationRankGermData (g + 1) M) :
    CharZeroDerivationRankGermData g M :=
  (c.1 ∘ j.succAbove, c.2 ∘ j.succAbove)

def matrixInProof_156 {g : ℕ} (j : Fin (g + 1)) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  τ.submatrix j.succAbove j.succAbove

theorem siegelMatrix_4 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (j : Fin g) {y : ℝ} (hy : 0 ≤ y) : SiegelImpl (matrixInProof_542 τ j y) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm matrixInProof_542
    rw [Matrix.transpose_add, Matrix.transpose_single, hτ.1.eq]
  · have hmapImpl : (matrixInProof_542 τ j y).map Complex.im = τ.map Complex.im + Matrix.single j j y := by
      ext a b
      simp only [matrixInProof_542, Matrix.map_apply, Matrix.add_apply, Matrix.single_apply,
        Complex.add_im]
      split_ifs <;> simp
    rw [hmapImpl, ← Matrix.diagonal_single]
    refine hτ.2.add_posSemidef (Matrix.PosSemidef.diagonal fun i => ?_)
    by_cases h : i = j
    · subst h; simp [hy]
    · simp [h]

theorem twoMulPosDefMem {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) :
    τ ∈ matrixInProof_141 g := by
  have hmapImpl : (τ + τᵀ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    rw [hτ.1.eq]
    ext a b
    simp
  show ((τ + τᵀ).map Complex.im).PosDef
  rw [hmapImpl]
  exact hτ.2.add hτ.2

theorem matrixEqExp_4 {g : ℕ} (M : ℕ) (P : MvPolynomial (Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (c : CharZeroDerivationRankGermData g M) (n : Fin g → ℤ) (j : Fin g) (y : ℝ) :
    evalDual_2 M P (matrixInProof_542 τ j y) c n =
      (Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℂ) *
        evalDual_2 M P τ c n := by
  have key : dualInProof_14 c n ⬝ᵥ (matrixInProof_542 τ j y) *ᵥ dualInProof_14 c n =
      dualInProof_14 c n ⬝ᵥ τ *ᵥ dualInProof_14 c n + (y : ℂ) * I * dualInProof_14 c n j ^ 2 := by
    simp only [matrixInProof_542, Matrix.add_mulVec, dotProduct_add]
    congr 1
    simp [Matrix.single_mulVec, dotProduct, Function.update_apply]
    ring
  have hu : dualInProof_14 c n j = (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
    simp [dualInProof_14]
  unfold evalDual_2
  rw [key, hu, Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem addIff_46 {g M : ℕ} (hM : 0 < M) (c : CharZeroDerivationRankGermData g M)
    (n : Fin g → ℤ) (j : Fin g) :
    (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 ↔ n j = 0 ∧ (c.1 j : ℕ) = 0 := by
  constructor
  · intro h
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : ((c.1 j : ℕ) : ℝ) < M := by exact_mod_cast (c.1 j).isLt
    have h0 : (0 : ℝ) ≤ ((c.1 j : ℕ) : ℝ) := by positivity
    have h' : (n j : ℝ) * M + ((c.1 j : ℕ) : ℝ) = 0 := by
      field_simp at h
      linarith
    have hn1 : (n j : ℝ) ≤ 0 := by nlinarith
    have hn2 : (-1 : ℝ) < n j := by nlinarith
    have hn : n j = 0 := by
      have a1 : n j ≤ 0 := by exact_mod_cast hn1
      have a2 : -1 < n j := by exact_mod_cast hn2
      omega
    refine ⟨hn, ?_⟩
    rw [hn] at h'
    simp at h'
    exact_mod_cast h'
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

theorem tendstoMatrix (hS : MvPolynomialMatrixCondition_4) {g M : ℕ} (hM : 0 < M)
    (P : MvPolynomial (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (c : CharZeroDerivationRankGermData g M) (j : Fin g) :
    Tendsto (fun y : ℝ => evalDual M P (matrixInProof_542 τ j y) c) atTop
      (𝓝 (∑' n : Fin g → ℤ,
        if n j = 0 ∧ (c.1 j : ℕ) = 0 then evalDual_2 M P τ c n else 0)) := by
  obtain ⟨U, hU, b, hb, hbdImpl⟩ := hS g M P τ (twoMulPosDefMem hτ)
  have integerInProof_30 : τ ∈ U := mem_of_mem_nhds hU
  show Tendsto (fun y : ℝ => ∑' n, evalDual_2 M P (matrixInProof_542 τ j y) c n) atTop _
  refine tendsto_tsum_of_dominated_convergence hb (fun n => ?_) ?_
  · simp only [matrixEqExp_4]
    split_ifs with h
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M = 0 := (addIff_46 hM c n j).2 h
      simp only [h0]
      simp
    · have h0 : (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M ≠ 0 := fun h' =>
        h ((addIff_46 hM c n j).1 h')
      have hpos : 0 < Real.pi * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      have hlim : Tendsto (fun y : ℝ => Real.exp (-(Real.pi * y *
          ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2))) atTop (𝓝 0) := by
        have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hpos)
        refine this.congr (fun y => ?_)
        simp only [Function.comp_apply, id]
        ring_nf
      have := ((Complex.continuous_ofReal.tendsto 0).comp hlim).mul_const
        (evalDual_2 M P τ c n)
      simpa using this
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy n
    rw [matrixEqExp_4, norm_mul]
    refine le_trans ?_ (hbdImpl τ integerInProof_30 c n)
    have h1 : ‖((Real.exp (-(Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2)) : ℝ) : ℂ)‖
        ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Real.pi * y * ((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M) ^ 2 := by positivity
      linarith
    calc _ ≤ 1 * ‖evalDual_2 M P τ c n‖ := by gcongr
      _ = _ := one_mul _

theorem dualEqInsertNth {g M : ℕ} (c : CharZeroDerivationRankGermData (g + 1) M) (j : Fin (g + 1))
    (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    dualInProof_14 c (Fin.insertNth j 0 n) = Fin.insertNth j 0 (dualInProof_14 (succAboveInProof j c) n) := by
  funext i
  induction i using Fin.succAboveCases j with
  | x => simp [dualInProof_14, hc]
  | p k => simp [dualInProof_14, succAboveInProof]

theorem insertNthEqMatrix {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : CharZeroDerivationRankGermData (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) (n : Fin g → ℤ) :
    evalDual_2 M 1 τ c (Fin.insertNth j 0 n) =
      evalDual_2 M 1 (matrixInProof_156 j τ) (succAboveInProof j c) n := by
  set u := dualInProof_14 (succAboveInProof j c) n with hu
  have h1 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ τ *ᵥ Fin.insertNth j 0 u =
      u ⬝ᵥ matrixInProof_156 j τ *ᵥ u := by
    simp only [dotProduct, mulVec, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, mul_zero, zero_add, matrixInProof_156, submatrix_apply]
  have h2 : (Fin.insertNth j 0 u : Fin (g + 1) → ℂ) ⬝ᵥ (fun i => ((c.2 i : ℕ) : ℂ) / M) =
      u ⬝ᵥ fun i => (((succAboveInProof j c).2 i : ℕ) : ℂ) / M := by
    simp only [dotProduct, Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, zero_mul, zero_add, succAboveInProof, Function.comp_apply]
  unfold evalDual_2
  rw [dualEqInsertNth c j hc n, ← hu, h1, h2]
  simp

theorem matrixIdentity_977 {g M : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (c : CharZeroDerivationRankGermData (g + 1) M) (j : Fin (g + 1)) (hc : (c.1 j : ℕ) = 0) :
    (∑' n : Fin (g + 1) → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then evalDual_2 M 1 τ c n else 0) =
      evalDual M 1 (matrixInProof_156 j τ) (succAboveInProof j c) := by
  have hinj : Function.Injective (fun n : Fin g → ℤ => (Fin.insertNth j 0 n : Fin (g + 1) → ℤ)) :=
    fun n m h => by simpa using congrArg (Fin.removeNth j) h
  rw [← hinj.tsum_eq]
  · unfold evalDual
    congr 1
    funext n
    simp only [Fin.insertNth_apply_same, true_and, hc, ite_true]
    exact insertNthEqMatrix τ c j hc n
  · intro n hn
    have h0 : n j = 0 := by
      by_contra h
      exact hn (by simp [h])
    exact ⟨Fin.removeNth j n, by simp [← h0]⟩

theorem tendstoGtMatrix_28 (hS : MvPolynomialMatrixCondition_4)
    (hD : MatrixExpCondition) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (hτ : SiegelImpl τ) (j : Fin (g + 1)) (c : CharZeroDerivationRankGermData (g + 1) M) :
    Tendsto (fun y : ℝ => expInProof M (matrixInProof_542 τ j y) c) atTop
      (𝓝 (if (c.1 j : ℕ) = 0 then expInProof M (matrixInProof_156 j τ) (succAboveInProof j c) else 0)) := by
  have h := tendstoMatrix hS hM 1 hτ c j
  simp only [← (hD _ _ _ _).1] at h
  by_cases hc : (c.1 j : ℕ) = 0
  · simp only [hc, ↓reduceIte]
    rw [(hD _ _ _ _).1, ← matrixIdentity_977 τ c j hc]
    exact h
  · simp only [hc, ↓reduceIte]
    simpa [hc] using h

theorem tendstoGtMatrix_29 (hS : MvPolynomialMatrixCondition_4)
    (hD : MatrixExpCondition) {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (j : Fin g) (f : Frame g M) :
    Tendsto (fun y : ℝ => genFinsuppMembership M (matrixInProof_542 τ j y) f) atTop (𝓝 0) := by
  classical
  set S : MvPolynomial (Fin g) ℂ → CharZeroDerivationRankGermData g M → ℂ := fun P c =>
    ∑' n : Fin g → ℤ, if n j = 0 ∧ (c.1 j : ℕ) = 0 then evalDual_2 M P τ c n else 0
      with hSdef
  set A : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ :=
    Matrix.of fun s t => t.elim (S 1 (f s)) fun p => S (X p.1.1 * X p.1.2) (f s) with hAEqAdd
  have hA0Impl : A.det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (some ⟨(j, j), le_rfl⟩)
    intro s
    simp only [hAEqAdd, Matrix.of_apply, Option.elim_some, hSdef]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    split_ifs with h
    · simp [evalDual_2, dualInProof_14, h.1, h.2]
    · rfl
  have hNormLeX : ∀ s t, Tendsto (fun y : ℝ => (Matrix.of fun s t : Option (arithmeticAbelianHeights g) =>
      t.elim (expInProof M (matrixInProof_542 τ j y) (f s)) fun p =>
        derivExp M (matrixInProof_542 τ j y) (f s) p) s t) atTop (𝓝 (A s t)) := by
    intro s t
    cases t with
    | none =>
      simp only [hAEqAdd, Matrix.of_apply, Option.elim_none]
      refine (tendstoMatrix hS hM 1 hτ (f s) j).congr' ?_
      filter_upwards with y
      exact ((hD g M _ (f s)).1).symm
    | some p =>
      simp only [hAEqAdd, Matrix.of_apply, Option.elim_some]
      refine (tendstoMatrix hS hM _ hτ (f s) j).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with y hy
      exact ((hD g M _ (f s)).2 (twoMulPosDefMem (siegelMatrix_4 hτ j hy)) p).symm
  rw [← hA0Impl]
  simp only [genFinsuppMembership, Matrix.det_apply]
  refine tendsto_finsetSum _ fun e _ => ?_
  exact (tendsto_finsetProd _ fun i _ => hNormLeX (e i) i).const_smul _

def toAffinePoint_25 {g M : ℕ} (j : Fin (g + 1))
    (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M) (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) : CharZeroDerivationRankGermData (g + 1) M ⊕ Frame (g + 1) M → ℂ :=
  Sum.elim (fun c => ζ c * if ((σ c).1 j : ℕ) = 0 then
    expInProof M τ' (succAboveInProof j (σ c)) else 0) fun _ => 0

theorem tendstoGtAeval (hS : MvPolynomialMatrixCondition_4) (hD : MatrixExpCondition)
    {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ)
    (j : Fin (g + 1)) (σ : CharZeroDerivationRankGermData (g + 1) M ≃ CharZeroDerivationRankGermData (g + 1) M)
    (ζ : CharZeroDerivationRankGermData (g + 1) M → ℂ)
    (G : MvPolynomial (CharZeroDerivationRankGermData (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    Tendsto (fun y : ℝ => aeval (frameInProof_42 σ ζ (matrixInProof_542 τ j y)) G) atTop
      (𝓝 (aeval (toAffinePoint_25 j σ ζ (matrixInProof_156 j τ)) G)) := by
  have hvImpl : Tendsto (fun y : ℝ => frameInProof_42 σ ζ (matrixInProof_542 τ j y)) atTop
      (𝓝 (toAffinePoint_25 j σ ζ (matrixInProof_156 j τ))) := by
    rw [tendsto_pi_nhds]
    rintro (c | f)
    · simp only [frameInProof_42, toAffinePoint_25, Sum.elim_inl]
      exact (tendstoGtMatrix_28 hS hD hM hτ j (σ c)).const_mul (ζ c)
    · simp only [frameInProof_42, toAffinePoint_25, Sum.elim_inr]
      simpa using (tendstoGtMatrix_29 hS hD hM hτ j (fun s => σ (f s))).const_mul
        (∏ s, ζ (f s))
  exact ((MvPolynomial.continuous_eval (p := G)).tendsto _).comp hvImpl

theorem siegelMatrix_5 {g : ℕ} (j : Fin (g + 1))
    {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : SiegelImpl τ) : SiegelImpl (matrixInProof_156 j τ) := by
  refine ⟨hτ.1.submatrix _, ?_⟩
  have : (matrixInProof_156 j τ).map Complex.im = (τ.map Complex.im).submatrix j.succAbove j.succAbove := by
    ext a b
    simp [matrixInProof_156]
  rw [this]
  exact hτ.2.submatrix (Fin.succAbove_right_injective)

end Arithmetic.AbelianHeights.SuccAboveCasesInsertNthTheory

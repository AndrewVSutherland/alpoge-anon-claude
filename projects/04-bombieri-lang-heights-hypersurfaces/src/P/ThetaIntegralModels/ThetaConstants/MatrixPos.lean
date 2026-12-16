module
public import P.ThetaIntegralModels.ThetaConstants.SumIdentity
public import P.ThetaIntegralModels.ThetaConstants.MultisetPiGtThree
public import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp
public import P.ThetaIntegralModels.ThetaConstants.DetBound2
public import P.ThetaIntegralModels.ThetaConstants.GSortEquiv
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma prodEqMul_2 (a b : Fin g) (u : Fin g → ℝ) :
    prodInProof {a, b} u = (u a : ℂ) * u b := by
  simp only [prodInProof, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]

theorem matrixPos_4 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, 0 < M → FactorialCondition_2 g c M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
        C * Real.exp (-K * hermiteInProof τ / M ^ 2) ≤ ‖genFinsuppMembership M τ‖ := by
  classical
  obtain ⟨v, hvImpl, hA⟩ := Arithmetic.MatrixConditionSubmonoidSingleData.matrixNeZero_40 g
  obtain ⟨A, hAEqAdd⟩ : ∃ A : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ,
      A = Matrix.of fun s t => t.elim (1 : ℂ) fun p => (v s p.1.1 : ℂ) * v s p.1.2 := ⟨_, rfl⟩
  rw [← hAEqAdd] at hA
  have hA1 : ∀ s t, ‖A s t‖ ≤ 1 := by
    intro s t
    have hv1 : ∀ j, ‖(v s j : ℂ)‖ ≤ 1 := fun j => by
      rw [Complex.norm_intCast]
      exact_mod_cast hvImpl s j
    cases t with
    | none => simp [hAEqAdd]
    | some p =>
      rw [hAEqAdd, Matrix.of_apply, Option.elim_some, norm_mul]
      exact (mul_le_mul (hv1 _) (hv1 _) (norm_nonneg _) zero_le_one).trans (mul_one 1).le
  have hDetNeZero_2 : 1 ≤ ‖A.det‖ := by
    obtain ⟨Z, hZImpl⟩ : ∃ Z : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℤ,
        Z = Matrix.of fun s t => t.elim (1 : ℤ) fun p => v s p.1.1 * v s p.1.2 := ⟨_, rfl⟩
    have hAZ : A.det = (Z.det : ℂ) := by
      rw [Int.cast_det]
      congr 1
      ext s t
      cases t <;> simp [hAEqAdd, hZImpl]
    have hZ0 : Z.det ≠ 0 := fun h => hA (by rw [hAZ, h, Int.cast_zero])
    rw [hAZ, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hZ0
  set δ : ℝ := 1 / factorialInProof_41 g with hAddIdentity_8
  have hδ : 0 < δ := by
    have := factorialBound_12 g
    positivity
  have hMvPolynomialDistinct : ∀ B : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ,
      (∀ i j, ‖B i j - A i j‖ ≤ δ) → ‖A.det‖ / 2 ≤ ‖B.det‖ := by
    intro B hB
    refine Arithmetic.MatrixConditionSubmonoidSingleData.detBound_8 A B hA1 hDetNeZero_2 fun i j => ?_
    have h := hB i j
    rw [hAddIdentity_8, factorialInProof_41, ← cardEqAdd_9] at h
    push_cast at h ⊢
    exact h
  obtain ⟨K₀, hK₀, hNormInv⟩ := expLeCexp g hc
  refine ⟨Fintype.card (Option (arithmeticAbelianHeights g)) * K₀, by positivity, fun M hMPos hG => ?_⟩
  have hM₁ := (hG g le_rfl).1
  have hLeMaxLeftIdentity_5 : 1 ≤ M := hMPos
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hLeMaxLeftIdentity_5
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hMPos.ne'
  obtain ⟨w, hw⟩ : ∃ w : Option (arithmeticAbelianHeights g) → Multiset (Fin g),
      w = fun t => t.elim 0 fun p => {p.1.1, p.1.2} := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Option (arithmeticAbelianHeights g) → ℂ,
      d = fun t => t.elim 1 fun _ => ((M : ℂ) ^ 2)⁻¹ := ⟨_, rfl⟩
  have hd0Impl : ∀ t, d t ≠ 0 := by
    intro t
    cases t <;> simp [hd, hMc]
  have hnd : ∀ t, ‖d t‖ = t.elim 1 fun _ => ((M : ℝ) ^ 2)⁻¹ := by
    intro t
    cases t <;> simp [hd]
  have hmw : ∀ s t, prodInProof (w t) (fun j => (v s j : ℝ) / M) = A s t * d t := by
    intro s t
    cases t with
    | none => simp [hw, hd, hAEqAdd, prodInProof]
    | some p =>
      simp only [hw, hd, hAEqAdd, Option.elim, prodEqMul_2, Matrix.of_apply]
      push_cast
      ring
  have hcard : ∀ t, (w t).card ≤ 2 := by
    intro t
    cases t <;> simp [hw]
  choose l hl hOneLeMin using fun s : Option (arithmeticAbelianHeights g) =>
    Arithmetic.AbelianHeights.sumIdentity_72 hMPos (v s)
  have hToRealEqENNReal : 0 < ‖A.det‖ := norm_pos_iff.mpr hA
  refine ⟨‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (arithmeticAbelianHeights g), by positivity,
    fun τ hτ => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Option (arithmeticAbelianHeights g) → ℂ,
      θ = fun s => cexpInProof τ 0 fun j => (v s j : ℝ) / M := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ,
      P = Matrix.of fun s t => prodCexp_3 (w t) M τ (fun j => (v s j : ℝ) / M) 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Option (arithmeticAbelianHeights g)) (Option (arithmeticAbelianHeights g)) ℂ,
      B = Matrix.of fun s t => P s t / (θ s * d t) := ⟨_, rfl⟩
  have hValuePos_26 : ∀ s, θ s ≠ 0 := fun s => by
    rw [hθ]
    exact Complex.exp_ne_zero _
  have hBA : ∀ s t, ‖B s t - A s t‖ ≤ δ := by
    intro s t
    have h := hM₁ τ hτ (v s) (hvImpl s) (w t) (hcard t)
    rw [hmw] at h
    have he : B s t - A s t = (P s t - A s t * d t * θ s) / (θ s * d t) := by
      rw [hB, Matrix.of_apply]
      field_simp [hValuePos_26 s, hd0Impl t]
    have hMulEqLeMulOfOneLeRight : δ / (M : ℝ) ^ 2 ≤ δ * ‖d t‖ := by
      rw [hnd]
      cases t with
      | none =>
        simpa using div_le_self hδ.le (one_le_pow₀ hMr)
      | some p => simp [div_eq_mul_inv]
    have hpos : 0 < ‖θ s‖ * ‖d t‖ := mul_pos (norm_pos_iff.mpr (hValuePos_26 s)) (norm_pos_iff.mpr (hd0Impl t))
    rw [he, norm_div, norm_mul, div_le_iff₀ hpos]
    calc ‖P s t - A s t * d t * θ s‖ ≤ δ / (M : ℝ) ^ 2 * ‖θ s‖ := by
          rw [hP, Matrix.of_apply, hθ]
          exact h
      _ ≤ δ * ‖d t‖ * ‖θ s‖ := mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeRight (norm_nonneg _)
      _ = δ * (‖θ s‖ * ‖d t‖) := by ring
  have hdetImpl : P.det = (∏ s, θ s) * ((∏ t, d t) * B.det) := by
    have e1 : P = Matrix.of fun s t => θ s * (Matrix.of fun s t => d t * B s t) s t := by
      ext s t
      rw [Matrix.of_apply, Matrix.of_apply, hB, Matrix.of_apply]
      field_simp [hValuePos_26 s, hd0Impl t]
    rw [e1, Matrix.det_mul_column, Matrix.det_mul_row]
  have hD : ∏ t, ‖d t‖ = ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (arithmeticAbelianHeights g) := by
    rw [Fintype.prod_option]
    simp [hnd]
  have hE : Real.exp (-(Fintype.card (Option (arithmeticAbelianHeights g)) * K₀) * hermiteInProof τ / M ^ 2) ≤
      ∏ s, ‖θ s‖ := by
    calc Real.exp (-(Fintype.card (Option (arithmeticAbelianHeights g)) * K₀) * hermiteInProof τ / M ^ 2)
        = ∏ _s : Option (arithmeticAbelianHeights g), Real.exp (-K₀ * hermiteInProof τ / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
          ring_nf
      _ ≤ ∏ s, ‖θ s‖ := Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun s _ => by
          rw [hθ]
          exact hNormInv M τ hτ (v s) (hvImpl s)
  have hPl : P = Matrix.of fun s t => ∑ c, l s c *
      t.elim (expInProof M τ c) fun p => derivExp M τ c p := by
    ext s t
    rw [hP, Matrix.of_apply, Matrix.of_apply, hOneLeMin s (w t) τ hτ.1 0]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    cases t with
    | none =>
      rw [hw]
      exact (tsumCongrMultisetEq M τ 0 c).symm
    | some p =>
      rw [hw]
      exact (derivExpEqProdCexp M hτ.1 c p).symm
  have hupImpl : ‖P.det‖ ≤ ‖genFinsuppMembership M τ‖ := by
    rw [hPl]
    exact Arithmetic.MatrixConditionSubmonoidSingleData.matrixGt_39 l hl fun c t => t.elim (expInProof M τ c) fun p =>
      derivExp M τ c p
  refine le_trans ?_ hupImpl
  rw [hdetImpl, norm_mul, norm_mul, norm_prod, norm_prod, hD]
  calc ‖A.det‖ / 2 * ((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (arithmeticAbelianHeights g) *
        Real.exp (-(Fintype.card (Option (arithmeticAbelianHeights g)) * K₀) * hermiteInProof τ / M ^ 2)
      = Real.exp (-(Fintype.card (Option (arithmeticAbelianHeights g)) * K₀) * hermiteInProof τ / M ^ 2) *
          (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (arithmeticAbelianHeights g) * (‖A.det‖ / 2)) := by ring
    _ ≤ (∏ s, ‖θ s‖) * (((M : ℝ) ^ 2)⁻¹ ^ Fintype.card (arithmeticAbelianHeights g) * ‖B.det‖) :=
        mul_le_mul hE (mul_le_mul_of_nonneg_left (hMvPolynomialDistinct B hBA) (by positivity)) (by positivity)
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem matrixPos_12 (g : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (M₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ, 0 < C ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelCondition c τ →
        C * Real.exp (-K * hermiteInProof τ / M ^ 2) ≤ ‖genFinsuppMembership M τ‖ := by
  obtain ⟨K, hK, hKM⟩ := matrixPos_4 g hc
  obtain ⟨M₀, hOneBound_23⟩ := existsFactorialCondition g hc
  exact ⟨max M₀ 1, K, hK, fun M hM =>
    hKM M (le_trans (le_max_right _ _) hM) (hOneBound_23 M (le_trans (le_max_left _ _) hM))⟩

end Arithmetic.AbelianHeights

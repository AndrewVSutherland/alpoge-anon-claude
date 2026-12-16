import P.FixedDegreeWittMethod.InfinitePlaceShapes.FinrankConditionCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead AbsoluteValueMatrixCondition)
open AbcStatement (ht)

namespace ArithmeticFixedDegreeCondition_22
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem valueNonneg_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem oneLeHeight {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => valueNonneg_2 (c j)]

omit [NumberField F] in
theorem valueNonneg_11 (K : Type) [Field K] [NumberField K] : 0 ≤ cfInProof K := by
  unfold cfInProof
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem valueNonneg_47 (K : Type) [Field K] [NumberField K] : 0 ≤ cfInProof_2 K := by
  unfold cfInProof_2
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), valueNonneg_11 K]

theorem valuePos_15 (bGt : MonotoneConditionCondition) {g : ℕ} (hg : 0 < g) : 0 < existsLogCard 0 2 g :=
  hg.trans_le (((bGt 0).2.2 (arithmeticInProof 0) (bGt 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)

theorem oneLeLam_4 (d : NumberFieldMatrixInfinitePlaceData F s r) : 1 ≤ d.evalIff :=
  Nat.ceil_pos.2 (Real.exp_pos _)

theorem valuePos_115 (d : NumberFieldMatrixInfinitePlaceData F s r) (hJImpl : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.logEvalIff := by
  unfold NumberFieldMatrixInfinitePlaceData.logEvalIff NumberFieldMatrixInfinitePlaceData.evalIff
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2

theorem powBoundInProof_108 {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)

theorem aLeMul_3 {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)

theorem powBoundInProof_859 {φ : Type} (d : NumberFieldMatrixInfinitePlaceData F s r) (ch : ShapeOrderClsShapeData s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.logEvalIff) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : DepTauCardDepData (Fin s ⊕ Fin r)} (hk1Impl : κ.kind ≠ 1) (hRealEqTrue : κ.real = true) (jjImpl : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.matrixInProof_173 ch κ jjImpl l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [NumberFieldMatrixInfinitePlaceData.matrixInProof_173, matrixInProof_138]
  simp only [hk1Impl, NumberFieldMatrixInfinitePlaceData.factorialInProof_19, hRealEqTrue, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have hscImpl : (0 : ℝ) < d.evalIff := by exact_mod_cast oneLeLam_4 d
  by_cases hk : (k : ℕ) < jjImpl ∧ (k : ℕ) < s
  · refine powBoundInProof_108 (A := max (d.L ⟨k, hk.2⟩) 0) ?_ hscImpl ?_
    · simp only [NumberFieldMatrixInfinitePlaceData.fieldIdentity, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [NumberFieldMatrixInfinitePlaceData.size, hk, and_self, ↓reduceDIte]
      exact aLeMul_3 hℓ
  · refine powBoundInProof_108 (A := 0) ?_ hscImpl ?_
    · simp only [NumberFieldMatrixInfinitePlaceData.fieldIdentity, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [NumberFieldMatrixInfinitePlaceData.size, hk, ↓reduceDIte, zero_add]
      exact aLeMul_3 hℓ

omit [NumberField F] in
theorem oneBound_112 (leadInProof_8 : AbsoluteValueMatrixCondition) (leadInProof_7 : MatrixLeadCondition) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold mulEqFactorial
  split_ifs with h
  · set τ := epsilonFinSumFinEquiv w M
    obtain ⟨Y, B, hSubmoduleDepMembership⟩ := leadInProof_7 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => ComputableMatrixCondition M τ p.1 p.2) ⟨(Y, B), hSubmoduleDepMembership⟩
    have hτ : ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := leadInProof_8 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end ArithmeticFixedDegreeCondition_22
open ArithmeticFixedDegreeCondition_22

theorem bGtHbalanced : ArithmeticFixedDegreeCondition_22 := by
  intro bGt leadInProof_8 leadInProof_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, hbalanced, -, hKW, -, -, hTotalDegreeLeG, -, -, hJImpl, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨hInlIdentity_17, hRealEqTrue, hSubalgebraMemArithmetic, huw, hexpImpl⟩ := hinf w
  have minimalPeriodInProof := (hu true).1
  obtain ⟨hshapeImpl, horder⟩ := hC.2.1 (d.infinitePlaceInProof w) hInlIdentity_17
    fun j => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.infinitePlaceInProof w) j)
  replace hshapeImpl : ch.shape (d.clsInfinitePlace ch w) = d.infinitePlaceInProof w := hshapeImpl
  replace horder : ch.order (d.clsInfinitePlace ch w) =
      fun j : Fin (s + 1) => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.infinitePlaceInProof w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans hTotalDegreeLeG)
  have hlev : (1 : ℝ) ≤ existsLogCard 0 2 g := by exact_mod_cast valuePos_15 bGt hg
  have hIdealEqBy : 0 < d.J := by
    have h1 := oneLeHeight c
    have h2 := valueNonneg_47 F
    nlinarith
  have hℓ := valuePos_115 d hIdealEqBy (by omega) (by omega)
  have hk1Impl : (d.infinitePlaceInProof w).kind ≠ 1 := by rw [hSubalgebraMemArithmetic]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixInProof_155 ch (d.clsInfinitePlace ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixInProof_155 ch (d.clsInfinitePlace ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumberFieldMatrixInfinitePlaceData.matrixInProof_155, hshapeImpl, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact oneBound_112 leadInProof_8 leadInProof_7
      (powBoundInProof_859 d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) hk1Impl hRealEqTrue j₀)
  have hFEqMvPolynomial := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using huw
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using (hexpImpl l).1
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, hSubalgebraMemArithmetic, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (hexpImpl l).2 using 2
    simp only [pow_one, zpow_add₀ minimalPeriodInProof, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPolynomial.1 _ _ | simp
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPolynomial.1 _ _ | simp
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, NumberFieldMatrixInfinitePlaceData.factorialInProof_19, hshapeImpl, hRealEqTrue,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast oneLeLam_4 d)
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hFEqMvPolynomial.2 q.1 q.2

end Arithmetic.FixedDegree

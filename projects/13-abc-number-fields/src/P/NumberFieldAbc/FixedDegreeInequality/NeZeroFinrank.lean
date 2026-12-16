import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition
import P.NumberFieldAbc.FixedDegreeInequality.Matrix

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

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.RelativeForm Arithmetic.RelativeForm.NumberFieldMatrixCondition_4 NumberFieldInfinitePlaceCondition_6
open Arithmetic.One (lead AbsoluteValueMatrixCondition)

namespace FinitePlaceCardBoundCondition
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem oneBound_234 {w : FinitePlace F} {κ : DepTauCardDepData (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (hValueNeZero_21 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (matrixInProof_138 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := matrixEqOne_25 (Int.cast_ne_zero.2 (hValueNeZero_21 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, matrixInProof_286,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact oneBound_27 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [matrixInProof_138, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem oneBound_112 (leadInProof_8 : AbsoluteValueMatrixCondition) (leadInProof_7 : MatrixLeadCondition) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((mulEqFactorial M (epsilonFinSumFinEquiv w M)).2 i k) ≤ 1 := by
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
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end FinitePlaceCardBoundCondition
open FinitePlaceCardBoundCondition

theorem hshapeHorder : FinitePlaceCardBoundCondition := by
  intro leadInProof_8 leadInProof_7 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨hInlIdentity_17, hRealEqTrue, -, huw, hexpImpl, honeImpl⟩ := hfin w
  have minimalPeriodInProof := (hu false).1
  obtain ⟨hshapeImpl, horder⟩ := hC.2.1 (d.κ₁ w) hInlIdentity_17
    fun j => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.κ₁ w) j)
  replace hshapeImpl : ch.shape (d.clsMatrix ch w) = d.κ₁ w := hshapeImpl
  replace horder : ch.order (d.clsMatrix ch w) =
      fun j : Fin (s + 1) => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (matrixInProof_138 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    oneBound_234 minimalPeriodInProof huw hInlIdentity_17.2.2 fun h => (honeImpl h).2
  have hM : ∀ (jjImpl : ℕ) l kkImpl, w (d.matrixInProof_173 ch (d.κ₁ w) jjImpl l kkImpl) ≤ 1 := by
    intro jjImpl l kkImpl
    simp only [NumberFieldMatrixInfinitePlaceData.matrixInProof_173, hRealEqTrue, NumberFieldMatrixInfinitePlaceData.factorialInProof_19, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (kkImpl : ℕ) < jjImpl ∧ (kkImpl : ℕ) < s
    · simpa [Matrix.mul_apply, NumberFieldMatrixInfinitePlaceData.fieldIdentity, hk] using (hMin.2.2.1 l ⟨kkImpl, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, NumberFieldMatrixInfinitePlaceData.fieldIdentity, hk] using hΦ l (ch.π jjImpl kkImpl)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [NumberFieldMatrixInfinitePlaceData.matrixInProof_155, hshapeImpl, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact oneBound_112 leadInProof_8 leadInProof_7 (fun x y => w.add_le x y) (hM j₀)
  have hFEqMvPolynomial := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using huw
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue] using (hexpImpl l).1
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (hexpImpl l).2 using 2
    by_cases hk2Impl : (d.κ₁ w).kind = 2 <;>
      simp only [hk2Impl, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ minimalPeriodInProof, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPolynomial.1 _ _ | simp
  · simp only [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, hshapeImpl, hRealEqTrue, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact hFEqMvPolynomial.1 _ _ | simp
  · simp [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight, NumberFieldMatrixInfinitePlaceData.factorialInProof_19, hshapeImpl, hRealEqTrue]
  · simpa [ShapeKindData.evalIdentity_2, NumberFieldMatrixInfinitePlaceData.cardBound_3, NumberFieldMatrixInfinitePlaceData.finrankEqLogHeight] using hFEqMvPolynomial.2 q.1 q.2

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Arithmetic.V Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open AbcStatement (ht)

namespace FinrankCondition_3
variable {F : Type} [Field F]

theorem valueNeZero_117 (hD : MatrixLeadCondition) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (mulEqFactorial M τ).2 i i ≠ 0 := by
  unfold mulEqFactorial
  split_ifs with h
  · obtain ⟨Y, B, hSubmoduleDepMembership⟩ := hD F ι n M τ h
    have hF : ComputableMatrixCondition M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => ComputableMatrixCondition M τ p.1 p.2)
      ⟨(Y, B), hSubmoduleDepMembership⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem logIdentity_116 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (hvImpl : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos hvImpl).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem hasSumGtSum_2 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem logEqZero_10 [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem addBound_270 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem mulIdentity_649 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end FinrankCondition_3

open FinrankCondition_3 in
theorem neZeroFinrank : FinrankCondition_3 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, isIntegralInProof_181, -, hFinrankIdentity, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, valuationWithZero_4⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := isIntegralInProof_181.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.matrixInProof_155 ch f j).2 i i ≠ 0 := fun f i =>
    valueNeZero_117 hD _ _ i
  have hBNotMemRoots : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixInProof_155 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have evalEqNatDegree : (0 : ℕ) < d.evalIff := Nat.ceil_pos.2 (Real.exp_pos _)
  have hvImpl : ∀ a, d.factorialInProof_19 a ≠ 0 := by
    intro a
    cases a
    · simp [NumberFieldMatrixInfinitePlaceData.factorialInProof_19]
    · simp [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, evalEqNatDegree.ne']
  have differentiableOnEqExp : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.finrankEqLogHeight ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixInProof_155 ch f j).2 i i)) -
        ((ch.shape f).valuationEqOne_2 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.existsSubalgebraAlgebraicIndependent j * Real.log (w (d.factorialInProof_19 (ch.shape f).real))) := by
    intro w f
    have h1 := logIdentity_116 w hX (hBNotMemRoots f) (hu (ch.shape f).real).1 (hvImpl (ch.shape f).real) d.D
      (d.T - 2 * d.polynomialMvPolynomial_2 j - 1) ((ch.shape f).valuationEqOne_2 d.D d.W) (d.existsSubalgebraAlgebraicIndependent j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixInProof_155 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.matrixInProof_155 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have hShapeEqInfinitePlace : ∀ v, ch.shape (d.clsInfinitePlace ch v) = d.infinitePlaceInProof v := fun v =>
    (hC.2.1 (d.infinitePlaceInProof v) (hinf v).1 _).1
  have hShapeIdentity_3 : ∀ w, ch.shape (d.clsMatrix ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have hLogIdentity_143 : ∀ v : InfinitePlace F,
      Real.log (v ((d.finrankEqLogHeight ch e).β (some j) (d.clsInfinitePlace ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.matrixInProof_155 ch (d.clsInfinitePlace ch v) j).2 i i)) -
          ((d.infinitePlaceInProof v).valuationEqOne_2 d.D d.W * Real.log (v (d.u true)) + d.existsSubalgebraAlgebraicIndependent j * -d.logEvalIff) := by
    intro v
    have h1 := differentiableOnEqExp v.1 (d.clsInfinitePlace ch v)
    have h2 : v.1 (d.factorialInProof_19 true) = ((d.evalIff : ℕ) : ℝ)⁻¹ := by
      simp only [NumberFieldMatrixInfinitePlaceData.factorialInProof_19, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.evalIff)
    rw [hShapeEqInfinitePlace v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have hLogIdentity_83 : ∀ w : FinitePlace F,
      Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) -
          (d.κ₁ w).valuationEqOne_2 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := differentiableOnEqExp w.1 (d.clsMatrix ch w)
    have h2 : w.1 (d.factorialInProof_19 false) = 1 := by simp [NumberFieldMatrixInfinitePlaceData.factorialInProof_19]
    rw [hShapeIdentity_3 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have hFDivisibility : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.matrixInProof_155 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ hFDivisibility.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have isometryInProof_8 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (hFDivisibility.mem_toFinset.2 hw)))
  have hEqInProof_35 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.matrixInProof_155 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have hShape_3 : ∀ w ∉ S, (((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [DepTauCardDepData.valuationEqOne_2, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => logEqZero_10 (hEqInProof_35 _ i) hw
  have hLogIdentity_21 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) =
      ∑ w ∈ T, Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hwTImpl => hw ?_
    beta_reduce
    rw [hLogIdentity_83 w, logEqZero_10 isometryInProof_8 hwTImpl, hGf w hwTImpl,
      hShape_3 w fun h => hwTImpl (hST h)]
    ring
  have hFinitePlaceBound_2 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun hwTImpl => hw (hGf w hwTImpl)
  have E1Impl := hasSumGtSum_2 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.finrankEqLogHeight ch e).β (some j) (d.clsInfinitePlace ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.matrixInProof_155 ch (d.clsInfinitePlace ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.infinitePlaceInProof v).valuationEqOne_2 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) (d.existsSubalgebraAlgebraicIndependent j * d.logEvalIff)
    (fun v _ => by rw [hLogIdentity_143 v]; ring)
  have E2 := hasSumGtSum_2 T
    (fun w : FinitePlace F => Real.log (w ((d.finrankEqLogHeight ch e).β (some j) (d.clsMatrix ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [hLogIdentity_83 w]; ring)
  have submoduleZMod_23 : ∑ w ∈ T, ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).valuationEqOne_2 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ hwS => by rw [hShape_3 w hwS, zero_mul]).symm
  have E3 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ isometryInProof_8, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have SubPairwiseCondition : d.mvPolynomialInProof_4 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.matrixInProof_155 ch (d.clsInfinitePlace ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.matrixInProof_155 ch (d.clsMatrix ch w) j).2 i i))) := by
    rw [NumberFieldMatrixInfinitePlaceData.mvPolynomialInProof_4, hFinitePlaceBound_2]
  have FullCondition : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hR0Impl : 0 ≤ isLocalRingMaximalIdeal d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : isLocalRingMaximalIdeal d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : isLocalRingMaximalIdeal d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.infinitePlaceInProof d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left hFinrankIdentity (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have hSphereMembership := addBound_270 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have hCastNonnegIdentity := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (isLocalRingMaximalIdeal d S / finrank ℚ F)
    (d.mvPolynomialInProof_4 ch j / finrank ℚ F) hR0Impl hR1 (by linarith [hSphereMembership])
  have hMulLeMulOfNonnegLeftIdentity_26 := mul_le_mul_of_nonneg_left hCastNonnegIdentity hd.le
  rw [mulIdentity_649 hd.ne'] at hMulLeMulOfNonnegLeftIdentity_26
  have frameInProof_9 := congrArg (fun z : ℝ => (d.D : ℝ) * z) E3
  have extInProof_11 := congrArg (fun z : ℝ => ((d.T - 2 * d.polynomialMvPolynomial_2 j - 1 : ℕ) : ℝ) * z) SubPairwiseCondition
  simp only [mul_add, mul_zero, mul_neg] at frameInProof_9 extInProof_11
  rw [infinitePlaceMult_2, hLogIdentity_21, E1Impl, E2, submoduleZMod_23, FullCondition]
  unfold isLocalRingMaximalIdeal at hMulLeMulOfNonnegLeftIdentity_26
  linarith

end Arithmetic.FixedDegree

end

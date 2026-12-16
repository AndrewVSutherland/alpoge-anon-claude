import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

section primeAlgebraicNumbers

variable {F : Type} [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] {v : AbsoluteValue AlgebraicClosureCarrier ℝ} {l : FinitePlace F}

theorem HermiteCondition.valuationIffComap (h : HermiteCondition v l) (a a' : F) : v (up a) ≤ v (up a') ↔ l a ≤ l a' := by
  obtain ⟨_, t, ht, e⟩ := h
  rw [e, e, Real.rpow_le_rpow_iff (apply_nonneg _ _) (apply_nonneg _ _) ht]

theorem HermiteCondition.finitePlaceLeOne (h : HermiteCondition v l) (a : F) : v (up a) ≤ 1 ↔ l a ≤ 1 := by
  simpa using h.valuationIffComap a 1

theorem HermiteCondition.valuationLtOne_8 (h : HermiteCondition v l) (a : F) : v (up a) < 1 ↔ l a < 1 := by
  simpa using (h.valuationIffComap 1 a).not

theorem HermiteCondition.oneStrictBound_8 (h : HermiteCondition v l) {n : ℕ} (hn : l n < 1) : v n < 1 := by
  simpa using (h.valuationLtOne_8 n).2 hn

theorem HermiteCondition.factorizationIdentity (h : HermiteCondition v l) {n : ℕ} (hn : l n = 1) : v n = 1 := by
  obtain ⟨_, t, _, e⟩ := h
  simpa [hn] using e n

theorem oneBound_29 (hvImpl : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 := hvImpl.apply_natCast_le_one (by simp) (by simp)

omit [Algebra F AlgebraicClosureCarrier]

theorem FinitePlacePrimePrimeData.valuePos_17 (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : 0 < dNotMemAdjoin l :=
  (Real.log_pos (by exact_mod_cast (P.prime l).one_lt)).trans_le (P.le l)

theorem FinitePlacePrimePrimeData.aIdentity (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : 0 < l (P.π l) := P.size l ▸ Real.exp_pos _

theorem FinitePlacePrimePrimeData.valuationDistinct_7 (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : l (P.π l) < 1 := by
  rw [P.size, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (P.valuePos_17 l))

theorem FinitePlacePrimePrimeData.castPosOutLt (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : 0 < l (P.p l) :=
  FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (P.prime l).ne_zero)

theorem FinitePlacePrimePrimeData.logIdentity_24 (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : P.hasDerivAtEqEta l = -dNotMemAdjoin l - Real.log (l (P.p l)) := by
  rw [FinitePlacePrimePrimeData.hasDerivAtEqEta, map_div₀, Real.log_div (P.aIdentity l).ne' (P.castPosOutLt l).ne', P.size, Real.log_exp]

theorem FinitePlacePrimePrimeData.valueNonneg_121 (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : 0 ≤ P.hasDerivAtEqEta l := by
  rw [FinitePlacePrimePrimeData.hasDerivAtEqEta, map_div₀]
  exact Real.log_nonneg ((one_le_div (P.castPosOutLt l)).2 (P.top l _ (P.lt l)))

end primeAlgebraicNumbers

section SubalgebraIdealCondition_2

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {β : Valuation AlgebraicClosureCarrier ℝ≥0} {x : K} {c : AlgebraicClosureCarrier} {ρ : ℝ}
  {μ : Valuation K ℝ≥0}

theorem mulIdentity_1150 (V : Val.ModelCondition) (hρ : 0 < ρ) (h : ValuationAlgebraMapNatTraceDualData β x c ρ μ) (a : AlgebraicClosureCarrier) (φ : K) : μ (a • φ) = β a * μ φ := by
  have := h (C a)
  rw [(V.poly AlgebraicClosureCarrier β c ρ hρ).const, aeval_C] at this
  rw [Algebra.smul_def, map_mul, NNReal.coe_injective this]

omit [Algebra AlgebraicClosureCarrier K] in
theorem sumLeT {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, μ (φ i) * r ≤ t) : μ (∑ i ∈ s, φ i) * r ≤ t :=
  Finset.sum_induction φ (fun y => μ y * r ≤ t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans hb]) (by simpa using ht) h

omit [Algebra AlgebraicClosureCarrier K] in
theorem sumLtT_2 {ι : Type} (s : Finset ι) (φ : ι → K) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t)
    (h : ∀ i ∈ s, μ (φ i) * r < t) : μ (∑ i ∈ s, φ i) * r < t :=
  Finset.sum_induction φ (fun y => μ y * r < t) (fun a b ha hb => by
    rcases le_max_iff.1 (μ.map_add a b) with h | h
    exacts [(mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt ha,
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h) hr).trans_lt hb]) (by simpa using ht) h

theorem matrixLeT_2 (V : Val.ModelCondition) [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] {X : Frame AlgebraicClosureCarrier K} {s : ℕ} {b : Fin s → AlgebraicClosureCarrier} (hb : AnalyticOnNhdSubfieldCondition X b) {w : ℕ}
    (hw : 0 < w) {φ : K} (hφ : φ ∈ X.R w 0) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ c, ∀ ρ > 0, ∀ μ, ValuationAlgebraMapNatTraceDualData β X.x c ρ μ → μ φ * ρ ^ w ≤ t) : matrixInProof_26 (logHeightLeFinrank_2 β) X b w φ ≤ t := by
  refine Real.iSup_le (fun π => ?_) ht
  rcases (NNReal.coe_nonneg (β (b π.1 - b π.2))).eq_or_lt with h0 | h0
  · simp only [valuationLtIsAlgebraic, logHeightLeFinrank_2, ← h0, zero_div, zero_pow hw.ne', mul_zero, ht]
  · obtain ⟨μ, h1, h2⟩ := V.valuationInProof_12 AlgebraicClosureCarrier K X s b hb β w φ hφ (b π.1) _ h0
    exact h2.trans (h _ _ h0 μ h1)

theorem oneBound_118 (v : AbsoluteValue AlgebraicClosureCarrier ℝ) {r : ℕ} (i : Fin r) : ⨆ j, v ((Pi.single i 1 : Fin r → AlgebraicClosureCarrier) j) ≤ 1 :=
  Real.iSup_le (fun j => by by_cases h : j = i <;> simp [h]) zero_le_one

end SubalgebraIdealCondition_2

theorem wBound {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (h : w ∈ toNNRealIdentity n₀ n₁) : 2 ≤ w := by
  simp only [toNNRealIdentity, Finset.mem_insert, Finset.mem_singleton] at h
  omega

end Arithmetic.Parshin.PluricanonicalDegree

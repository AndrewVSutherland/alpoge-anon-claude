module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
import P.Framework.PointHyperplaneModels.SpectralRepresentations.Isomorphic

@[expose] public section

open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.BoundedWeight
variable {p : ℕ}

theorem measurableSetMeasurable (γ : BoundedWeight (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)

def on (γ : BoundedWeight (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : BoundedWeight (p := p) := ⟨_, measurableSetMeasurable γ hA⟩
theorem measurableToNNReal_4 : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_id.real_toNNReal, (p : ℝ).toNNReal, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le

protected def idImpl : BoundedWeight (p := p) := ⟨_, measurableToNNReal_4⟩
def idealInclusion (γ : BoundedWeight (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem measurableSetIdealInclusion (γ : BoundedWeight (p := p)) (n : ℤ) : MeasurableSet (γ.idealInclusion n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem pStrictBound : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

theorem tLeMul (ht : 0 < t) (hμ : 0 < μ) : t ≤ logbPrime_2 p t μ ∧ logbPrime_2 p t μ < p * t := by
  rw [logbPrime_2, ite_eq_right ht.ne']
  exact RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ

theorem tLeLogbPrime_2 (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ logbPrime_2 p t μ ∧ logbPrime_2 p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [logbPrime_2]
  · exact (tLeMul ht hμ).imp_right le_of_lt

theorem logbPrimeEqPow (ht : 0 < t) (hμ : 0 < μ) {n : ℤ}
    (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    logbPrime_2 p t μ = μ * (p : ℝ) ^ n := by
  rw [logbPrime_2, ite_eq_right ht.ne', RpowLtRpowOfExponentLtRpowLogbTheory.isomorphicImpl pStrictBound hμ (RpowLtRpowOfExponentLtRpowLogbTheory.zModIff pStrictBound ht hμ) h]

theorem logbPrimeIdentity_4 (ht : 0 < t) (hμ : 0 < μ) : logbPrime_2 p (logbPrime_2 p t μ) μ = logbPrime_2 p t μ := by
  have hc := ht.trans_le (tLeMul (p := p) ht hμ).1
  obtain ⟨N, e⟩ : ∃ N : ℤ, logbPrime_2 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hc ⊢
  exact logbPrimeEqPow hc hμ ⟨le_rfl, lt_mul_of_one_lt_left hc pStrictBound⟩

theorem logbPrimeIdentity_5 {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    logbPrime_2 p t' μ = logbPrime_2 p t μ ∨ logbPrime_2 p t' μ = p * logbPrime_2 p t μ := by
  have hw := tLeMul (p := p) ht hμ
  have hp : (0 : ℝ) < p := one_pos.trans (pStrictBound (p := p))
  obtain ⟨N, e⟩ : ∃ N : ℤ, logbPrime_2 p t μ = μ * (p : ℝ) ^ N := ⟨_, ite_eq_right ht.ne'⟩
  rw [e] at hw ⊢
  by_cases hc : t' ≤ μ * (p : ℝ) ^ N
  · exact .inl (logbPrimeEqPow (ht.trans h) hμ ⟨hc, by nlinarith⟩)
  have e' : μ * (p : ℝ) ^ (N + 1) = p * (μ * (p : ℝ) ^ N) := by rw [zpow_add_one₀ hp.ne']; ring
  exact .inr ((logbPrimeEqPow (ht.trans h) hμ (by rw [e']; constructor <;> nlinarith)).trans e')

variable (γ : BoundedWeight (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
private theorem normLeEval : (γ.1 μ : ℝ) ≤ logbPrime_2 p (γ.1 μ) μ ∧ logbPrime_2 p (γ.1 μ) μ ≤ p * γ.1 μ :=
  tLeLogbPrime_2 (γ.1 μ).coe_nonneg (one_pos.trans_le hμ.1)

theorem logbPrimeIdentity_3 : (γ.primeLogbPrime.1 μ : ℝ) = logbPrime_2 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).coe_nonneg.trans (normLeEval γ hμ).1)

theorem nNRealCoeLeCoeLe : γ.1 μ ≤ γ.primeLogbPrime.1 μ :=
  NNReal.coe_le_coe.1 ((normLeEval γ hμ).1.trans_eq (logbPrimeIdentity_3 γ hμ).symm)

theorem lamBound_12 : γ.primeLogbPrime.1 μ ≤ p * γ.1 μ :=
  NNReal.coe_le_coe.1 <| by simpa [logbPrimeIdentity_3 γ hμ] using (normLeEval γ hμ).2

theorem powIdentity_121 : γ.primeLogbPrime.1 μ = 0 ∨ ∃ n : ℤ, γ.primeLogbPrime.1 μ = μ * (p : ℝ) ^ n := by
  have e := logbPrimeIdentity_3 γ hμ
  unfold logbPrime_2 at e
  split_ifs at e
  exacts [.inl (by exact_mod_cast e), .inr ⟨_, e⟩]

theorem maxIdentity_60 : (γ.logbPrimeSmul.1 μ : ℝ) = max (logbPrime_2 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  change ((γ.primeLogbPrime.1 μ - (p + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, logbPrimeIdentity_3 γ hμ]
  congr 1; push_cast; ring

theorem maxIdentity_38 : (γ.smulLogbPrime.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - logbPrime_2 p (γ.1 μ) μ) 0 := by
  change (((p + 1) / 2 * γ.1 μ - γ.primeLogbPrime.1 μ : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_sub_def, logbPrimeIdentity_3 γ hμ]
  congr 1; push_cast; ring

theorem subEqLogbPrime : (γ.smulLogbPrime.1 μ - γ.logbPrimeSmul.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - logbPrime_2 p (γ.1 μ) μ := by
  rw [maxIdentity_38 γ hμ, maxIdentity_60 γ hμ, max_def, max_def]
  split_ifs <;> linarith

omit hμ in
theorem mulEqZero_15 (μ : ℝ) : γ.smulLogbPrime.1 μ * γ.logbPrimeSmul.1 μ = 0 := by
  rcases le_total ((p + 1) / 2 * γ.1 μ) (γ.primeLogbPrime.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)

theorem powEqLogbPrime_2 :
    (γ.logbPrimeSmul.1 μ + γ.smulLogbPrime.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - logbPrime_2 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.smulLogbPrime.1 μ * γ.logbPrimeSmul.1 μ : ℝ) = 0 := by exact_mod_cast mulEqZero_15 γ μ
  rw [← subEqLogbPrime γ hμ]
  linear_combination 4 * h

theorem evalEqUniv_2 : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.logbPrimeSmul.1 μ = 2 * γ.primeLogbPrime.1 μ + 2 * γ.smulLogbPrime.1 μ := by
  apply NNReal.coe_injective
  push_cast
  linarith [subEqLogbPrime γ hμ, logbPrimeIdentity_3 γ hμ]

omit hμ in
theorem mulLeAdd_20 (μ : ℝ) : 2 * γ.logbPrimeSmul.1 μ ≤ ((p : ℝ≥0) + 2) * γ.primeLogbPrime.1 μ :=
  mul_le_mul' le_add_self tsub_le_self

theorem mulLeAdd_12 : 2 * γ.smulLogbPrime.1 μ ≤ ((p : ℝ≥0) + 2) * γ.primeLogbPrime.1 μ := by
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [maxIdentity_38 γ hμ, logbPrimeIdentity_3 γ hμ, max_def]
  have h := (γ.1 μ).coe_nonneg.trans (normLeEval γ hμ).1
  split_ifs <;> nlinarith [(normLeEval γ hμ).1, mul_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) h]

end ArithmeticProofFramework.ResidueGeometry.BoundedWeight

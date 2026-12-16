import Mathlib
import P.EllipticTranscendence.DifferentialElimination.NumberFieldValuationCondition
import P.EllipticTranscendence.DifferentialElimination.DerivationExtCommutatorApply
import P.EllipticTranscendence.DifferentialElimination.MatrixIsUnit
import P.EllipticTranscendence.IsogenyEstimates.Trunc

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.SumUnivThreeCoeffMkTheory

open MvPolynomial IsogenyEstimates IsogenyEstimates.M IsogenyEstimates.M.AddChooseMulFactorialMulFactorialTheory

noncomputable section

section Val
variable {K : Type} [Field K] (nu : AddValuation K (WithTop ℤ))

def WithTopCondition (k : ℤ) (x : K) : Prop := ((k : ℤ) : WithTop ℤ) ≤ nu x

theorem genInProof_2 (k : ℤ) : WithTopCondition nu k 0 := by simp [WithTopCondition]

theorem mapLeAdd {k : ℤ} {x y : K} (hx : WithTopCondition nu k x) (hy : WithTopCondition nu k y) : WithTopCondition nu k (x + y) :=
  nu.map_le_add hx hy

theorem unfoldMapNeg {k : ℤ} {x : K} (hx : WithTopCondition nu k x) : WithTopCondition nu k (-x) := by
  unfold WithTopCondition; rwa [nu.map_neg]

theorem subEqAddNeg {k : ℤ} {x y : K} (hx : WithTopCondition nu k x) (hy : WithTopCondition nu k y) : WithTopCondition nu k (x - y) := by
  rw [sub_eq_add_neg]; exact mapLeAdd nu hx (unfoldMapNeg nu hy)

theorem algebraMapInProof_3 {a b : ℤ} {x y : K} (hx : WithTopCondition nu a x) (hy : WithTopCondition nu b y) : WithTopCondition nu (a + b) (x * y) := by
  unfold WithTopCondition at *; rw [nu.map_mul, WithTop.coe_add]; exact add_le_add hx hy

theorem leTransInProof {a b : ℤ} {x : K} (hab : a ≤ b) (hx : WithTopCondition nu b x) : WithTopCondition nu a x :=
  le_trans (by exact_mod_cast hab) hx

theorem sumMembership {ι : Type} (s : Finset ι) (f : ι → K) (k : ℤ) (h : ∀ i ∈ s, WithTopCondition nu k (f i)) :
    WithTopCondition nu k (∑ i ∈ s, f i) :=
  AddValuation.map_le_sum nu h

theorem succPowSucc_2 {a : ℤ} {x : K} (hx : WithTopCondition nu a x) (n : ℕ) : WithTopCondition nu (n * a) (x ^ n) := by
  induction n with
  | zero => simp [WithTopCondition]
  | succ n ih =>
    rw [pow_succ]
    have := algebraMapInProof_3 nu ih hx
    convert this using 2; push_cast; ring

theorem nonunitsIff : WithTopCondition nu 0 (1 : K) := by simp [WithTopCondition]

theorem powerSeries_36 {k : ℤ} {x y : K} (h : x = y) (hy : WithTopCondition nu k y) : WithTopCondition nu k x := h ▸ hy

end Val

section subringInProof_10
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem algebraMapInProof_39 (c : ℚ) : WithTopCondition nu 0 (algebraMap ℚ K c) := by
  by_cases hc : c = 0
  · simp [hc, WithTopCondition]
  · unfold WithTopCondition; rw [hQ c hc]; simp

theorem mvPolynomialAeval_22 {y : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) (p : CharpolyCarrier ℚ) : WithTopCondition nu 0 (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact algebraMapInProof_39 nu hQ a
  | add p q hp hq => rw [map_add]; exact mapLeAdd nu hp hq
  | mul_X p n hp => rw [map_mul, aeval_X]; simpa using algebraMapInProof_3 nu hp (hy n)

omit hQ in
def ev (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (CharpolyCarrier ℚ)) : K :=
  ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * t ^ j

theorem sumMembershipAlgebraMap {y : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) {t : K} (ht : WithTopCondition nu 0 t) (μ : ℕ)
    (u : PowerSeries (CharpolyCarrier ℚ)) : WithTopCondition nu 0 (ev y t μ u) := by
  refine sumMembership nu _ _ 0 fun j _ => ?_
  simpa using algebraMapInProof_3 nu (mvPolynomialAeval_22 nu hQ hy _) (by simpa using succPowSucc_2 nu ht j)

omit hQ in
theorem addIdentity_16 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (CharpolyCarrier ℚ)) :
    ev y t μ (u + v) = ev y t μ u + ev y t μ v := by
  simp [ev, add_mul, Finset.sum_add_distrib]

omit hQ in
theorem evalIdentity_16 (y : Fin 5 → K) (t : K) (μ : ℕ) (u v : PowerSeries (CharpolyCarrier ℚ)) :
    ev y t μ (u - v) = ev y t μ u - ev y t μ v := by
  simp [ev, sub_mul, Finset.sum_sub_distrib]

omit hQ in
theorem powerSeriesEqAeval (y : Fin 5 → K) (t : K) (μ : ℕ) (b : CharpolyCarrier ℚ) :
    ev y t μ (PowerSeries.C b) = aeval y b := by
  unfold ev
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [PowerSeries.coeff_C, hj]
  · simp

omit hQ in
theorem powerSeriesEqAeval_5 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (CharpolyCarrier ℚ)) (b : CharpolyCarrier ℚ) :
    ev y t μ (u * PowerSeries.C b) = ev y t μ u * aeval y b := by
  simp only [ev, PowerSeries.coeff_mul_C, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hQ in
theorem powerSeriesIdentity_75 (y : Fin 5 → K) (t : K) (μ : ℕ) (u : PowerSeries (CharpolyCarrier ℚ)) :
    ev y t μ u = (PowerSeries.trunc (μ + 1) u).eval₂ (aeval y).toRingHom t := by
  rw [Polynomial.eval₂_eq_sum_range' _ (PowerSeries.natDegree_trunc_lt u μ)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.1 hj)]
  rfl

theorem evalAeval_4 {y : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) {t : K} (ht : WithTopCondition nu 0 t)
    (r : Polynomial (CharpolyCarrier ℚ)) : WithTopCondition nu 0 (r.eval₂ (aeval y).toRingHom t) := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine sumMembership nu _ _ 0 fun j _ => ?_
  simpa using algebraMapInProof_3 nu (mvPolynomialAeval_22 nu hQ hy (r.coeff j)) (by simpa using succPowSucc_2 nu ht j)

theorem searchProcedureMvPolynomial {y : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) {t : K} (ht : WithTopCondition nu 1 t) (μ : ℕ)
    (u v : PowerSeries (CharpolyCarrier ℚ)) :
    WithTopCondition nu (μ + 1) (ev y t μ (u * v) - ev y t μ u * ev y t μ v) := by
  have ht0Impl : WithTopCondition nu 0 t := leTransInProof nu (by norm_num) ht
  set p := PowerSeries.trunc (μ + 1) u * PowerSeries.trunc (μ + 1) v
  have h1 : ev y t μ (u * v) = (PowerSeries.trunc (μ + 1) (p : PowerSeries (CharpolyCarrier ℚ))).eval₂
      (aeval y).toRingHom t := by
    rw [powerSeriesIdentity_75, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul]
  have h2 : ev y t μ u * ev y t μ v = p.eval₂ (aeval y).toRingHom t := by
    rw [powerSeriesIdentity_75, powerSeriesIdentity_75, Polynomial.eval₂_mul]
  have hdvd : (Polynomial.X ^ (μ + 1) : Polynomial (CharpolyCarrier ℚ)) ∣
      PowerSeries.trunc (μ + 1) (p : PowerSeries (CharpolyCarrier ℚ)) - p := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  rw [h1, h2, ← Polynomial.eval₂_sub, hr, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have := algebraMapInProof_3 nu (succPowSucc_2 nu ht (μ + 1)) (evalAeval_4 nu hQ hy ht0Impl r)
  refine leTransInProof nu (le_of_eq ?_) this
  push_cast; ring

end subringInProof_10

section subringInProof_51

theorem existsPowerSeries : ∃ Φ : CharpolyCarrier ℚ →+* PowerSeries (CharpolyCarrier ℚ), ∀ b, Φ b = powerSeries_13 b := by
  obtain ⟨⟨Φ, hΦ⟩, _⟩ := IsogenyEstimates.G.powerSeriesCoeffDerivative (CharpolyCarrier ℚ) (CharpolyCarrier ℚ) ((D ℚ).restrictScalars ℤ) (RingHom.id _)
  exact ⟨Φ, fun b => (hΦ b).trans rfl⟩

theorem addIdentity_782 (b c : CharpolyCarrier ℚ) : powerSeries_13 (b + c) = powerSeries_13 b + powerSeries_13 c := by
  obtain ⟨Φ, hΦ⟩ := existsPowerSeries; rw [← hΦ, ← hΦ, ← hΦ, map_add]

theorem mulIdentity_1001 (b c : CharpolyCarrier ℚ) : powerSeries_13 (b * c) = powerSeries_13 b * powerSeries_13 c := by
  obtain ⟨Φ, hΦ⟩ := existsPowerSeries; rw [← hΦ, ← hΦ, ← hΦ, map_mul]

theorem powerSeriesIdentity_50 (a : ℚ) : powerSeries_13 (C a) = PowerSeries.C (C a) := by
  ext j
  cases j with
  | zero => simp [powerSeries_13]
  | succ j =>
    have h0 : D ℚ (C a : CharpolyCarrier ℚ) = 0 := by
      rw [show (C a : CharpolyCarrier ℚ) = algebraMap ℚ (CharpolyCarrier ℚ) a from rfl, Derivation.map_algebraMap]
    simp only [powerSeries_13, PowerSeries.coeff_mk, Function.iterate_succ_apply, h0,
      Function.iterate_fixed (map_zero (D ℚ)), smul_zero, PowerSeries.coeff_C]
    simp

theorem powEqMul_54 (j : ℕ) : ∃ c : CharpolyCarrier ℚ, (D ℚ)^[j] (tendstoGtAtTop ℚ) = c * tendstoGtAtTop ℚ := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (-2 * YaImpl ℚ * (2 * charpolyCarrier ℚ - 1)) + D ℚ c, ?_⟩
    rw [Function.iterate_succ_apply', hc, Derivation.leibniz, mapSubDerivation ℚ, smul_eq_mul, smul_eq_mul]
    ring

end subringInProof_51

section CoreCondition
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

theorem aevalInProof_47 {y q : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) (hq : ∀ i, WithTopCondition nu 0 (q i)) {t : K}
    (ht : WithTopCondition nu 1 t) (μ : ℕ) (hg : ∀ i, WithTopCondition nu (μ + 1) (ev y t μ (powerSeries_13 (X i)) - q i)) (b : CharpolyCarrier ℚ) :
    WithTopCondition nu (μ + 1) (ev y t μ (powerSeries_13 b) - aeval q b) := by
  have ht0Impl : WithTopCondition nu 0 t := leTransInProof nu (by norm_num) ht
  induction b using MvPolynomial.induction_on with
  | C a => rw [powerSeriesIdentity_50, powerSeriesEqAeval, aeval_C, aeval_C, sub_self]; exact genInProof_2 nu _
  | add p r hp hr =>
    rw [addIdentity_782, addIdentity_16, map_add, add_sub_add_comm]; exact mapLeAdd nu hp hr
  | mul_X p n hp =>
    rw [mulIdentity_1001, map_mul, aeval_X]
    have e : ev y t μ (powerSeries_13 p * powerSeries_13 (X n)) - aeval q p * q n =
        (ev y t μ (powerSeries_13 p * powerSeries_13 (X n)) - ev y t μ (powerSeries_13 p) * ev y t μ (powerSeries_13 (X n))) +
        ev y t μ (powerSeries_13 p) * (ev y t μ (powerSeries_13 (X n)) - q n) + q n * (ev y t μ (powerSeries_13 p) - aeval q p) := by
      ring
    rw [e]
    refine mapLeAdd nu (mapLeAdd nu (searchProcedureMvPolynomial nu hQ hy ht μ _ _) ?_) ?_
    · simpa using algebraMapInProof_3 nu (sumMembershipAlgebraMap nu hQ hy ht0Impl μ (powerSeries_13 p)) (hg n)
    · simpa using algebraMapInProof_3 nu (hq n) hp

omit hQ in
theorem addIdentity_725 (y : Fin 5 → K) (t : K) (μ : ℕ) (hμ : 1 ≤ μ) :
    ev y t μ (powerSeries_13 (X 0)) = y 0 + t := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 1 := ⟨μ - 1, by omega⟩
  have hD : D ℚ (X 0 : CharpolyCarrier ℚ) = 1 := oneIdentity_50 ℚ
  have h2 : ∀ j, (D ℚ)^[j + 2] (X 0 : CharpolyCarrier ℚ) = 0 := by
    intro j
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, (D ℚ).map_one_eq_zero,
      Function.iterate_fixed (map_zero (D ℚ))]
  unfold ev
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [powerSeries_13, PowerSeries.coeff_mk, h2, smul_zero, map_zero, zero_mul, Finset.sum_const_zero]
  simp [hD]; ring

theorem aevalInProof_33 {y q : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) (hq : ∀ i, WithTopCondition nu 0 (q i)) {t : K}
    (ht : WithTopCondition nu 1 t) (μ : ℕ) (hμ : 1 ≤ μ) (hq0Impl : q 0 = y 0 + t)
    (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), WithTopCondition nu (μ + 1) (ev y t μ (powerSeries_13 (X i)) - q i))
    (b : CharpolyCarrier ℚ) : WithTopCondition nu (μ + 1) (ev y t μ (powerSeries_13 b) - aeval q b) := by
  have ht0Impl : WithTopCondition nu 0 t := leTransInProof nu (by norm_num) ht
  set e1 := ev y t μ (powerSeries_13 (X 1)) with he1
  have hr0 : ∀ z : Fin 5 → K, aeval z (tendstoGtAtTop ℚ) = 2 * z 0 * (z 0 - 1) * z 1 - 1 := by
    intro z; simp [tendstoGtAtTop, charpolyCarrier, YaImpl]
  have hMvPolynomialIdentity_10 : ev y t μ (powerSeries_13 (tendstoGtAtTop ℚ)) = 0 := by
    unfold ev
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨c, hc⟩ := powEqMul_54 j
    simp [powerSeries_13, PowerSeries.coeff_mk, hc, map_smul, map_mul, hr0, hryImpl]
  have step : ∀ q' : Fin 5 → K, (∀ i, WithTopCondition nu 0 (q' i)) → q' 0 = q 0 →
      (∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), q' i = q i) →
      WithTopCondition nu (μ + 1) (e1 - q' 1) → ∀ b : CharpolyCarrier ℚ, WithTopCondition nu (μ + 1) (ev y t μ (powerSeries_13 b) - aeval q' b) := by
    intro q' hq' h0 hqInProof_5 h1
    refine aevalInProof_47 nu hQ hy hq' ht μ fun i => ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [addIdentity_725 y t μ hμ, h0, hq0Impl, sub_self]; exact genInProof_2 nu _
    · exact h1
    · show WithTopCondition nu _ (ev y t μ (powerSeries_13 (X 2)) - q' 2)
      have := hg 2 (by simp); rwa [hqInProof_5 2 (by simp)]
    · show WithTopCondition nu _ (ev y t μ (powerSeries_13 (X 3)) - q' 3)
      have := hg 3 (by simp); rwa [hqInProof_5 3 (by simp)]
    · show WithTopCondition nu _ (ev y t μ (powerSeries_13 (X 4)) - q' 4)
      have := hg 4 (by simp); rwa [hqInProof_5 4 (by simp)]
  have hstep1 := step (Function.update q 1 e1)
    (fun i => by
      by_cases h : i = 1
      · subst h; simpa using sumMembershipAlgebraMap nu hQ hy ht0Impl μ (powerSeries_13 (X 1))
      · simpa [h] using hq i)
    (by simp) (fun i hi => by fin_cases hi <;> simp) (by simp; exact genInProof_2 nu _) (tendstoGtAtTop ℚ)
  rw [hMvPolynomialIdentity_10, zero_sub, hr0] at hstep1
  simp only [Function.update_self, ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true,
    Function.update_of_ne] at hstep1
  have h1 : WithTopCondition nu (μ + 1) (e1 - q 1) := by
    have := unfoldMapNeg nu (algebraMapInProof_3 nu (hq 1) hstep1)
    rw [zero_add] at this
    refine powerSeries_36 nu ?_ this
    linear_combination (-e1) * hrq
  exact step q hq rfl (fun _ _ => rfl) h1 b

end CoreCondition

section PolynomialIdentityCondition
variable {K : Type} [Field K] [CharZero K]

theorem aevalIdentity_513 (y : Fin 5 → K) (i : Fin 5) :
    aeval y (D ℤ (X i)) = aeval y (D ℚ (X i)) := by
  fin_cases i <;> simp [powIdentity_191]

theorem aevalIdentity_679 (y : Fin 5 → K) (m : Fin 3) (i : Fin 5) :
    aeval y (V ℤ m (X i)) = aeval y (V ℚ m (X i)) := by
  fin_cases m <;> fin_cases i <;> simp [V, powIdentity_123, mulIdentity_355, rangeIdentityIdentity]

theorem aevalIdentity_686 (d : Derivation ℚ K K) (y : Fin 5 → K) (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : AevalCondition_9 d y n) (i : Fin 5) :
    d (y i) = d (y 0) * aeval y (D ℚ (X i)) + ∑ m : Fin 3, n m * aeval y (V ℚ m (X i)) := by
  have h2 : d (2 : K) = 0 := by have := d.map_natCast 2; simpa using this
  fin_cases i
  · simp [powIdentity_191, V, powIdentity_123, mulIdentity_355, rangeIdentityIdentity, Fin.sum_univ_three]
  · have h := congrArg d hryImpl
    simp only [Derivation.leibniz, Derivation.map_one_eq_zero, map_sub, h2, smul_eq_mul] at h
    simp [powIdentity_191, V, powIdentity_123, mulIdentity_355, rangeIdentityIdentity, Fin.sum_univ_three]
    linear_combination y 1 * h - d (y 1) * hryImpl
  · have := hn 0
    simp only [powerSeries_7, aevalIdentity_513, aevalIdentity_679] at this
    simpa using this
  · have := hn 1
    simp only [powerSeries_7, aevalIdentity_513, aevalIdentity_679] at this
    simpa using this
  · have := hn 2
    simp only [powerSeries_7, aevalIdentity_513, aevalIdentity_679] at this
    simpa using this

theorem aevalEqSum (d : Derivation ℚ K K) (y : Fin 5 → K) (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : AevalCondition_9 d y n) (b : CharpolyCarrier ℚ) :
    d (aeval y b) = d (y 0) * aeval y (D ℚ b) + ∑ m : Fin 3, n m * aeval y (V ℚ m b) := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have hc : (C a : CharpolyCarrier ℚ) = algebraMap ℚ (CharpolyCarrier ℚ) a := rfl
    rw [aeval_C, Derivation.map_algebraMap, hc]
    simp [Derivation.map_algebraMap]
  | add p r hp hr =>
    simp only [map_add, hp, hr, mul_add, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have hg := aevalIdentity_686 d y hryImpl n hn i
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, hg,
      Fin.sum_univ_three] at *
    ring

theorem powerSeriesIdentity_68 (d : Derivation ℚ K K) (y : Fin 5 → K) (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (n : Fin 3 → K) (hn : AevalCondition_9 d y n) (t : K) (μ : ℕ) (u : PowerSeries (CharpolyCarrier ℚ)) :
    d (ev y t μ u) = d (y 0) * ev y t μ (powerSeries_14 (D ℚ) u) +
      ∑ m : Fin 3, n m * ev y t μ (powerSeries_14 (V ℚ m) u) +
      d t * (ev y t μ (PowerSeries.derivative (R := CharpolyCarrier ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ) := by
  have hA : ∀ j, d (aeval y (PowerSeries.coeff j u) * t ^ j) =
      (d (y 0) * aeval y (PowerSeries.coeff j (powerSeries_14 (D ℚ) u)) +
        ∑ m : Fin 3, n m * aeval y (PowerSeries.coeff j (powerSeries_14 (V ℚ m) u))) * t ^ j +
      d t * (aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1))) := by
    intro j
    rw [Derivation.leibniz, Derivation.leibniz_pow, aevalEqSum d y hryImpl n hn]
    simp only [powerSeries_14, PowerSeries.coeff_mk, smul_eq_mul, nsmul_eq_mul]
    ring
  have hB : ∑ j ∈ Finset.range (μ + 1), aeval y (PowerSeries.coeff j u) * ((j : K) * t ^ (j - 1)) =
      ev y t μ (PowerSeries.derivative (R := CharpolyCarrier ℚ) u) -
        ((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) u) * t ^ μ := by
    unfold ev
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [PowerSeries.coeff_derivative, map_mul, map_add, map_natCast, map_one, Nat.cast_zero,
      zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hs : ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * (((x : K) + 1) * t ^ x) =
        ∑ x ∈ Finset.range μ, aeval y (PowerSeries.coeff (x + 1) u) * ((x : K) + 1) * t ^ x :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs]; ring
  unfold ev
  rw [map_sum, Finset.sum_congr rfl fun j _ => hA j, Finset.sum_add_distrib, ← Finset.mul_sum, hB]
  simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  rfl

end PolynomialIdentityCondition

section Core
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)
include hQ

omit hQ in
theorem ringHomEqCoeff (y : Fin 5 → K) (t : K) (μ : ℕ) (f : Fin 3 → PowerSeries (CharpolyCarrier ℚ)) :
    ev y t μ (∑ m, f m) = ∑ m, ev y t μ (f m) := by
  simp only [Fin.sum_univ_three, addIdentity_16]

omit hQ in
def matrixInProof_40 (y : Fin 5 → K) (t : K) (μ : ℕ) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun m k => ev y t μ (matrixPowerSeries m k)

theorem algebraMapInProof_45 (n : ℕ) : WithTopCondition nu 0 (n : K) := by
  have := algebraMapInProof_39 nu hQ n; simpa using this

theorem matrixInProof_739 {y : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) {t : K} (ht : WithTopCondition nu 0 t) (μ : ℕ)
    (m k : Fin 3) : WithTopCondition nu 0 (matrixInProof_40 y t μ m k) := sumMembershipAlgebraMap nu hQ hy ht μ _

theorem matrixMulVec_6 {y q : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) (hq : ∀ i, WithTopCondition nu 0 (q i))
    (ht : WithTopCondition nu 1 (q 0 - y 0)) (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      WithTopCondition nu (μ + 1) (ev y (q 0 - y 0) μ (powerSeries_13 (X i)) - q i))
    (d : Derivation ℚ K K) (e N : ℤ) (he : 0 ≤ e) (hN : 0 ≤ N)
    (hd : ∀ (k : ℤ) (f : K), WithTopCondition nu k f → WithTopCondition nu (k - e) (d f))
    (n n' : Fin 3 → K) (hn : AevalCondition_9 d y n) (hn' : AevalCondition_9 d q n') (hnb : ∀ k, WithTopCondition nu (-N) (n k))
    (r : Fin 3) :
    WithTopCondition nu (μ - e - N) (∑ m, ((matrixInProof_40 y (q 0 - y 0) μ).mulVec n m - n' m) *
      aeval q (V ℚ m (X (powerSeries_7 r)))) := by
  set t := q 0 - y 0 with htdef
  have ht0Impl : WithTopCondition nu 0 t := leTransInProof nu (by norm_num) ht
  have hq0Impl : q 0 = y 0 + t := by rw [htdef]; ring
  set b : CharpolyCarrier ℚ := X (powerSeries_7 r)
  have hcong := aevalInProof_33 nu hQ hy hq ht μ hμ hq0Impl hryImpl hrq hg
  have injectiveNeSubmatrix := hd _ _ (hcong b)
  have hDLtQ : ∀ f, WithTopCondition nu 0 f → WithTopCondition nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have logLeSubmodule := algebraMapInProof_3 nu (hDLtQ _ (hq 0)) (hcong (D ℚ b))
  have finitePlaceLeHeight : ∀ k, WithTopCondition nu (-N + (μ + 1)) (n k * (ev y t μ (∑ m, matrixPowerSeries m k * powerSeries_13 (V ℚ m b)) -
      ∑ m, matrixInProof_40 y t μ m k * aeval q (V ℚ m b))) := by
    intro k
    refine algebraMapInProof_3 nu (hnb k) ?_
    rw [ringHomEqCoeff, ← Finset.sum_sub_distrib]
    refine sumMembership nu _ _ _ fun m _ => ?_
    have e : ev y t μ (matrixPowerSeries m k * powerSeries_13 (V ℚ m b)) - matrixInProof_40 y t μ m k * aeval q (V ℚ m b) =
        (ev y t μ (matrixPowerSeries m k * powerSeries_13 (V ℚ m b)) - ev y t μ (matrixPowerSeries m k) * ev y t μ (powerSeries_13 (V ℚ m b))) +
        matrixInProof_40 y t μ m k * (ev y t μ (powerSeries_13 (V ℚ m b)) - aeval q (V ℚ m b)) := by
      simp only [matrixInProof_40, Matrix.of_apply]; ring
    rw [e]
    exact mapLeAdd nu (searchProcedureMvPolynomial nu hQ hy ht μ _ _) (by simpa using algebraMapInProof_3 nu (matrixInProof_739 nu hQ hy ht0Impl μ m k) (hcong _))
  have hNormBound_3 : WithTopCondition nu 0 ((μ : K) + 1) := by
    have := algebraMapInProof_45 nu hQ (μ + 1); push_cast at this; exact this
  have aLeCard : WithTopCondition nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (powerSeries_13 b)) * t ^ μ)) :=
    algebraMapInProof_3 nu (hDLtQ _ ht0Impl) (algebraMapInProof_3 nu (algebraMapInProof_3 nu hNormBound_3 (mvPolynomialAeval_22 nu hQ hy _)) (succPowSucc_2 nu ht μ))
  have hE1 := powerSeriesIdentity_68 d y hryImpl n hn t μ (powerSeries_13 b)
  have hE2Impl := aevalEqSum d q hrq n' hn' b
  obtain ⟨lamInProof_94, lamInProof_96⟩ := powerSeriesPowerSeries b
  rw [lamInProof_94, lamInProof_96] at hE1
  have dirInProof_14 : ∀ k, powerSeries_14 (V ℚ k) (powerSeries_13 b) = ∑ m, matrixPowerSeries m k * powerSeries_13 (V ℚ m b) := fun k => powerSeriesCoeffMk k b
  simp only [dirInProof_14] at hE1
  have hdt : d t = d (q 0) - d (y 0) := by rw [htdef, map_sub]
  have key : (∑ m, ((matrixInProof_40 y t μ).mulVec n m - n' m) * aeval q (V ℚ m b)) =
      d (ev y t μ (powerSeries_13 b) - aeval q b) - d (q 0) * (ev y t μ (powerSeries_13 (D ℚ b)) - aeval q (D ℚ b)) -
        ∑ k, n k * (ev y t μ (∑ m, matrixPowerSeries m k * powerSeries_13 (V ℚ m b)) - ∑ m, matrixInProof_40 y t μ m k * aeval q (V ℚ m b)) +
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (powerSeries_13 b)) * t ^ μ) := by
    rw [map_sub, hE1, hE2Impl]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hdt]
    ring
  rw [key]
  refine mapLeAdd nu (subEqAddNeg nu (subEqAddNeg nu (leTransInProof nu (by omega) injectiveNeSubmatrix) (leTransInProof nu (by omega) logLeSubmodule))
    (sumMembership nu _ _ _ fun k _ => leTransInProof nu (by omega) (finitePlaceLeHeight k))) (leTransInProof nu (by push_cast; omega) aLeCard)

theorem aevalIdentity_279 {y : Fin 5 → K} (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1) (i j : Fin 3) :
    aeval y (matrixInProof_129 ℚ i j) = matrixInProof_135 (y 0) i j := by
  have h0 : 2 * y 0 * (y 0 - 1) ≠ 0 := by intro h; rw [h, zero_mul] at hryImpl; exact zero_ne_one hryImpl
  have ha : IsogenyEstimates.a (y 0) = y 1 := by
    rw [IsogenyEstimates.a, eq_comm, eq_div_iff h0]; linear_combination hryImpl
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hryImpl / 2
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_129, matrixInProof_135, matrixInProof_162, YaImpl, ratFunc_6, charpolyCarrier, ha, hc]

omit hQ in
theorem valueEqZero_1099 (j : Fin 3) (m k : Fin 3) : powerSeries_14 (V ℚ j) (matrixPowerSeries m k) = 0 := by
  ext i
  simp [powerSeries_14, matrixPowerSeries, Derivation.map_smul, matrixEqZero_92]

theorem matrixInProof_828 {y q : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) (hq : ∀ i, WithTopCondition nu 0 (q i))
    (ht : WithTopCondition nu 1 (q 0 - y 0)) (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 1 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      WithTopCondition nu (μ + 1) (ev y (q 0 - y 0) μ (powerSeries_13 (X i)) - q i))
    (d : Derivation ℚ K K) (e : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), WithTopCondition nu k f → WithTopCondition nu (k - e) (d f))
    (n : Fin 3 → K) (hn : AevalCondition_9 d y n) (m k : Fin 3) :
    WithTopCondition nu (μ - e) (d (matrixInProof_40 y (q 0 - y 0) μ m k) -
      (d (q 0) • (matrixInProof_135 (q 0) * matrixInProof_40 y (q 0 - y 0) μ) - d (y 0) • (matrixInProof_40 y (q 0 - y 0) μ * matrixInProof_135 (y 0))) m k) := by
  set t := q 0 - y 0 with htdef
  have ht0Impl : WithTopCondition nu 0 t := leTransInProof nu (by norm_num) ht
  have hq0Impl : q 0 = y 0 + t := by rw [htdef]; ring
  have hcong := aevalInProof_33 nu hQ hy hq ht μ hμ hq0Impl hryImpl hrq hg
  have hDLtQ : ∀ f, WithTopCondition nu 0 f → WithTopCondition nu (-e) (d f) := fun f hf => by simpa using hd 0 f hf
  have hE := powerSeriesIdentity_68 d y hryImpl n hn t μ (matrixPowerSeries m k)
  have h1f := congrFun (congrFun unfoldMatrix_7 m) k
  have hPowEqAddMem := congrFun (congrFun unfoldMatrix_5 m) k
  simp only [Matrix.map_apply, Matrix.add_apply] at h1f hPowEqAddMem
  have hPowerSeriesIdentity_19 : powerSeries_14 (D ℚ) (matrixPowerSeries m k) = PowerSeries.derivative (R := CharpolyCarrier ℚ) (matrixPowerSeries m k) -
      (matrixPowerSeries * (matrixInProof_129 ℚ).map PowerSeries.C) m k := by rw [h1f]; ring
  simp only [valueEqZero_1099] at hE
  have hMvPolynomialIdentity_10 : ev y t μ 0 = 0 := by simp [ev]
  rw [hPowerSeriesIdentity_19, hPowEqAddMem] at hE
  simp only [hMvPolynomialIdentity_10, mul_zero, Finset.sum_const_zero, add_zero] at hE
  have hA : ev y t μ ((matrixPowerSeries * (matrixInProof_129 ℚ).map PowerSeries.C) m k) = (matrixInProof_40 y t μ * matrixInProof_135 (y 0)) m k := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, addIdentity_16, Matrix.map_apply, powerSeriesEqAeval_5, matrixInProof_40,
      Matrix.of_apply, aevalIdentity_279 nu hQ hryImpl]
  have hB : WithTopCondition nu (μ + 1) (ev y t μ (((matrixInProof_129 ℚ).map powerSeries_13 * matrixPowerSeries) m k) - (matrixInProof_135 (q 0) * matrixInProof_40 y t μ) m k) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, addIdentity_16, Matrix.map_apply]
    have hr : ∀ r : Fin 3, WithTopCondition nu (μ + 1) (ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m r) * matrixPowerSeries r k) -
        matrixInProof_135 (q 0) m r * matrixInProof_40 y t μ r k) := by
      intro r
      have e : ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m r) * matrixPowerSeries r k) - matrixInProof_135 (q 0) m r * matrixInProof_40 y t μ r k =
          (ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m r) * matrixPowerSeries r k) - ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m r)) * ev y t μ (matrixPowerSeries r k)) +
          matrixInProof_40 y t μ r k * (ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m r)) - aeval q (matrixInProof_129 ℚ m r)) := by
        rw [aevalIdentity_279 nu hQ hrq]; simp only [matrixInProof_40, Matrix.of_apply]; ring
      rw [e]
      exact mapLeAdd nu (searchProcedureMvPolynomial nu hQ hy ht μ _ _)
        (by simpa using algebraMapInProof_3 nu (matrixInProof_739 nu hQ hy ht0Impl μ r k) (hcong _))
    have e2 : ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m 0) * matrixPowerSeries 0 k) + ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m 1) * matrixPowerSeries 1 k) +
        ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m 2) * matrixPowerSeries 2 k) -
        (matrixInProof_135 (q 0) m 0 * matrixInProof_40 y t μ 0 k + matrixInProof_135 (q 0) m 1 * matrixInProof_40 y t μ 1 k + matrixInProof_135 (q 0) m 2 * matrixInProof_40 y t μ 2 k) =
        (ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m 0) * matrixPowerSeries 0 k) - matrixInProof_135 (q 0) m 0 * matrixInProof_40 y t μ 0 k) +
        (ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m 1) * matrixPowerSeries 1 k) - matrixInProof_135 (q 0) m 1 * matrixInProof_40 y t μ 1 k) +
        (ev y t μ (powerSeries_13 (matrixInProof_129 ℚ m 2) * matrixPowerSeries 2 k) - matrixInProof_135 (q 0) m 2 * matrixInProof_40 y t μ 2 k) := by ring
    rw [e2]
    exact mapLeAdd nu (mapLeAdd nu (hr 0) (hr 1)) (hr 2)
  have hNormBound_3 : WithTopCondition nu 0 ((μ : K) + 1) := by
    have := algebraMapInProof_45 nu hQ (μ + 1); push_cast at this; exact this
  have aLeCard : WithTopCondition nu (-e + ((0 + 0) + μ * 1)) (d t * (((μ : K) + 1) *
      aeval y (PowerSeries.coeff (μ + 1) (matrixPowerSeries m k)) * t ^ μ)) :=
    algebraMapInProof_3 nu (hDLtQ _ ht0Impl) (algebraMapInProof_3 nu (algebraMapInProof_3 nu hNormBound_3 (mvPolynomialAeval_22 nu hQ hy _)) (succPowSucc_2 nu ht μ))
  have logLeSubmodule := algebraMapInProof_3 nu (hDLtQ _ (hq 0)) hB
  have hdt : d t = d (q 0) - d (y 0) := by rw [htdef, map_sub]
  have key : d (matrixInProof_40 y t μ m k) - (d (q 0) • (matrixInProof_135 (q 0) * matrixInProof_40 y t μ) - d (y 0) • (matrixInProof_40 y t μ * matrixInProof_135 (y 0))) m k =
      d (q 0) * (ev y t μ (((matrixInProof_129 ℚ).map powerSeries_13 * matrixPowerSeries) m k) - (matrixInProof_135 (q 0) * matrixInProof_40 y t μ) m k) -
        d t * (((μ : K) + 1) * aeval y (PowerSeries.coeff (μ + 1) (matrixPowerSeries m k)) * t ^ μ) := by
    have hP : matrixInProof_40 y t μ m k = ev y t μ (matrixPowerSeries m k) := rfl
    rw [hP, hE, evalIdentity_16, hA, ← hPowEqAddMem, hdt]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact subEqAddNeg nu (leTransInProof nu (by omega) logLeSubmodule) (leTransInProof nu (by push_cast; omega) aLeCard)

omit hQ in
theorem matrixEqRange_12 {y : Fin 5 → K} (t : K) (μ : ℕ) (hμ : 2 ≤ μ) :
    ∃ s, matrixInProof_40 y t μ 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) ∧
      s = ∑ j ∈ Finset.range (μ - 2), aeval y (PowerSeries.coeff (j + 3) (matrixPowerSeries 0 2)) * t ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, μ = m + 2 := ⟨μ - 2, by omega⟩
  obtain ⟨h0, h1, h2⟩ := matrixMulApply_12
  refine ⟨∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (matrixPowerSeries 0 2)) * t ^ j, ?_, by simp⟩
  simp only [matrixInProof_40, Matrix.of_apply, ev]
  rw [show m + 2 + 1 = m + 3 by ring, Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2]
  have hs : ∑ i ∈ Finset.range m, aeval y (PowerSeries.coeff (i + 1 + 1 + 1) (matrixPowerSeries 0 2)) * t ^ (i + 1 + 1 + 1) =
      t ^ 2 * (t * ∑ j ∈ Finset.range m, aeval y (PowerSeries.coeff (j + 3) (matrixPowerSeries 0 2)) * t ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hs]
  simp [YaImpl]
  ring

end Core

section PlaceCarrierPlaceCondition
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem unfoldMapMul {k L : ℤ} {a x : K} (h : WithTopCondition nu k (a * x)) (ha : nu a ≤ (L : WithTop ℤ)) :
    WithTopCondition nu (k - L) x := by
  unfold WithTopCondition at *
  rw [nu.map_mul] at h
  cases hx : nu x with
  | top => exact le_top
  | coe b =>
    cases hA : nu a with
    | top => rw [hA] at ha; exact absurd ha (by simp)
    | coe c =>
      rw [hx, hA] at h; rw [hA] at ha
      have h1 : k ≤ c + b := by exact_mod_cast h
      have h2 : c ≤ L := by exact_mod_cast ha
      exact_mod_cast (show k - L ≤ b by omega)

omit [CharZero K] in
def subringInProof_495 : Subring K where
  carrier := {x | WithTopCondition nu 0 x}
  mul_mem' := fun {a b} ha hb => by simpa using algebraMapInProof_3 nu ha hb
  one_mem' := nonunitsIff nu
  add_mem' := fun ha hb => mapLeAdd nu ha hb
  zero_mem' := genInProof_2 nu 0
  neg_mem' := fun ha => unfoldMapNeg nu ha

omit [CharZero K] in
theorem detAdjugate (M : Matrix (Fin 3) (Fin 3) K) (hM : ∀ i j, WithTopCondition nu 0 (M i j)) :
    WithTopCondition nu 0 M.det ∧ ∀ i j, WithTopCondition nu 0 (M.adjugate i j) := by
  let M' : Matrix (Fin 3) (Fin 3) (subringInProof_495 nu) := fun i j => ⟨M i j, hM i j⟩
  have hM' : (subringInProof_495 nu).subtype.mapMatrix M' = M := by ext i j; rfl
  refine ⟨?_, fun i j => ?_⟩
  · rw [← hM', ← RingHom.map_det]; exact (M'.det).2
  · rw [← hM', ← RingHom.map_adjugate]; exact (M'.adjugate i j).2

omit [CharZero K] in
theorem detAdjugate_2 (π : K) (hπ : nu π = 1) (A : ℕ) (M : Matrix (Fin 3) (Fin 3) K)
    (hM : ∀ i j, WithTopCondition nu (-A) (M i j)) :
    WithTopCondition nu (-(3 * A)) M.det ∧ ∀ i j, WithTopCondition nu (-(2 * A)) (M.adjugate i j) := by
  have hp : ∀ k : ℕ, nu (π ^ k) = (k : ℤ) := by
    intro k; rw [nu.map_pow, hπ]; simp
  have hM' : ∀ i j, WithTopCondition nu 0 ((π ^ A • M) i j) := by
    intro i j
    have := algebraMapInProof_3 nu (show WithTopCondition nu A (π ^ A) by unfold WithTopCondition; rw [hp]) (hM i j)
    simpa [Matrix.smul_apply, smul_eq_mul] using this
  obtain ⟨h1, h2⟩ := detAdjugate nu _ hM'
  rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul] at h1
  refine ⟨?_, fun i j => ?_⟩
  · have := unfoldMapMul nu h1 (le_of_eq (hp _)); simpa [mul_comm] using this
  · have h := h2 i j
    rw [Matrix.adjugate_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, ← pow_mul] at h
    have := unfoldMapMul nu h (le_of_eq (hp _)); simpa [mul_comm] using this

include hQ in
theorem aevalIdentityAlgebraMap {y : Fin 5 → K} (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hy1 : WithTopCondition nu 0 (y 1))
    (i j : Fin 3) : WithTopCondition nu 0 (matrixInProof_135 (y 0) i j) := by
  rw [← aevalIdentity_279 nu hQ hryImpl]
  have h2 : WithTopCondition nu 0 (2 : K) := by simpa using algebraMapInProof_45 nu hQ 2
  have hh : WithTopCondition nu 0 (1 / 2 : K) := by simpa using algebraMapInProof_39 nu hQ (1 / 2)
  have hc : y 1 * y 0 * (y 0 - 1) = 1 / 2 := by linear_combination hryImpl / 2
  have hh' : WithTopCondition nu 0 (2⁻¹ : K) := by simpa using hh
  fin_cases i <;> fin_cases j <;> simp [matrixInProof_129, matrixInProof_162, YaImpl, ratFunc_6, charpolyCarrier, hc] <;> (first | exact genInProof_2 nu 0 | exact hy1 | exact unfoldMapNeg nu hh' | exact unfoldMapNeg nu (nonunitsIff nu) | simpa using algebraMapInProof_3 nu h2 hy1)

include hQ in
theorem mulVecInProof_2 {zilberPinkHeightsIdentity : Type} [Field zilberPinkHeightsIdentity] [Algebra zilberPinkHeightsIdentity K] (ddImpl : Derivation zilberPinkHeightsIdentity K K)
    {y q : Fin 5 → K} (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1) (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1)
    (hy1 : WithTopCondition nu 0 (y 1)) (hq1Impl : WithTopCondition nu 0 (q 1)) (hy0 : WithTopCondition nu 0 (y 0)) (hq0Impl : WithTopCondition nu 0 (q 0))
    (P : Matrix (Fin 3) (Fin 3) K) (hP0 : ∀ i j, WithTopCondition nu 0 (P i j)) (e A subalgebraInProof_15 μ' : ℤ) (he : 0 ≤ e)
    (hd : ∀ (k : ℤ) (f : K), WithTopCondition nu k f → WithTopCondition nu (k - e) (ddImpl f))
    (hP : ∀ m k, WithTopCondition nu μ' (ddImpl (P m k) - (ddImpl (q 0) • (matrixInProof_135 (q 0) * P) - ddImpl (y 0) • (P * matrixInProof_135 (y 0))) m k))
    (m m' : Fin 3 → K) (hm : ∀ i, WithTopCondition nu (-A) (m i)) (hmm : ∀ i, WithTopCondition nu subalgebraInProof_15 (m' i - (P.mulVec m) i))
    (hK : subalgebraInProof_15 ≤ μ' - A) :
    (∀ i, WithTopCondition nu (subalgebraInProof_15 - e) (matrixMulVec ddImpl (q 0) m' i - (P.mulVec (matrixMulVec ddImpl (y 0) m)) i)) ∧
      (∀ i, WithTopCondition nu (-(A + e)) (matrixMulVec ddImpl (y 0) m i)) := by
  have hDLtQ : ∀ f, WithTopCondition nu 0 f → WithTopCondition nu (-e) (ddImpl f) := fun f hf => by simpa using hd 0 f hf
  have hB := aevalIdentityAlgebraMap nu hQ hryImpl hy1
  have hB' := aevalIdentityAlgebraMap nu hQ hrq hq1Impl
  constructor
  · intro i
    have key : matrixMulVec ddImpl (q 0) m' i - (P.mulVec (matrixMulVec ddImpl (y 0) m)) i =
        ddImpl (m' i - (P.mulVec m) i) - ddImpl (q 0) * ∑ r, matrixInProof_135 (q 0) i r * (m' r - (P.mulVec m) r) +
        ∑ r, (ddImpl (P i r) - (ddImpl (q 0) • (matrixInProof_135 (q 0) * P) - ddImpl (y 0) • (P * matrixInProof_135 (y 0))) i r) * m r := by
      simp only [matrixMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_sub, Derivation.leibniz]
      ring
    rw [key]
    refine mapLeAdd nu (subEqAddNeg nu (hd _ _ (hmm i)) ?_) (sumMembership nu _ _ _ fun r _ => ?_)
    · have := algebraMapInProof_3 nu (hDLtQ _ hq0Impl) (sumMembership nu Finset.univ _ (0 + subalgebraInProof_15) fun r _ => algebraMapInProof_3 nu (hB' i r) (hmm r))
      exact leTransInProof nu (by omega) this
    · exact leTransInProof nu (by omega) (algebraMapInProof_3 nu (hP i r) (hm r))
  · intro i
    simp only [matrixMulVec]
    refine subEqAddNeg nu (leTransInProof nu (by omega) (hd (-A) _ (hm i))) ?_
    have := algebraMapInProof_3 nu (hDLtQ _ hy0) (sumMembership nu Finset.univ _ (0 + -A) fun r _ => algebraMapInProof_3 nu (hB i r) (hm r))
    exact leTransInProof nu (show -(A + e) ≤ -e + (0 + -A) by omega)
      (powerSeries_36 nu (by simp [Matrix.mulVec, dotProduct]) this)

end PlaceCarrierPlaceCondition

section Final
variable {K : Type} [Field K] [CharZero K] (nu : AddValuation K (WithTop ℤ))
  (hQ : ∀ c : ℚ, c ≠ 0 → nu (algebraMap ℚ K c) = 0)

omit [CharZero K] in
theorem kLeMul {k : ℤ} {T : ℕ} {t w : K} (h : WithTopCondition nu k (t ^ 2 * w)) (ht : nu t ≤ (T : WithTop ℤ))
    (hw : ¬ WithTopCondition nu 1 w) : k ≤ 2 * T := by
  unfold WithTopCondition at *
  rw [nu.map_mul, nu.map_pow] at h
  cases hwv : nu w with
  | top => exact absurd (hwv ▸ le_top) hw
  | coe c =>
    cases htv : nu t with
    | top => rw [htv] at ht; exact absurd ht (by simp)
    | coe τ =>
      rw [hwv, htv] at h; rw [htv] at ht; rw [hwv] at hw
      have h1 : k ≤ 2 * τ + c := by
        rw [← WithTop.coe_nsmul, ← WithTop.coe_add] at h
        have h' : k ≤ 2 • τ + c := by exact_mod_cast h
        simpa using h'
      have h2 : τ ≤ T := by exact_mod_cast ht
      have h3 : c < 1 := by
        by_contra hc; push_neg at hc; exact hw (by exact_mod_cast hc)
      omega

include hQ in
theorem htdefLeTrans {zilberPinkHeightsIdentity : Type} [Field zilberPinkHeightsIdentity] [Algebra zilberPinkHeightsIdentity K] (ddImpl : Derivation zilberPinkHeightsIdentity K K) (π : K)
    (hπ : nu π = 1) {y q : Fin 5 → K} (hy : ∀ i, WithTopCondition nu 0 (y i)) (hq : ∀ i, WithTopCondition nu 0 (q i))
    (ht : WithTopCondition nu 1 (q 0 - y 0)) (hryImpl : 2 * y 0 * (y 0 - 1) * y 1 = 1)
    (hrq : 2 * q 0 * (q 0 - 1) * q 1 = 1) (μ : ℕ) (hμ : 2 ≤ μ)
    (hg : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)),
      WithTopCondition nu (μ + 1) (ev y (q 0 - y 0) μ (powerSeries_13 (X i)) - q i))
    (d dl : Derivation ℚ K K) (hdl : ⇑dl = ⇑ddImpl) (e N L T withTopInProof_10 withTopInProof_9 : ℕ)
    (hd : ∀ (k : ℤ) (f : K), WithTopCondition nu k f → WithTopCondition nu (k - e) (d f))
    (integerInProof_32 : ∀ (k : ℤ) (f : K), WithTopCondition nu k f → WithTopCondition nu (k - e) (dl f))
    (n n' nlImpl : Fin 3 → K) (hn : AevalCondition_9 d y n) (hn' : AevalCondition_9 d q n') (hnl : AevalCondition_9 dl y nlImpl)
    (hnb : ∀ k, WithTopCondition nu (-N) (n k)) (hL : nu (aeval q (HasDerivAtCondition_2 ℚ)) ≤ (L : WithTop ℤ))
    (hT : nu (q 0 - y 0) ≤ (T : WithTop ℤ))
    (hdet0 : (matrixInProof_256 ddImpl (y 0) n).det ≠ 0) (matrixInProof_964 : nu (matrixInProof_256 ddImpl (y 0) n).det ≤ (withTopInProof_10 : WithTop ℤ))
    (hdefImpl : ∀ r, ((matrixInProof_256 ddImpl (y 0) n).det • matrixMulVec ddImpl (q 0) (matrixMulVec ddImpl (q 0) (matrixMulVec ddImpl (q 0) n')) -
        (matrixInProof_256 ddImpl (q 0) n').mulVec ((matrixInProof_256 ddImpl (y 0) n).adjugate.mulVec
          (matrixMulVec ddImpl (y 0) (matrixMulVec ddImpl (y 0) (matrixMulVec ddImpl (y 0) n))))) r ≠ 0 →
        nu (((matrixInProof_256 ddImpl (y 0) n).det • matrixMulVec ddImpl (q 0) (matrixMulVec ddImpl (q 0) (matrixMulVec ddImpl (q 0) n')) -
        (matrixInProof_256 ddImpl (q 0) n').mulVec ((matrixInProof_256 ddImpl (y 0) n).adjugate.mulVec
          (matrixMulVec ddImpl (y 0) (matrixMulVec ddImpl (y 0) (matrixMulVec ddImpl (y 0) n))))) r) ≤ (withTopInProof_9 : WithTop ℤ))
    (hM2 : ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map ddImpl = ddImpl (q 0) • (matrixInProof_135 (q 0) * Ψ) - ddImpl (y 0) • (Ψ * matrixInProof_135 (y 0)) → Ψ 0 2 = 0)
    (hbig : 2 * T + withTopInProof_10 + withTopInProof_9 + 20 * e + 10 * N + L < μ) : False := by
  set t := q 0 - y 0 with htdef
  have ht0Impl : WithTopCondition nu 0 t := leTransInProof nu (by norm_num) ht
  set P := matrixInProof_40 y t μ with hPdef
  have hP0 : ∀ i j, WithTopCondition nu 0 (P i j) := matrixInProof_739 nu hQ hy ht0Impl μ
  set W : Matrix (Fin 3) (Fin 3) K := Matrix.of fun m r => aeval q (V ℚ m (X (powerSeries_7 r))) with hWdef
  have hPolynomialGtAlgebraMap : ∀ i j, WithTopCondition nu 0 (W i j) := fun i j => mvPolynomialAeval_22 nu hQ hq _
  have hIsUnitEqOneMul : W.det = 24 * aeval q (HasDerivAtCondition_2 ℚ) := by
    have maximalIdealValuation_2 : W = (aeval q).toRingHom.mapMatrix (matrixInProof_376 ℚ) := by ext i j; rfl
    rw [maximalIdealValuation_2, ← RingHom.map_det, matrixDetFinThree ℚ]; simp
  have withTopInProof_6 : nu W.det ≤ (L : WithTop ℤ) := by
    rw [hIsUnitEqOneMul, nu.map_mul]
    have zModCastHom_3 : nu (24 : K) = 0 := by
      have := hQ 24 (by norm_num); simpa using this
    rw [zModCastHom_3, zero_add]; exact hL
  have h1 := matrixMulVec_6 nu hQ hy hq ht hryImpl hrq μ (by omega) hg d e N (by omega) (by omega) hd n n' hn hn' hnb
  have hK0 : ∀ i, WithTopCondition nu ((μ : ℤ) - e - N - L) (n' i - (P.mulVec n) i) := by
    intro i
    set v : Fin 3 → K := fun m => (P.mulVec n) m - n' m
    have hvImpl : (W.det • v) i = ∑ r, (∑ m, v m * W m r) * W.adjugate r i := by
      have := congrFun (show (Matrix.vecMul (Matrix.vecMul v W) W.adjugate) = W.det • v by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]) i
      rw [← this]; simp [Matrix.vecMul, dotProduct]
    have hs : WithTopCondition nu ((μ : ℤ) - e - N) ((W.det • v) i) := by
      rw [hvImpl]
      exact sumMembership nu _ _ _ fun r _ =>
        leTransInProof nu (by omega) (algebraMapInProof_3 nu (h1 r) ((detAdjugate nu W hPolynomialGtAlgebraMap).2 r i))
    rw [Pi.smul_apply, smul_eq_mul] at hs
    have := unfoldMapNeg nu (unfoldMapMul nu hs withTopInProof_6)
    simp only [v, neg_sub] at this
    exact this
  have hP : ∀ m k, WithTopCondition nu ((μ : ℤ) - e)
      (ddImpl (P m k) - (ddImpl (q 0) • (matrixInProof_135 (q 0) * P) - ddImpl (y 0) • (P * matrixInProof_135 (y 0))) m k) := by
    intro m k
    have := matrixInProof_828 nu hQ hy hq ht hryImpl hrq μ (by omega) hg dl e (by omega) integerInProof_32 nlImpl hnl m k
    rw [hdl] at this; exact this
  have hSubIdentity_48 : ∀ (k : ℤ) (f : K), WithTopCondition nu k f → WithTopCondition nu (k - e) (ddImpl f) := by rw [← hdl]; exact integerInProof_32
  have hy1 := hy 1; have hq1Impl := hq 1; have hy0 := hy 0; have hq0Impl := hq 0
  obtain ⟨c1, b1Impl⟩ := mulVecInProof_2 nu hQ ddImpl hryImpl hrq hy1 hq1Impl hy0 hq0Impl P hP0 e N _ _ (by omega) hSubIdentity_48 hP n n'
    hnb hK0 (by omega)
  obtain ⟨c2, b2Impl⟩ := mulVecInProof_2 nu hQ ddImpl hryImpl hrq hy1 hq1Impl hy0 hq0Impl P hP0 e (N + e) _ _ (by omega) hSubIdentity_48 hP
    _ _ b1Impl c1 (by omega)
  obtain ⟨c3Impl, b3Impl⟩ := mulVecInProof_2 nu hQ ddImpl hryImpl hrq hy1 hq1Impl hy0 hq0Impl P hP0 e (N + e + e) _ _ (by omega)
    hSubIdentity_48 hP _ _ b2Impl c2 (by omega)
  set matrixInProof_2 := matrixInProof_256 ddImpl (y 0) n
  set matrixInProof_994 := matrixInProof_256 ddImpl (q 0) n'
  set v := matrixMulVec ddImpl (y 0) (matrixMulVec ddImpl (y 0) (matrixMulVec ddImpl (y 0) n))
  set v' := matrixMulVec ddImpl (q 0) (matrixMulVec ddImpl (q 0) (matrixMulVec ddImpl (q 0) n'))
  set E := matrixInProof_994 - P * matrixInProof_2 with hE
  have hPN : ∀ i j, (P * matrixInProof_2) i j = (P.mulVec (![n, matrixMulVec ddImpl (y 0) n, matrixMulVec ddImpl (y 0) (matrixMulVec ddImpl (y 0) n)] j)) i := by
    intro i j; simp [matrixInProof_2, matrixInProof_256, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  set A2 : ℕ := N + 2 * e
  have hMatrixEqBy_34 : ∀ i j, WithTopCondition nu (-(A2 : ℕ)) (matrixInProof_2 i j) := by
    intro i j
    fin_cases j
    · simpa [matrixInProof_2, matrixInProof_256] using leTransInProof nu (by push_cast; omega) (hnb i)
    · simpa [matrixInProof_2, matrixInProof_256] using leTransInProof nu (by push_cast; omega) (b1Impl i)
    · simpa [matrixInProof_2, matrixInProof_256] using leTransInProof nu (by push_cast; omega) (b2Impl i)
  have hBoundedDegreeMemUniv : ∀ i j, WithTopCondition nu ((μ : ℤ) - e - N - L - 2 * e) (E i j) := by
    intro i j
    simp only [hE, Matrix.sub_apply, hPN]
    fin_cases j
    · simpa [matrixInProof_994, matrixInProof_256] using leTransInProof nu (by omega) (hK0 i)
    · simpa [matrixInProof_994, matrixInProof_256] using leTransInProof nu (by omega) (c1 i)
    · simpa [matrixInProof_994, matrixInProof_256] using leTransInProof nu (by omega) (c2 i)
  obtain ⟨hdetA, hAdjugateIdentity⟩ := detAdjugate_2 nu π hπ A2 matrixInProof_2 hMatrixEqBy_34
  have hMatrixIdentity_211 : matrixInProof_2.det • v' - matrixInProof_994.mulVec (matrixInProof_2.adjugate.mulVec v) =
      matrixInProof_2.det • (v' - P.mulVec v) - E.mulVec (matrixInProof_2.adjugate.mulVec v) := by
    have hN' : matrixInProof_994 = E + P * matrixInProof_2 := by rw [hE]; abel
    rw [hN', Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v matrixInProof_2, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, smul_sub]
    abel
  have hMatrixEqMulVec_2 : matrixInProof_2.det • v' = matrixInProof_994.mulVec (matrixInProof_2.adjugate.mulVec v) := by
    rw [← sub_eq_zero]
    funext r
    by_contra hNeInProof
    have logSc : WithTopCondition nu ((μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e)
        ((matrixInProof_2.det • v' - matrixInProof_994.mulVec (matrixInProof_2.adjugate.mulVec v)) r) := by
      rw [hMatrixIdentity_211, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine subEqAddNeg nu ?_ ?_
      · exact leTransInProof nu (by push_cast; omega) (algebraMapInProof_3 nu hdetA (c3Impl r))
      · simp only [Matrix.mulVec, dotProduct]
        refine sumMembership nu _ _ _ fun j _ => ?_
        refine leTransInProof nu (by push_cast; omega) (algebraMapInProof_3 nu (hBoundedDegreeMemUniv r j) (sumMembership nu _ _ (-(2 * A2 : ℤ) +
          -((N + e + e + e : ℕ) : ℤ)) fun s _ => algebraMapInProof_3 nu (hAdjugateIdentity j s) (b3Impl s)))
    have hle := hdefImpl r hNeInProof
    have := le_trans logSc hle
    have : (μ : ℤ) - e - N - L - 3 * e - 3 * A2 - (N + 3 * e) - 2 * A2 - 2 * e ≤ withTopInProof_9 := by
      exact_mod_cast this
    push_cast [A2] at this
    omega
  have stdAddCharInProof_11 := matrixIsUnit_3 zilberPinkHeightsIdentity K ddImpl (y 0) (q 0) n n' hdet0 hMatrixEqMulVec_2
  have hz := hM2 _ stdAddCharInProof_11
  have hU : IsUnit matrixInProof_2.det := isUnit_iff_ne_zero.mpr hdet0
  have hPs : matrixInProof_994 * matrixInProof_2⁻¹ = E * matrixInProof_2⁻¹ + P := by
    rw [hE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU, Matrix.mul_one]; abel
  rw [hPs, Matrix.add_apply] at hz
  have hMulEqOne_5 : matrixInProof_2.det * (E * matrixInProof_2⁻¹) 0 2 = (E * matrixInProof_2.adjugate) 0 2 := by
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.inverse_eq_inv', mul_inv_cancel₀ hdet0, one_mul]
  have hdP : WithTopCondition nu ((μ : ℤ) - e - N - L - 2 * e + -(2 * A2 : ℤ)) (matrixInProof_2.det * P 0 2) := by
    have e1 : matrixInProof_2.det * P 0 2 = -(E * matrixInProof_2.adjugate) 0 2 := by
      rw [← hMulEqOne_5]; linear_combination matrixInProof_2.det * hz
    rw [e1]
    refine unfoldMapNeg nu ?_
    simp only [Matrix.mul_apply]
    exact sumMembership nu _ _ _ fun r _ => by
      exact_mod_cast algebraMapInProof_3 nu (hBoundedDegreeMemUniv 0 r) (hAdjugateIdentity r 2)
  have hPowerSeries_5 := unfoldMapMul nu hdP matrixInProof_964
  obtain ⟨s, hs, hsdef⟩ := matrixEqRange_12 (y := y) t μ hμ
  have hs0 : WithTopCondition nu 0 s := by
    rw [hsdef]; exact sumMembership nu _ _ _ fun j _ => by
      simpa using algebraMapInProof_3 nu (mvPolynomialAeval_22 nu hQ hy _) (by simpa using succPowSucc_2 nu ht0Impl j)
  have hw : ¬ WithTopCondition nu 1 (y 1 ^ 2 + t * s) := by
    intro h
    have h2 : WithTopCondition nu 1 (y 1 ^ 2) := by
      have := subEqAddNeg nu h (show WithTopCondition nu 1 (t * s) by simpa using algebraMapInProof_3 nu ht hs0)
      simpa using this
    have hc : WithTopCondition nu 0 (2 * y 0 * (y 0 - 1)) := by
      have h2' : WithTopCondition nu 0 (2 : K) := by simpa using algebraMapInProof_45 nu hQ 2
      simpa using algebraMapInProof_3 nu (algebraMapInProof_3 nu h2' hy0) (subEqAddNeg nu hy0 (nonunitsIff nu))
    have := algebraMapInProof_3 nu h2 (succPowSucc_2 nu hc 2)
    have h1 : y 1 ^ 2 * (2 * y 0 * (y 0 - 1)) ^ 2 = 1 := by linear_combination (1 + 2 * y 0 * (y 0 - 1) * y 1) * hryImpl
    rw [h1] at this
    unfold WithTopCondition at this; rw [nu.map_one] at this
    have h10Impl : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := this
    exact absurd (WithTop.coe_le_coe.mp h10Impl) (by norm_num)
  have hs' : P 0 2 = t ^ 2 * (y 1 ^ 2 + t * s) := hs
  rw [hs'] at hPowerSeries_5
  have := kLeMul nu hPowerSeries_5 hT hw
  push_cast [A2] at this
  omega

end Final

end

end IsogenyEstimates.M.SumUnivThreeCoeffMkTheory

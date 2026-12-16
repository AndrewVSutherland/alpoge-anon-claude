module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.NumberFieldPolynomialCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLeTheory
open ArithmeticProofFramework MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem scaleRootsIffEval {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem hzeroImpl : house (0 : F) = 0 := by
  unfold house
  simp

theorem honeImpl : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem hpowImpl (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeImpl
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem aevalEqMvPowerSeries (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def mvPolynomialInProof_849 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def lexInProof (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem isWeightedHomogeneousLex (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (lexInProof ι d) (mvPolynomialInProof_849 θ d l) (Finsupp.single l 1) := by
  unfold mvPolynomialInProof_849
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (lexInProof ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (lexInProof ι d) (l, a))
  simpa [lexInProof] using this

theorem isHomogeneousMvPolynomial (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (mvPolynomialInProof_849 θ d l) 1 := by
  unfold mvPolynomialInProof_849
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem houseLePow_6 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * mvPolynomialInProof_849 θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (houseNonneg _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [aevalEqMvPowerSeries, map_mul, map_pow, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
      refine (houseBound_3 _ _).trans (mul_le_mul ?_ (hP _) (houseNonneg _) (by positivity))
      refine (hpowImpl _ _).trans ((pow_le_pow_left₀ (houseNonneg _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, aevalEqMvPowerSeries, map_zero, hzeroImpl]
      positivity
  unfold mvPolynomialInProof_849
  rw [Finset.mul_sum, coeff_sum, aevalEqMvPowerSeries, map_sum]
  refine (scaleRootsIffEval _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def mvPolynomialInProof_811 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolynomialInProof_849 θ d l) (monomial m 1)

theorem mvPolynomialEqOne_35 (θ : 𝓞 F) (d : ℕ) {ι : Type} : mvPolynomialInProof_811 θ d (0 : ι →₀ ℕ) = 1 := by
  unfold mvPolynomialInProof_811
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem mvPolynomialIdentity_665 (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    mvPolynomialInProof_811 θ d (Finsupp.single a b + f) = mvPolynomialInProof_849 θ d a ^ b * mvPolynomialInProof_811 θ d f := by
  unfold mvPolynomialInProof_811
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def ValuationCondition (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (lexInProof ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem valuationConditionFinsupp (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : ValuationCondition θ d P v e H) (a : ι) (b : ℕ) :
    ValuationCondition θ d (mvPolynomialInProof_849 θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : mvPolynomialInProof_849 θ d a ^ (b + 1) * P = (mvPolynomialInProof_849 θ d a ^ b * P) * mvPolynomialInProof_849 θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (isWeightedHomogeneousLex θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (isHomogeneousMvPolynomial θ d a)
      convert this using 1
      omega
    · intro n
      have := houseLePow_6 θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem valuationConditionGtSum (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    ValuationCondition θ d (mvPolynomialInProof_811 θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [mvPolynomialEqOne_35]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using honeImpl
      · rw [aevalEqMvPowerSeries, map_zero, hzeroImpl]
        simp
  | single_add a b f ha hb ih =>
    rw [mvPolynomialIdentity_665]
    have := valuationConditionFinsupp θ d M hM hM1 _ _ _ _ ih a b
    have mvPolynomialSubring : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [mvPolynomialSubring]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def mvPolynomialInProof_788 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolynomialInProof_849 θ d l) (evalDistinct_2 (Δ : 𝓞 F) k P)

theorem evalDistinctIdentity_20 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    evalDistinct_2 Δ (k + 1) P = C Δ * evalDistinct_2 Δ k P := by
  unfold evalDistinct_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem isWeightedHomogeneousLex_2 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (lexInProof ι d) (mvPolynomialInProof_811 θ d m) m :=
  (valuationConditionGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem mvPolynomialEqCoeff_34 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (mvPolynomialInProof_788 θ d Δ k P).coeff n = P.coeff (Finsupp.weight (lexInProof ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (lexInProof ι d) n).sum fun _ t => t) *
      (mvPolynomialInProof_811 θ d (Finsupp.weight (lexInProof ι d) n)).coeff n := by
  classical
  have htermImpl : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => mvPolynomialInProof_849 θ d l) (monomial m c) = C c * mvPolynomialInProof_811 θ d m := by
    intro m c
    unfold mvPolynomialInProof_811
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold mvPolynomialInProof_788 evalDistinct_2
  rw [map_sum, coeff_sum]
  simp_rw [htermImpl, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (lexInProof ι d) n → (mvPolynomialInProof_811 θ d m).coeff n = 0 := by
    intro m hNeInProof
    by_contra hc
    exact hNeInProof (isWeightedHomogeneousLex_2 θ d m hc).symm
  by_cases h0 : Finsupp.weight (lexInProof ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (lexInProof ι d) n)]
    · intro m _ hNeInProof
      rw [hz m hNeInProof, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have hNeInProof : m ≠ Finsupp.weight (lexInProof ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m hNeInProof, mul_zero]

theorem supportEqCoeff_8 {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem primitiveElementConstantBound_2 (d k : ℕ) : k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d ≤ kappa1 d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have hk1Impl : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have hD3EqAdd : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd1Impl : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have distInProof_14 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hD3EqAdd)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk hd1Impl).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have BallEncardCondition : k * d * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk distInProof_14)
  have BallSigCondition : primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul hk1Impl hD3EqAdd))
  have E : kappa1 d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold kappa1
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 BallEncardCondition BallSigCondition
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem logBound_547 (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (hdegImpl : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((mvPolynomialInProof_788 θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * intLogHeight Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with hMdefImpl
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlpImpl : 0 ≤ intLogHeight Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (mvPolynomialInProof_788 θ d Δ k P).coeff n = 0
  · rw [hz, aevalEqMvPowerSeries, map_zero, hzeroImpl, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * intLogHeight Δ := mul_nonneg (Nat.cast_nonneg _) hlpImpl
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMeasureLeAdd))
    linarith
  set m := Finsupp.weight (lexInProof ι d) n with hm
  have hc := mvPolynomialEqCoeff_34 θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hmkImpl : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans hdegImpl
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hE1 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [aevalEqMvPowerSeries, map_pow, map_intCast]
    refine (hpowImpl _ _).trans ((pow_le_pow_left₀ (houseNonneg _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((mvPolynomialInProof_811 θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((valuationConditionGtSum θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hE1 hmkImpl)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have hprodImpl : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolynomialInProof_811 θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [aevalEqMvPowerSeries, map_mul, map_mul, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
    refine (houseBound_3 _ _).trans ?_
    refine mul_le_mul ?_ h3 (houseNonneg _) (by positivity)
    refine (houseBound_3 _ _).trans ?_
    exact mul_le_mul h1 h2 (houseNonneg _) (by positivity)
  have differentiableOnEqExp : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolynomialInProof_811 θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) hE1, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) hprodImpl)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlAImpl : Real.log A ≤ B := hB m
  have hLENeZero : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have hOneLeLogDiscr : Real.log D = intLogHeight Δ := rfl
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hLENeZero hk0Impl
  rw [hOneLeLogDiscr] at differentiableOnEqExp
  linarith

end Final

theorem rangeEqIdeal : NumberFieldPolynomialCondition_9 := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B hdegImpl hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => mvPolynomialInProof_788 θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, supportEqCoeff_8] at hn
    have hTn : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := mvPolynomialEqCoeff_34 θ d Δ k (ρ q.1) n
    change (mvPolynomialInProof_788 θ d Δ k (ρ q.1)).coeff n ≠ 0 at hTn
    rw [hc] at hTn
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul hTn)
    have hS := right_ne_zero_of_mul hTn
    have hh := (valuationConditionGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (lexInProof ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (hdegImpl q.1)
  · intro q n
    rw [supportEqCoeff_8]
    refine (hT.hLogBound_22 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := logBound_547 d k θ Δ (ρ q.1) B hB0 (hdegImpl q.1) (hB q.1) n
    have hX := oneLeLogDiscr F
    have hc0 : (0 : ℝ) ≤ primitiveElementConstant d := Nat.cast_nonneg _
    have hΔ := hT.hPrimitiveElementConstantBound
    have hθ := hT.hθ
    have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d : ℕ) : ℝ) ≤ (kappa1 d k : ℝ) := by
      exact_mod_cast primitiveElementConstantBound_2 d k
    push_cast at hN
    have i1Impl : (k : ℝ) * intLogHeight Δ ≤ k * (primitiveElementConstant d * logDiscr_7 F) := mul_le_mul_of_nonneg_left hΔ hk0Impl
    have i2Impl : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (primitiveElementConstant d * logDiscr_7 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hd0Impl) hk0Impl
    have i3Impl : (k : ℝ) * d ≤ k * d * logDiscr_7 F := by nlinarith [mul_nonneg hk0Impl hd0Impl]
    have i4Impl := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ logDiscr_7 F by linarith)
    change Real.log (max 1 (house (((mvPolynomialInProof_788 θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + primitiveElementConstant d * logDiscr_7 F ≤ B + kappa1 d k * logDiscr_7 F
    nlinarith
  · intro i
    rw [evalDistinctIdentity_20 _ _ _ (hdegImpl i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * mvPolynomialInProof_788 θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (mvPolynomialInProof_788 θ d Δ k (ρ i)).support, monomial n' (co ((mvPolynomialInProof_788 θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, supportEqCoeff_8, eq_intCast, zsmul_eq_mul]
    ring

end HouseNormMulLeTheory

theorem mvPolynomialEqAeval_13 : NumberFieldPolynomialCondition_9 := HouseNormMulLeTheory.rangeEqIdeal

end Arithmetic

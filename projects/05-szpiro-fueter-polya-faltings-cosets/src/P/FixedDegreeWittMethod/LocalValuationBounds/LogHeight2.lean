module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition
public import P.FixedDegreeWittMethod.LocalValuationBounds.HcoeffValuation
public import P.FixedDegreeWittMethod.LocalValuationBounds.LtSuccIffLtOrEqHj
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrix2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial NumberField IsDedekindDomain Arithmetic.WittVectorMethod.Core

section Val
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem aLeB_29 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul' h (le_refl c⁻¹)
  rwa [mul_inv_cancel_right₀ hc, mul_inv_cancel_right₀ hc] at this

theorem powBoundInProof_678 {u : Γ} (hu0 : u ≠ 0) (hu1 : u ≤ 1) {m n : ℤ} (h : m ≤ n) :
    u ^ n ≤ u ^ m := by
  have hk : n = m + ((n - m).toNat : ℤ) := by omega
  rw [hk, zpow_add₀ hu0, zpow_natCast]
  calc u ^ m * u ^ (n - m).toNat ≤ u ^ m * 1 := mul_le_mul' le_rfl (pow_le_one' hu1 _)
    _ = u ^ m := mul_one _

theorem powStrictBound_10 {u : Γ} (hu0 : u ≠ 0) (hu1 : u < 1) {m n : ℤ} (h : m < n) :
    u ^ n < u ^ m := by
  have hk : n = (m + 1) + ((n - m - 1).toNat : ℤ) := by omega
  have h1 : u ^ n ≤ u ^ (m + 1) := powBoundInProof_678 hu0 hu1.le (by omega)
  refine lt_of_le_of_lt h1 ?_
  rw [zpow_add₀ hu0, zpow_one]
  by_contra hc
  push_neg at hc
  have : (1 : Γ) * u ^ m ≤ u * u ^ m := by rw [mul_comm u]; simpa using hc
  exact absurd (aLeB_29 (zpow_ne_zero m hu0) this) (not_le.2 hu1)

theorem addIdentity_1244 {R : Type*} [Ring R] (v : Valuation R Γ) {x y : R} (h : v y < v x) :
    v (x + y) = v x := by
  apply le_antisymm (v.map_add_le le_rfl h.le)
  by_contra hc
  push_neg at hc
  have : v x ≤ max (v (x + y)) (v y) := by
    have e : x = x + y - y := by abel
    calc v x = v (x + y - y) := by rw [← e]
      _ ≤ max (v (x + y)) (v y) := v.map_sub _ _
  rcases le_max_iff.1 this with h' | h'
  · exact absurd h' (not_le.2 hc)
  · exact absurd h' (not_le.2 h)
end Val

variable {L : Type} [Field L] [NumberField L]

theorem valuationNeZero_2 {w : PrImpl L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)

theorem valuationLtOne_27 {w : PrImpl L} {q : ℕ} (hq : Over w q) : w.valuation L (q : L) < 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) q]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 hq.2

theorem valuationIff_3 {w : PrImpl L} {q : ℕ} {N : ℤ} {y : L} : WithTopCondition w q N y ↔ w.valuation L y ≤ w.valuation L (q : L) ^ N := by
  unfold WithTopCondition
  rw [map_zpow₀]

theorem WithTopCondition.mul {w : PrImpl L} {q : ℕ} {N M : ℤ} {x y : L} (hq : Over w q) (hx : WithTopCondition w q N x) (hy : WithTopCondition w q M y) :
    WithTopCondition w q (N + M) (x * y) := by
  rw [valuationIff_3] at *
  rw [map_mul, zpow_add₀ (valuationNeZero_2 hq)]
  exact mul_le_mul' hx hy

theorem WithTopCondition.add {w : PrImpl L} {q : ℕ} {N : ℤ} {x y : L} (hx : WithTopCondition w q N x) (hy : WithTopCondition w q N y) :
    WithTopCondition w q N (x + y) := by
  rw [valuationIff_3] at *
  exact (w.valuation L).map_add_le hx hy

theorem WithTopCondition.existsCharZeroIsAlgClosed {w : PrImpl L} {q : ℕ} {N : ℤ} {x : L} (hx : WithTopCondition w q N x) : WithTopCondition w q N (-x) := by
  rw [valuationIff_3] at *
  rwa [Valuation.map_neg]

theorem WithTopCondition.intermediateFieldGt {w : PrImpl L} {q : ℕ} {N : ℤ} {x y : L} (hx : WithTopCondition w q N x) (hy : WithTopCondition w q N y) :
    WithTopCondition w q N (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.existsCharZeroIsAlgClosed

theorem WithTopCondition.mono {w : PrImpl L} {q : ℕ} {N M : ℤ} {x : L} (hq : Over w q) (h : M ≤ N) (hx : WithTopCondition w q N x) :
    WithTopCondition w q M x := by
  rw [valuationIff_3] at *
  exact hx.trans (powBoundInProof_678 (valuationNeZero_2 hq) (valuationLtOne_27 hq).le h)

theorem WithTopCondition.mprInProof {w : PrImpl L} {q : ℕ} {N : ℤ} {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, WithTopCondition w q N (f i)) :
    WithTopCondition w q N (∑ i ∈ s, f i) := by
  rw [valuationIff_3]
  exact (w.valuation L).map_sum_le fun i hi => valuationIff_3.1 (h i hi)

theorem valuationIffValuation {w : PrImpl L} {q : ℕ} (N : ℤ) : WithTopCondition w q N 0 := by
  rw [valuationIff_3, Valuation.map_zero]
  exact zero_le'

theorem valuationIff_10 {w : PrImpl L} {q : ℕ} {y : L} : WithTopCondition w q 0 y ↔ w.valuation L y ≤ 1 := by
  rw [valuationIff_3, zpow_zero]

theorem WithTopCondition.map {w : PrImpl L} {q : ℕ} {N : ℤ} {γ : L ≃ₐ[ℚ] L} (hγ : DifferentiableOnIccCondition w γ) {y : L} :
    WithTopCondition w q N (γ y) ↔ WithTopCondition w q N y := by
  rw [valuationIff_3, valuationIff_3, hγ]

theorem valuationIdentity_75 {w : PrImpl L} {q : ℕ} (hq : Over w q) {M N : ℤ} (hMN : M < N) {x y : L}
    (hx : w.valuation L (q : L) ^ M ≤ w.valuation L x) (hy : WithTopCondition w q N y) :
    w.valuation L (x + y) = w.valuation L x :=
  addIdentity_1244 _ ((valuationIff_3.1 hy).trans_lt
    ((powStrictBound_10 (valuationNeZero_2 hq) (valuationLtOne_27 hq) hMN).trans_le hx))

theorem valuationBound_61 {w : PrImpl L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    w.valuation L y ≤ w.valuation L (q : L) ^ ⌊pMemIdeal w q y⌋ := by
  set u := w.valuation L (q : L)
  have hu0 : u ≠ 0 := valuationNeZero_2 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have differentiableOnEqExp : WithZero.log u < 0 := by
    have := valuationLtOne_27 hq
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 this
  have hOrderBound_2 : (0 : ℝ) < (valuationIdentity w (q : L) : ℝ) := by
    unfold valuationIdentity
    exact_mod_cast neg_pos.2 differentiableOnEqExp
  have hfl : (⌊pMemIdeal w q y⌋ : ℝ) * (valuationIdentity w (q : L) : ℝ) ≤ (valuationIdentity w y : ℝ) := by
    have := Int.floor_le (pMemIdeal w q y)
    unfold pMemIdeal at this
    exact (le_div_iff₀ hOrderBound_2).1 this
  have hint : ⌊pMemIdeal w q y⌋ * valuationIdentity w (q : L) ≤ valuationIdentity w y := by exact_mod_cast hfl
  unfold valuationIdentity at hint
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul]
  have h2 : ⌊pMemIdeal w q y⌋ * -(WithZero.log u) ≤ -(WithZero.log (w.valuation L y)) := hint
  linarith

theorem aevalIdentity_266 (γ : L ≃ₐ[ℚ] L) (x : L) (P : ℚ[X]) : aeval (γ x) P = γ (aeval x P) := by
  simpa using Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) x P

theorem mapDivMapRatCastEq (γ : L ≃ₐ[ℚ] L) (x : L) (D : ℚ) : γ (x / (D : L)) = γ x / (D : L) := by
  rw [map_div₀, map_ratCast]

theorem existsAevalAevalDef {ι : Type} [Fintype ι] (P : ℚ[X]) (ρ : ι → L)
    (hP : P.map (algebraMap ℚ L) = ∏ i, (X - C (ρ i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (ρ i) = ρ j := by
  have h0 : ∀ x : L, aeval x P = ∏ j, (x - ρ j) := by
    intro x
    rw [aeval_def, ← eval_map, hP, eval_prod]
    simp
  have hz : aeval (γ (ρ i)) P = 0 := by
    rw [aevalIdentity_266, h0 (ρ i), Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), map_zero]
  rw [h0] at hz
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hz
  exact ⟨j, sub_eq_zero.1 hj⟩

section InjInjectivePadicValNatData
variable {η ζ A : Type} {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] {𝒞 : MvPolynomialSubringCondition ℚ η ζ}
  (S : 𝒞.InjInjectivePadicValNatData (algebraMap ℚ L) A E)

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.injInProof (a₀ : A) : ZModTailDistSigData L A :=
  ⟨S.Θ, S.inj.1, fun γ a => existsAevalAevalDef _ _ S.oneLtLog.1 γ a, a₀⟩

def MvPolynomialSubringCondition.InjInjectivePadicValNatData.injInProof_3 (i : ζ) (σ₀ : E i) : ZModTailDistSigData L (E i) :=
  ⟨S.ρ i, S.inj.2 i, fun γ σ => existsAevalAevalDef _ _ (S.oneLtLog.2 i) γ σ, σ₀⟩

theorem MvPolynomialSubringCondition.InjInjectivePadicValNatData.aevalIdentity_549 (i : ζ) (a : A) : S.ρ i (S.s i a) = aeval (S.Θ a) (𝒞.polynomialMvPolynomial i) := by
  rw [← S.polynomialMvPolynomial i a, aeval_def]

theorem MvPolynomialSubringCondition.InjInjectivePadicValNatData.aevalIdentityEq {γ : L ≃ₐ[ℚ] L} {a₀ a : A} (h : γ (S.Θ a₀) = S.Θ a) (i : ζ) :
    S.ρ i (S.s i a) = γ (S.ρ i (S.s i a₀)) := by
  rw [S.aevalIdentity_549, S.aevalIdentity_549, ← h, aevalIdentity_266]

theorem MvPolynomialSubringCondition.InjInjectivePadicValNatData.injInProof_2 {w : PrImpl L} {a₀ a : A} (h : (S.injInProof a₀).CondSuccCondition w a) (i : ζ) :
    (S.injInProof_3 i (S.s i a₀)).CondSuccCondition w (S.s i a) := by
  obtain ⟨γ, hγ, hΘ⟩ := h
  exact ⟨γ, hγ, (S.aevalIdentityEq hΘ i).symm⟩
end InjInjectivePadicValNatData

theorem valuationLeOne_43 (w : PrImpl L) {E X c d : L} (hc : c ≠ 0) (h : X * c = d)
    (hle : w.valuation L E * w.valuation L d ≤ w.valuation L c) : w.valuation L (E * X) ≤ 1 := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  apply aLeB_29 hc0
  rw [one_mul, ← map_mul, mul_assoc, h, map_mul]
  exact hle

theorem cardLeValuation (w : PrImpl L) {κ : Type*} (s : Finset κ) (f : κ → L) (u : WithZero (Multiplicative ℤ))
    (K : ℤ) (h : ∀ i ∈ s, u ^ K ≤ w.valuation L (f i)) : u ^ (K * s.card) ≤ w.valuation L (∏ i ∈ s, f i) := by
  rw [map_prod, zpow_mul, zpow_natCast, ← Finset.prod_const]
  exact Finset.prod_le_prod' h

theorem WithTopCondition.coeffCondition_19 {w : PrImpl L} {q : ℕ} (hq : Over w q) {N : ℤ} {x : L} (hx : WithTopCondition w q 0 x) (h : WithTopCondition w q N (x - 1))
    (k : ℕ) : WithTopCondition w q N (x ^ k - 1) := by
  rw [← geom_sum_mul, mul_comm]
  have hs : WithTopCondition w q 0 (∑ i ∈ Finset.range k, x ^ i) := by
    apply WithTopCondition.mprInProof
    intro i _
    rw [valuationIff_10] at *
    rw [map_pow]
    exact pow_le_one' hx i
  simpa using h.mul hq hs

theorem nBound_14 {w : PrImpl L} {q : ℕ} (hq : Over w q) {N : ℤ} {y : L} (hy : y ≠ 0) (h : WithTopCondition w q N y) :
    N ≤ ⌊pMemIdeal w q y⌋ := by
  rw [valuationIff_3] at h
  have hu0 : w.valuation L (q : L) ≠ 0 := valuationNeZero_2 hq
  have hy0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have differentiableOnEqExp : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [← WithZero.log_one]
    exact (WithZero.log_lt_log hu0 one_ne_zero).2 (valuationLtOne_27 hq)
  have hOrderBound_2 : (0 : ℝ) < (valuationIdentity w (q : L) : ℝ) := by
    unfold valuationIdentity
    exact_mod_cast neg_pos.2 differentiableOnEqExp
  rw [← WithZero.log_le_log hy0 (zpow_ne_zero _ hu0), WithZero.log_zpow, smul_eq_mul] at h
  have hint : N * valuationIdentity w (q : L) ≤ valuationIdentity w y := by
    unfold valuationIdentity
    linarith
  apply Int.le_floor.2
  unfold pMemIdeal
  rw [le_div_iff₀ hOrderBound_2]
  exact_mod_cast hint

theorem MatrixInProof.valuationLeOne_25 {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : MatrixInProof L η ζ A E) (w : PrImpl L)
    (intermediateFieldAdjoin_53 : ∀ i σ, w.valuation L (T.polynomialMvPolynomial i σ) ≤ 1) (valuationEp : ∀ i σ, w.valuation L (T.ep' i σ) ≤ 1)
    (hz : ∀ i σ, w.valuation L (T.ep' i σ * T.z i σ) ≤ 1) (hyyImpl : ∀ j a, w.valuation L (T.matrixInProof_43 j a) ≤ 1)
    (hValuationLeOne : w.valuation L T.normedFieldEqNorm ≤ 1) : ∀ t ∈ T.formsImpl, w.valuation L t ≤ 1 := by
  have hlag : ∀ (i : ζ) (c : E i → L), (∀ σ, w.valuation L (c σ) ≤ 1) →
      ∀ k, w.valuation L ((T.zeroLocusNeEval i c).coeff k) ≤ 1 := by
    intro i c hc k
    unfold MatrixInProof.zeroLocusNeEval
    rw [finset_sum_coeff]
    apply (w.valuation L).map_sum_le
    intro σ _
    rw [coeff_C_mul, map_mul]
    exact mul_le_one' (hc σ) (coeffLeOne_2 (w.valuation L) _ _ (fun σ' => intermediateFieldAdjoin_53 i σ') k)
  rintro t (rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, -, rfl⟩)
  · exact hValuationLeOne
  · exact coeffLeOne_2 (w.valuation L) _ _ (intermediateFieldAdjoin_53 i) k
  · exact hlag i _ (valuationEp i) k
  · exact hlag i _ (fun σ => by simpa using hz i σ) k
  · exact coeffLeOne_2 (w.valuation L) _ _ (hyyImpl j) k
  · apply (w.valuation L).map_sum_le
    intro a _
    rw [map_prod]
    exact Finset.prod_le_one' (fun j _ => by rw [map_pow]; exact pow_le_one' (hyyImpl j a) _)

theorem logHeightEqLog (z : ℤ) : Height.logHeight₁ (z : ℚ) = intLogHeight z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max, intLogHeight]
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have := logHeightEqLog (M : ℤ)
  rw [Int.cast_natCast] at this
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rw [this, intLogHeight, Int.cast_natCast, Nat.abs_cast, max_eq_right h1]

theorem heightLeMul_5 {a : ℚ[X]} {h : ℝ} (ha : matrixInProof_38 a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, hMeasureLeAdd, hz⟩ := ha
  obtain ⟨z, hzkImpl, hlpImpl⟩ := hz k
  rw [hzkImpl, div_eq_mul_inv]
  calc Height.logHeight₁ ((z : ℚ) * (M : ℚ)⁻¹)
      ≤ Height.logHeight₁ (z : ℚ) + Height.logHeight₁ ((M : ℚ)⁻¹) := Height.logHeight₁_mul_le _ _
    _ = intLogHeight z + Real.log M := by rw [Height.logHeight₁_inv, logHeightEqLog, logHeight₁_natCast hM]
    _ ≤ 2 * h := by linarith

def idealInProof_20 (s : Finset ℕ) (n : ℕ → ℤ) : ℚ := ∏ q ∈ s, (q : ℚ) ^ n q

theorem idealNeZero_4 {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) : idealInProof_20 s n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hs q hq))

theorem padicValRatIdentity {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (n : ℕ → ℤ) {p : ℕ} (hp : p ∈ s) :
    padicValRat p (idealInProof_20 s n) = n p := by
  haveI : Fact p.Prime := ⟨hs p hp⟩
  have key : ∀ t ⊆ s, padicValRat p (∏ q ∈ t, (q : ℚ) ^ n q) = ∑ q ∈ t, if q = p then n q else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have htsImpl : t ⊆ s := (Finset.subset_insert _ _).trans ht
      have hasImpl : a ∈ s := ht (Finset.mem_insert_self _ _)
      have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hs a hasImpl).ne_zero
      have hz : padicValRat p ((a : ℚ) ^ n a) = n a * padicValRat p a := by
        obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
        · rw [hm, zpow_natCast, padicValRat.pow _]
        · rw [hm, zpow_neg, zpow_natCast, padicValRat.inv, padicValRat.pow _]
          ring
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ ha0)
          (show (∏ q ∈ t, (q : ℚ) ^ n q) ≠ 0 from idealNeZero_4 (fun q hq => (hs q (htsImpl hq)).ne_zero) n),
        hz, ih htsImpl]
      congr 1
      by_cases hap : a = p
      · rw [if_pos hap, hap, padicValRat.self (hs p hp).one_lt, mul_one]
      · haveI : Fact a.Prime := ⟨hs a hasImpl⟩
        rw [if_neg hap, padicValRat.of_nat, padicValNat_primes (Ne.symm hap)]
        simp
  rw [idealInProof_20, key s le_rfl, Finset.sum_ite_eq' s p n, if_pos hp]

theorem heightLeLog {s : Finset ℕ} (hs : ∀ q ∈ s, q ≠ 0) (n : ℕ → ℤ) :
    Height.logHeight₁ (idealInProof_20 s n) ≤ ∑ q ∈ s, (|n q| : ℝ) * Real.log q := by
  unfold idealInProof_20
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hpowImpl : Height.logHeight₁ ((a : ℚ) ^ n a) = (|n a| : ℝ) * Real.log a := by
      have ha0 : 0 < a := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self _ _))
      obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (n a)
      · rw [hm, zpow_natCast, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
      · rw [hm, zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow, logHeight₁_natCast ha0]
        simp
    calc Height.logHeight₁ ((a : ℚ) ^ n a * ∏ q ∈ t, (q : ℚ) ^ n q)
        ≤ Height.logHeight₁ ((a : ℚ) ^ n a) + Height.logHeight₁ (∏ q ∈ t, (q : ℚ) ^ n q) :=
          Height.logHeight₁_mul_le _ _
      _ ≤ _ := by
          rw [hpowImpl]
          exact add_le_add le_rfl (ih fun q hq => hs q (Finset.mem_insert_of_mem hq))

def arithmeticSubmoduleMatrix_46 (δ B : ℕ) : ℕ := (δ + 1) ^ 4 + 1 + δ ^ 2 * (2 * B + 1)

def arithmeticSubmoduleMatrix_43 (δ B : ℕ) : ℕ := δ * arithmeticSubmoduleMatrix_46 δ B + 2 * B + δ + 2

def arithmeticSubmoduleMatrix_26 (δ k₁ : ℕ) : ℕ := 32 * (δ + 1) ^ 5 * (k₁ + 2)

theorem addLePow_105 (δ B : ℕ) : arithmeticSubmoduleMatrix_43 δ B + 4 * δ * B ≤ 8 * (δ + 1) ^ 5 * (B + 1) := by
  unfold arithmeticSubmoduleMatrix_43 arithmeticSubmoduleMatrix_46
  have h1 : δ * (δ + 1) ^ 4 ≤ (δ + 1) ^ 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.le_succ δ) |>.trans_eq' (Nat.mul_comm _ _)
  have h2 : δ ^ 3 ≤ (δ + 1) ^ 5 :=
    (Nat.pow_le_pow_left (Nat.le_succ δ) 3).trans (Nat.pow_le_pow_right (Nat.succ_pos δ) (by norm_num))
  have h3 : δ ≤ (δ + 1) ^ 5 :=
    (Nat.le_succ δ).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos δ) (show 1 ≤ 5 by norm_num))
  have h4 : 1 ≤ (δ + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos δ)
  have h5 : δ ^ 3 * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h2
  have h6Impl : δ * B ≤ (δ + 1) ^ 5 * B := Nat.mul_le_mul_right _ h3
  have h7 : B ≤ (δ + 1) ^ 5 * B := by nlinarith
  nlinarith

section SqrtConditionCondition_3
variable [IsGalois ℚ L]

def addSubgroupInProof_67 {ι : Type} [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q : ℕ) : AddSubgroup ℚ[X] where
  carrier := {a | a.degree < Fintype.card ι ∧ ∀ i, WithTopCondition w q 0 (aeval (Φ.ρ i) a)}
  zero_mem' := by
    refine ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, fun i => ?_⟩
    rw [map_zero]
    exact valuationIffValuation 0
  add_mem' := by
    intro a b ha hb
    exact ⟨(degree_add_le _ _).trans_lt (max_lt ha.1 hb.1), fun i => by rw [map_add]; exact (ha.2 i).add (hb.2 i)⟩
  neg_mem' := by
    intro a ha
    exact ⟨by rw [degree_neg]; exact ha.1, fun i => by rw [map_neg]; exact (ha.2 i).existsCharZeroIsAlgClosed⟩

def addSubgroupInProof_75 {ι : Type} [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q : ℕ) (σ σ' : ι) : addSubgroupInProof_67 Φ w q →+ L where
  toFun g := aeval (Φ.ρ σ) (g : ℚ[X]) - aeval (Φ.ρ σ') (g : ℚ[X])
  map_zero' := by simp
  map_add' x y := by simp only [AddSubgroup.coe_add, map_add]; ring

theorem valuationIffMapPow {w : PrImpl L} {q : ℕ} (B : ℕ) : WithTopCondition w q (B : ℤ) ((q : L) ^ B) := by
  rw [valuationIff_3, map_pow, zpow_natCast]

theorem cardNeValuation_2 (iSupConstZero : NumberFieldIsGaloisCondition_19) (psumInProof : DepLamCondition) {ι : Type} [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L)
    (q B C : ℕ) (hq : Over w q) (hB : Φ.Bd w q B)
    (hC : C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, ValuationCondition_2 w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, WithTopCondition w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i j, i ≠ j → ¬ WithTopCondition w q ((C + 1 + Fintype.card ι ^ 2 * (2 * B + 1) : ℕ) : ℤ)
        (aeval (Φ.ρ i) a - aeval (Φ.ρ j) a)) ∧
      ∀ i, i ≠ Φ.i₀ →
        w.valuation L (q : L) ^ (C : ℤ) ≤ w.valuation L (aeval (Φ.ρ Φ.i₀) a - aeval (Φ.ρ i) a) := by
  classical
  obtain ⟨a₀, hPadicValRat, hPadicValRat_2, hPadicValRat_3⟩ := iSupConstZero L ι Φ w q C hq hC
  have hu0 : w.valuation L (q : L) ≠ 0 := valuationNeZero_2 hq
  have hu1 : w.valuation L (q : L) < 1 := valuationLtOne_27 hq
  let P := {p : ι × ι // p.1 ≠ p.2}
  let e := Fintype.equivFin P
  let f : Fin (Fintype.card P) → addSubgroupInProof_67 Φ w q →+ L := fun j => addSubgroupInProof_75 Φ w q (e.symm j).1.1 (e.symm j).1.2
  have hf : ∀ (j : Fin (Fintype.card P)) (g : addSubgroupInProof_67 Φ w q),
      f j g = aeval (Φ.ρ (e.symm j).1.1) (g : ℚ[X]) - aeval (Φ.ρ (e.symm j).1.2) (g : ℚ[X]) := fun _ _ => rfl
  have rEqZero : ∀ j g, WithTopCondition w q 0 (f j g) := fun j g => by rw [hf]; exact (g.2.2 _).intermediateFieldGt (g.2.2 _)
  have hfC : ∀ j, ∃ g, ¬ WithTopCondition w q ((2 * B + 1 : ℕ) : ℤ) (f j g) := by
    intro j
    have hNeInProof : (e.symm j).1.1 ≠ (e.symm j).1.2 := (e.symm j).2
    have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨_, _, hNeInProof⟩
    have hvalImpl : ∀ i, aeval (Φ.ρ i) (Polynomial.C ((q : ℚ) ^ B) * X) = (q : L) ^ B * Φ.ρ i := fun i => by simp
    have hmem : Polynomial.C ((q : ℚ) ^ B) * X ∈ addSubgroupInProof_67 Φ w q := by
      refine ⟨(degree_C_mul_X_le _).trans_lt (by exact_mod_cast hcard), fun i => ?_⟩
      rw [hvalImpl]
      have := (valuationIffMapPow (w := w) (q := q) B).mul hq (hB.1 i)
      simpa using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    show ¬ WithTopCondition w q _ (aeval (Φ.ρ (e.symm j).1.1) (Polynomial.C ((q : ℚ) ^ B) * X) -
      aeval (Φ.ρ (e.symm j).1.2) (Polynomial.C ((q : ℚ) ^ B) * X))
    rw [hvalImpl, hvalImpl, ← mul_sub]
    intro hgeImpl
    rw [valuationIff_3, map_mul] at hgeImpl
    have hd : w.valuation L (q : L) ^ B ≤ w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      have := hB.2 _ _ hNeInProof
      rwa [map_pow] at this
    have h1 : w.valuation L (q : L) ^ ((2 * B : ℕ) : ℤ) ≤
        w.valuation L ((q : L) ^ B) * w.valuation L (Φ.ρ (e.symm j).1.1 - Φ.ρ (e.symm j).1.2) := by
      rw [map_pow, zpow_natCast, two_mul, pow_add]
      exact mul_le_mul' le_rfl hd
    have h2 := powStrictBound_10 hu0 hu1 (show ((2 * B : ℕ) : ℤ) < ((2 * B + 1 : ℕ) : ℤ) by omega)
    exact absurd (hgeImpl.trans_lt h2) (not_lt.2 h1)
  obtain ⟨g, hg⟩ := psumInProof L (addSubgroupInProof_67 Φ w q) w q (2 * B + 1) (Fintype.card P) f ⟨a₀, hPadicValRat, hPadicValRat_2⟩ (C + 1)
    hq rEqZero hfC
  let x : addSubgroupInProof_67 Φ w q := ⟨a₀, hPadicValRat, hPadicValRat_2⟩ + (q ^ (C + 1)) • g
  have hxv : ∀ y : L, aeval y (x : ℚ[X]) = aeval y a₀ + (q : L) ^ (C + 1) * aeval y (g : ℚ[X]) := by
    intro y
    simp [x, nsmul_eq_mul]
  have hP : Fintype.card P ≤ Fintype.card ι ^ 2 := by
    rw [sq, ← Fintype.card_prod]
    exact Fintype.card_subtype_le _
  refine ⟨(x : ℚ[X]), x.2.1, x.2.2, fun i j hij hgeImpl => ?_, fun i hi => ?_⟩
  · have h := hg (e ⟨(i, j), hij⟩)
    rw [hf] at h
    simp only [Equiv.symm_apply_apply] at h
    apply h
    refine hgeImpl.mono hq ?_
    have := Nat.mul_le_mul_right (2 * B + 1) hP
    push_cast
    push_cast at this
    linarith
  · have hs := hPadicValRat_3 i hi
    rw [map_pow, Valuation.map_sub_swap] at hs
    have heq : aeval (Φ.ρ Φ.i₀) (x : ℚ[X]) - aeval (Φ.ρ i) (x : ℚ[X]) =
        (aeval (Φ.ρ Φ.i₀) a₀ - aeval (Φ.ρ i) a₀) +
          (q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X])) := by
      rw [hxv, hxv]
      ring
    have finsuppSingle_53 : WithTopCondition w q ((C + 1 : ℕ) : ℤ)
        ((q : L) ^ (C + 1) * (aeval (Φ.ρ Φ.i₀) (g : ℚ[X]) - aeval (Φ.ρ i) (g : ℚ[X]))) := by
      simpa using (valuationIffMapPow (w := w) (q := q) (C + 1)).mul hq ((g.2.2 _).intermediateFieldGt (g.2.2 _))
    rw [heq, valuationIdentity_75 hq (M := (C : ℤ)) (by push_cast; omega) _ finsuppSingle_53]
    · rwa [zpow_natCast]
    · rwa [zpow_natCast]

theorem existsDegreeCard_2 (psumInProof_3 : NumberFieldIsGaloisCondition_24) {ι : Type} [Fintype ι] (Φ : ZModTailDistSigData L ι) (w : PrImpl L) (q B : ℕ)
    (hq : Over w q) :
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, WithTopCondition w q 0 (aeval (Φ.ρ i) a)) ∧
      (∀ i, Φ.CondSuccCondition w i → WithTopCondition w q 1 (aeval (Φ.ρ i) a - 1)) ∧
      ∀ i, ¬ Φ.CondSuccCondition w i → WithTopCondition w q ((B + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) a - (q : L) ^ (B + 1)) := by
  obtain ⟨a₀, hdegImpl, ha₀⟩ := psumInProof_3 L ι Φ w q (B + 2) hq
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨Φ.i₀⟩
  have hvalImpl : ∀ i, aeval (Φ.ρ i) (a₀ + C ((q : ℚ) ^ (B + 1))) = aeval (Φ.ρ i) a₀ + (q : L) ^ (B + 1) :=
    fun i => by simp
  have hq1Impl : WithTopCondition w q 1 ((q : L) ^ (B + 1)) := (valuationIffMapPow (B + 1)).mono hq (by omega)
  have hq0Impl : WithTopCondition w q 0 ((q : L) ^ (B + 1)) := (valuationIffMapPow (B + 1)).mono hq (by omega)
  have honeImpl : WithTopCondition w q 0 (1 : L) := valuationIff_10.2 (by rw [map_one])
  refine ⟨a₀ + C ((q : ℚ) ^ (B + 1)), ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · exact (degree_add_le _ _).trans_lt (max_lt hdegImpl (degree_C_le.trans_lt (by exact_mod_cast hcard)))
  · rw [hvalImpl]
    by_cases hi : Φ.CondSuccCondition w i
    · have h1 := ((ha₀ i).1 hi).mono hq (show (0 : ℤ) ≤ ((B + 2 : ℕ) : ℤ) by omega)
      have : aeval (Φ.ρ i) a₀ = (aeval (Φ.ρ i) a₀ - 1) + 1 := by ring
      rw [this]
      exact (h1.add honeImpl).add hq0Impl
    · exact (((ha₀ i).2 hi).mono hq (by omega)).add hq0Impl
  · rw [hvalImpl, add_sub_right_comm]
    exact (((ha₀ i).1 hi).mono hq (by omega)).add hq1Impl
  · rw [hvalImpl, add_sub_cancel_right]
    exact (ha₀ i).2 hi
end SqrtConditionCondition_3

section Approx
variable [IsGalois ℚ L]

theorem cardNeValuation (iSupConstZero : NumberFieldIsGaloisCondition_19) (psumInProof : DepLamCondition) (psumInProof_2 : NumberFieldOverCondition) {ι : Type} [Fintype ι] (Φ : ZModTailDistSigData L ι)
    (Ps : Finset ℕ) (w : ℕ → PrImpl L) (B C : ℕ → ℕ)
    (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.Bd (w q) q (B q) ∧ (C q = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C q = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, ValuationCondition_2 (w q) h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      matrixInProof_38 b (∑ q ∈ Ps, (((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℝ) + 4 * Fintype.card ι * B q) *
        Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧ Function.Injective (fun i => aeval (Φ.ρ i) b) ∧
      ∀ q ∈ Ps, (∀ i, WithTopCondition (w q) q 0 (aeval (Φ.ρ i) b)) ∧
        (∀ i j, i ≠ j → ¬ WithTopCondition (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
          (aeval (Φ.ρ i) b - aeval (Φ.ρ j) b)) ∧
        ∀ i, i ≠ Φ.i₀ →
          (w q).valuation L (q : L) ^ (C q : ℤ) ≤ (w q).valuation L (aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b) := by
  classical
  have hex := fun q (hq : q ∈ Ps) =>
    cardNeValuation_2 iSupConstZero psumInProof Φ (w q) q (B q) (C q) (h q hq).1 (h q hq).2.1 (h q hq).2.2
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, hdegImpl, hHt, happ, hNeInProof, hinj⟩ := psumInProof_2 L ι Φ Ps w B
    (fun q => C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1)) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2.1, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, hdegImpl, hHt, hNeInProof, hinj, fun q hq => ?_⟩
  have hq' := (h q hq).1
  have hAevalEqBy_5 : ∀ i, WithTopCondition (w q) q ((C q + 1 + Fintype.card ι ^ 2 * (2 * B q + 1) : ℕ) : ℤ)
      (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := fun i => by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, hint, pairInProof_27, hbase⟩ := ha q hq
  refine ⟨fun i => ?_, fun i j hij hgeImpl => ?_, fun i hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
    rw [e]
    exact ((hAevalEqBy_5 i).mono hq' (by positivity)).add (hint i)
  · have e : aeval (Φ.ρ i) b - aeval (Φ.ρ j) b =
        ((aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) - (aeval (Φ.ρ j) b - aeval (Φ.ρ j) (a q hq))) +
          (aeval (Φ.ρ i) (a q hq) - aeval (Φ.ρ j) (a q hq)) := by ring
    rw [e, valuationIff_3] at hgeImpl
    exact hOneIdentity_29.addLeS_3 _ (valuationIff_3.1 ((hAevalEqBy_5 i).intermediateFieldGt (hAevalEqBy_5 j)))
      (fun h' => pairInProof_27 i j hij (valuationIff_3.2 h')) hgeImpl
  · have e : aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ i) b =
        (aeval (Φ.ρ Φ.i₀) (a q hq) - aeval (Φ.ρ i) (a q hq)) +
          ((aeval (Φ.ρ Φ.i₀) b - aeval (Φ.ρ Φ.i₀) (a q hq)) - (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuationIdentity_75 hq' (M := (C q : ℤ)) (by omega) (hbase i hi)
      ((hAevalEqBy_5 Φ.i₀).intermediateFieldGt (hAevalEqBy_5 i))]
    exact hbase i hi

theorem valuationIdentity_61 (psumInProof_3 : NumberFieldIsGaloisCondition_24) (psumInProof_2 : NumberFieldOverCondition) {ι : Type} [Fintype ι] (Φ : ZModTailDistSigData L ι)
    (Ps : Finset ℕ) (w : ℕ → PrImpl L) (B : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.Bd (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      matrixInProof_38 b (∑ q ∈ Ps, (((B q + 2 : ℕ) : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      ∀ q ∈ Ps, ∀ i, (Φ.CondSuccCondition (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = 1) ∧
        (¬ Φ.CondSuccCondition (w q) i → (w q).valuation L (aeval (Φ.ρ i) b) = (w q).valuation L (q : L) ^ (B q + 1)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => existsDegreeCard_2 psumInProof_3 Φ (w q) q (B q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  obtain ⟨b, hdegImpl, hHt, happ, hNeInProof, -⟩ := psumInProof_2 L ι Φ Ps w B (fun q => B q + 2) a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact (ha q hq).2.1⟩)
  refine ⟨b, hdegImpl, hHt, hNeInProof, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have hAevalEqBy_5 : WithTopCondition (w q) q ((B q + 2 : ℕ) : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  obtain ⟨-, -, valuationAlgebraMap_5, hfarImpl⟩ := ha q hq
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · have e : aeval (Φ.ρ i) b = 1 + ((aeval (Φ.ρ i) (a q hq) - 1) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by
      ring
    rw [e, valuationIdentity_75 hq' (M := 0) (N := 1) (by norm_num) (by rw [map_one, zpow_zero])
      ((valuationAlgebraMap_5 i hi).add (hAevalEqBy_5.mono hq' (by omega))), map_one]
  · have e : aeval (Φ.ρ i) b = (q : L) ^ (B q + 1) +
        ((aeval (Φ.ρ i) (a q hq) - (q : L) ^ (B q + 1)) + (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq))) := by ring
    rw [e, valuationIdentity_75 hq' (M := ((B q + 1 : ℕ) : ℤ)) (N := ((B q + 2 : ℕ) : ℤ)) (by omega)
      (by rw [map_pow, zpow_natCast]) ((hfarImpl i hi).add hAevalEqBy_5), map_pow]

theorem existsDegreeCard (psumInProof_3 : NumberFieldIsGaloisCondition_24) (psumInProof_2 : NumberFieldOverCondition) {ι : Type} [Fintype ι] (Φ : ZModTailDistSigData L ι)
    (Ps : Finset ℕ) (w : ℕ → PrImpl L) (B N : ℕ → ℕ) (h : ∀ q ∈ Ps, Over (w q) q ∧ Φ.Bd (w q) q (B q)) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      matrixInProof_38 b (∑ q ∈ Ps, ((N q : ℝ) + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      ∀ q ∈ Ps, ∀ i, WithTopCondition (w q) q 0 (aeval (Φ.ρ i) b) ∧
        (Φ.CondSuccCondition (w q) i → WithTopCondition (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - 1)) ∧
        (¬ Φ.CondSuccCondition (w q) i → WithTopCondition (w q) q (N q : ℤ) (aeval (Φ.ρ i) b)) := by
  classical
  have hex := fun q (hq : q ∈ Ps) => psumInProof_3 L ι Φ (w q) q (N q) (h q hq).1
  choose a ha using hex
  let a' : ℕ → ℚ[X] := fun q => if hq : q ∈ Ps then a q hq else 0
  have ha' : ∀ q (hq : q ∈ Ps), a' q = a q hq := fun q hq => dif_pos hq
  have honeImpl : ∀ q, WithTopCondition (w q) q 0 (1 : L) := fun q => valuationIff_10.2 (by rw [map_one])
  have hint : ∀ q (hq : q ∈ Ps) i, WithTopCondition (w q) q 0 (aeval (Φ.ρ i) (a q hq)) := by
    intro q hq i
    by_cases hi : Φ.CondSuccCondition (w q) i
    · have e : aeval (Φ.ρ i) (a q hq) = (aeval (Φ.ρ i) (a q hq) - 1) + 1 := by ring
      rw [e]
      exact ((((ha q hq).2 i).1 hi).mono (h q hq).1 (by positivity)).add (honeImpl q)
    · exact (((ha q hq).2 i).2 hi).mono (h q hq).1 (by positivity)
  obtain ⟨b, hdegImpl, hHt, happ, -, -⟩ := psumInProof_2 L ι Φ Ps w B N a'
    (fun q hq => ⟨(h q hq).1, (h q hq).2, by rw [ha' q hq]; exact (ha q hq).1,
      by rw [ha' q hq]; exact hint q hq⟩)
  refine ⟨b, hdegImpl, hHt, fun q hq i => ?_⟩
  have hq' := (h q hq).1
  have hAevalEqBy_5 : WithTopCondition (w q) q (N q : ℤ) (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) := by
    have := happ q hq i
    rwa [map_sub, ha' q hq] at this
  have e : aeval (Φ.ρ i) b = (aeval (Φ.ρ i) b - aeval (Φ.ρ i) (a q hq)) + aeval (Φ.ρ i) (a q hq) := by ring
  refine ⟨?_, fun hi => ?_, fun hi => ?_⟩
  · rw [e]
    exact (hAevalEqBy_5.mono hq' (by positivity)).add (hint q hq i)
  · rw [e, add_sub_assoc]
    exact hAevalEqBy_5.add (((ha q hq).2 i).1 hi)
  · rw [e]
    exact hAevalEqBy_5.add (((ha q hq).2 i).2 hi)
end Approx

end Arithmetic.WittVectorMethod.Loc

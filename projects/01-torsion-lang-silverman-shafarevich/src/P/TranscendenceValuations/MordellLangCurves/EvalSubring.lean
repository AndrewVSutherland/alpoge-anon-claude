import P.TranscendenceValuations.MordellLangCurves.GeneralPosition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open Polynomial FunctionFieldHeights

noncomputable section

theorem A.mulLtOne_27 (O : ValuationSubring AlgebraicClosureCarrier) {a b : O.ValueGroup} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem A.valuationLeOne_77 (O : ValuationSubring AlgebraicClosureCarrier) {x : AlgebraicClosureCarrier} (hx : x ∈ O) : O.valuation x ≤ 1 :=
  (O.valuation_le_one_iff x).2 hx

theorem A.valuationEqOne_180 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : AlgebraicClosureCarrier) < 1) {n : ℕ}
    (hn : ¬ p ∣ n) : O.valuation (n : AlgebraicClosureCarrier) = 1 := by
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hn)
  have h1 : (u : AlgebraicClosureCarrier) * p + (w : AlgebraicClosureCarrier) * n = 1 := by exact_mod_cast huw
  refine le_antisymm (A.valuationLeOne_77 O (natCast_mem O n)) (not_lt.1 fun hlt => ?_)
  have h2 : O.valuation ((u : AlgebraicClosureCarrier) * p + (w : AlgebraicClosureCarrier) * n) < 1 := by
    refine O.valuation.map_add_lt ?_ ?_
    · rw [O.valuation.map_mul, mul_comm]; exact A.mulLtOne_27 O h (A.valuationLeOne_77 O (intCast_mem O u))
    · rw [O.valuation.map_mul, mul_comm]; exact A.mulLtOne_27 O hlt (A.valuationLeOne_77 O (intCast_mem O w))
  rw [h1, O.valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem A.valuationIdentity_184 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : AlgebraicClosureCarrier) < 1) {n : ℕ}
    (hn : n ≠ 0) : ∃ e : ℕ, O.valuation (n : AlgebraicClosureCarrier) = O.valuation (p : AlgebraicClosureCarrier) ^ e := by
  obtain ⟨e, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  exact ⟨e, by rw [Nat.cast_mul, Nat.cast_pow, O.valuation.map_mul, O.valuation.map_pow,
    A.valuationEqOne_180   O hp h hn', mul_one]⟩

theorem A.valuationIdentity_201 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : AlgebraicClosureCarrier) < 1) {N : ℤ}
    (hN : N ≠ 0) : ∃ e : ℕ, O.valuation (N : AlgebraicClosureCarrier) = O.valuation (p : AlgebraicClosureCarrier) ^ e := by
  obtain ⟨e, he⟩ := A.valuationIdentity_184 O hp h (Int.natAbs_ne_zero.2 hN)
  refine ⟨e, ?_⟩
  rcases Int.natAbs_eq N with h' | h'
  · rw [h', Int.cast_natCast]; exact he
  · rw [h', Int.cast_neg, Int.cast_natCast, O.valuation.map_neg]; exact he

theorem A.aevalMemO_12 (O : ValuationSubring AlgebraicClosureCarrier) {y : AlgebraicClosureCarrier} (hy : y ∈ O) (Q : ℤ[X]) : aeval y Q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hy i) _

theorem A.valuationBound_112 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (h : O.valuation (p : AlgebraicClosureCarrier) < 1) {y : AlgebraicClosureCarrier}
    (hy : y ∈ O) (hy0 : y ≠ 0) : ∃ K : ℕ, O.valuation (p : AlgebraicClosureCarrier) ^ K ≤ O.valuation y := by
  obtain ⟨P, hP0, hAlgebraicNumbersDivisibility⟩ : IsAlgebraic ℤ y :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicClosureCarrier).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero] at hPQ hQ
  rw [X_dvd_iff] at hQ
  have complexInProof_11 : aeval y Q = 0 := by
    rw [hPQ, map_mul, map_pow, aeval_X] at hAlgebraicNumbersDivisibility
    exact (mul_eq_zero.1 hAlgebraicNumbersDivisibility).resolve_left (pow_ne_zero _ hy0)
  have key : ((Q.coeff 0 : ℤ) : AlgebraicClosureCarrier) = -(y * aeval y Q.divX) := by
    have h3 := congrArg (aeval y) (X_mul_divX_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C, complexInProof_11, eq_intCast] at h3
    linear_combination h3
  obtain ⟨e, he⟩ := A.valuationIdentity_201 O hp h hQ
  refine ⟨e, ?_⟩
  rw [← he, key, O.valuation.map_neg, O.valuation.map_mul]
  exact mul_le_of_le_one_right' (A.valuationLeOne_77 O (A.aevalMemO_12 O hy _))

theorem A.aMemO_12 (O : ValuationSubring AlgebraicClosureCarrier) {χ : AlgebraicClosureCarrier[X]} (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ O) {a : AlgebraicClosureCarrier}
    (ha : χ.eval a = 0) : a ∈ O := by
  by_contra hao
  have h1 : 1 < O.valuation a := not_le.1 fun h' => hao ((O.valuation_le_one_iff a).1 h')
  have hsum := ha
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at hsum
  rcases Nat.eq_zero_or_pos χ.natDegree with h0 | h0
  · rw [h0, Finset.sum_range_zero, pow_zero, zero_add] at hsum; exact one_ne_zero hsum
  have hb : O.valuation (∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i) ≤
      O.valuation a ^ (χ.natDegree - 1) := by
    refine O.valuation.map_sum_le fun i hi => ?_
    rw [O.valuation.map_mul, O.valuation.map_pow]
    rw [Finset.mem_range] at hi
    exact (mul_le_of_le_one_left' (A.valuationLeOne_77 O (hc i))).trans (pow_le_pow_right₀ h1.le (by omega))
  have he : a ^ χ.natDegree = -∑ i ∈ Finset.range χ.natDegree, χ.coeff i * a ^ i := by
    linear_combination hsum
  have h2 : O.valuation a ^ (χ.natDegree - 1) * O.valuation a ≤ O.valuation a ^ (χ.natDegree - 1) * 1 := by
    rw [mul_one, ← pow_succ, Nat.sub_add_cancel h0, ← O.valuation.map_pow, he, O.valuation.map_neg]; exact hb
  have hNeInProof : O.valuation a ^ (χ.natDegree - 1) ≠ 0 := pow_ne_zero _ (lt_trans zero_lt_one h1).ne'
  exact absurd (le_of_mul_le_mul_left h2 (zero_lt_iff.2 hNeInProof)) (not_le.2 h1)

def A.ValuationCondition_36 (O : ValuationSubring AlgebraicClosureCarrier) (p : ℕ) (E : Subfield AlgebraicClosureCarrier) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ k : ℤ, O.valuation x = O.valuation (p : AlgebraicClosureCarrier) ^ k

def A.subringInProof_360 (O : ValuationSubring AlgebraicClosureCarrier) (E : Subfield AlgebraicClosureCarrier) : Subring AlgebraicClosureCarrier := E.toSubring ⊓ O.toSubring

theorem A.subringIff_36 (O : ValuationSubring AlgebraicClosureCarrier) {E : Subfield AlgebraicClosureCarrier} {x : AlgebraicClosureCarrier} : x ∈ A.subringInProof_360 O E ↔ x ∈ E ∧ x ∈ O :=
  Subring.mem_inf

def A.evalSubring (O : ValuationSubring AlgebraicClosureCarrier) (E : Subfield AlgebraicClosureCarrier) (a : AlgebraicClosureCarrier) (g : (A.subringInProof_360 O E)[X]) : AlgebraicClosureCarrier :=
  g.eval₂ (A.subringInProof_360 O E).subtype a

theorem A.evalSubringMemO (O : ValuationSubring AlgebraicClosureCarrier) {E : Subfield AlgebraicClosureCarrier} {a : AlgebraicClosureCarrier} (ha : a ∈ O) (g : (A.subringInProof_360 O E)[X]) :
    A.evalSubring O E a g ∈ O := by
  rw [A.evalSubring, eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem ((A.subringIff_36 O).1 (g.coeff i).2).2 (pow_mem ha i)

theorem A.subringMembership_95 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (hpvImpl : O.valuation (p : AlgebraicClosureCarrier) < 1)
    {E : Subfield AlgebraicClosureCarrier} (hE : A.ValuationCondition_36 O p E) {x : AlgebraicClosureCarrier} (hx : x ∈ A.subringInProof_360 O E) (hvImpl : O.valuation x < 1) :
    x / p ∈ A.subringInProof_360 O E := by
  rw [A.subringIff_36] at hx ⊢
  refine ⟨div_mem hx.1 (natCast_mem E p), ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, zero_div]; exact O.zero_mem
  obtain ⟨k, hk⟩ := hE x hx.1 hx0
  have hp0 : O.valuation (p : AlgebraicClosureCarrier) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hpleImpl : O.valuation (p : AlgebraicClosureCarrier) ≤ 1 := A.valuationLeOne_77 O (natCast_mem O p)
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at hk
    rcases m with _ | m
    · rw [pow_zero] at hk; rw [hk] at hvImpl; exact absurd hvImpl (lt_irrefl _)
    · apply (O.valuation_le_one_iff _).1
      rw [map_div₀, hk, pow_succ, mul_div_cancel_right₀ _ hp0]
      exact pow_le_one₀ zero_le' hpleImpl
  · exfalso
    rw [zpow_neg, zpow_natCast] at hk
    have h1 : O.valuation x * O.valuation (p : AlgebraicClosureCarrier) ^ m = 1 := by rw [hk, inv_mul_cancel₀ (pow_ne_zero _ hp0)]
    exact absurd h1 (ne_of_lt (A.mulLtOne_27 O hvImpl (pow_le_one₀ zero_le' hpleImpl)))

theorem A.gEqSubring_3 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (hpvImpl : O.valuation (p : AlgebraicClosureCarrier) < 1)
    {E : Subfield AlgebraicClosureCarrier} (hE : A.ValuationCondition_36 O p E) (g : (A.subringInProof_360 O E)[X]) (hg : ∀ i, O.valuation (g.coeff i : AlgebraicClosureCarrier) < 1) :
    ∃ r : (A.subringInProof_360 O E)[X], g = C (p : A.subringInProof_360 O E) * r := by
  refine ⟨∑ i ∈ g.support, monomial i ⟨(g.coeff i : AlgebraicClosureCarrier) / p, A.subringMembership_95 O hp hpvImpl hE (g.coeff i).2 (hg i)⟩, ?_⟩
  conv_lhs => rw [g.as_sum_support]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C_mul_monomial]
  congr 1
  apply Subtype.ext
  show (g.coeff i : AlgebraicClosureCarrier) = (p : AlgebraicClosureCarrier) * ((g.coeff i : AlgebraicClosureCarrier) / p)
  have hp0 : (p : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  field_simp

theorem A.valuationLtOne_153 (O : ValuationSubring AlgebraicClosureCarrier) {E : Subfield AlgebraicClosureCarrier} {a : AlgebraicClosureCarrier} (ha : a ∈ O)
    (μ : (A.subringInProof_360 O E)[X])
    (hminImpl : ∀ μ' : (A.subringInProof_360 O E)[X], μ'.Monic → O.valuation (A.evalSubring O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (ρ : (A.subringInProof_360 O E)[X]) (hNatDegreeStrictBound_2 : ρ.natDegree < μ.natDegree) (valuationInProof_90 : O.valuation (A.evalSubring O E a ρ) < 1) :
    ∀ i, O.valuation (ρ.coeff i : AlgebraicClosureCarrier) < 1 := by
  classical
  by_contra hNeInProof
  push_neg at hNeInProof
  obtain ⟨i₀, hi₀⟩ := hNeInProof
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, s = ρ.support.filter fun i => O.valuation (ρ.coeff i : AlgebraicClosureCarrier) = 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, t = ρ.support.filter fun i => ¬ O.valuation (ρ.coeff i : AlgebraicClosureCarrier) = 1 := ⟨_, rfl⟩
  obtain ⟨factorialBound, hbig⟩ : ∃ b : (A.subringInProof_360 O E)[X], b = ∑ i ∈ s, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  obtain ⟨cardDistinct, hCardDistinctSubring⟩ : ∃ b : (A.subringInProof_360 O E)[X], b = ∑ i ∈ t, monomial i (ρ.coeff i) := ⟨_, rfl⟩
  have hsplit : ρ = factorialBound + cardDistinct := by
    rw [hbig, hCardDistinctSubring, hs, ht, Finset.sum_filter_add_sum_filter_not]; exact ρ.as_sum_support
  have hcoefImpl : ∀ n, factorialBound.coeff n = if n ∈ s then ρ.coeff n else 0 := by
    intro n; rw [hbig, finset_sum_coeff]; simp only [coeff_monomial]; exact Finset.sum_ite_eq' s n _
  have hCoeffNeValuation : ∀ i ∈ s, ρ.coeff i ≠ 0 ∧ O.valuation (ρ.coeff i : AlgebraicClosureCarrier) = 1 := fun i hi => by
    rw [hs, Finset.mem_filter, mem_support_iff] at hi; exact hi
  have hByIdentity_280 : i₀ ∈ s := by
    have h1 : O.valuation (ρ.coeff i₀ : AlgebraicClosureCarrier) = 1 :=
      le_antisymm (A.valuationLeOne_77 O ((A.subringIff_36 O).1 (ρ.coeff i₀).2).2) hi₀
    rw [hs, Finset.mem_filter, mem_support_iff]
    refine ⟨fun h0 => ?_, h1⟩
    rw [h0] at h1; simp at h1
  have hFactorialBoundDistinct : factorialBound ≠ 0 := fun h0 => by
    have h2 := hcoefImpl i₀
    rw [h0, coeff_zero, if_pos hByIdentity_280] at h2
    exact (hCoeffNeValuation i₀ hByIdentity_280).1 h2.symm
  have hd : factorialBound.natDegree ∈ s := by
    by_contra hn
    have h2 := hcoefImpl factorialBound.natDegree
    rw [if_neg hn] at h2
    exact (leadingCoeff_ne_zero.2 hFactorialBoundDistinct) h2
  have hlc : factorialBound.leadingCoeff = ρ.coeff factorialBound.natDegree := by rw [leadingCoeff, hcoefImpl, if_pos hd]
  obtain ⟨-, hValuation_23⟩ := hCoeffNeValuation _ hd
  have hc0 : (ρ.coeff factorialBound.natDegree : AlgebraicClosureCarrier) ≠ 0 := fun h0 => by
    rw [h0, O.valuation.map_zero] at hValuation_23; exact zero_ne_one hValuation_23
  have hu : (ρ.coeff factorialBound.natDegree : AlgebraicClosureCarrier)⁻¹ ∈ A.subringInProof_360 O E :=
    (A.subringIff_36 O).2 ⟨inv_mem ((A.subringIff_36 O).1 (ρ.coeff factorialBound.natDegree).2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hValuation_23, inv_one])⟩
  have hmonImpl : (C (⟨_, hu⟩ : A.subringInProof_360 O E) * factorialBound).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc]; exact Subtype.ext (inv_mul_cancel₀ hc0))
  have hValuationEqBy_37 : O.valuation (A.evalSubring O E a cardDistinct) < 1 := by
    rw [hCardDistinctSubring, A.evalSubring, eval₂_finset_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun i hi => ?_
    rw [eval₂_monomial, O.valuation.map_mul]
    have hitImpl : ¬ O.valuation (ρ.coeff i : AlgebraicClosureCarrier) = 1 := by rw [ht, Finset.mem_filter] at hi; exact hi.2
    have h1 : O.valuation (ρ.coeff i : AlgebraicClosureCarrier) < 1 :=
      lt_of_le_of_ne (A.valuationLeOne_77 O ((A.subringIff_36 O).1 (ρ.coeff i).2).2) hitImpl
    exact A.mulLtOne_27 O h1 (A.valuationLeOne_77 O (pow_mem ha i))
  have hValuationEqBy_36 : O.valuation (A.evalSubring O E a factorialBound) < 1 := by
    have he : A.evalSubring O E a factorialBound = A.evalSubring O E a ρ - A.evalSubring O E a cardDistinct := by
      rw [eq_sub_iff_add_eq, A.evalSubring, A.evalSubring, A.evalSubring, ← eval₂_add, ← hsplit]
    rw [he]; exact lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt valuationInProof_90 hValuationEqBy_37)
  have hv' : O.valuation (A.evalSubring O E a (C (⟨_, hu⟩ : A.subringInProof_360 O E) * factorialBound)) < 1 := by
    rw [A.evalSubring, eval₂_mul, eval₂_C, O.valuation.map_mul, mul_comm]
    exact A.mulLtOne_27 O hValuationEqBy_36 (A.valuationLeOne_77 O ((A.subringIff_36 O).1 hu).2)
  have hdegImpl : (C (⟨_, hu⟩ : A.subringInProof_360 O E) * factorialBound).natDegree < μ.natDegree := by
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt ?_ hNatDegreeStrictBound_2)
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    rw [hcoefImpl]; split_ifs
    · exact coeff_eq_zero_of_natDegree_lt hN
    · rfl
  exact absurd (hminImpl _ hmonImpl hv') (not_le.2 hdegImpl)

theorem A.gEqSubring_2 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (hpvImpl : O.valuation (p : AlgebraicClosureCarrier) < 1)
    {E : Subfield AlgebraicClosureCarrier} (hE : A.ValuationCondition_36 O p E) {a : AlgebraicClosureCarrier} (ha : a ∈ O) (μ : (A.subringInProof_360 O E)[X]) (hμ : μ.Monic)
    (valuationEvalSubring : O.valuation (A.evalSubring O E a μ) < 1)
    (hminImpl : ∀ μ' : (A.subringInProof_360 O E)[X], μ'.Monic → O.valuation (A.evalSubring O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree)
    (g : (A.subringInProof_360 O E)[X]) (hg : O.valuation (A.evalSubring O E a g) < 1) :
    ∃ q r : (A.subringInProof_360 O E)[X], g = μ * q + C (p : A.subringInProof_360 O E) * r := by
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    rw [A.evalSubring, eval₂_one, O.valuation.map_one] at valuationEvalSubring; exact lt_irrefl _ valuationEvalSubring
  have hrv : O.valuation (A.evalSubring O E a (g %ₘ μ)) < 1 := by
    have he : A.evalSubring O E a (g %ₘ μ) = A.evalSubring O E a g - A.evalSubring O E a μ * A.evalSubring O E a (g /ₘ μ) := by
      rw [eq_sub_iff_add_eq, A.evalSubring, A.evalSubring, A.evalSubring, A.evalSubring, ← eval₂_mul, ← eval₂_add, modByMonic_add_div g μ]
    rw [he]
    refine lt_of_le_of_lt (O.valuation.map_sub _ _) (max_lt hg ?_)
    rw [O.valuation.map_mul]; exact A.mulLtOne_27 O valuationEvalSubring (A.valuationLeOne_77 O (A.evalSubringMemO O ha _))
  obtain ⟨r, hr⟩ := A.gEqSubring_3 O hp hpvImpl hE (g %ₘ μ)
    (A.valuationLtOne_153 O ha μ hminImpl (g %ₘ μ) (natDegree_modByMonic_lt g hμ hμ1) hrv)
  exact ⟨g /ₘ μ, r, by rw [← hr, add_comm]; exact (modByMonic_add_div g μ).symm⟩

theorem A.valuationIdentity_197 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) (hpvImpl : O.valuation (p : AlgebraicClosureCarrier) < 1)
    {E : Subfield AlgebraicClosureCarrier} (hE : A.ValuationCondition_36 O p E) {a : AlgebraicClosureCarrier} (ha : a ∈ O) (χ : (A.subringInProof_360 O E)[X]) (hχ : χ.Monic)
    (hEvalSubringEqZero : A.evalSubring O E a χ = 0) (hχ' : O.valuation (A.evalSubring O E a (derivative χ)) = 1)
    (g : (A.subringInProof_360 O E)[X]) (hg : A.evalSubring O E a g ≠ 0) :
    ∃ k : ℕ, O.valuation (A.evalSubring O E a g) = O.valuation (p : AlgebraicClosureCarrier) ^ k := by
  classical
  have hex : ∃ n, ∃ μ : (A.subringInProof_360 O E)[X], μ.Monic ∧ O.valuation (A.evalSubring O E a μ) < 1 ∧ μ.natDegree = n :=
    ⟨_, χ, hχ, by rw [hEvalSubringEqZero, O.valuation.map_zero]; exact zero_lt_one, rfl⟩
  obtain ⟨μ, hμm, valuationEvalSubring, hFinrankEqRpowInvNatCastPow⟩ := Nat.find_spec hex
  have hminImpl : ∀ μ' : (A.subringInProof_360 O E)[X], μ'.Monic → O.valuation (A.evalSubring O E a μ') < 1 → μ.natDegree ≤ μ'.natDegree :=
    fun μ' h1 h2 => hFinrankEqRpowInvNatCastPow ▸ Nat.find_min' hex ⟨μ', h1, h2, rfl⟩
  have hdivImpl := A.gEqSubring_2 O hp hpvImpl hE ha μ hμm valuationEvalSubring hminImpl
  obtain ⟨h, r₂, hχs⟩ := hdivImpl χ (by rw [hEvalSubringEqZero, O.valuation.map_zero]; exact zero_lt_one)
  have logHeightLeFinrank : ∀ f₁ f₂ : (A.subringInProof_360 O E)[X], A.evalSubring O E a (f₁ * f₂) = A.evalSubring O E a f₁ * A.evalSubring O E a f₂ :=
    fun _ _ => by unfold A.evalSubring; simp only [eval₂_mul]
  have hSingleIdentityDivisibility : ∀ f₁ f₂ : (A.subringInProof_360 O E)[X], A.evalSubring O E a (f₁ + f₂) = A.evalSubring O E a f₁ + A.evalSubring O E a f₂ :=
    fun _ _ => by unfold A.evalSubring; simp only [eval₂_add]
  have uniformPoints : ∀ f₁ f₂ : (A.subringInProof_360 O E)[X], A.evalSubring O E a (f₁ - f₂) = A.evalSubring O E a f₁ - A.evalSubring O E a f₂ :=
    fun _ _ => by unfold A.evalSubring; simp only [eval₂_sub]
  have qIdentity : A.evalSubring O E a (C (p : A.subringInProof_360 O E)) = p := by rw [A.evalSubring, eval₂_C, map_natCast]
  have hp0 : O.valuation (p : AlgebraicClosureCarrier) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have hh : O.valuation (A.evalSubring O E a h) = 1 := by
    refine le_antisymm (A.valuationLeOne_77 O (A.evalSubringMemO O ha h)) (not_lt.1 fun hlt => ?_)
    have hd : derivative χ = derivative μ * h + μ * derivative h + C (p : A.subringInProof_360 O E) * derivative r₂ := by
      conv_lhs => rw [hχs]
      rw [derivative_add, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [hd, hSingleIdentityDivisibility, hSingleIdentityDivisibility, logHeightLeFinrank, logHeightLeFinrank, logHeightLeFinrank, qIdentity] at hχ'
    have h1 : O.valuation (A.evalSubring O E a (derivative μ) * A.evalSubring O E a h) < 1 := by
      rw [O.valuation.map_mul, mul_comm]; exact A.mulLtOne_27 O hlt (A.valuationLeOne_77 O (A.evalSubringMemO O ha _))
    have h2 : O.valuation (A.evalSubring O E a μ * A.evalSubring O E a (derivative h)) < 1 := by
      rw [O.valuation.map_mul]; exact A.mulLtOne_27 O valuationEvalSubring (A.valuationLeOne_77 O (A.evalSubringMemO O ha _))
    have h3 : O.valuation ((p : AlgebraicClosureCarrier) * A.evalSubring O E a (derivative r₂)) < 1 := by
      rw [O.valuation.map_mul]; exact A.mulLtOne_27 O hpvImpl (A.valuationLeOne_77 O (A.evalSubringMemO O ha _))
    have h4 := O.valuation.map_add_lt (O.valuation.map_add_lt h1 h2) h3
    rw [hχ'] at h4; exact lt_irrefl _ h4
  have key : ∀ K : ℕ, ∀ g : (A.subringInProof_360 O E)[X], A.evalSubring O E a g ≠ 0 →
      O.valuation (p : AlgebraicClosureCarrier) ^ K ≤ O.valuation (A.evalSubring O E a g) →
      ∃ k : ℕ, O.valuation (A.evalSubring O E a g) = O.valuation (p : AlgebraicClosureCarrier) ^ k := by
    intro K
    induction K with
    | zero =>
      intro g _ hK
      refine ⟨0, ?_⟩
      rw [pow_zero] at hK ⊢
      exact le_antisymm (A.valuationLeOne_77 O (A.evalSubringMemO O ha g)) hK
    | succ K ih =>
      intro g hg0 hK
      by_cases h1 : O.valuation (A.evalSubring O E a g) = 1
      · exact ⟨0, by rw [h1, pow_zero]⟩
      have hlt : O.valuation (A.evalSubring O E a g) < 1 := lt_of_le_of_ne (A.valuationLeOne_77 O (A.evalSubringMemO O ha g)) h1
      obtain ⟨q, r₁, hgs⟩ := hdivImpl g hlt
      have H1 : A.evalSubring O E a g = A.evalSubring O E a μ * A.evalSubring O E a q + (p : AlgebraicClosureCarrier) * A.evalSubring O E a r₁ := by
        conv_lhs => rw [hgs]
        rw [hSingleIdentityDivisibility, logHeightLeFinrank, logHeightLeFinrank, qIdentity]
      have H2 : (0 : AlgebraicClosureCarrier) = A.evalSubring O E a μ * A.evalSubring O E a h + (p : AlgebraicClosureCarrier) * A.evalSubring O E a r₂ := by
        rw [← hEvalSubringEqZero]; conv_lhs => rw [hχs]
        rw [hSingleIdentityDivisibility, logHeightLeFinrank, logHeightLeFinrank, qIdentity]
      have H : A.evalSubring O E a g * A.evalSubring O E a h = (p : AlgebraicClosureCarrier) * A.evalSubring O E a (r₁ * h - r₂ * q) := by
        rw [uniformPoints, logHeightLeFinrank, logHeightLeFinrank]; linear_combination A.evalSubring O E a h * H1 - A.evalSubring O E a q * H2
      have hvImpl : O.valuation (A.evalSubring O E a g) =
          O.valuation (p : AlgebraicClosureCarrier) * O.valuation (A.evalSubring O E a (r₁ * h - r₂ * q)) := by
        have h5 := congrArg O.valuation H
        rwa [O.valuation.map_mul, O.valuation.map_mul, hh, mul_one] at h5
      have hr0 : A.evalSubring O E a (r₁ * h - r₂ * q) ≠ 0 := by
        intro h0; rw [h0, O.valuation.map_zero, mul_zero] at hvImpl; exact hg0 (O.valuation.zero_iff.1 hvImpl)
      have hK' : O.valuation (p : AlgebraicClosureCarrier) ^ K ≤ O.valuation (A.evalSubring O E a (r₁ * h - r₂ * q)) := by
        rw [hvImpl, pow_succ'] at hK; exact le_of_mul_le_mul_left hK (zero_lt_iff.2 hp0)
      obtain ⟨k, hk⟩ := ih _ hr0 hK'
      exact ⟨k + 1, by rw [hvImpl, hk, pow_succ']⟩
  obtain ⟨K, hK⟩ := A.valuationBound_112 O hp hpvImpl (A.evalSubringMemO O ha g) hg
  exact key K g hg hK

theorem A.powMemO_6 (O : ValuationSubring AlgebraicClosureCarrier) {p : ℕ} (hp : p.Prime) {E : Subfield AlgebraicClosureCarrier} (hE : A.ValuationCondition_36 O p E)
    {x : AlgebraicClosureCarrier} (hx : x ∈ E) : ∃ m : ℕ, ∀ j : ℕ, m ≤ j → (p : AlgebraicClosureCarrier) ^ j * x ∈ O := by
  have hpleImpl : O.valuation (p : AlgebraicClosureCarrier) ≤ 1 := A.valuationLeOne_77 O (natCast_mem O p)
  have valuationInProof_92 : ∀ j : ℕ, (p : AlgebraicClosureCarrier) ^ j ∈ O := fun j => pow_mem (natCast_mem O p) j
  have hp0 : O.valuation (p : AlgebraicClosureCarrier) ≠ 0 := O.valuation.ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  by_cases hx0 : x = 0
  · exact ⟨0, fun j _ => by rw [hx0, mul_zero]; exact O.zero_mem⟩
  obtain ⟨k, hk⟩ := hE x hx hx0
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · refine ⟨0, fun j _ => mul_mem (valuationInProof_92 j) ((O.valuation_le_one_iff x).1 ?_)⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le' hpleImpl
  · refine ⟨n, fun j hj => ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    have he : (p : AlgebraicClosureCarrier) ^ (n + i) * x = (p : AlgebraicClosureCarrier) ^ i * ((p : AlgebraicClosureCarrier) ^ n * x) := by ring
    rw [he]
    refine mul_mem (valuationInProof_92 i) ((O.valuation_le_one_iff _).1 (le_of_eq ?_))
    rw [O.valuation.map_mul, O.valuation.map_pow, hk, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp0)]

theorem aMemE_2 (O : ValuationSubring AlgebraicClosureCarrier) (p : ℕ) (hp : p.Prime) (h : O.valuation (p : AlgebraicClosureCarrier) < 1) :
    ∃ E : Subfield AlgebraicClosureCarrier, (∀ a ∈ E, O.valuation a < 1 → O.valuation a ≤ O.valuation (p : AlgebraicClosureCarrier)) ∧
      ∀ (χ : Polynomial AlgebraicClosureCarrier) (a : AlgebraicClosureCarrier), χ.Monic → (∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) → χ.eval a = 0 →
        O.valuation (χ.derivative.eval a) = 1 → a ∈ E := by
  classical
  have hpQ : (p : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hp0 : O.valuation (p : AlgebraicClosureCarrier) ≠ 0 := O.valuation.ne_zero_iff.2 hpQ
  have hchain : ∀ c ⊆ {E : Subfield AlgebraicClosureCarrier | A.ValuationCondition_36 O p E}, IsChain (· ≤ ·) c → ∀ y ∈ c,
      ∃ ub ∈ {E : Subfield AlgebraicClosureCarrier | A.ValuationCondition_36 O p E}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    refine ⟨sSup c, ?_, fun z hz => le_sSup hz⟩
    intro x hx hx0
    obtain ⟨z, hz, hxz⟩ := (Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hch.directedOn).1 hx
    exact (hc hz : A.ValuationCondition_36 O p z) x hxz hx0
  have hbase : (⊥ : IntermediateField ℚ AlgebraicClosureCarrier).toSubfield ∈ {E : Subfield AlgebraicClosureCarrier | A.ValuationCondition_36 O p E} := by
    intro x hx hx0
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    have hq : q ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
    obtain ⟨e₁, he₁⟩ := A.valuationIdentity_201 O hp h (Rat.num_ne_zero.2 hq)
    obtain ⟨e₂, he₂⟩ := A.valuationIdentity_184 O hp h q.den_nz
    refine ⟨(e₁ : ℤ) - e₂, ?_⟩
    rw [eq_ratCast, Rat.cast_def, map_div₀, he₁, he₂, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
  obtain ⟨E, -, rEPred_3⟩ := zorn_le_nonempty₀ _ hchain _ hbase
  have hE : A.ValuationCondition_36 O p E := rEPred_3.1
  refine ⟨E, fun x hx hvImpl => ?_, fun χ a hm hc hr hd => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0, O.valuation.map_zero]; exact zero_le'
    have hxO : x ∈ O := (O.valuation_le_one_iff x).1 hvImpl.le
    have h1 := A.subringMembership_95 O hp h hE ((A.subringIff_36 O).2 ⟨hx, hxO⟩) hvImpl
    have h2 : O.valuation (x / p) ≤ 1 := A.valuationLeOne_77 O ((A.subringIff_36 O).1 h1).2
    have h3 : x = x / p * p := (div_mul_cancel₀ x hpQ).symm
    rw [h3, O.valuation.map_mul]
    exact mul_le_of_le_one_left' h2
  · have haO : a ∈ O := A.aMemO_12 O hm (fun i => (hc i).2) hr
    have hsub : (χ.coeffs : Set AlgebraicClosureCarrier) ⊆ A.subringInProof_360 O E := fun c hc' => by
      obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc'
      exact (A.subringIff_36 O).2 (hc n)
    have hmapImpl : (χ.toSubring (A.subringInProof_360 O E) hsub).map (A.subringInProof_360 O E).subtype = χ := map_toSubring _ _ _
    have hOptionEquivLeftEqBy : (χ.toSubring (A.subringInProof_360 O E) hsub).Monic := (monic_toSubring _ _ _).2 hm
    have logHeightLeFinrank : ∀ f : (A.subringInProof_360 O E)[X], A.evalSubring O E a f = (f.map (A.subringInProof_360 O E).subtype).eval a :=
      fun f => (eval_map _ _).symm
    have hEvalSubringEqZero : A.evalSubring O E a (χ.toSubring (A.subringInProof_360 O E) hsub) = 0 := by rw [logHeightLeFinrank, hmapImpl]; exact hr
    have hHasFDerivAtEqDifferentiableAt : O.valuation (A.evalSubring O E a (derivative (χ.toSubring (A.subringInProof_360 O E) hsub))) = 1 := by
      rw [logHeightLeFinrank, ← derivative_map, hmapImpl]; exact hd
    have hT : ∀ y ∈ Subring.closure (insert a (E : Set AlgebraicClosureCarrier)),
        ∃ g : (A.subringInProof_360 O E)[X], ∃ m : ℕ, (p : AlgebraicClosureCarrier) ^ m * y = A.evalSubring O E a g := by
      intro y hy
      induction hy using Subring.closure_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨X, 0, by simp [A.evalSubring]⟩
        · obtain ⟨m, hm'⟩ := A.powMemO_6 O hp hE hx
          have hmem : (p : AlgebraicClosureCarrier) ^ m * x ∈ A.subringInProof_360 O E :=
            (A.subringIff_36 O).2 ⟨mul_mem (pow_mem (natCast_mem E p) m) hx, hm' m le_rfl⟩
          exact ⟨C ⟨_, hmem⟩, m, by simp [A.evalSubring]⟩
      | zero => exact ⟨0, 0, by simp [A.evalSubring]⟩
      | one => exact ⟨1, 0, by simp [A.evalSubring]⟩
      | add x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨C ((p : A.subringInProof_360 O E) ^ m₂) * g₁ + C ((p : A.subringInProof_360 O E) ^ m₁) * g₂, m₁ + m₂, ?_⟩
        simp only [A.evalSubring, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, eval₂_C, map_pow, map_natCast] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
      | neg x _ hx =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        refine ⟨-g₁, m₁, ?_⟩
        simp only [A.evalSubring, eval₂_neg] at h₁ ⊢
        rw [← h₁]; ring
      | mul x y _ _ hx hy =>
        obtain ⟨g₁, m₁, h₁⟩ := hx
        obtain ⟨g₂, m₂, h₂⟩ := hy
        refine ⟨g₁ * g₂, m₁ + m₂, ?_⟩
        simp only [A.evalSubring, eval₂_mul] at h₁ h₂ ⊢
        rw [← h₁, ← h₂]; ring
    have hvalImpl : ∀ w ∈ Subring.closure (insert a (E : Set AlgebraicClosureCarrier)), w ≠ 0 →
        ∃ k : ℤ, O.valuation w = O.valuation (p : AlgebraicClosureCarrier) ^ k := by
      intro w hw hw0
      obtain ⟨g, m, hg⟩ := hT w hw
      have hg0 : A.evalSubring O E a g ≠ 0 := by rw [← hg]; exact mul_ne_zero (pow_ne_zero _ hpQ) hw0
      obtain ⟨k, hk⟩ := A.valuationIdentity_197 O hp h hE haO _ hOptionEquivLeftEqBy hEvalSubringEqZero hHasFDerivAtEqDifferentiableAt g hg0
      refine ⟨(k : ℤ) - m, ?_⟩
      have h5 := congrArg O.valuation hg
      rw [O.valuation.map_mul, O.valuation.map_pow, hk] at h5
      rw [zpow_sub₀ hp0, zpow_natCast, zpow_natCast, ← h5, mul_div_cancel_left₀ _ (pow_ne_zero _ hp0)]
    have hFV : A.ValuationCondition_36 O p (Subfield.closure (insert a (E : Set AlgebraicClosureCarrier))) := by
      intro x hx hx0
      obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
      have hz0Impl : z ≠ 0 := by rintro rfl; exact hx0 (div_zero y)
      have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (zero_div z)
      obtain ⟨k₁, hk₁⟩ := hvalImpl y hy hy0
      obtain ⟨k₂, hk₂⟩ := hvalImpl z hz hz0Impl
      exact ⟨k₁ - k₂, by rw [map_div₀, hk₁, hk₂, zpow_sub₀ hp0]⟩
    have hle : E ≤ Subfield.closure (insert a (E : Set AlgebraicClosureCarrier)) :=
      fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem a hx)
    exact rEPred_3.2 hFV hle (Subfield.subset_closure (Set.mem_insert a _))

end
end ValuationHeightToolkit

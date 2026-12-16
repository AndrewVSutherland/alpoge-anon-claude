module

public import P.Framework.TensorValuations.DyadicCycleApproximation.CardGt

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ)
  (R : Fin J → (weierstrassCurveSubmodule → Q) → ℚ)

def zMemRange (c : Fin 3) (o : Option (Fin J)) : (weierstrassCurveSubmodule → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

def localResolutionDataNeZero (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : weierstrassCurveSubmodule → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, zMemRange L R (ω i) (ν i) fun l => z l i
    else 0

def piFinsetUniv_3 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : weierstrassCurveSubmodule → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem expIntegralEqSum (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) :
    expIntegral L k τ = ∑ ν, localResolutionDataNeZero L R τ ν := by
  funext z
  have hp (c w) : ∑ o, zMemRange L R c o w = L c w := by
    fin_cases c <;> simp [zMemRange, Fintype.sum_option, h]
  simp only [expIntegral, localResolutionDataNeZero, Finset.sum_apply, ← hp, Fintype.prod_sum]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

theorem powIdentity_139 (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    localResolutionDataNeZero (q • L) (q • R) τ ν = q ^ k • localResolutionDataNeZero L R τ ν := by
  funext z
  simp only [localResolutionDataNeZero, Pi.smul_apply, smul_eq_mul, mul_sum, mul_ite, mul_zero, ← Fin.prod_const,
    ← prod_mul_distrib]
  congr! with ω _ _ i
  cases ν i <;> by_cases hc : ω i = 0 <;> simp [zMemRange, hc]

theorem sumBound_50 (τ : Fin 3 → ℕ) :
    ∑ ν : Fin k → Option (Fin J), ∑ z, |(localResolutionDataNeZero L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(zMemRange L R c o z : ℝ)|) ^ k := by
  calc _ ≤ ∑ ν : Fin k → Option (Fin J), ∑ z : weierstrassCurveSubmodule → Fin k → Q, ∑ ω : Fin k → Fin 3,
        ∏ i, |(zMemRange L R (ω i) (ν i) (fun l => z l i) : ℝ)| := by
        gcongr with ν _ z _
        rw [localResolutionDataNeZero, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, Finset.abs_prod]
        · simpa using prod_nonneg fun i _ => abs_nonneg _
    _ = _ := by
        rw [← Fin.prod_const]
        simp only [Fintype.prod_sum]
        refine sum_congr rfl fun ν _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun ω _ => Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl

theorem elimIdentity_64 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : weierstrassCurveSubmodule → Fin k → Q) :
    localResolutionDataNeZero L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * piFinsetUniv_3 L τ ν fun l i => z l i := by
  simp only [localResolutionDataNeZero, piFinsetUniv_3, mul_sum, mul_ite, mul_zero]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hC : ∀ c, #{i | ω i = c} = τ c
  · by_cases hD : ∀ i, ω i = 0 ↔ ν i ≠ none
    · rw [if_pos hC, if_pos ⟨hC, hD⟩, ← prod_subtype {i | ν i = none} (by simp)
        fun i => L (ω i) fun l => z l i, prod_filter, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := hD i
      cases h : ν i <;> simp_all [zMemRange]
    · obtain ⟨i, hi⟩ := not_forall.1 hD
      rw [if_pos hC, if_neg fun h => hi (h.2 i)]
      refine prod_eq_zero (mem_univ i) ?_
      cases h : ν i <;> by_cases h0 : ω i = 0 <;> simp_all [zMemRange]
  · simp [hC]

theorem integralInProof_22 (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (piFinsetUniv_3 L τ ν) := by
  choose f hf using h
  exact fun z => ⟨_, by simp only [piFinsetUniv_3, hf]; norm_cast⟩

theorem valueEqZero_693 {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    localResolutionDataNeZero L R τ ν = 0 := by
  funext z
  rw [elimIdentity_64, Pi.zero_apply, piFinsetUniv_3]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun ω _ => if_neg ?_)
  rintro ⟨hC, hD⟩
  exact h (by rw [← hC 0]; congr 1; ext i; simp [hD i])

variable {u : ℕ} {p : Fin J → ℕ}

theorem powGt_48 (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, LogIdentityCondition loadInProof (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    LogIdentityCondition loadInProof (localResolutionDataNeZero L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by rw [hQ]; positivity)
  have h1 : LogIdentityCondition loadInProof (integralInProof fun i : Fin k => (ν i).elim 1 R) fun e =>
      ∏ i, 2 ^ ![(ν i).elim 0 p, (ν i).elim 0 p, (ν i).elim 0 (u - p ·),
        (ν i).elim 0 (u - p ·)] e := by
    refine LogIdentityCondition.integralInProof fun i => ?_
    cases ν i
    exacts [LogIdentityCondition.ackMembership.mono fun _ => Nat.one_le_two_pow, hR _]
  have h3 : MaxCondition (localResolutionDataNeZero L R τ ν) (tensorKroneckerProduct (integralInProof fun i : Fin k => (ν i).elim 1 R) (piFinsetUniv_3 L τ ν)) :=
    MaxCondition.sub' (fun _ x => (x, fun i => x i)) (elimIdentity_64 τ ν)
  refine LogIdentityCondition.mono (h3.trans (h1.kroneckerMapEqTrace (cardGt_13 (integralInProof_22 hL τ ν)))) fun e => le_of_eq ?_
  rw [prod_pow_eq_pow_sum, Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul,
    ← pow_add]
  fin_cases e <;> simp [ha, hb, mul_assoc]

theorem elimEqMin (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, LogIdentityCondition loadInProof (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (P : ℕ) :
    LogIdentityCondition loadInProof (∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = P then localResolutionDataNeZero L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
        2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  refine LogIdentityCondition.mono ((MaxCondition.mprInProof fun ν => ?_).trans (LogIdentityCondition.kroneckerMapEqTrace univCard_5 (MaxCondition.reflImpl (logIdentity loadInProof
    fun e => Fin (2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
      u * (k - τ 0) * ![1, 1, 2, 0] e)))))) fun e => le_of_eq ?_
  · split_ifs with hP
    · by_cases hτ : #{i | ν i ≠ none} = τ 0
      · have hk : P + ∑ i, (ν i).elim 0 (u - p ·) = u * τ 0 := by
          rw [← hP, ← hτ, ← sum_add_distrib, card_filter, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          cases ν i with
          | none => simp
          | some j => simpa using Nat.add_sub_of_le (hp j)
        have := card_filter_add_card_filter_not (s := univ) (ν · = none)
        have h2 : #{i | ¬ν i = none} = τ 0 := hτ
        simp only [card_univ, Fintype.card_fin] at this
        exact LogIdentityCondition.mono (powGt_48 (b := u * τ 0 - P) (n := k - τ 0) hQ hL hR τ ν hP (by omega)
          (by omega)) fun e => le_of_eq (by rw [min_eq_left (by omega)])
      · rw [valueEqZero_693 hτ]; exact LogIdentityCondition.aevalIff
    · exact LogIdentityCondition.aevalIff
  · simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

theorem infinitePlaceLeC {m : ℕ} (hJImpl : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e *
      2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have hJ1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by norm_cast; omega)
  have hab : (min P (u * m) : ℝ) + ((u * m - P : ℕ) : ℝ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  simp only [Fin.sum_univ_four]
  norm_num [Real.log_mul, Real.log_pow, Nat.cast_sub hm, (by positivity : ((J : ℝ) + 1) ^ k ≠ 0)]
  nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤ 3 * k), hab,
    Real.log_nonneg one_le_two]

end GridTensorNetworks

end ArithmeticProofFramework

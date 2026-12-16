module
public import P.SerreUniformityBounds.TorsionPointValuations.LiftCondition2
public import P.ThetaNullHeights.SymmetricForms.RangeDistinct

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module WeierstrassCurve Height Finset
open scoped Classical

variable {L : Type} [Field L]

private noncomputable def comapSubmodule_5 (W : WeierstrassCurve L) (T : W.toAffine.Point) (k : ℕ) : L :=
  (k • T).xRep 0 + W.b₂ / 12

private lemma mulIdentity_1106 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (weierstrassCurve_4 W p T).b₄ = W.b₄ - 5 * icoXRep_2 W p T := by
  simp only [weierstrassCurve_4, WeierstrassCurve.b₄]
  ring

private lemma mulIdentity_1547 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (weierstrassCurve_4 W p T).b₆ =
      W.b₆ - 2 * W.b₂ * icoXRep_2 W p T - 14 * icoXRep_3 W p T := by
  simp only [weierstrassCurve_4, WeierstrassCurve.b₆, WeierstrassCurve.b₂]
  ring

private lemma weierstrassCurveEq (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point) :
    (weierstrassCurve_4 W p T).b₂ = W.b₂ := by
  simp only [weierstrassCurve_4, WeierstrassCurve.b₂]

private lemma addIdentity_1028 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (weierstrassCurve_4 W p T).c₄ = W.c₄ + 120 * icoXRep_2 W p T := by
  simp only [WeierstrassCurve.c₄, weierstrassCurveEq, mulIdentity_1106]
  ring

private lemma icoIdentity_5 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (weierstrassCurve_4 W p T).c₄ =
      W.c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * comapSubmodule_5 W T k ^ 2 - W.c₄ / 24) := by
  rw [addIdentity_1028, icoXRep_2]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  simp only [comapSubmodule_5, WeierstrassCurve.c₄]
  ring

private lemma icoIdentity_26 [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) :
    (weierstrassCurve_4 W p T).c₆ = W.c₆ + ∑ k ∈ Ico 1 p,
      (30240 * comapSubmodule_5 W T k ^ 3 - 378 * W.c₄ * comapSubmodule_5 W T k - 14 * W.c₆) := by
  have h : (weierstrassCurve_4 W p T).c₆ =
      W.c₆ + ((252 * W.b₂) * icoXRep_2 W p T + 3024 * icoXRep_3 W p T) := by
    simp only [WeierstrassCurve.c₆, WeierstrassCurve.c₆, weierstrassCurveEq, mulIdentity_1106,
      mulIdentity_1547]
    ring
  rw [h, icoXRep_2, icoXRep_3, mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  simp only [comapSubmodule_5, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
  ring

private lemma icoXRepEqPow [CharZero L] (W : WeierstrassCurve L) (p : ℕ)
    (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0)
    (hp : 1 ≤ p) (hD : (weierstrassCurve_4 W p T).Δ *
      (∏ k ∈ Ico 1 p, twoCubic W ((k • T).xRep 0)) ^ 2 = W.Δ ^ p) :
    icoXRep W p T = (weierstrassCurve_4 W p T).c₄ ^ 3 / (weierstrassCurve_4 W p T).Δ := by
  have hValueNeZero_15 : (weierstrassCurve_4 W p T).Δ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hD
    exact pow_ne_zero p hΔ hD.symm
  have hq : icoXRep W p T = (W.c₄ + 120 * icoXRep_2 W p T) ^ 3 * icoTwoCubic W p T / W.Δ :=
    rfl
  have hpowImpl : W.Δ ^ (p - 1) * W.Δ = W.Δ ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel hp]
  have hΨ : ∏ k ∈ Ico 1 p, twoCubic W ((k • T).xRep 0) ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero, mul_zero] at hD
    exact pow_ne_zero p hΔ hD.symm
  rw [hq, addIdentity_1028, icoTwoCubic, mul_div_assoc, div_div, hpowImpl, ← hD]
  field_simp

private lemma subLeAdd_15 (v : AbsoluteValue L ℝ) (a b : L) : v (a - b) ≤ v a + v b := by
  rw [sub_eq_add_neg]
  exact (v.add_le _ _).trans (by rw [v.map_neg])

private lemma subLeMax_22 [NumberField L] (v : FinitePlace L) (a b : L) :
    v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg]
  have h : v (-b) = v b := v.1.map_neg b
  exact (v.add_le _ _).trans (by rw [h])

private lemma oneBound_13 [NumberField L] (v : FinitePlace L) (n : ℕ) :
    v (n : L) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma sumLeM [NumberField L] (v : FinitePlace L) (s : Finset ℕ) (f : ℕ → L)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ k ∈ s, v (f k) ≤ B) : v (∑ k ∈ s, f k) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (v.add_le _ _).trans (max_le (h a (mem_insert_self a s))
      (ih fun k hk => h k (mem_insert_of_mem hk)))

private lemma icoBound_3 [NumberField L] (v : FinitePlace L) (p : ℕ) (ξ : ℕ → L) (c₄ c₆ : L)
    {σ : ℝ} (hσ : 0 ≤ σ) (hξ : ∀ k ∈ Ico 1 p, v (36 * (p : L) ^ 2) * v (ξ k) ≤ σ)
    (h₄ : v c₄ ≤ σ ^ 2) (h₆ : v c₆ ≤ σ ^ 3) :
    v ((36 * (p : L) ^ 2) ^ 2 * (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24))) ≤ σ ^ 2 ∧
    v ((36 * (p : L) ^ 2) ^ 3 * (c₆ + ∑ k ∈ Ico 1 p,
      (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆))) ≤ σ ^ 3 := by
  set P : L := 36 * (p : L) ^ 2 with hP
  have hP1 : v P ≤ 1 := by
    have : P = ((36 * p ^ 2 : ℕ) : L) := by rw [hP]; push_cast; ring
    rw [this]; exact oneBound_13 v _
  have hn : ∀ n : ℕ, v (n : L) ≤ 1 := oneBound_13 v
  have hz : ∀ k ∈ Ico 1 p, v (P * ξ k) ≤ σ := fun k hk => by rw [map_mul]; exact hξ k hk
  have mvPolynomialInProof_37 : 0 ≤ v P := by positivity
  constructor
  · have e : P ^ 2 * (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) =
        P ^ 2 * c₄ + ∑ k ∈ Ico 1 p, ((720 : ℕ) * (P * ξ k) ^ 2 - ((5 : ℕ) * P ^ 2) * c₄) := by
      rw [mul_add, mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [e]
    refine (v.add_le _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc v P ^ 2 * v c₄ ≤ 1 * σ ^ 2 := by gcongr; exact pow_le_one₀ mvPolynomialInProof_37 hP1
        _ = σ ^ 2 := one_mul _
    · refine sumLeM v _ _ (by positivity) fun k hk => ?_
      refine (subLeMax_22 v _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]
        calc v ((720 : ℕ) : L) * v (P * ξ k) ^ 2 ≤ 1 * σ ^ 2 := by
              gcongr
              · exact hn _
              · exact hz k hk
          _ = σ ^ 2 := one_mul _
      · rw [map_mul, map_mul, map_pow]
        calc v ((5 : ℕ) : L) * v P ^ 2 * v c₄ ≤ 1 * 1 * σ ^ 2 := by
              gcongr
              · exact hn _
              · exact pow_le_one₀ mvPolynomialInProof_37 hP1
          _ = σ ^ 2 := by ring
  · have e : P ^ 3 * (c₆ + ∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) =
        P ^ 3 * c₆ + ∑ k ∈ Ico 1 p, ((30240 : ℕ) * (P * ξ k) ^ 3 -
          (378 : ℕ) * P ^ 2 * c₄ * (P * ξ k) - (14 : ℕ) * P ^ 3 * c₆) := by
      rw [mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [e]
    have hEqInProof_48 : 0 ≤ σ ^ 3 := by positivity
    refine (v.add_le _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc v P ^ 3 * v c₆ ≤ 1 * σ ^ 3 := by gcongr; exact pow_le_one₀ mvPolynomialInProof_37 hP1
        _ = σ ^ 3 := one_mul _
    · refine sumLeM v _ _ hEqInProof_48 fun k hk => ?_
      refine (subLeMax_22 v _ _).trans
        (max_le ((subLeMax_22 v _ _).trans (max_le ?_ ?_)) ?_)
      · rw [map_mul, map_pow]
        calc v ((30240 : ℕ) : L) * v (P * ξ k) ^ 3 ≤ 1 * σ ^ 3 := by
              gcongr
              · exact hn _
              · exact hz k hk
          _ = σ ^ 3 := one_mul _
      · rw [map_mul, map_mul, map_mul, map_pow]
        calc v ((378 : ℕ) : L) * v P ^ 2 * v c₄ * v (P * ξ k) ≤ 1 * 1 * σ ^ 2 * σ := by
              gcongr
              · exact hn _
              · exact pow_le_one₀ mvPolynomialInProof_37 hP1
              · exact hz k hk
          _ = σ ^ 3 := by ring
      · rw [map_mul, map_mul, map_pow]
        calc v ((14 : ℕ) : L) * v P ^ 3 * v c₆ ≤ 1 * 1 * σ ^ 3 := by
              gcongr
              · exact hn _
              · exact pow_le_one₀ mvPolynomialInProof_37 hP1
          _ = σ ^ 3 := by ring

private lemma icoBound_4 (v : InfinitePlace L) (p : ℕ) (ξ : ℕ → L) (c₄ c₆ : L) {M : ℝ}
    (hM : 0 ≤ M) (hξ : ∀ k ∈ Ico 1 p, v (ξ k) ≤ M) (h₄ : v c₄ ≤ M ^ 2) (h₆ : v c₆ ≤ M ^ 3) :
    v (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) ≤ (1 + 841 * p) * M ^ 2 ∧
    v (c₆ + ∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) ≤
      (1 + 30632 * p) * M ^ 3 := by
  have hn : ∀ n : ℕ, v (n : L) = n := InfinitePlace.map_natCast v
  have hcard : ((Ico 1 p).card : ℝ) ≤ p := by
    rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le p 1
  have hv0Impl : ∀ x : L, 0 ≤ v x := fun x => by positivity
  constructor
  · have htermImpl : ∀ k ∈ Ico 1 p, v (6 * ξ k ^ 2 - c₄ / 24) ≤ 7 * M ^ 2 := fun k hk => by
      refine (subLeAdd_15 v.1 _ _).trans ?_
      have e6 : v (6 : L) = 6 := by exact_mod_cast hn 6
      have hPowEqPowAdd_3 : v (24 : L) = 24 := by exact_mod_cast hn 24
      have : v (6 * ξ k ^ 2) = 6 * v (ξ k) ^ 2 := by rw [map_mul, map_pow, e6]
      have h2 : v (c₄ / 24) = v c₄ / 24 := by rw [map_div₀, hPowEqPowAdd_3]
      change v (6 * ξ k ^ 2) + v (c₄ / 24) ≤ _
      rw [this, h2]
      have := hξ k hk
      have : v (ξ k) ^ 2 ≤ M ^ 2 := by gcongr
      nlinarith
    have hsum : v (∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) ≤ p * (7 * M ^ 2) := by
      refine (v.1.sum_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ _ htermImpl).trans ?_
      rw [nsmul_eq_mul]
      gcongr
    have hCrossProduct_2 : v (120 : L) = 120 := by exact_mod_cast hn 120
    calc v (c₄ + 120 * ∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24))
        ≤ v c₄ + v (120 : L) * v (∑ k ∈ Ico 1 p, (6 * ξ k ^ 2 - c₄ / 24)) := by
          rw [← map_mul]; exact v.1.add_le _ _
      _ ≤ M ^ 2 + 120 * (p * (7 * M ^ 2)) := by rw [hCrossProduct_2]; gcongr
      _ = (1 + 840 * p) * M ^ 2 := by ring
      _ ≤ (1 + 841 * p) * M ^ 2 := by gcongr; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · have htermImpl : ∀ k ∈ Ico 1 p, v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆) ≤ 30632 * M ^ 3 :=
      fun k hk => by
      have e1 : v (30240 : L) = 30240 := by exact_mod_cast hn 30240
      have e2 : v (378 : L) = 378 := by exact_mod_cast hn 378
      have e3Impl : v (14 : L) = 14 := by exact_mod_cast hn 14
      have h1 : v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆) ≤
          v (30240 * ξ k ^ 3) + v (378 * c₄ * ξ k) + v (14 * c₆) := by
        refine (subLeAdd_15 v.1 _ _).trans ?_
        change v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k) + v (14 * c₆) ≤ _
        have := subLeAdd_15 v.1 (30240 * ξ k ^ 3) (378 * c₄ * ξ k)
        change v (30240 * ξ k ^ 3 - 378 * c₄ * ξ k) ≤ v (30240 * ξ k ^ 3) + v (378 * c₄ * ξ k)
          at this
        linarith
      refine h1.trans ?_
      rw [map_mul, map_pow, map_mul, map_mul, map_mul, e1, e2, e3Impl]
      have hx := hξ k hk
      have hx0 := hv0Impl (ξ k)
      have hc0 := hv0Impl c₄
      have : v (ξ k) ^ 3 ≤ M ^ 3 := by gcongr
      have : v c₄ * v (ξ k) ≤ M ^ 2 * M := by gcongr
      nlinarith
    have hsum : v (∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) ≤
        p * (30632 * M ^ 3) := by
      refine (v.1.sum_le _ _).trans ?_
      refine (sum_le_card_nsmul _ _ _ htermImpl).trans ?_
      rw [nsmul_eq_mul]
      gcongr
    calc v (c₆ + ∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆))
        ≤ v c₆ + v (∑ k ∈ Ico 1 p, (30240 * ξ k ^ 3 - 378 * c₄ * ξ k - 14 * c₆)) :=
          v.1.add_le _ _
      _ ≤ M ^ 3 + p * (30632 * M ^ 3) := by gcongr
      _ = (1 + 30632 * p) * M ^ 3 := by ring

private lemma mulHeightLeFinrank_5 [NumberField L] {y x : Fin 2 → L} (hx : x ≠ 0) {D : ℝ}
    (hD : 1 ≤ D) (hExpBound_8 : ∀ v : InfinitePlace L, ∀ i, v (y i) ≤ D * ⨆ k, v (x k))
    (hnon : ∀ v : FinitePlace L, ∀ i, v (y i) ≤ ⨆ k, v (x k)) :
    mulHeight y ≤ D ^ finrank ℚ L * mulHeight x := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD) (one_le_mulHeight x)
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have isIntegralInProof_185 : ∀ (v : InfinitePlace L) (z : Fin 2 → L), 0 ≤ ⨆ k, v (z k) :=
    fun v z => Real.iSup_nonneg fun k => v.1.nonneg _
  have hSfLeMul : ∀ (v : FinitePlace L) (z : Fin 2 → L), 0 ≤ ⨆ k, v (z k) :=
    fun v z => Real.iSup_nonneg fun k => v.1.nonneg _
  rw [NumberField.mulHeight_eq hy, NumberField.mulHeight_eq hx, ← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun v => hSfLeMul v y)
    (mul_nonneg (pow_nonneg hD0 _) (prod_nonneg fun v _ => pow_nonneg (isIntegralInProof_185 v x) _))
  · rw [← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (isIntegralInProof_185 v y) _) fun v _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (isIntegralInProof_185 v y) (Real.iSup_le (hExpBound_8 v) (mul_nonneg hD0 (isIntegralInProof_185 v x))) _
  · exact finprod_le_finprod₀ (Arithmetic.MatrixConditionSubmonoidSingleData.nonarchAbsValInProof_3 hy)
      (fun v => hSfLeMul v y) (Arithmetic.MatrixConditionSubmonoidSingleData.nonarchAbsValInProof_3 hx)
      fun v => Real.iSup_le (hnon v) (hSfLeMul v x)

private lemma maxBound_106 (v : AbsoluteValue L ℝ) (a b : L) :
    max (v a) (v b) ≤ ⨆ k, v (![a, b] k) :=
  max_le (Finite.le_ciSup_of_le 0 (by simp)) (Finite.le_ciSup_of_le 1 (by simp))

private lemma smallBound {a b S σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 ≤ σ) (h6Impl : σ ^ 6 = S)
    (hS : max (a ^ 3) (b ^ 2) = S) : a ≤ σ ^ 2 ∧ b ≤ σ ^ 3 := by
  constructor
  · refine (pow_le_pow_iff_left₀ ha (by positivity) (by norm_num : (3 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul, h6Impl, ← hS]
    exact le_max_left _ _
  · refine (pow_le_pow_iff_left₀ hb (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul, h6Impl, ← hS]
    exact le_max_right _ _

private lemma powEqS_4 {S : ℝ} (hS : 0 ≤ S) : ∃ σ : ℝ, 0 ≤ σ ∧ σ ^ 6 = S :=
  ⟨S ^ ((6 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg hS _, Real.rpow_inv_natCast_pow hS (by norm_num)⟩

private lemma powLeMax_26 [NumberField L] (haveILimUnder : NumberFieldWeierstrassCurveCondition_63)
    (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (h5 : 5 ≤ p) (hT : addOrderOf T = p) (v : InfinitePlace L) :
    v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).c₄ ^ 3) ≤
        1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2) ∧
      v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).Δ) ≤
        1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * max (v W.c₄ ^ 3) (v W.c₆ ^ 2) := by
  have hMulHeight_5 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  obtain ⟨S, hS⟩ : ∃ S, max (v W.c₄ ^ 3) (v W.c₆ ^ 2) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ le_max_of_le_left (pow_nonneg (v.1.nonneg _) _)
  obtain ⟨σ, algebraMapInProof_146, hMulHeight_9⟩ := powEqS_4 hS0
  obtain ⟨h4, h6Impl⟩ := smallBound (v.1.nonneg W.c₄) (v.1.nonneg W.c₆) algebraMapInProof_146 hMulHeight_9 hS
  obtain ⟨M, hM⟩ : ∃ M, M = (p : ℝ) ^ 2 * σ := ⟨_, rfl⟩
  have hM0Impl : 0 ≤ M := by rw [hM]; positivity
  have hCardIdentity_13 : M ^ 6 = (p : ℝ) ^ 12 * S := by rw [hM, ← hMulHeight_9]; ring
  have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hMulHeight_5
  have hCardIdentity_15 : σ ≤ M := by rw [hM]; nlinarith
  have hξ : ∀ k ∈ Ico 1 p, v (comapSubmodule_5 W T k) ≤ M := fun k hk => by
    have h := haveILimUnder L W p T hΔ hp h5 hT k hk v
    refine (pow_le_pow_iff_left₀ (v.1.nonneg _) hM0Impl (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hCardIdentity_13, ← hS]
    exact h
  have hAckIdentity : v W.c₄ ≤ M ^ 2 := h4.trans (by gcongr)
  have hPowEqGcongr_4 : v W.c₆ ≤ M ^ 3 := h6Impl.trans (by gcongr)
  obtain ⟨b4Impl, phiInProof⟩ := icoBound_4 v p (comapSubmodule_5 W T) W.c₄ W.c₆ hM0Impl hξ hAckIdentity hPowEqGcongr_4
  rw [← icoIdentity_5] at b4Impl
  rw [← icoIdentity_26] at phiInProof
  have mvPolynomialInProof_37 : v (36 * (p : L) ^ 2) = 36 * (p : ℝ) ^ 2 := by
    rw [show (36 * (p : L) ^ 2) = ((36 * p ^ 2 : ℕ) : L) by push_cast; ring,
      InfinitePlace.map_natCast]
    push_cast; ring
  have h1728 : v (1728 : L) = 1728 := by exact_mod_cast InfinitePlace.map_natCast v 1728
  have hBaseChangeEqAlgebraMap_2 : v (weierstrassCurve_4 W p T).c₄ ^ 3 ≤ 842 ^ 3 * (p : ℝ) ^ 15 * S := by
    calc v (weierstrassCurve_4 W p T).c₄ ^ 3 ≤ ((842 * p) * M ^ 2) ^ 3 := by
          gcongr
          exact b4Impl.trans (by gcongr; linarith)
      _ = 842 ^ 3 * (p : ℝ) ^ 3 * M ^ 6 := by ring
      _ = 842 ^ 3 * (p : ℝ) ^ 15 * S := by rw [hCardIdentity_13]; ring
  have hBaseChangeEqAlgebraMap_3 : v (weierstrassCurve_4 W p T).c₆ ^ 2 ≤ 30633 ^ 2 * (p : ℝ) ^ 15 * S := by
    calc v (weierstrassCurve_4 W p T).c₆ ^ 2 ≤ ((30633 * p) * M ^ 3) ^ 2 := by
          gcongr
          exact phiInProof.trans (by gcongr; linarith)
      _ = 30633 ^ 2 * (p : ℝ) ^ 2 * M ^ 6 := by ring
      _ = 30633 ^ 2 * (p : ℝ) ^ 14 * S := by rw [hCardIdentity_13]; ring
      _ ≤ 30633 ^ 2 * (p : ℝ) ^ 15 * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hMulHeight_5 (by norm_num : 14 ≤ 15)) (by norm_num)) hS0
  have hpS : (0 : ℝ) ≤ (p : ℝ) ^ 27 * S := mul_nonneg (pow_nonneg (Nat.cast_nonneg p) 27) hS0
  rw [hS]
  constructor
  · rw [map_mul, map_mul, map_pow, map_pow, mvPolynomialInProof_37, h1728]
    calc 1728 * (36 * (p : ℝ) ^ 2) ^ 6 * v (weierstrassCurve_4 W p T).c₄ ^ 3
        ≤ 1728 * (36 * (p : ℝ) ^ 2) ^ 6 * (842 ^ 3 * (p : ℝ) ^ 15 * S) := by gcongr
      _ = 1728 * 36 ^ 6 * 842 ^ 3 * ((p : ℝ) ^ 27 * S) := by ring
      _ ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * S := by nlinarith
  · have e : 1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).Δ =
        (36 * (p : L) ^ 2) ^ 6 * ((weierstrassCurve_4 W p T).c₄ ^ 3 - (weierstrassCurve_4 W p T).c₆ ^ 2) := by
      rw [← (weierstrassCurve_4 W p T).c_relation]; ring
    have hsub := subLeAdd_15 v.1 ((weierstrassCurve_4 W p T).c₄ ^ 3) ((weierstrassCurve_4 W p T).c₆ ^ 2)
    rw [map_pow, map_pow] at hsub
    rw [e, map_mul, map_pow, mvPolynomialInProof_37]
    calc (36 * (p : ℝ) ^ 2) ^ 6 * v ((weierstrassCurve_4 W p T).c₄ ^ 3 - (weierstrassCurve_4 W p T).c₆ ^ 2)
        ≤ (36 * (p : ℝ) ^ 2) ^ 6 * (842 ^ 3 * (p : ℝ) ^ 15 * S +
            30633 ^ 2 * (p : ℝ) ^ 15 * S) := by
          gcongr
          exact hsub.trans (add_le_add hBaseChangeEqAlgebraMap_2 hBaseChangeEqAlgebraMap_3)
      _ = 36 ^ 6 * (842 ^ 3 + 30633 ^ 2) * ((p : ℝ) ^ 27 * S) := by ring
      _ ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * S := by nlinarith

private lemma powLeMax_46 [NumberField L] (onePointData : NumberFieldWeierstrassCurveCondition_72)
    (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point) (hΔ : W.Δ ≠ 0) (hp : p.Prime)
    (h5 : 5 ≤ p) (hT : addOrderOf T = p) (v : FinitePlace L) :
    v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).c₄ ^ 3) ≤
        max (v W.c₄ ^ 3) (v W.c₆ ^ 2) ∧
      v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).Δ) ≤
        max (v W.c₄ ^ 3) (v W.c₆ ^ 2) := by
  obtain ⟨S, hS⟩ : ∃ S, max (v W.c₄ ^ 3) (v W.c₆ ^ 2) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ le_max_of_le_left (pow_nonneg (v.1.nonneg _) _)
  obtain ⟨σ, algebraMapInProof_146, hMulHeight_9⟩ := powEqS_4 hS0
  obtain ⟨h4, h6Impl⟩ := smallBound (v.1.nonneg W.c₄) (v.1.nonneg W.c₆) algebraMapInProof_146 hMulHeight_9 hS
  have hξ : ∀ k ∈ Ico 1 p, v (36 * (p : L) ^ 2) * v (comapSubmodule_5 W T k) ≤ σ := fun k hk => by
    have h := onePointData L W p T hΔ hp h5 hT k hk v
    refine (pow_le_pow_iff_left₀ (by positivity) algebraMapInProof_146 (by norm_num : (6 : ℕ) ≠ 0)).mp ?_
    rw [hMulHeight_9, ← hS]
    exact h
  obtain ⟨b4Impl, phiInProof⟩ := icoBound_3 v p (comapSubmodule_5 W T) W.c₄ W.c₆ algebraMapInProof_146 hξ h4 h6Impl
  rw [← icoIdentity_5] at b4Impl
  rw [← icoIdentity_26] at phiInProof
  set P : L := 36 * (p : L) ^ 2 with hP
  rw [hS]
  constructor
  · have e : 1728 * P ^ 6 * (weierstrassCurve_4 W p T).c₄ ^ 3 =
        ((1728 : ℕ) : L) * (P ^ 2 * (weierstrassCurve_4 W p T).c₄) ^ 3 := by push_cast; ring
    rw [e, map_mul, map_pow]
    calc v ((1728 : ℕ) : L) * v (P ^ 2 * (weierstrassCurve_4 W p T).c₄) ^ 3 ≤ 1 * (σ ^ 2) ^ 3 := by
          gcongr
          exact oneBound_13 v _
      _ = S := by rw [← hMulHeight_9]; ring
  · have e : 1728 * P ^ 6 * (weierstrassCurve_4 W p T).Δ =
        (P ^ 2 * (weierstrassCurve_4 W p T).c₄) ^ 3 - (P ^ 3 * (weierstrassCurve_4 W p T).c₆) ^ 2 := by
      rw [mul_assoc, mul_comm (P ^ 6), ← mul_assoc, (weierstrassCurve_4 W p T).c_relation]; ring
    rw [e]
    refine (subLeMax_22 v _ _).trans (max_le ?_ ?_)
    · rw [map_pow]
      calc v (P ^ 2 * (weierstrassCurve_4 W p T).c₄) ^ 3 ≤ (σ ^ 2) ^ 3 := by gcongr
        _ = S := by rw [← hMulHeight_9]; ring
    · rw [map_pow]
      calc v (P ^ 3 * (weierstrassCurve_4 W p T).c₆) ^ 2 ≤ (σ ^ 3) ^ 2 := by gcongr
        _ = S := by rw [← hMulHeight_9]; ring

private lemma mulHeightLeFinrank_8 [NumberField L] (W : WeierstrassCurve L) (hΔ : W.Δ ≠ 0) :
    mulHeight ![W.c₄ ^ 3, W.c₆ ^ 2] ≤ 1729 ^ finrank ℚ L * mulHeight₁ (jInv W) := by
  have hrel : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have hxj : ![W.c₄ ^ 3, W.c₆ ^ 2] = W.Δ • ![jInv W, jInv W - 1728] := by
    ext i
    fin_cases i
    · simp [jInv]; field_simp
    · simp [jInv]; field_simp; linear_combination hrel
  rw [hxj, mulHeight_smul_eq_mulHeight _ hΔ, mulHeight₁_eq_mulHeight]
  refine mulHeightLeFinrank_5 (by simp) (by norm_num) ?_ ?_
  · intro v i
    have hs := maxBound_106 v.1 (jInv W) 1
    rw [map_one] at hs
    have hsj : v (jInv W) ≤ ⨆ k, v (![jInv W, 1] k) := (le_max_left _ _).trans hs
    have hs1 : 1 ≤ ⨆ k, v (![jInv W, 1] k) := (le_max_right _ _).trans hs
    have hj0 : 0 ≤ v (jInv W) := v.1.nonneg _
    fin_cases i
    · change v (jInv W) ≤ 1729 * ⨆ k, v (![jInv W, 1] k)
      linarith
    · change v (jInv W - 1728) ≤ 1729 * ⨆ k, v (![jInv W, 1] k)
      have h1728 : v (1728 : L) = 1728 := by exact_mod_cast InfinitePlace.map_natCast v 1728
      have h := subLeAdd_15 v.1 (jInv W) 1728
      change v (jInv W - 1728) ≤ v (jInv W) + v (1728 : L) at h
      rw [h1728] at h
      linarith
  · intro v i
    have hs := maxBound_106 v.1 (jInv W) 1
    rw [map_one] at hs
    have hsj : v (jInv W) ≤ ⨆ k, v (![jInv W, 1] k) := (le_max_left _ _).trans hs
    have hs1 : 1 ≤ ⨆ k, v (![jInv W, 1] k) := (le_max_right _ _).trans hs
    fin_cases i
    · exact hsj
    · change v (jInv W - 1728) ≤ ⨆ k, v (![jInv W, 1] k)
      refine (subLeMax_22 v _ _).trans (max_le hsj ?_)
      have h : v ((1728 : ℕ) : L) ≤ 1 := oneBound_13 v _
      push_cast at h
      exact h.trans hs1

private lemma logLePow_2 : (1728 * 1729 * 36 ^ 6 * 10 ^ 9 : ℝ) ≤ 5 ^ 73 := by norm_num

private lemma logBound_526 {p : ℕ} (h5 : 5 ≤ p) :
    Real.log (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) ≤ 100 * Real.log p := by
  have hValueEqZero_17 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  rw [show (100 : ℝ) * Real.log p = Real.log ((p : ℝ) ^ 100) by rw [Real.log_pow]; norm_num]
  refine Real.log_le_log (by positivity) ?_
  have hLamIdentity_6 : (5 : ℝ) ^ 73 ≤ (p : ℝ) ^ 73 := pow_le_pow_left₀ (by norm_num) hValueEqZero_17 _
  have : (0 : ℝ) < (p : ℝ) ^ 27 := by positivity
  calc 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729
      = (1728 * 1729 * 36 ^ 6 * 10 ^ 9) * (p : ℝ) ^ 27 := by ring
    _ ≤ (p : ℝ) ^ 73 * (p : ℝ) ^ 27 := by gcongr; exact logLePow_2.trans hLamIdentity_6
    _ = (p : ℝ) ^ 100 := by ring

public theorem liftCondition_166 : LiftCondition_80 := by
  intro conjInProof_4 haveILimUnder onePointData L _ _ W p T hΔ hp h5 hT
  have hD := conjInProof_4 L W p T hΔ hp h5 hT
  have hJImpl := icoXRepEqPow W p T hΔ (by omega) hD
  have hc0 : (1728 * (36 * (p : L) ^ 2) ^ 6 : L) ≠ 0 := by
    have : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ this)))
  have hx0 : ![W.c₄ ^ 3, W.c₆ ^ 2] ≠ 0 := by
    intro h
    have h0 : W.c₄ ^ 3 = 0 := by simpa using congrFun h 0
    have h1 : W.c₆ ^ 2 = 0 := by simpa using congrFun h 1
    apply hΔ
    have : (1728 : L) * W.Δ = 0 := by rw [W.c_relation, h0, h1, sub_zero]
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hD1 : (1 : ℝ) ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 := by
    have : (1 : ℝ) ≤ (p : ℝ) ^ 27 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    nlinarith
  have key : mulHeight ((1728 * (36 * (p : L) ^ 2) ^ 6 : L) •
      ![(weierstrassCurve_4 W p T).c₄ ^ 3, (weierstrassCurve_4 W p T).Δ]) ≤
      (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27) ^ finrank ℚ L * mulHeight ![W.c₄ ^ 3, W.c₆ ^ 2] := by
    refine mulHeightLeFinrank_5 hx0 hD1 (fun v i => ?_) (fun v i => ?_)
    · obtain ⟨b1Impl, b2Impl⟩ := powLeMax_26 haveILimUnder W p T hΔ hp h5 hT v
      have hs := maxBound_106 v.1 (W.c₄ ^ 3) (W.c₆ ^ 2)
      rw [map_pow, map_pow] at hs
      have hD0 : (0 : ℝ) ≤ 1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 := by positivity
      fin_cases i
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).c₄ ^ 3) ≤ _
        exact b1Impl.trans (mul_le_mul_of_nonneg_left hs hD0)
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).Δ) ≤ _
        exact b2Impl.trans (mul_le_mul_of_nonneg_left hs hD0)
    · obtain ⟨b1Impl, b2Impl⟩ := powLeMax_46 onePointData W p T hΔ hp h5 hT v
      have hs := maxBound_106 v.1 (W.c₄ ^ 3) (W.c₆ ^ 2)
      rw [map_pow, map_pow] at hs
      fin_cases i
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).c₄ ^ 3) ≤ _
        exact b1Impl.trans hs
      · change v (1728 * (36 * (p : L) ^ 2) ^ 6 * (weierstrassCurve_4 W p T).Δ) ≤ _
        exact b2Impl.trans hs
  have hd : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hmul : mulHeight₁ (icoXRep W p T) ≤
      (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) ^ finrank ℚ L * mulHeight₁ (jInv W) := by
    have e1 : mulHeight₁ (icoXRep W p T) = mulHeight ((1728 * (36 * (p : L) ^ 2) ^ 6 : L) •
        ![(weierstrassCurve_4 W p T).c₄ ^ 3, (weierstrassCurve_4 W p T).Δ]) := by
      rw [hJImpl, mulHeight₁_div_eq_mulHeight, mulHeight_smul_eq_mulHeight _ hc0]
    rw [e1]
    calc _ ≤ _ := key
      _ ≤ (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27) ^ finrank ℚ L *
            (1729 ^ finrank ℚ L * mulHeight₁ (jInv W)) := by
          gcongr
          exact mulHeightLeFinrank_8 W hΔ
      _ = _ := by rw [mul_pow (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27) 1729]; ring
  have differentiableOnEqExp : logHeight₁ (icoXRep W p T) ≤
      finrank ℚ L * Real.log (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) +
        logHeight₁ (jInv W) := by
    have hpos : 0 < (1728 * 36 ^ 6 * 10 ^ 9 * (p : ℝ) ^ 27 * 1729) ^ finrank ℚ L := by positivity
    rw [logHeight₁, logHeight₁, ← Real.log_pow, ← Real.log_mul hpos.ne' (mulHeight₁_pos _).ne']
    exact Real.log_le_log (mulHeight₁_pos _) hmul
  have hconst := logBound_526 h5
  unfold ht
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

end Corollaries

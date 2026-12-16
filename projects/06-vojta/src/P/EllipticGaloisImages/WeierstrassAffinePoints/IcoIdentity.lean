module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Subgroup

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma twoCubicEqPow_3 (hW : ValuationWithZeroMultiplicativeData val W) (x : K) :
    twoCubic W x = 4 * (x ^ 3 + W.a₄ * x + W.a₆) := by
  simp only [twoCubic, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, hW.a₁_eq,
    hW.a₂_eq, hW.a₃_eq]
  ring

private lemma oneIdentity_467 (hW : ValuationWithZeroMultiplicativeData val W) : val (4 : K) = 1 := by
  have h : (4 : K) = 2 * 2 := by norm_num
  rw [h, map_mul, hW.dEqFinsupp, one_mul]

private lemma twoCubicLeOne (hW : ValuationWithZeroMultiplicativeData val W) {x : K} (hx : val x ≤ 1) :
    val (twoCubic W x) ≤ 1 := by
  rw [twoCubicEqPow_3 hW, map_mul, oneIdentity_467 hW, one_mul]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
    hW.hOneBound_9)
  · rw [map_pow]
    exact pow_le_one' hx 3
  · rw [map_mul]
    exact mul_le_one' hW.hOneBound_10 hx

private lemma twoCubicEqPow_8 (hW : ValuationWithZeroMultiplicativeData val W) {x : K} (hx : 1 < val x) :
    val (twoCubic W x) = val x ^ 3 := by
  rw [twoCubicEqPow_3 hW, map_mul, oneIdentity_467 hW, one_mul, add_assoc]
  have hlowImpl : val (W.a₄ * x + W.a₆) < val (x ^ 3) := by
    have h1 : val (W.a₄ * x + W.a₆) ≤ val x := by
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (hW.hOneBound_9.trans hx.le))
      rw [map_mul]
      exact mul_le_of_le_one_left' hW.hOneBound_10
    refine h1.trans_lt ?_
    rw [map_pow]
    calc val x = val x ^ 1 := (pow_one _).symm
      _ < val x ^ 3 := pow_lt_pow_right₀ hx (by norm_num)
  rw [Valuation.map_add_eq_of_lt_left _ hlowImpl, map_pow]

open Classical in
private lemma icoIdentity_23 (hW : ValuationWithZeroMultiplicativeData val W) (p : ℕ) (T : W.toAffine.Point) :
    val (icoTwoCubic W p T) = (∏ k ∈ Finset.Ico 1 p, val (twoCubic W ((k • T).xRep 0))) ^ 2 := by
  rw [icoTwoCubic, map_div₀, map_pow, map_pow, hW.variableChangeEq, one_pow, div_one, map_prod]

open Classical in
theorem oneBound_210 (hW : ValuationWithZeroMultiplicativeData val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ≤ 1) :
    val (icoTwoCubic W p T) ≤ 1 := by
  rw [icoIdentity_23 hW]
  exact pow_le_one' (Finset.prod_le_one fun k hk => twoCubicLeOne hW (h k hk)) 2

open Classical in
theorem icoIdentity_6 (hW : ValuationWithZeroMultiplicativeData val W) {p : ℕ} {T : W.toAffine.Point}
    (h : ∀ k ∈ Finset.Ico 1 p, 1 < val ((k • T).xRep 0)) :
    val (icoTwoCubic W p T) = ∏ k ∈ Finset.Ico 1 p, val ((k • T).xRep 0) ^ 6 := by
  rw [icoIdentity_23 hW, Finset.prod_congr rfl fun k hk => twoCubicEqPow_8 hW (h k hk),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← pow_mul]

end Corollaries

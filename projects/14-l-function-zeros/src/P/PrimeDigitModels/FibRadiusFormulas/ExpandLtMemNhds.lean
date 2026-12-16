module
public import P.WittLinearExtension.WittFrames.PowLeMin

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ComplexCarrier
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {p : ℕ} [Fact p.Prime]

def minInProof_3 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem zModEqOne_11 : maxNatDegree (1 : (ZMod p)[X]) X = 1 := by
  simp [maxNatDegree]

theorem vAddEqOne_2 (v : OnePoint (ZMod p)) : vAdd v 1 (elimVAdd v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

theorem powEqMin (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    matrixIdentityOnePoint a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hD : maxNatDegree (1 : (ZMod p)[X]) X ≠ 0 := by rw [zModEqOne_11]; exact one_ne_zero
  have hdegImpl : maxNatDegree ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [OnePointInftyTheory.powEqMul_12, zModEqOne_11, mul_one]
  have hl : ∀ v : OnePoint (ZMod p), elimVAdd v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := by
    intro v h0
    have := OnePointInftyTheory.valueEqZero_142 (hc.pow (m := p ^ e) (n := p ^ e)) h0
    rw [hdegImpl] at this
    exact pow_ne_zero e (Fact.out : p.Prime).ne_zero this
  have hordImpl : ∀ v : OnePoint (ZMod p),
      vAdd v (p ^ e) (elimVAdd v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := OnePointInftyTheory.vAddIdentity_9 hc hD e v
    rw [hdegImpl, zModEqOne_11, vAddEqOne_2, mul_one] at h
    exact h
  simp only [matrixIdentityOnePoint, stepBoundOnePoint, id]
  rw [Finset.sum_congr rfl fun v _ => OnePointInftyTheory.stepBoundEqMin (a v) v v (hl v)]
  rw [hdegImpl]
  simp only [hordImpl]
  push_cast
  ring

theorem minIdentity_23 (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendstoGtExpand :
    Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (minInProof_3 N ω)) := by
  have hfunImpl : (fun e => (matrixIdentityOnePoint (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := ExpandEvenTheory.powStrictBound_2 e
    rw [map_one, expand_X, ← one_pow (p ^ e), powEqMin]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [hfunImpl]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (ExpandEvenTheory.tendstoGtAtTop_42 ω v).min (tendsto_const_nhds.sub (ExpandEvenTheory.tendstoGtAtTop_42 ω v))).sub_const 2
  simpa only [minInProof_3, minIdentity_23] using h

theorem minIdentity_4 (h : 0 < minInProof_3 N ω) : (onePointZMod_7 N ω : ℝ) = minInProof_3 N ω ∧ onePointZMod_14 N ω = id := by
  obtain ⟨h1, h2⟩ := isCoprimeExpandEq N ω (isCoprime_one_left : IsCoprime (1 : (ZMod p)[X]) X) h
    (tendstoGtExpand N ω)
  refine ⟨h1, ?_⟩
  rw [h2]
  simpa using (OnePointInftyTheory.onePointEqId (p := p) 0)

theorem maxBound_15 : max (minInProof_3 N ω) 0 ≤ onePointZMod_7 N ω := by
  by_cases h : 0 < minInProof_3 N ω
  · rw [max_eq_left h.le]
    exact (minIdentity_4 N ω h).1.symm.le
  · exact max_le (le_trans (not_lt.1 h) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)

open Classical in
theorem sumIdentity_779 (h : 0 < onePointZMod_7 N ω) :
    (onePointZMod_7 N ω : ℝ) ≤ ∑ v ∈ N with onePointZMod_14 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with onePointZMod_14 N ω v ≠ v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  obtain ⟨hlim, logHeightLeFinrank⟩ := tendstoAtTop_3 N ω F G hFG
  have hR : Tendsto (fun e => ∑ v ∈ N with onePointZMod_14 N ω v = v, (wt p ω e v : ℝ) / p ^ e -
      ∑ v ∈ N with onePointZMod_14 N ω v ≠ v, (wt p ω e v : ℝ) / p ^ e) atTop
      (𝓝 (∑ v ∈ N with onePointZMod_14 N ω v = v, (ω v : ℝ) - ∑ v ∈ N with onePointZMod_14 N ω v ≠ v, (ω v : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => ExpandEvenTheory.tendstoGtAtTop_42 ω v).sub
      (tendsto_finsetSum _ fun v _ => ExpandEvenTheory.tendstoGtAtTop_42 ω v)
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [logHeightLeFinrank h] with e he
  have hq : (0 : ℝ) < (p : ℝ) ^ e := ExpandEvenTheory.powStrictBound_2 e
  have hle := onePointIdentity_41 (wt p ω e) N (hFG e).1
  rw [he] at hle
  have hZImpl : matrixIdentityOnePoint (wt p ω e) N (F e) (G e) ≤
      ∑ v ∈ N with onePointZMod_14 N ω v = v, (wt p ω e v : ℤ) - ∑ v ∈ N with onePointZMod_14 N ω v ≠ v, (wt p ω e v : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * maxNatDegree (F e) (G e) := by positivity
    linarith
  have hle' : (matrixIdentityOnePoint (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N with onePointZMod_14 N ω v = v, (wt p ω e v : ℝ) - ∑ v ∈ N with onePointZMod_14 N ω v ≠ v, (wt p ω e v : ℝ) := by
    exact_mod_cast hZImpl
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
  exact div_le_div_of_nonneg_right hle' hq.le

open Classical in
theorem sumIdentity_427 (h : 0 < onePointZMod_7 N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with onePointZMod_14 N ω v = v, (ω v : ℝ) := by
  have h1 := sumIdentity_779 N ω h
  have h2 := Finset.sum_filter_add_sum_filter_not N (fun v => onePointZMod_14 N ω v = v) fun v => (ω v : ℝ)
  have h3 : (0 : ℝ) < onePointZMod_7 N ω := h
  linarith

open Classical in
theorem univIdentity_44 :
    onePointZMod_7 Finset.univ (fun v => if v ∈ N then ω v else 0) = onePointZMod_7 N ω ∧
      (0 < onePointZMod_7 N ω → onePointZMod_14 Finset.univ (fun v => if v ∈ N then ω v else 0) = onePointZMod_14 N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with hScIdentity_4
  have hMatrixBound : ∀ e (f g : (ZMod p)[X]), matrixIdentityOnePoint (wt p ω' e) Finset.univ f g = matrixIdentityOnePoint (wt p ω e) N f g := by
    intro e f g
    simp only [matrixIdentityOnePoint, stepBoundOnePoint, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · refine Finset.sum_congr rfl fun v hvImpl => ?_
      simp [hScIdentity_4, wt, hvImpl]
    · intro v _ hvImpl
      have h0 : wt p ω' e v = 0 := by simp [hScIdentity_4, wt, hvImpl]
      rw [h0, stepBoundInProof_2]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  have hbest : ∀ e (f g : (ZMod p)[X]), IsMaxOrderIndexSet (wt p ω' e) Finset.univ f g ↔ IsMaxOrderIndexSet (wt p ω e) N f g := by
    intro e f g
    simp only [IsMaxOrderIndexSet, hMatrixBound]
  obtain ⟨F, G, hFG⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  have hIsMaxOrderIndexSetEqHbest : ∀ e, IsMaxOrderIndexSet (wt p ω' e) Finset.univ (F e) (G e) := fun e => (hbest e _ _).2 (hFG e)
  obtain ⟨hl, hvImpl⟩ := tendstoAtTop_3 N ω F G hFG
  obtain ⟨hl', hv'⟩ := tendstoAtTop_3 Finset.univ ω' F G hIsMaxOrderIndexSetEqHbest
  simp only [hMatrixBound] at hl'
  have heq : onePointZMod_7 Finset.univ ω' = onePointZMod_7 N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, heImpl⟩ := ((hvImpl h).and (hv' (by rw [heq]; exact h))).exists
  exact heImpl.symm.trans he

open Classical in
theorem univLeCard_14 (mvPowerSeriesPderiv : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (minInProof_3 N ω)) < onePointZMod_7 N ω) :
    ((Finset.univ.filter fun v => onePointZMod_14 N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  obtain ⟨hlim, logHeightLeFinrank⟩ := tendstoAtTop_3 N ω F G hFG
  obtain ⟨hx', hrestImpl⟩ := max_lt_iff.1 hδ
  obtain ⟨hk', hidImpl⟩ := max_lt_iff.1 hrestImpl
  have hValuationEqZeroLtIff : 0 < onePointZMod_7 N ω := NNReal.coe_pos.1 (hx.trans hx')
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e1 := hlim.eventually (lt_mem_nhds hx')
  have e2 := hlim.eventually (lt_mem_nhds hk')
  have hT : Tendsto (fun e : ℕ => minInProof_3 N ω + 2 * (N.card : ℝ) / (p : ℝ) ^ e) atTop (𝓝 (minInProof_3 N ω)) := by
    simpa using tendsto_const_nhds.add (ExpandEvenTheory.tendstoPeriodic (p := p) (2 * (N.card : ℝ)))
  have e3Impl := (hlim.sub hT).eventually (lt_mem_nhds (sub_pos.2 hidImpl))
  obtain ⟨e, h1, h2, h3, h4⟩ := (e1.and (e2.and (e3Impl.and (logHeightLeFinrank hValuationEqZeroLtIff)))).exists
  rw [← h4]
  have h3Impl := sub_pos.1 h3
  have hc := (hFG e).1
  have hq : (0 : ℝ) < (p : ℝ) ^ e := ExpandEvenTheory.powStrictBound_2 e
  have hMatrixBound : (0 : ℝ) < matrixIdentityOnePoint (wt p ω e) N (F e) (G e) := (div_pos_iff_of_pos_right hq).1 (hx.trans h1)
  have hValuePos_34 : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := ExpandEvenTheory.eNNRealLeMul ω e v
    rw [div_le_iff₀ hq] at this
    linarith
  have hR0Impl : 0 ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by positivity
  by_cases hD : maxNatDegree (F e) (G e) = 0
  · have hfix := filterLeAdd Finset.univ hc (gNeMul hc hD)
    rw [hD] at hfix
    have : ((Finset.univ.filter fun v => onePoint_4 (F e) (G e) v = v).card : ℝ) ≤ 1 := by exact_mod_cast hfix
    linarith
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, hFactorialIdentity, -, hvalImpl, -⟩ := fEqIsCoprime hc hD
  have c1 := powLeCard_14 (wt p ω e) N (r := r) hc₀ hW
  have c2 := powLeSum_3 (wt p ω e) N r f₀ g₀
  rw [← hf, ← hg] at c1 c2
  have hCardEqGcongr : (matrixIdentityOnePoint (wt p ω e) N (F e) (G e) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by exact_mod_cast c1
  have hAddEqBy : (matrixIdentityOnePoint (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ r * maxNatDegree f₀ g₀ := by exact_mod_cast c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [hvalImpl]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    have hc1 : IsCoprime f₀ (f₀ * X ^ 1) := by rw [pow_one, ← hX]; exact hc₀
    have hD1 : maxNatDegree f₀ g₀ = 1 := by
      have := OnePointInftyTheory.powEqN hc1
      rw [pow_one, ← hX] at this
      exact this
    rw [hD1, Nat.cast_one, mul_one] at hAddEqBy
    have hmul : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (p : ℝ) ^ e * (2 * p) := mul_le_mul_of_nonneg_left mvPowerSeriesPderiv hq.le
    have hr1 : (p : ℝ) ^ r < (p : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
    have hPowEqInvNonneg : p ^ r < p ^ (e + 1) := by exact_mod_cast hr1
    have hAbsReLeNormIdentity_2 : r ≤ e := by
      by_contra hlt
      exact absurd hPowEqInvNonneg (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show e + 1 ≤ r by omega)))
    have hk2Impl : (0 : ℝ) < N.card := by
      by_contra hk0Impl
      have hMatrixIdentity_3 : (N.card : ℝ) ≤ 0 := not_lt.1 hk0Impl
      nlinarith [hpr, hMatrixIdentity_3, hCardEqGcongr, hMatrixBound]
    have hA : (N.card : ℝ) / p * (p : ℝ) ^ e < matrixIdentityOnePoint (wt p ω e) N (F e) (G e) := (lt_div_iff₀ hq).1 h2
    have hB : (N.card : ℝ) * (p : ℝ) ^ e < (N.card : ℝ) * ((p : ℝ) ^ r * p) := by
      have h5 : (N.card : ℝ) / p * (p : ℝ) ^ e * p = (N.card : ℝ) * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp0.ne']
      have h6Impl := mul_lt_mul_of_pos_right (hA.trans_le hCardEqGcongr) hp0
      nlinarith [h5, h6Impl, mul_pos hpr hp0]
    have residueEqZero_2 : (p : ℝ) ^ e < (p : ℝ) ^ (r + 1) := by rw [pow_succ]; exact lt_of_mul_lt_mul_left hB hk2Impl.le
    have hAlgebraMapEqEquivPerm : p ^ e < p ^ (r + 1) := by exact_mod_cast residueEqZero_2
    have hAbsReLeNormIdentity : e ≤ r := by
      by_contra hlt
      exact absurd hAlgebraMapEqEquivPerm (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show r + 1 ≤ e by omega)))
    have hreImpl : r = e := le_antisymm hAbsReLeNormIdentity_2 hAbsReLeNormIdentity
    have c3Impl := powLeMin_4 (wt p ω e) N r hc₀ hD1
    rw [← hf, ← hg, hreImpl] at c3Impl
    have hDistEqBy : (matrixIdentityOnePoint (wt p ω e) N (F e) (G e) : ℝ) ≤
        ∑ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) - 2 * (p : ℝ) ^ e := by exact_mod_cast c3Impl
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤
        min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) + 2 := by
      intro v _
      have hu := ExpandEvenTheory.eNNRealLeMul ω e v
      have hl := ExpandEvenTheory.powBoundInProof_504 ω e v
      rw [div_le_iff₀ hq] at hu
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))
    have hMulIdentity_187 : (p : ℝ) ^ e * minInProof_3 N ω =
        ∑ v ∈ N, min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) - 2 * (p : ℝ) ^ e := by
      rw [minInProof_3, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← minIdentity_23, mul_min_of_nonneg _ _ hq.le]
        ring_nf
      · ring
    have hslImpl := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hslImpl
    have hMinEqBy_6 : (p : ℝ) ^ e * minInProof_3 N ω + 2 * N.card < matrixIdentityOnePoint (wt p ω e) N (F e) (G e) := by
      have := (lt_div_iff₀ hq).1 h3Impl
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at this
      linarith
    linarith
  · have hfix := filterLeAdd Finset.univ hc₀ hX
    have hCastToBlocks : ((Finset.univ.filter fun v => onePoint_4 f₀ g₀ v = v).card : ℝ) ≤ maxNatDegree f₀ g₀ + 1 := by
      exact_mod_cast hfix
    have hA : 2 * (p : ℝ) ^ r * maxNatDegree f₀ g₀ < (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by linarith
    have hB : x * (p : ℝ) ^ e < (N.card : ℝ) * (p : ℝ) ^ r := by
      have := (lt_div_iff₀ hq).1 h1
      nlinarith
    have hA' : x * (2 * (p : ℝ) ^ r * maxNatDegree f₀ g₀) < x * ((p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ)) :=
      mul_lt_mul_of_pos_left hA hx
    have hB' : x * (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (N.card : ℝ) * (p : ℝ) ^ r * ∑ v ∈ N, (ω v : ℝ) :=
      mul_le_mul_of_nonneg_right hB.le hValuePos_34
    have hC : (p : ℝ) ^ r * (2 * x * maxNatDegree f₀ g₀) < (p : ℝ) ^ r * ((∑ v ∈ N, (ω v : ℝ)) * N.card) := by
      nlinarith
    have hD' := lt_of_mul_lt_mul_left hC hpr.le
    have hle : (maxNatDegree f₀ g₀ : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem maxBound_198 (hk : 2 ≤ N.card) (w : ℝ≥0) :
    (onePointZMod_10 N w : ℝ) ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hk2Impl : (2 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine OnePointInftyTheory.bBound_11 N w (c := 0) fun e f g hc => ?_
  rw [add_zero]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := ExpandEvenTheory.powStrictBound_2 e
  have hm0 : 0 ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) :=
    le_max_of_le_right (div_nonneg (by linarith) hp0.le)
  by_cases hD : maxNatDegree f g = 0
  · have h0 := OnePointInftyTheory.cardBound_52 (OnePointInftyTheory.subMembership p w e) N hc hD
    have h0Impl : (matrixIdentityOnePoint (fun _ => OnePointInftyTheory.subMembership p w e) N f g : ℝ) ≤ ((2 : ℝ) - N.card) * OnePointInftyTheory.subMembership p w e := by exact_mod_cast h0
    have h1 : ((2 : ℝ) - N.card) * OnePointInftyTheory.subMembership p w e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hm0 hq.le]
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, hFactorialIdentity, -, -, -⟩ := fEqIsCoprime hc hD
  subst hf hg
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with torsionPoints_2 | torsionPoints_2
  · have c2 := powLeSum_3 (fun _ => OnePointInftyTheory.subMembership p w e) N r f₀ g₀
    simp only [Finset.sum_const, nsmul_eq_mul] at c2
    have hAddEqBy : (matrixIdentityOnePoint (fun _ => OnePointInftyTheory.subMembership p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤
        N.card * (OnePointInftyTheory.subMembership p w e : ℝ) - 2 * (p : ℝ) ^ r * maxNatDegree f₀ g₀ := by exact_mod_cast c2
    have hl := OnePointInftyTheory.subMembershipLePow p w e
    have hA : (N.card : ℝ) * OnePointInftyTheory.subMembership p w e ≤ N.card * ((p : ℝ) ^ e * w) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hB : (p : ℝ) ^ e ≤ (p : ℝ) ^ r * maxNatDegree f₀ g₀ := by
      calc (p : ℝ) ^ e ≤ (p : ℝ) ^ r := pow_le_pow_right₀ hp1 torsionPoints_2
        _ = (p : ℝ) ^ r * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ r * maxNatDegree f₀ g₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast hFactorialIdentity) hpr.le
    have hC : (N.card * (w : ℝ) - 2) * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
    nlinarith
  · have c1 := powLeCard_14 (fun _ => OnePointInftyTheory.subMembership p w e) N (r := r) hc₀ hW
    have hCardEqGcongr : (matrixIdentityOnePoint (fun _ => OnePointInftyTheory.subMembership p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by
      exact_mod_cast c1
    have hpe : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 torsionPoints_2
    have hE : ((N.card : ℝ) - 2) * (p : ℝ) ^ r = ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; ring
    have hF : ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) ≤ ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hpe (div_nonneg (by linarith) hp0.le)
    have hG : ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith

theorem cardBound_130 (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (onePointZMod_10 N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (maxBound_198 N (by omega) w).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ N.card / p := div_nonneg (Nat.cast_nonneg _) hp0
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hp0

end ZeroFreeHalfPlane.ComplexCarrier

module
public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsMatrixTrace
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointEqId
public import P.Framework.PointHyperplaneModels.SL2Representations.MatrixGt

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

def subMembership (p : ℕ) (ω : ℝ≥0) (e : ℕ) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω / 2⌋₊

theorem subMembershipIdentity_30 (p : ℕ) (ω : ℝ≥0) (e : ℕ) : wt p (fun _ => ω) e = fun _ => subMembership p ω e := rfl

theorem evenSubMembership (p : ℕ) (ω : ℝ≥0) (e : ℕ) : Even (subMembership p ω e) := even_two_mul _

theorem subMembershipLePow (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (subMembership p ω e : ℝ) ≤ p ^ e * ω := by
  have h := NNReal.coe_le_coe.2 (Nat.floor_le (a := (p : ℝ≥0) ^ e * ω / 2) (by positivity))
  push_cast at h
  unfold subMembership
  push_cast
  linarith

theorem powLtSubMembership (p : ℕ) (ω : ℝ≥0) (e : ℕ) : (p : ℝ) ^ e * ω < subMembership p ω e + 2 := by
  have h := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω / 2))
  push_cast at h
  unfold subMembership
  push_cast
  linarith

variable {p : ℕ} [Fact p.Prime]

theorem powStrictBound_19 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem tendstoPeriodic (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendstoGtSubMembership (ω : ℝ≥0) : Tendsto (fun e => (subMembership p ω e : ℝ) / (p : ℝ) ^ e) atTop (𝓝 ω) := by
  have hl : Tendsto (fun e : ℕ => (ω : ℝ) - 2 / (p : ℝ) ^ e) atTop (𝓝 ω) := by
    simpa using (tendsto_const_nhds (x := (ω : ℝ))).sub (tendstoPeriodic (p := p) 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun e => ?_) (fun e => ?_)
  · have hp := powStrictBound_19 (p := p) e
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [powLtSubMembership p ω e]
  · rw [div_le_iff₀ (powStrictBound_19 e)]
    linarith [subMembershipLePow p ω e]

variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)

theorem zModGtSubMembership : ∃ f g : ℕ → (ZMod p)[X], ∀ e, IsMaxOrderIndexSet (fun _ => subMembership p ω e) N (f e) (g e) := by
  choose f g h using fun e => isMaxOrderIndexSetBound (fun _ => subMembership p ω e) (fun _ => evenSubMembership p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩

private theorem onePointIdentity_50 {f g : ℕ → (ZMod p)[X]} (h : ∀ e, IsMaxOrderIndexSet (fun _ => subMembership p ω e) N (f e) (g e)) :
    Tendsto (fun e => (matrixIdentityOnePoint (fun _ => subMembership p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (onePointZMod_10 N ω)) ∧
      (0 < onePointZMod_10 N ω → ∀ᶠ e in atTop, onePoint_4 (f e) (g e) = existsMatrixTrace N ω) := by
  simpa only [subMembershipIdentity_30] using tendstoAtTop_3 N (fun _ => ω) f g fun e => by
    rw [subMembershipIdentity_30]
    exact h e

theorem bBound_11 {b c : ℝ} (h : ∀ (e : ℕ) (f g : (ZMod p)[X]), IsCoprime f g →
    (matrixIdentityOnePoint (fun _ => subMembership p ω e) N f g : ℝ) ≤ b * p ^ e + c) : (onePointZMod_10 N ω : ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := zModGtSubMembership N ω
  have hu : Tendsto (fun e : ℕ => b + c / (p : ℝ) ^ e) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (tendstoPeriodic (p := p) c)
  refine le_of_tendsto_of_tendsto' (onePointIdentity_50 N ω hfg).1 hu fun e => ?_
  have hp := powStrictBound_19 (p := p) e
  rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith [h e (f e) (g e) (hfg e).1]

theorem cardIdentity_47 (h : 0 < N.card * min (ω : ℝ) (2 - ω) - 2) :
    (onePointZMod_10 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 ∧ existsMatrixTrace N ω = id := by
  have key : ∀ e : ℕ,
      (matrixIdentityOnePoint (wt p (fun _ => ω) e) N (expand _ (p ^ e) (1 : (ZMod p)[X]))
          (expand _ (p ^ e) X) : ℝ) / p ^ e =
        N.card * min ((subMembership p ω e : ℝ) / p ^ e) (2 - (subMembership p ω e : ℝ) / p ^ e) - 2 := fun e => by
    have hp := powStrictBound_19 (p := p) e
    have h2 : (2 : ℝ) - subMembership p ω e / p ^ e = (2 * p ^ e - subMembership p ω e) / p ^ e := by field_simp
    rw [subMembershipIdentity_30, map_one, expand_X, powEqCard_3, h2, min_div_div_right hp.le]
    push_cast
    field_simp
  have hl := ((((tendstoGtSubMembership (p := p) ω).min (tendsto_const_nhds.sub (tendstoGtSubMembership ω))).const_mul
    (N.card : ℝ)).sub_const 2).congr fun e => (key e).symm
  have := isCoprimeExpandEq N (fun _ => ω) (f := 1) (g := X) isCoprime_one_left h hl
  exact ⟨this.1, this.2.trans (by simpa using onePointEqId (p := p) 0)⟩

theorem continuousGe_4 : Continuous fun ω : ℝ≥0 => (onePointZMod_10 N ω : ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun x y => ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq]
  simpa [Finset.sum_const, nsmul_eq_mul] using subLeSum N (fun _ => x) (fun _ => y)

theorem cardIdentity_134 {u v : ℝ≥0} (huv : u < v)
    (h : ∀ x ∈ Set.Ioo u v, 0 < N.card * min (x : ℝ) (2 - x) - 2) (hω : ω ∈ Set.Icc u v) :
    (onePointZMod_10 N ω : ℝ) = N.card * min (ω : ℝ) (2 - ω) - 2 := by
  have heq :
      Set.EqOn (fun x : ℝ≥0 => (onePointZMod_10 N x : ℝ)) (fun x => N.card * min (x : ℝ) (2 - x) - 2)
          (Set.Ioo u v) :=
    fun x hx => (cardIdentity_47 N x (h x hx)).1
  have hc := heq.closure (continuousGe_4 N)
    ((continuous_const.mul
      (NNReal.continuous_coe.min (continuous_const.sub NNReal.continuous_coe))).sub continuous_const)
  rw [closure_Ioo huv.ne] at hc
  exact hc hω

theorem valueEqZero_623 (h2 : N.card = 2) : (onePointZMod_10 N ω : ℝ) = 0 := by
  refine le_antisymm (bBound_11 N ω (b := 0) (c := 0) fun e f g hfg => ?_)
      (NNReal.coe_nonneg _)
  simpa using (Int.cast_le (R := ℝ)).2 (valueNonpos_7 (subMembership p ω e) h2 hfg)

theorem cardIdentity_28 (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) : (onePointZMod_10 N ω : ℝ) = N.card * ω - 2 := by
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  have hValueNeZero_18 : (0 : ℝ) ≤ ω := ω.2
  rcases Nat.lt_or_ge N.card 3 with hc | hc
  · have hc' : (N.card : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hc
    have : 2 ≤ N.card := by exact_mod_cast (show (2 : ℝ) ≤ N.card by nlinarith)
    have h2 : N.card = 2 := by omega
    rw [h2] at h₁ ⊢
    rw [valueEqZero_623 N ω h2]
    push_cast at h₁ ⊢
    linarith
  · have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast hc
    have hu1 : (2 / N.card : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; push_cast; rw [div_lt_one (by linarith)]; linarith
    have hx : ∀ x ∈ Set.Ioo (2 / N.card : ℝ≥0) 1, 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
      rintro x ⟨hx1, hx2⟩
      rw [← NNReal.coe_lt_coe] at hx1 hx2
      push_cast at hx1 hx2
      rw [div_lt_iff₀ (by linarith)] at hx1
      rw [min_eq_left (by linarith)]; linarith
    have hω : ω ∈ Set.Icc (2 / N.card : ℝ≥0) 1 := by
      refine ⟨?_, h₂⟩
      rw [← NNReal.coe_le_coe]; push_cast; rw [div_le_iff₀ (by linarith)]; linarith
    rw [cardIdentity_134 N ω hu1 hx hω, min_eq_left (by linarith)]

theorem mulIdentity_292 (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) : (onePointZMod_10 N ω : ℝ) = 4 - 3 * ω := by
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h₂' : 3 * (ω : ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv : (1 : ℝ≥0) < 4 / 3 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  have hx : ∀ x ∈ Set.Ioo (1 : ℝ≥0) (4 / 3), 0 < N.card * min (x : ℝ) (2 - x) - 2 := by
    rintro x ⟨hx1, hx2⟩
    rw [← NNReal.coe_lt_coe] at hx1 hx2
    push_cast at hx1 hx2
    rw [h3, min_eq_right (by linarith)]; push_cast; linarith
  have hω : ω ∈ Set.Icc (1 : ℝ≥0) (4 / 3) := by
    refine ⟨h₁, ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [cardIdentity_134 N ω huv hx hω, h3, min_eq_right (by linarith)]
  push_cast
  ring

theorem subMembershipBound_7 (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) {e j : ℕ}
    (hj : 2 * p ^ j < 3 * subMembership p ω e) : 4 * (p : ℝ) ^ j - 3 * subMembership p ω e ≤ 6 := by
  have hpe := powStrictBound_19 (p := p) e
  have hj' : 2 * (p : ℝ) ^ j < 3 * subMembership p ω e := by exact_mod_cast hj
  have h1 := subMembershipLePow p ω e
  have h2 := powLtSubMembership p ω e
  by_contra hc
  refine h ((j : ℤ) - e) ?_
  rw [zpow_sub₀ (Nat.cast_pos.2 (Fact.out : p.Prime).pos).ne', zpow_natCast, zpow_natCast,
    ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hpe, lt_div_iff₀ hpe]
  constructor <;> nlinarith

theorem mulBoundInProof_106 (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) : (onePointZMod_10 N ω : ℝ) ≤ 3 * ω / 5 := by
  refine bBound_11 N ω (c := 6) fun e f g hfg => ?_
  have hL := subMembershipLePow p ω e
  have h0 : (0 : ℝ) ≤ 3 * ω / 5 * p ^ e := by positivity
  rcases mulEqPow_11 (subMembership p ω e) h3 hfg with h5 | ⟨j, rfl, hj, -⟩
  · have : (5 : ℝ) * matrixIdentityOnePoint (fun _ => subMembership p ω e) N f g ≤ 3 * subMembership p ω e := by exact_mod_cast h5
    nlinarith
  · have ht :=
      (powLeMin_2 (subMembership p ω e) h3 (pow_ne_zero j (Fact.out : p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have : (matrixIdentityOnePoint (fun _ => subMembership p ω e) N f (f * X ^ p ^ j) : ℝ)
        ≤ 4 * (p : ℝ) ^ j - 3 * subMembership p ω e := by
      exact_mod_cast ht
    linarith [subMembershipBound_7 ω h hj]

theorem evenIdentity (h : 0 < onePointZMod_10 N ω) : ∃ (a : ℕ) (f g : (ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < matrixIdentityOnePoint (fun _ => a) N f g ∧ onePoint_4 f g = existsMatrixTrace N ω := by
  obtain ⟨f, g, hfg⟩ := zModGtSubMembership N ω
  obtain ⟨ht, hvImpl⟩ := onePointIdentity_50 N ω hfg
  obtain ⟨e, he, hMatrixMembership⟩ := ((ht.eventually_const_lt (NNReal.coe_pos.2 h)).and (hvImpl h)).exists
  refine ⟨subMembership p ω e, f e, g e, evenSubMembership p ω e, (hfg e).1, ?_, hMatrixMembership⟩
  exact_mod_cast (div_pos_iff_of_pos_right (powStrictBound_19 e)).1 he

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

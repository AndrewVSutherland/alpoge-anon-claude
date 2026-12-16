module
public import P.Framework.PointHyperplaneModels.SL2Representations.SSupIsCoprime

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

private theorem existsIsMaxOrderIndexSet_2 {k : Type} [Field k] (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], IsMaxOrderIndexSet a N f g := by
  set S := {x | ∃ f g : k[X], IsCoprime f g ∧ matrixIdentityOnePoint a N f g = x}
  have hNeInProof : S.Nonempty := ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  have hbdImpl : BddAbove S := ⟨_, by rintro _ ⟨f, g, -, rfl⟩; exact sumBound_36 a N f g⟩
  obtain ⟨f, g, hc, hfg⟩ := Int.csSup_mem hNeInProof hbdImpl
  exact ⟨f, g, hc, fun f' g' h' => hfg ▸ le_csSup hbdImpl ⟨f', g', h', rfl⟩⟩

section ContainsSpecialLinearTopCondition
theorem expandEqPow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : matrixIdentityOnePoint (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * matrixIdentityOnePoint a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, expandEqMul, ih]

theorem expandIdentity (f g : (ZMod p)[X]) (j : ℕ) :
    onePoint_4 (expand _ (p ^ j) f) (expand _ (p ^ j) g) = onePoint_4 f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', expand_mul, expandIdentity_2, ih]

theorem isMaxOrderIndexSetGtExpand_2 (ha : ∀ v, Even (a v)) (h : IsMaxOrderIndexSet a N f g) (j : ℕ) :
    IsMaxOrderIndexSet (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa [expand_one] using h
  | succ j ih => simpa [pow_succ', mul_assoc, expand_mul] using isMaxOrderIndexSetGtExpand (fun v => (ha v).mul_left _) ih

theorem powIdentity_231 (ha : ∀ v, Even (a v)) (j : ℕ) : sSupIsCoprime (fun v => p ^ j * a v) N = p ^ j * sSupIsCoprime a N := by
  obtain ⟨f, g, h⟩ := existsIsMaxOrderIndexSet_2 a N
  rw [isGreatestCsSupEqEq (isMaxOrderIndexSetGtExpand_2 ha h j), isGreatestCsSupEqEq h, expandEqPow]
end ContainsSpecialLinearTopCondition

section metricSpaceDist
theorem powStrictBound_2 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

theorem absOfPosAbsDiv {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := powStrictBound_2 (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w => by
    rw [pow_add]; field_simp [(powStrictBound_2 (p := p) e).ne', (powStrictBound_2 (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

theorem haMulLeft (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(sSupIsCoprime a' N : ℝ) / p ^ (e + j) - sSupIsCoprime a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply absOfPosAbsDiv
  rw [← powIdentity_231 ha j]
  exact haAbsLe ha' fun v => (ha v).mul_left _

theorem expandInProof (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(matrixIdentityOnePoint a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - matrixIdentityOnePoint a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply absOfPosAbsDiv
  rw [← expandEqPow]
  unfold matrixIdentityOnePoint stepBoundOnePoint
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  unfold stepBoundInProof_2
  split_ifs
  · exact le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm (_ : ℤ), max_self]
end metricSpaceDist

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem evenInProof (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem powBoundInProof_1089 (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem eNNRealLeMul (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (powStrictBound_2 e)]; linarith [(powBoundInProof_1089 ω e v).1]

theorem powBoundInProof_504 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (powStrictBound_2 e), sub_mul, div_mul_cancel₀ _ (powStrictBound_2 e).ne']
  linarith [(powBoundInProof_1089 ω e v).2]

theorem tendstoPeriodic (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem tendstoGtAtTop_42 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (tendstoPeriodic (p := p) 2))
    tendsto_const_nhds (powBoundInProof_504 ω · v) (eNNRealLeMul ω · v)

omit [Fact p.Prime] in
theorem submoduleInProof_176 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

theorem tendstoGtLam_6 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem tendstoGtAtTop_83 (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ => (((tendstoGtAtTop_42 ω v).comp (tendstoGtLam_6 e)).sub tendsto_const_nhds).abs

theorem tendstoGtAtTop_40 (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ => ((tendstoGtAtTop_42 ω v).sub (tendstoGtAtTop_42 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

private theorem distLeCard_38 (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((sSupIsCoprime (wt p ω m) N : ℝ) / p ^ m) (sSupIsCoprime (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (haMulLeft (evenInProof ω e) (evenInProof ω _) e j).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [powStrictBound_2 e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [eNNRealLeMul ω (e + j) v, powBoundInProof_504 ω (e + j) v, eNNRealLeMul ω e v, powBoundInProof_504 ω e v]

theorem tendstoGtAtTop_32 (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e => 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm => ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (distLeCard_38 ω N hn) (distLeCard_38 ω N hm))
    · simpa using ((tendstoPeriodic (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e => div_nonneg ?_ (powStrictBound_2 e).le⟩, hδ⟩
  obtain ⟨f, g, h⟩ := existsIsMaxOrderIndexSet_2 (wt p ω e) N
  exact_mod_cast isGreatestCsSupEqEq h ▸ valueNonneg_152 (evenInProof ω e) h

theorem atTopInProof_26 (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < matrixIdentityOnePoint a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, IsMaxOrderIndexSet (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, onePoint_4 (F m) (G m) = onePoint_4 f g := by
  obtain ⟨J, hJImpl⟩ := eventually_atTop.1 ((tendstoGtAtTop_83 ω (fun v => (a v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds hlt))
  refine eventually_atTop.2 ⟨e + J, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (expandInProof (N := N) a (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (powStrictBound_2 (e + j))).1 (by linarith [hJImpl j (by omega)])
  rw [resolveRightEq (evenInProof ω _) (hFG _) (by simpa using h.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), expandIdentity]

theorem zModIdentity_73 {δ : ℝ} (hδ : Tendsto (fun e => (sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, IsMaxOrderIndexSet (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, onePoint_4 (F m) (G m) = φ := by
  obtain ⟨e, he1, he2Impl⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((tendstoPeriodic (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb⟩ := existsIsMaxOrderIndexSet_2 (wt p ω e) N
  refine ⟨onePoint_4 f g, fun F G hFG => atTopInProof_26 (a := wt p ω e) (e := e) ω hb.1 ?_ hFG⟩
  rw [isGreatestCsSupEqEq hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [eNNRealLeMul ω e v, powBoundInProof_504 ω e v, div_pos two_pos (powStrictBound_2 (p := p) e)]
  rw [mul_div_assoc] at he2Impl; linarith

theorem zModGtSubMembership (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, IsMaxOrderIndexSet (wt p ω m) N (F m) (G m) := by
  choose F G h using fun m => existsIsMaxOrderIndexSet_2 (wt p ω m) N
  exact ⟨F, G, h⟩
end Limit

end ArithmeticProofFramework.ResidueGeometry.ExpandEvenTheory

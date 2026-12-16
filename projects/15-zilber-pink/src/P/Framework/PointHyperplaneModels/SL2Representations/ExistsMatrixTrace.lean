module

public import P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
import P.Framework.PointHyperplaneModels.SL2Representations.ZModGtSubMembership

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
section Real
variable {p : ℕ} [Fact p.Prime]
theorem existsOnePointZMod_2 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ : ℝ≥0) (φ : OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsMaxOrderIndexSet (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, onePoint_4 (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := ExpandEvenTheory.tendstoGtAtTop_32 ω N
  obtain ⟨φ, hφ⟩ : ∃ φ : OnePoint (ZMod p) → OnePoint (ZMod p), 0 < δ → ∀ f g : ℕ → (ZMod p)[X],
      (∀ e, IsMaxOrderIndexSet (wt p ω e) N (f e) (g e)) → ∀ᶠ e in atTop, onePoint_4 (f e) (g e) = φ := by
    by_cases h0 : 0 < δ
    · exact (ExpandEvenTheory.zModIdentity_73 ω hδ (NNReal.coe_pos.2 h0)).imp fun _ h _ => h
    · exact ⟨id, fun h => absurd h h0⟩
  exact ⟨δ, φ, fun f g hb => ⟨hδ.congr fun e => by rw [ExpandEvenTheory.isGreatestCsSupEqEq (hb e)], (hφ · f g hb)⟩⟩
def onePointZMod_7 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ≥0 :=
  (existsOnePointZMod_2 N ω).choose
def onePointZMod_14 (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) :
    OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (existsOnePointZMod_2 N ω).choose_spec.choose
abbrev onePointZMod_10 (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : ℝ≥0 := onePointZMod_7 N fun _ => ω
abbrev existsMatrixTrace (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  onePointZMod_14 N fun _ => ω
variable (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ≥0)
theorem tendstoAtTop_3 (f g : ℕ → (ZMod p)[X]) (h : ∀ e, IsMaxOrderIndexSet (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (f e) (g e) : ℝ) / p ^ e) atTop (𝓝 (onePointZMod_7 N ω)) ∧
      (0 < onePointZMod_7 N ω → ∀ᶠ e in atTop, onePoint_4 (f e) (g e) = onePointZMod_14 N ω) :=
  (existsOnePointZMod_2 N ω).choose_spec.choose_spec f g h
private theorem tendstoGtAtTop_68 :
    Tendsto (fun e => (ExpandEvenTheory.sSupIsCoprime (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 (onePointZMod_7 N ω)) := by
  obtain ⟨F, G, hb⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  exact (tendstoAtTop_3 N ω F G hb).1.congr fun e => by rw [ExpandEvenTheory.isGreatestCsSupEqEq (hb e)]
theorem isCoprimeExpandEq {f g : (ZMod p)[X]} (h : IsCoprime f g) {δ : ℝ} (hδ : 0 < δ)
    (hl : Tendsto (fun e => (matrixIdentityOnePoint (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) : ℝ) /
      p ^ e) atTop (𝓝 δ)) : (onePointZMod_7 N ω : ℝ) = δ ∧ onePointZMod_14 N ω = onePoint_4 f g := by
  have hc : ∀ e, IsCoprime (expand (ZMod p) (p ^ e) f) (expand _ (p ^ e) g) := fun e =>
    h.map (expand (ZMod p) (p ^ e)).toRingHom
  have hpos : ∀ᶠ e in atTop, 0 < matrixIdentityOnePoint (wt p ω e) N (expand _ (p ^ e) f) (expand _ (p ^ e) g) :=
    (hl.eventually_const_lt hδ).mono fun e he => by
      exact_mod_cast (div_pos_iff_of_pos_right (ExpandEvenTheory.powStrictBound_2 e)).1 he
  have hd : (onePointZMod_7 N ω : ℝ) = δ := by
    refine tendsto_nhds_unique (tendstoGtAtTop_68 N ω) (hl.congr' (hpos.mono fun e he => ?_))
    dsimp only
    rw [ExpandEvenTheory.isGreatestCsSupEqEq (ExpandEvenTheory.isMaxOrderIndexSet (ExpandEvenTheory.evenInProof ω e) (hc e) he)]
  obtain ⟨F, G, hb⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  have hφ := (tendstoAtTop_3 N ω F G hb).2 (by rw [← NNReal.coe_pos, hd]; exact hδ)
  obtain ⟨e, he, hp⟩ := (hφ.and hpos).exists
  refine ⟨hd, ?_⟩
  rw [← he, ExpandEvenTheory.resolveRightEq (ExpandEvenTheory.evenInProof ω e) (hb e) (hc e) hp,
    ExpandEvenTheory.expandIdentity]
private theorem sumIdentity_468 (a a' : OnePoint (ZMod p) → ℕ) (e : ℕ) :
    ∑ v ∈ N, |(a v : ℝ) / p ^ e - (a' v : ℝ) / p ^ e| =
      ((∑ v ∈ N, |(a v : ℤ) - a' v| : ℤ) : ℝ) / p ^ e := by
  push_cast
  simp_rw [Finset.sum_div, ← sub_div, abs_div, abs_of_pos (ExpandEvenTheory.powStrictBound_2 e)]
theorem subLeSum : |(onePointZMod_7 N ω : ℝ) - onePointZMod_7 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine le_of_tendsto_of_tendsto' ((tendstoGtAtTop_68 N ω).sub (tendstoGtAtTop_68 N ω')).abs
    (ExpandEvenTheory.tendstoGtAtTop_40 ω ω') fun e => ?_
  simpa only [add_zero] using
    ExpandEvenTheory.haMulLeft (N := N) (ExpandEvenTheory.evenInProof ω' e) (ExpandEvenTheory.evenInProof ω e) e 0
theorem minEqSum (h : onePointZMod_14 N ω ≠ onePointZMod_14 N ω') :
    min (onePointZMod_7 N ω) (onePointZMod_7 N ω') = 0 ∨
      (onePointZMod_7 N ω : ℝ) + onePointZMod_7 N ω' ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hb⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  obtain ⟨F', G', hb'⟩ := ExpandEvenTheory.zModGtSubMembership ω' N
  have ev := ((tendstoAtTop_3 N ω F G hb).2 h1).and ((tendstoAtTop_3 N ω' F' G' hb').2 h2)
  refine le_of_tendsto_of_tendsto ((tendstoGtAtTop_68 N ω).add (tendstoGtAtTop_68 N ω'))
    (ExpandEvenTheory.tendstoGtAtTop_40 ω ω') (ev.mono fun e ⟨e1, e2⟩ => ?_)
  have h3 := (ExpandEvenTheory.mulIdentityInlLe (ExpandEvenTheory.evenInProof ω' e) (hb' e) (hb e).1).resolve_left
    (by rw [e1, e2]; exact h.symm)
  have h4 := (abs_le.1 (subSubSubCancelRightSumSubDistrib (wt p ω e) (wt p ω' e) N (F e) (G e))).2
  dsimp only
  rw [sumIdentity_468, ExpandEvenTheory.isGreatestCsSupEqEq (hb e), ExpandEvenTheory.isGreatestCsSupEqEq (hb' e), ← add_div]
  refine div_le_div_of_nonneg_right ?_ (ExpandEvenTheory.powStrictBound_2 e).le
  exact_mod_cast (by linarith : matrixIdentityOnePoint (wt p ω e) N (F e) (G e) +
    matrixIdentityOnePoint (wt p ω' e) N (F' e) (G' e) ≤ ∑ v ∈ N, |(wt p ω e v : ℤ) - wt p ω' e v|)
theorem sumBound_6 : onePointZMod_7 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hb⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto_of_tendsto' (tendstoGtAtTop_68 N ω)
    (tendsto_finsetSum N fun v _ => ExpandEvenTheory.tendstoGtAtTop_42 ω v) fun e => ?_
  rw [ExpandEvenTheory.isGreatestCsSupEqEq (hb e), ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (ExpandEvenTheory.powStrictBound_2 e).le
  exact_mod_cast ExpandEvenTheory.sumBound_36 (wt p ω e) N (F e) (G e)
theorem mulIdentity_116 : onePointZMod_7 N (fun v => p * ω v) = p * onePointZMod_7 N ω ∧
    (0 < onePointZMod_7 N ω → onePointZMod_14 N (fun v => p * ω v) = onePointZMod_14 N ω) := by
  have h1 : (onePointZMod_7 N (fun v => p * ω v) : ℝ) = p * onePointZMod_7 N ω := by
    refine tendsto_nhds_unique (tendstoGtAtTop_68 N _)
      ((((tendstoGtAtTop_68 N ω).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ)).congr fun e => ?_)
    simp only [Function.comp_apply, ExpandEvenTheory.submoduleInProof_176, pow_succ']
    rw [mul_div_assoc', mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
  refine ⟨by exact_mod_cast h1, fun h0 => ?_⟩
  obtain ⟨F, G, hb⟩ := ExpandEvenTheory.zModGtSubMembership ω N
  have hb1 : ∀ e, IsMaxOrderIndexSet (wt p (fun v => p * ω v) e) N (F (e + 1)) (G (e + 1)) := fun e => by
    rw [ExpandEvenTheory.submoduleInProof_176]; exact hb (e + 1)
  have hpos : 0 < onePointZMod_7 N (fun v => p * ω v) := by
    rw [← NNReal.coe_pos, h1]
    exact mul_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (NNReal.coe_pos.2 h0)
  obtain ⟨e, he1, he2Impl⟩ := (((tendstoAtTop_3 N _ (F <| · + 1) (G <| · + 1) hb1).2 hpos).and
    ((tendsto_add_atTop_nat 1).eventually ((tendstoAtTop_3 N ω F G hb).2 h0))).exists
  exact he1.symm.trans he2Impl
end Real
end ArithmeticProofFramework.ResidueGeometry

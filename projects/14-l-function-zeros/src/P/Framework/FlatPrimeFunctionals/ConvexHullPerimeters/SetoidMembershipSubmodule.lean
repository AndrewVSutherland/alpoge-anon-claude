module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ArithmeticAction
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InsertUnionCondition

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀]
  {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X) (T₀ : FamImpl B Z₀ W₀ V X₀)

def submoduleMembership_2 : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (wt t T T₀ fun _ => univ) (submoduleInProof_167 t (fun _ => True) (ElimCondition_4 univ) fun q z => z (mulEqZero D q))

def zMod_8 : (((∀ v, X₀ v) × (B → Z₀) × (B → W₀)) × (∀ v, X v) × ContinuousDifferentiableCondition t) × (Z₀ → ContinuousDifferentiableCondition t) ≃
    PostCarrier_2 Z₀ W₀ X X₀ t × ContinuousDifferentiableCondition t where
  toFun h := (((fun v => (h.1.2.1 v, h.1.1.1 v), h.1.1.2), h.2), h.1.2.2)
  invFun h := (((fun v => (h.1.1.1 v).2, h.1.1.2), fun v => (h.1.1.1 v).1, h.2), h.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem arithmeticActionGt :
    IsRationalTensorRestriction (tensorKroneckerProduct (tensorKroneckerProduct (mvPolynomialIffAeval_2 T₀ fun _ => True) (arithmeticActionImpl t T))
            (integralInProof (X := fun (_ : Z₀) _ => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) fun _ => evalIdentity_2 t V ∅))
      (tensorKroneckerProduct (evalIdentity_2 t V ∅) (submoduleMembership_2 t T T₀)) := by
  unfold mvPolynomialIffAeval_2 arithmeticActionImpl evalIdentity_2 submoduleMembership_2
  rw [integralEqProd (fun (_ : Z₀) => elimElimCondition t V ∅)]
  simp only [mulIdentity_84]
  refine mulSumSumComm ((zMod_8 t).trans (toFunInvFun_5 t
    fun (g : (∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) b => some (g.2.1 b))) (fun h => ?_) ?_
  · simp [wt, zMod_8, toFunInvFun_5, finsuppDomLCongr]
  rintro (v | q)
  · refine Loc.locInProof_11 (fun y => (Classical.arbitrary _, y.1.2, y.1.1)) fun h _ y => ?_
    simp [inlInr_59, inrIdentity, elimElimCondition, submoduleInProof_167, zMod_8, toFunInvFun_5, submoduleEqMul, mul_comm]
  refine Loc.locInProof_11 (fun y => (y.2 y.1.1.1, y.1.1,
    Function.update (fun ι => (y.2 ι).1) y.1.1.1 y.1.2.1, y.1.2.2)) fun h _ y => ?_
  obtain ⟨⟨⟨x₀, z, w⟩, nodeInProof, en⟩, σ⟩ := h
  obtain ⟨⟨⟨ι, w'⟩, k, o⟩, κ⟩ := y
  simp only [inlInr_59, inrIdentity, elimElimCondition, submoduleInProof_167, gen, Sum.elim_inr, Equiv.trans_apply, zMod_8, toFunInvFun_5,
    Equiv.coe_fn_mk, iteEqRightEq t (notElimCondition q), locEqElim, Option.elim_some]
  rw [locEqUpdate t (fun b => some (z b)) (en, σ) q rfl]
  by_cases hι : ι = z (mulEqZero D q)
  · subst hι
    rw [cardLeN, updateInProof_5, prodIdentity, Function.update_self, Function.update_self]
    have : adjoinEqTop (∀ i, (κ i).1 = locInProof_2 t q (σ i)) = adjoinEqTop (_ ∧ _) :=
      propextExactsEq ⟨fun h => ⟨h (z (mulEqZero D q)), fun i (_ : i ≠ _) => h i⟩, fun h i => by
        by_cases hi : i = z (mulEqZero D q); exacts [hi ▸ h.1, h.2 i hi]⟩
    rw [this, submoduleEqMul]
    ring
  · simp [hι]

def setoidMembershipSubmodule {Y : V → Type} (ι : Z₀) : ∀ p : V ⊕ Q D, setoidMembership Y (fun _ : Q D => submoduleInProof Z₀ W₀ t) p → Z₀
  | .inl _, _ => ι
  | .inr _, x => x.1.1

theorem submoduleMembershipUniv (z₀ : B → Z₀) : submoduleMembership_2 t T T₀ = mvPowerSeriesDvdDiagonal (wt t T T₀ fun _ => univ) fun p h x =>
    submoduleInProof_167 t (ValuationConditionConjCondition univ) (ElimCondition_4 univ) (fun q z => z (mulEqZero D q)) p h x *
      adjoinEqTop (∀ b, p ∈ inrInProof_4 V (fun q => mulEqZero D q = b) → setoidMembershipSubmodule t (z₀ b) p x = h.1.2.1 b) := by
  unfold submoduleMembership_2
  congr 1
  funext p h x
  rcases p with v | q
  · simp [submoduleInProof_167]
  · by_cases hq : x.1.1 = h.1.2.1 (mulEqZero D q) <;> simp [submoduleInProof_167, gen, setoidMembershipSubmodule, hq]

omit [Fintype B] [DecidableEq B] in
theorem univInl_2 {a : D.A} (ha : D.NodeCondition a) : ValuationConditionConjCondition univ (.inl a : Q D) := by
  rcases ha with h | h
  exacts [.inl ⟨_, mem_univ _, (Option.ne_none_iff_exists'.1 h).choose_spec⟩, .inr ⟨rfl, h⟩]

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (F : Flat) (y : V → EuclideanPlane)
include hD

omit [Fintype B] [DecidableEq V] in
theorem inrIdentity_40 (b : B) : (inrInProof_4 V fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b).Nonempty := by
  obtain ⟨a, rfl, ha⟩ := (hD.subalgebraInProof_35 b).1
  exact ⟨.inr (.inl a), inrIff.2 ⟨univInl_2 ha, rfl⟩⟩

theorem xIdentityBound_2 (b : B) :
    sinInProof (xIdentity_24 D '' {q | mulEqZero D q = b}) - sinInProof (xIdentity_24 D '' {q | ValuationConditionConjCondition univ q ∧ mulEqZero D q = b}) ≤ ε := by
  have h2 : sinInProof (D.pos '' {a | D.node a = b ∧ D.NodeCondition a}) ≤
      sinInProof (xIdentity_24 D '' {q | ValuationConditionConjCondition univ q ∧ mulEqZero D q = b}) :=
    eqEmptyOrNonemptyValueNonnegLe (by rintro _ ⟨a, ⟨rfl, ha⟩, rfl⟩; exact ⟨.inl a, ⟨univInl_2 ha, rfl⟩, rfl⟩)
      (bornologyIsBounded _)
  linarith [(hD.subalgebraInProof_35 b).2, xIdentityBound hD (r := (mulEqZero D · = b)) fun _ => id]

theorem submoduleNePolynomial_2 (z₀ : B → Z₀) (h0 : submoduleMembership_2 t T T₀ ≠ 0) : submoduleInProof_149 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labelledTensor (submoduleMembership_2 t T T₀) (D.elimPos_2 y)) ≤
      F.val (labelledTensor (submoduleInProof_149 t T T₀ (fun _ => univ) univ) (D.elimPos_2 y)) +
      Fintype.card B * ε * Real.log (Fintype.card Z₀) := by
  have hS := inrIdentity_40 (V := V) hD
  have extInProof_4 : ∀ b, inrInProof_4 V (fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b) ⊆ inrInProof_4 V fun q => mulEqZero D q = b :=
    fun b => inrInclusion fun _ h => h.2
  have hf : ∀ b, ∀ u ∈ inrInProof_4 V (fun q : Q D => ValuationConditionConjCondition univ q ∧ mulEqZero D q = b), ∀ (h : PostCarrier_2 Z₀ W₀ X X₀ t) x,
      submoduleInProof_167 t (ValuationConditionConjCondition univ) (ElimCondition_4 univ) (fun q z => z (mulEqZero D q)) u h x ≠ 0 →
        setoidMembershipSubmodule t (z₀ b) u x = h.1.2.1 b := by
    rintro b (v | q) hu h x hx
    · exact absurd hu (inlNotMemInr v)
    obtain ⟨hq, rfl⟩ := inrIff.1 hu
    exact equivalenceInProof (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) hq
  rw [submoduleMembershipUniv t T T₀ z₀] at h0 ⊢
  have key := polynomialIdentity_21 F (D.elimPos_2 y) (wt t T T₀ fun _ => univ) (fun b => setoidMembershipSubmodule t (z₀ b))
    (fun b (h : PostCarrier_2 Z₀ W₀ X X₀ t) => h.1.2.1 b) hS extInProof_4 hf
  refine ⟨valueNeZero_84 hS extInProof_4 hf h0, key.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)))⟩
  simp only [inrEqXIdentity]
  simpa using sum_le_card_nsmul univ _ ε fun b _ => xIdentityBound_2 hD b

theorem submoduleNePolynomial (h0 : T₀ ≠ 0) (hact : t.recInProof T ≠ 0) : submoduleInProof_149 t T T₀ (fun _ => univ) univ ≠ 0 ∧
    F.val (labelledTensor (T₀.inrNode D.node) (Sum.elim y D.pos)) + F.val (labelledTensor (t.recInProof T) (D.elimPos_2 y)) ≤
      F.val (labelledTensor (submoduleInProof_149 t T T₀ (fun _ => univ) univ) (D.elimPos_2 y)) +
        Fintype.card B * ε * Real.log (Fintype.card Z₀) +
          (1 - Fintype.card Z₀) * ∑ b, t.sumSmallGt b := by
  obtain ⟨z₀, -⟩ := Function.ne_iff.1 h0
  have hc := (pushInl (D := D) T₀).lamNeZero (pushNeZero (nodeNeZero T₀ hD.gEqInl h0) _)
  have ha := (arithmeticActionInProof_7 t T).lamNeZero hact
  have he := evalIdentityNeZero_2 (V := V) t
  have hR := (arithmeticActionGt t T T₀).lamNeZero (valueNeZero_9 (valueNeZero_9 hc ha) (integralNeZero fun _ => he))
  have hf : submoduleMembership_2 t T T₀ ≠ 0 := fun h => hR (by funext x; simp [tensorKroneckerProduct, h])
  obtain ⟨hn, hvImpl⟩ := submoduleNePolynomial_2 t T T₀ hD F y z₀ hf
  have h1 := F.finrankBound (arithmeticActionGt t T T₀) (D.elimPos_2 y)
  rw [F.mul _ _ _ (valueNeZero_9 hc ha) (integralNeZero fun _ => he), F.mul _ _ _ hc ha,
    F.integralInProof _ (fun _ => he),
    F.mul _ _ _ he hf, le_antisymm (polynomialLeSum t hD F y) (sumLePolynomial t F y)] at h1
  have h2 := F.finrankBound (pushInl (D := D) T₀) (D.elimPos_2 y)
  rw [F.push', show D.elimPos_2 y ∘ Sum.map id Sum.inl = Sum.elim y D.pos by
    funext p; rcases p with v | a <;> rfl] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1
  exact ⟨hn, by linarith [F.finrankBound (arithmeticActionInProof_7 t T) (D.elimPos_2 y)]⟩

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory

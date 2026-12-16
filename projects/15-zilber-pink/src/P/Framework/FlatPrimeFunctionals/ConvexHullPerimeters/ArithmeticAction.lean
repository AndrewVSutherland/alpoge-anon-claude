module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀]
  {D : NodePosSigmaData B}

def inlInr_59 (hz : Q D → Prop) :
    ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → setoidMembership X₀ (fun _ : Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1 v)
  | .inr q, h, x => adjoinEqTop (q.isLeft → x.2 = h.2.2 (mulEqZero D q)) * adjoinEqTop (hz q → x.1 = h.2.1 (mulEqZero D q))

def mvPolynomialIffAeval_2 (T₀ : FamImpl B Z₀ W₀ V X₀) (hz : Q D → Prop) :
    (∀ p, setoidMembership X₀ (fun _ : Q D => Z₀ × W₀) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun h => T₀ h.2.1 h.2.2 h.1) (inlInr_59 hz)

variable (T₀ : FamImpl B Z₀ W₀ V X₀)

theorem inrGtInl (x : ∀ p, setoidMembership X₀ (fun _ : Q D => Z₀ × W₀) p) : mvPolynomialIffAeval_2 T₀ (fun q => q.isLeft) x =
    ∑ z : B → Z₀, ∑ w : B → W₀, adjoinEqTop (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [mvPolynomialIffAeval_2, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, Fintype.prod_sum_type, inlInr_59, mulEqZero, Sum.elim_inl,
    Sum.isLeft_inl, Sum.isLeft_inr, eq_self_iff_true, Bool.false_eq_true, false_implies,
    true_implies, oneIdentity_4, mul_one, prod_const_one, Prod.ext_iff, forall_and, submoduleEqMul]
  simp only [prod_mul_distrib, prodIdentity]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · simp only [eq_self_iff_true, implies_true, oneIdentity_4, one_mul]
    exact Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => by ring
  · exact fun ξ hξ => by simp [valueEqZero_9 (mt funext hξ.symm)]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem inrIdentity_18 (x : ∀ p, setoidMembership X₀ (fun _ : D.A => Z₀ × W₀) p) : T₀.inrNode D.node x =
    ∑ z : B → Z₀, ∑ w : B → W₀, adjoinEqTop (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  refine Fintype.sum_congr _ _ fun z => Fintype.sum_congr _ _ fun w => ?_
  split_ifs with h
  · rw [oneIdentity_2 h, one_mul]
  · rw [valueEqZero_9 h, zero_mul]

def cardBound {Y : V → Type} {M : Type} :
    ∀ p : V ⊕ Q D, (∀ p' : V ⊕ D.A, setoidMembership Y (fun _ => M) p') → setoidMembership Y (fun _ : Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.submatrixEqMul D.submatrixEqMul) q))

theorem pushInl :
    IsRationalTensorRestriction (push (Sum.map id Sum.inl) (T₀.inrNode D.node)) (mvPolynomialIffAeval_2 (D := D) T₀ fun _ => True) := by
  have key (z : Z₀) : ∑ ι : Z₀, adjoinEqTop (ι = z) = 1 := by simpa using sumIdentity_95 z fun _ => (1 : ℚ)
  refine (IsRationalTensorRestriction.sub' (T := mvPolynomialIffAeval_2 T₀ fun q => q.isLeft) cardBound fun z => ?_).trans ?_
  · rw [inrGtInl, ArithmeticProofFramework.push, inrIdentity_18] <;> rfl
  unfold mvPolynomialIffAeval_2
  refine mulSumSumComm (Equiv.refl _) (fun _ => rfl) fun p => ?_
  rcases p with v | a | j | j
  iterate 2 exact Loc.locInProof_11 id fun _ _ _ => by simp [inlInr_59]
  all_goals
    refine Loc.mprInProof (τ := Z₀) (fun _ _ => 1) (fun y ι => (ι, (y : Z₀ × W₀).2)) fun _ _ _ => ?_
  all_goals simp [inlInr_59, key]

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
theorem nodeNeZero (hD : Function.Surjective D.node) (h0 : T₀ ≠ 0) : T₀.inrNode D.node ≠ 0 := by
  obtain ⟨z, w, ξ, h⟩ : ∃ z w ξ, T₀ z w ξ ≠ 0 := by simpa [funext_iff] using h0
  have key (z' : B → Z₀) (w' : B → W₀) : adjoinEqTop (∀ a, (z (D.node a), w (D.node a)) =
      (z' (D.node a), w' (D.node a))) = adjoinEqTop (w = w' ∧ z = z') :=
    propextExactsEq ⟨fun hh => ⟨funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).2),
      funext (hD.forall.2 fun a => (Prod.mk.inj (hh a)).1)⟩, fun ⟨h1, h2⟩ _ => by rw [h1, h2]⟩
  intro hc
  have e := congrFun hc fun | .inl v => ξ v | .inr a => (z (D.node a), w (D.node a))
  simp only [inrIdentity_18, key, submoduleEqMul, mul_assoc, sumIdentity_97, Pi.zero_apply] at e
  exact h e

variable (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X)

def inrIdentity : ∀ p, (∀ v, X v) × ContinuousDifferentiableCondition t → setoidMembership X (fun _ : Q D => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) p → ℚ
  | .inl v, h, x => adjoinEqTop (x = h.1 v)
  | .inr q, h, x => evalEqUniv t (ElimCondition_4 univ q) q (locInProof_2 t q h.2) x.1 x.2

def arithmeticActionImpl : (∀ p, setoidMembership X (fun _ : Q D => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun h => postInProof t T h.2.1 h.1) (inrIdentity t)

def inlInr_104 : ∀ p, setoidMembership X t.setoidMembership_3 p → setoidMembership X (fun _ : Q D => PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x =>
    (Classical.arbitrary _, Function.update (Classical.arbitrary (PostCarrier t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem univInl_3 (a : D.A) (l l' : t.FrameCondition) (m : t.TrdegOverCondition) (o : PostCarrier t) :
    evalEqUniv t (ElimCondition_4 univ (.inl a)) (.inl a) (l, m) (l', m) o = adjoinEqTop (D.optionInProof a = none → l' = l) := by
  cases h : D.optionInProof a <;> simp [evalEqUniv, ElimCondition_4, elimInProof_24, h, post]

theorem arithmeticActionIdentity_21 (x : ∀ p, setoidMembership X t.setoidMembership_3 p) :
    t.recInProof T x = arithmeticActionImpl t T fun p => inlInr_104 t p (x p) := by
  unfold SignTypeValCondition.recInProof
  simp only [arithmeticActionImpl, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, Fintype.prod_sum_type, inrIdentity, inlInr_104, locInProof_2,
    univInl_3, elimConditionIff, notElimConditionInr, mem_univ, postIdentity, iteEqRightEq, not_false_eq_true, post,
    Function.update_self, Prod.mk.injEq, eq_self_iff_true, true_and]
  simp only [prodIdentity]
  rw [Fintype.sum_eq_single fun v => x (.inl v)]
  · refine Fintype.sum_congr _ _ fun l => ?_
    rw [Fintype.sum_eq_single fun j => x (.inr (.inr (.inr j)))]
    · simp only [eq_self_iff_true, implies_true, oneIdentity_4, one_mul, mul_one, postInProof]
      split_ifs with hc
      · rw [oneIdentity_2 hc]; ring
      · rw [valueEqZero_9 hc]; ring
    · exact fun m hm => by simp [valueEqZero_9 (mt funext hm.symm)]
  · exact fun ξ hξ => by simp [valueEqZero_9 (mt funext hξ.symm)]

theorem arithmeticActionInProof_7 : IsRationalTensorRestriction (t.recInProof T) (arithmeticActionImpl t T) := IsRationalTensorRestriction.sub' (inlInr_104 t) (arithmeticActionIdentity_21 t T)

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory

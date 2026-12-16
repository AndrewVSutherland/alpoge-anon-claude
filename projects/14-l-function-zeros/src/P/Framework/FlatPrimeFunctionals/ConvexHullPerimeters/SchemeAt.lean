module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLeLog

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] {G : ℝ}

theorem famProdIdentityLe (ψ : FamNodeData P B G) {S : FamImpl B Z' W' V X'} {T : FamImpl B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v))
    (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : FamImpl B Z' W' V X := fun z w x => T (fun b => e (z b)) (fun b => k (w b)) x
  have hU : U ≠ 0 := fun h0 => hS <| funext fun z => funext fun w => funext fun x =>
    (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) fun v => g v (x v))
  refine (ψ.res y ⟨fun v a b => if b = g v a then 1 else 0, fun z w x => ?_⟩ hS).trans
    (ψ.step y ⟨fun _ => e.symm, fun _ _ w => k w, fun _ _ _ => 1, fun z w x => ?_⟩ hU)
  · rw [h, prodIdentity_8 (fun _ _ => 1) g]
    simp [U]
  · rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · exact fun z' _ hz => if_neg fun h' => hz (funext fun b => e.symm_apply_eq.1 (h' b))
    · simp

variable (D : NodePosSigmaData B)

abbrev OptionCarrier : Type := {a : D.A // D.optionInProof a = none} ⊕ D.J

def elimNode : OptionCarrier D → B := Sum.elim (fun a => D.node a) D.nodeDist

abbrev IdealIndRenameBindData (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def hparImpl : OptionCarrier D → IdealIndRenameBindData D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (FrameCondition TrdegOverCondition : Type) (Dc : D.J → Type)

@[reducible] def setoidMembership_2 (X : V → Type) : IdealIndRenameBindData D V → Type :=
  setoidMembership (setoidMembership X (setoidMembership (fun _ => FrameCondition) (setoidMembership Dc fun _ => TrdegOverCondition))) fun j => FrameCondition × Dc j × TrdegOverCondition

def schemeAt (T : FamImpl B Z W V X) : FamImpl B (Z × FrameCondition) W (IdealIndRenameBindData D V) (setoidMembership_2 D FrameCondition TrdegOverCondition Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.optionInProof a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.nodeDist j)).2, x (.inl (.inr (.inr (.inl j)))),
        x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def topIdentity : D.J ⊕ D.J → Bool → IdealIndRenameBindData D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def elimInl_9 : V ⊕ OptionCarrier D → IdealIndRenameBindData D V := Sum.elim (fun v => .inl (.inl v)) (hparImpl D)

variable [Fintype FrameCondition] [Nonempty FrameCondition] [Fintype TrdegOverCondition] [Nonempty TrdegOverCondition] [∀ j, Fintype (Dc j)]
  [∀ j, Nonempty (Dc j)]

instance instSetoidMembership (p : IdealIndRenameBindData D V) : Fintype (setoidMembership_2 D FrameCondition TrdegOverCondition Dc X p) :=
  inferInstanceAs (Fintype (setoidMembership (setoidMembership X (setoidMembership (fun _ => FrameCondition) (setoidMembership Dc fun _ => TrdegOverCondition)))
    (fun j => FrameCondition × Dc j × TrdegOverCondition) p))

open Classical in
def famSetoidMembership_2 (T : FamImpl B Z W V X) : FamImpl B ((Z × FrameCondition) × Unit) (W × Unit) (IdealIndRenameBindData D V) fun _ =>
    (∀ p, setoidMembership X (fun _ : OptionCarrier D => FrameCondition) p) × ∀ e, setoidMembership Dc (fun _ : D.J => TrdegOverCondition) e :=
  ((T.famSetoidMembership (elimNode D) fun _ => (univ : Finset FrameCondition)).push (elimInl_9 D)).kroneckerMapEqTrace
    (FamImpl.famInProof_6 B (logIdentity (topIdentity D) (setoidMembership Dc fun _ => TrdegOverCondition)))

def zXConditionY : ∀ p : IdealIndRenameBindData D V, (∀ p, setoidMembership X (fun _ : OptionCarrier D => FrameCondition) p) ×
    (∀ e, setoidMembership Dc (fun _ : D.J => TrdegOverCondition) e) → setoidMembership_2 D FrameCondition TrdegOverCondition Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c =>
    if h : D.optionInProof a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary FrameCondition
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem schemeAtIdentity (T : FamImpl B Z W V X) (z w x) : famSetoidMembership_2 D FrameCondition TrdegOverCondition Dc T z w x =
    schemeAt D FrameCondition TrdegOverCondition Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => zXConditionY D FrameCondition TrdegOverCondition Dc p (x p) := by
  classical
  simp only [famSetoidMembership_2, schemeAt, FamImpl.kroneckerMapEqTrace, FamImpl.push, FamImpl.famSetoidMembership, FamImpl.famInProof_6, ArithmeticProofFramework.tensorKroneckerProduct, ArithmeticProofFramework.push, logIdentity,
    mem_univ, implies_true, true_and, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · have := h1 (.inl ⟨a, ha⟩)
    simp only [zXConditionY, dif_pos ha]
    exact this
  · exact Prod.ext (h1 (.inr j)) (Prod.ext (h2 (.inl j)).symm (h2 (.inr j)))
  · rintro (⟨a, ha⟩ | j)
    · have := h1 a ha
      simp only [zXConditionY, dif_pos ha] at this
      exact this
    · exact congrArg Prod.fst (h2 j)
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)

omit [Fintype B][DecidableEq B][Fintype Z][Fintype W][Fintype V][DecidableEq V][∀v,Fintype (X v)] in
theorem nodeNeZero_3 {A : Type} {T : FamImpl B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.famSetoidMembership node (fun _ => (univ : Finset FrameCondition)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  have m := Classical.arbitrary FrameCondition
  refine Function.ne_iff.2 ⟨fun b => (z b, m), Function.ne_iff.2 ⟨w, Function.ne_iff.2
    ⟨Sum.rec (motive := fun p => setoidMembership X (fun _ => FrameCondition) p) x fun _ => m, ?_⟩⟩⟩
  simp only [FamImpl.famSetoidMembership]
  rw [if_pos ⟨fun _ => mem_univ _, fun _ => rfl⟩]
  exact hx

theorem pushNeZero_3 {V' : Type} [Fintype V'] [DecidableEq V'] {T : FamImpl B Z W V X} (h0 : T ≠ 0)
    (f : V → V') : T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨z, Function.ne_iff.2 ⟨w, ArithmeticProofFramework.pushNeZero hw f⟩⟩

theorem setoidMembershipGt : ∀ e, Nonempty (setoidMembership Dc (fun _ : D.J => TrdegOverCondition) e) := by
  rintro (j | j)
  · exact inferInstanceAs (Nonempty (Dc j))
  · exact inferInstanceAs (Nonempty TrdegOverCondition)

open Classical in
theorem logIdentityTopIdentity : logIdentity (topIdentity D (V := V)) (setoidMembership Dc fun _ => TrdegOverCondition) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ e => (setoidMembershipGt D TrdegOverCondition Dc e).some, by simp [logIdentity]⟩

theorem frameConditionNeZero {T : FamImpl B Z W V X} (h0 : T ≠ 0) : famSetoidMembership_2 D FrameCondition TrdegOverCondition Dc T ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ :=
    Function.ne_iff.1 (pushNeZero_3 (nodeNeZero_3 FrameCondition h0 (elimNode D)) (elimInl_9 D))
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨fun b => (z b, ()), Function.ne_iff.2
    ⟨fun b => (w b, ()), ArithmeticProofFramework.valueNeZero_9 hw (logIdentityTopIdentity D TrdegOverCondition Dc)⟩⟩

theorem schemeAtNeZero {T : FamImpl B Z W V X} (h0 : T ≠ 0) : schemeAt D FrameCondition TrdegOverCondition Dc T ≠ 0 := fun h =>
  frameConditionNeZero D FrameCondition TrdegOverCondition Dc h0 <| funext fun z => funext fun w => funext fun x =>
    (schemeAtIdentity D FrameCondition TrdegOverCondition Dc T z w x).trans (congrFun (congrFun (congrFun h _) _) _)

theorem inlLeSchemeAt (hG : 0 < G) (ψ : FamNodeData P B G) {F : TensorValuation P} (hF : ψ.StrictDerivationCondition F id id)
    {T : FamImpl B Z W V X} (h0 : T ≠ 0) (π : IdealIndRenameBindData D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // elimNode D h = b} => π (hparImpl D h)) * Real.log (Fintype.card FrameCondition) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) *
          Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card TrdegOverCondition)) ≤
      ψ.val (schemeAt D FrameCondition TrdegOverCondition Dc T) π := by
  classical
  haveI := setoidMembershipGt D TrdegOverCondition Dc
  have hL := nodeNeZero_3 FrameCondition h0 (elimNode D)
  have hW : FamImpl.famInProof_6 B (logIdentity (topIdentity D (V := V)) (setoidMembership Dc fun _ => TrdegOverCondition)) ≠ 0 := fun h =>
    logIdentityTopIdentity D TrdegOverCondition Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ elimInl_9 D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (hparImpl D h) :=
    funext fun p => by cases p <;> rfl
  have e4 := hF (logIdentity (topIdentity D (V := V)) (setoidMembership Dc fun _ => TrdegOverCondition)) π
  rw [Function.id_comp] at e4
  refine le_trans (le_of_eq ?_) (famProdIdentityLe ψ (Equiv.prodUnique (Z × FrameCondition) Unit) Prod.fst
    (zXConditionY D FrameCondition TrdegOverCondition Dc) (schemeAtIdentity D FrameCondition TrdegOverCondition Dc T) (frameConditionNeZero D FrameCondition TrdegOverCondition Dc h0) π)
  rw [famSetoidMembership_2, ψ.mul π (pushNeZero_3 hL _) hW, ψ.push _ π hL, hπ,
    ψ.nodeIdentity hG h0 _ _ _ (fun _ => (univ : Finset FrameCondition)) fun _ => univ_nonempty,
    e4, F.logIdentity, Fintype.sum_sum_type, card_univ, sum_mul, sum_add_distrib]
  rfl

end ArithmeticProofFramework.FlatRealization.UnusedSectionVarsConvexHullTheory

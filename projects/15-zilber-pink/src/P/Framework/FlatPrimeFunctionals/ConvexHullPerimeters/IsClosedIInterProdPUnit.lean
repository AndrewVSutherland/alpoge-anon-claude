module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.LimDefault
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Cone

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

structure FamIsClosedIInterData (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [zMod_35 : Fintype Z]
  [hSubRel : Fintype W]
  [gramInProof : Fintype V]
  [gramInProof_2 : DecidableEq V]
  [hFinitePlaceIdentity : ∀ v, Fintype (X v)]
  T : FamImpl B Z W V X
  y : V → P

attribute [instance] FamIsClosedIInterData.zMod_35 FamIsClosedIInterData.hSubRel FamIsClosedIInterData.gramInProof FamIsClosedIInterData.gramInProof_2 FamIsClosedIInterData.hFinitePlaceIdentity

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem reflDetLog [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) :
    ZXCondition (submoduleMemSubring B c) y (submoduleMemSubring B c') y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ZXCondition.zXConditionY_2 (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (ProdCoeSortCondition.detLog (p := p) fun _ _ _ _ _ _ => rfl) fun _ _ _ => ?_
  simp [submoduleMemSubring, FamImpl.famInProof_6, detIdentity_4, h]

namespace FamIsClosedIInterData

instance : Mul (FamIsClosedIInterData P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, setoidMembership S.X T.X, famInProof_8 S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (FamIsClosedIInterData P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, submoduleMemSubring B 1, Empty.elim⟩⟩

abbrev existsEncArr (S : FamIsClosedIInterData P B) (T : FamImpl B S.Z S.W S.V S.X) : FamIsClosedIInterData P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : FamIsClosedIInterData P B) : Prop := ZXCondition S.T S.y T.T T.y

def size (S : FamIsClosedIInterData P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : FamIsClosedIInterData P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := ZXCondition.trans h h'
theorem Le.pivotInProof (h : S.Le T) (U : FamIsClosedIInterData P B) : (U * S).Le (U * T) := ZXCondition.zXConditionFam_2 h
theorem zXCondition_11 (S T : FamIsClosedIInterData P B) : (S * T).Le (T * S) := ZXCondition.zXConditionFam_6
theorem Le.zXCondition (h : S.Le T) (U : FamIsClosedIInterData P B) : (S * U).Le (T * U) := ZXCondition.zXConditionFam h

theorem equivProdAssoc (S T U : FamIsClosedIInterData P B) : (S * T * U).Le (S * (T * U)) :=
  ZXCondition.zXConditionY (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => linearIndependentIdentity (fun v => a (.inl (.inl v)))
      (linearIndependentIdentity (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem zXCondition_10 (S T U : FamIsClosedIInterData P B) : (S * (T * U)).Le (S * T * U) :=
  (zXCondition_11 S _).trans <| (equivProdAssoc T U S).trans <| (zXCondition_11 T _).trans <|
    (equivProdAssoc U S T).trans (zXCondition_11 U _)

theorem actInProof_10 (S T U : FamIsClosedIInterData P B) : (S * (T * U)).Le (T * (S * U)) :=
  (zXCondition_10 S T U).trans <| ((zXCondition_11 S T).zXCondition U).trans (equivProdAssoc T S U)

theorem equivProdPUnit (S : FamIsClosedIInterData P B) : (S * 1).Le S :=
  ZXCondition.zXConditionY (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem equivProdPUnit_2 (S : FamIsClosedIInterData P B) : S.Le (S * 1) :=
  ZXCondition.zXConditionY (Equiv.prodPUnit _).symm (·, ()) (g := fun a => linearIndependentIdentity a fun _ => ())
    (fun v _ _ H => by rcases v with v | v; exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem zXCondition_9 (S : FamIsClosedIInterData P B) : (1 * S).Le S := (zXCondition_11 1 S).trans (equivProdPUnit S)
theorem zXCondition_7 (S : FamIsClosedIInterData P B) : S.Le (1 * S) := (equivProdPUnit_2 S).trans (zXCondition_11 S 1)

theorem evalIdentity_77 [Nonempty P] (S : FamIsClosedIInterData P B) (i c) : (S.existsEncArr (evalIdentity_2 i c)).Le 1 :=
  (zXConditionEvalIdentity i c S.y Empty.elim).trans (reflDetLog c one_ne_zero _)

theorem logBound_2 [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := iffNeIffZeroApply.1 h
  exact (reflDetLog 1 hx _).trans (zXCondition_8 _ _ _ z w x)

end FamIsClosedIInterData

structure MonoFamIsClosedIInterData (f : FamIsClosedIInterData P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : FamIsClosedIInterData P B) (T T' : FamImpl B S.Z S.W S.V S.X),
    f (S.existsEncArr (T + T')) ≤ f (S.existsEncArr T) + f (S.existsEncArr T')

theorem MonoFamIsClosedIInterData.congr {f : FamIsClosedIInterData P B → ℝ} (h : MonoFamIsClosedIInterData f) {S T : FamIsClosedIInterData P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem MonoFamIsClosedIInterData.sizeBound_3 [Nonempty P] {f : FamIsClosedIInterData P B → ℝ} (h : MonoFamIsClosedIInterData f) (S : FamIsClosedIInterData P B) :
    f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.existsEncArr (∑ i ∈ s, evalIdentity_2 i (S.T i.1 i.2.1 i.2.2))) ≤ (s.card + 1) * f 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.mono (S.existsEncArr 0) 1 ZXCondition.aevalIff
    | insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have := h.add S (evalIdentity_2 a (S.T a.1 a.2.1 a.2.2)) (∑ i ∈ s, evalIdentity_2 i (S.T i.1 i.2.1 i.2.2))
      have := h.mono _ _ (FamIsClosedIInterData.evalIdentity_77 S a (S.T a.1 a.2.1 a.2.2))
      push_cast
      linarith
  have := key univ
  rw [← tEqEvalIdentity S.T, card_univ] at this
  exact this

theorem coneGtSize [Nonempty P] :
    MulUnusedSectionVarsTheory.Cone (fun S : FamIsClosedIInterData P B => (S.size + 1 : ℝ)) {f | MonoFamIsClosedIInterData f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : MonoFamIsClosedIInterData g) => hg.nonneg S) hf,
      fun S T h => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : MonoFamIsClosedIInterData g) => hg.mono S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : MonoFamIsClosedIInterData g) => hg.add S T T') hf⟩
  add f (hf : MonoFamIsClosedIInterData f) g (hg : MonoFamIsClosedIInterData g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : MonoFamIsClosedIInterData f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : MonoFamIsClosedIInterData f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.pivotInProof S),
    fun U T T' => by
      have e : famInProof_8 S.T (T + T') = famInProof_8 S.T T + famInProof_8 S.T T' := by
        funext z w x; simp only [famInProof_8, singleIdentity_2, Pi.add_apply, mul_add]
      have := hf.add (S * U) (famInProof_8 S.T T) (famInProof_8 S.T T')
      rw [← e] at this
      exact this⟩
  comm f (hf : MonoFamIsClosedIInterData f) S T U := hf.congr (FamIsClosedIInterData.actInProof_10 S T U) (FamIsClosedIInterData.actInProof_10 T S U)
  one f (hf : MonoFamIsClosedIInterData f) S := hf.congr (FamIsClosedIInterData.equivProdPUnit S) (FamIsClosedIInterData.equivProdPUnit_2 S)
  valuationLePow f (hf : MonoFamIsClosedIInterData f) U := ⟨hf.nonneg U, hf.sizeBound_3 U⟩

theorem logIdentity_36 [Nonempty P] {G : ℝ} (hG : 0 < G) {g : FamIsClosedIInterData P B → ℝ} (h : MonoFamIsClosedIInterData g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : FamNodeData P B G, ∀ S : FamIsClosedIInterData P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have oneLeA_2 : ∀ S : FamIsClosedIInterData P B, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.mono _ _ (FamIsClosedIInterData.logBound_2 hS)
  obtain ⟨v, hvImpl⟩ : ∃ v : FamIsClosedIInterData P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S : FamIsClosedIInterData P B, S.T ≠ 0 → v S = G * Real.log (g S) := fun S hS =>
    (hvImpl S).trans (if_neg hS)
  have evalDistinct : ∀ S T : FamIsClosedIInterData P B, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (ZXCondition.lamNeZero hST hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_pos.trans_le (oneLeA_2 S hS)) (h.mono _ _ hST)) hG.le
  have matrixInProof_91 : ∀ S T : FamIsClosedIInterData P B, S.Le T → T.Le S → T.T ≠ 0 → v S = v T := fun S T h2 h3 hT =>
    le_antisymm (evalDistinct S T h2 (ZXCondition.lamNeZero h3 hT)) (evalDistinct T S h3 hT)
  have zModMatrix : ∀ S U R : FamIsClosedIInterData P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (ZXCondition.lamNeZero h3 (famNeZero hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (zero_lt_one.trans_le (oneLeA_2 S hS)).ne' (zero_lt_one.trans_le (oneLeA_2 U hU)).ne',
      mul_add]
  have ex : ∀ S : FamIsClosedIInterData P B, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (oneLeA_2 S hS))]
  refine ⟨{ val := fun T y => v ⟨_, _, _, _, T, y⟩
            zero := fun _ => (hvImpl _).trans (if_pos rfl)
            res := fun _ hST hS => evalDistinct _ _ (ZXCondition.zXCondition_2 hST) hS
            step := fun _ hST hS => evalDistinct _ _ (ZXCondition.zXCondition_6 hST) hS
            mul := fun y hS hT => zModMatrix _ _ _ (zXConditionFam_4 _ _ y) (zXConditionFam_3 _ _ y) hS hT
            push := fun f T y hT => by apply matrixInProof_91; exacts [zXConditionPush f T y, pushInProof_3 f T y, hT]
            rulesCondition := ?one, add := ?add }, vS⟩
  case one =>
    intro V X _ _ _ T y hy
    beta_reduce
    by_cases h0 : FamImpl.famInProof_6 B T = 0
    · exact (hvImpl _).trans (if_pos h0)
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨v₀⟩ => ⟨y v₀, (hy · v₀)⟩
    have hle := (h.mono ⟨_, _, _, _, FamImpl.famInProof_6 B T, y⟩ 1 (ZXCondition.zXConditionY_2 (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (ProdCoeSortCondition.detLog (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = (∏ _ : B, (1 : ℚ)) * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp [Fintype.sum_unique])).trans_eq h1
    rw [vS _ h0, le_antisymm hle (oneLeA_2 _ h0), Real.log_one, mul_zero]
  case add =>
    intro Z W V X _ _ _ _ _ S T y hS hT hST
    beta_reduce
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end ArithmeticProofFramework.FlatRealization.TensorFamilyValuation

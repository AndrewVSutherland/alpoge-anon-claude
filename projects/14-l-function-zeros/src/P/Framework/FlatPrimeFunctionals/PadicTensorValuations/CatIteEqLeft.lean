module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.FinrankBoundIffToSubring
import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.IteApplyRes

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory
variable {V : Type} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

theorem sSupBound_16 (φ : GNonnegMonoGNonnegData V) {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (f : ∀ v, X v → Y v) (p : ∀ v, X v → Prop)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => f v (x v))
    (h2 : ∀ x, ¬(∀ v, p v (x v)) → S x = 0) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} (hw : ∀ v a, ws v a ≤ wt v (f v a)) :
    φ.sSupInProof_2 S ws ≤ φ.sSupInProof_2 T wt := by
  have h : PolynomialCondition S (fun x => ∑ v, ws v (x v)) T fun z => ∑ v, wt v (z v) :=
    (PolynomialCondition.reflImpl _ _).comapSubmodule f p h1 h2 fun x _ => sum_le_sum fun v _ => hw v (x v)
  refine φ.sBound_5 h0 fun n τ hp => φ.addLeMul_5 (PolynomialCondition.zMemRange (fun _ a => a) ws ?_) hp
  simpa only [sum_comm (γ := Fin n)] using h.finrankEqSubmodule n

structure InjInjectiveCatData (V : Type) : Type 1 where
  U : Type
  X : Type
  [catInProof : Fintype U]
  [hFinitePlaceIdentity : Fintype X]
  c : U → ℚ
  l : U → V → X
  inj : Function.Injective l

attribute [instance] InjInjectiveCatData.catInProof InjInjectiveCatData.hFinitePlaceIdentity

namespace InjInjectiveCatData
variable (N : InjInjectiveCatData V)

def evalEqSum (z : V → N.X) : ℚ := open Classical in ∑ u, if z = N.l u then N.c u else 0

theorem sumEqSingleIteEqRightEq (u : N.U) : N.evalEqSum (N.l u) = N.c u := by
  rw [evalEqSum, sum_eq_single u (fun u' _ h => ite_eq_right fun h' => h (N.inj h').symm) (by simp)]
  exact ite_eq_left rfl

variable {N} in
theorem zIdentity_29 {z : V → N.X} (h : N.evalEqSum z ≠ 0) : ∃ u, z = N.l u := by
  rw [evalEqSum] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, iteNeRightIff hu⟩

variable {N} in
theorem valueNeZero_31 (h : ∃ u, N.c u ≠ 0) : N.evalEqSum ≠ 0 := by
  obtain ⟨u, hu⟩ := h
  exact fun h0 => hu ((N.sumEqSingleIteEqRightEq u).symm.trans (congrFun h0 _))

def val (φ : GNonnegMonoGNonnegData V) (o : V) (w : N.X → ℝ) : ℝ := φ.sSupInProof_2 N.evalEqSum fun v a => if v = o then w a else 0

variable {N} {N' : InjInjectiveCatData V} (φ : GNonnegMonoGNonnegData V) (o : V)

theorem addBound_90 (h0 : ∃ u, N.c u ≠ 0) {w w' : N.X → ℝ} {c : ℝ}
    (h : ∀ u, w (N.l u o) ≤ w' (N.l u o) + c) :
    N.val φ o w ≤ N.val φ o w' + c := by
  refine φ.sSupBound_3 (valueNeZero_31 h0) fun x hx => ?_
  obtain ⟨u, rfl⟩ := zIdentity_29 hx
  simpa using h u

private theorem injectiveInProof_242 {e : N'.U → N.U}
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v) :
    Function.Injective e :=
  fun u u' h => N'.inj (funext fun v => hl u u' v (by rw [h]))

theorem valuationLeMul_2 (e : N'.U → N.U) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v → N'.l u v = N'.l u' v)
    (hk : ∀ u, (∀ v, ∃ u', N.l (e u') v = N.l u v) → u ∈ Set.range e) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) ≤ w (N.l (e u) o)) :
    N'.val φ o w' ≤ N.val φ o w := by
  classical
  have he := injectiveInProof_242 hl
  have key : ∀ x u, (∀ v, ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v) ↔
      ∃ u', e u' = u ∧ x = N'.l u' := by
    refine fun x u => ⟨fun h => ?_, fun ⟨u', hu, hx⟩ v => ⟨u', by rw [hx], by rw [hu]⟩⟩
    obtain ⟨u', rfl⟩ := hk u fun v => (h v).imp fun _ h => h.2
    refine ⟨u', rfl, funext fun v => ?_⟩
    obtain ⟨u'', h1, h2⟩ := h v
    rw [← h1]
    exact hl _ _ v h2
  refine φ.sSupBound (fun v a b => if ∃ u, N'.l u v = a ∧ N.l (e u) v = b then 1 else 0)
    (fun x => ?_) (valueNeZero_31 h0) fun x z hz hA => ?_
  · have hp : ∀ u, (∏ v, ((if ∃ u', N'.l u' v = x v ∧ N.l (e u') v = N.l u v then 1 else 0 : ℤ)
        : ℚ)) = if ∃ u', e u' = u ∧ x = N'.l u' then 1 else 0 := fun u => by
      push_cast
      rw [Fintype.prod_boole]
      exact hqEq (key x u)
    simp only [applyTensorMaps, evalEqSum, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true, hp]
    refine Fintype.sum_of_injective e he _ _
      (fun u hu => by rw [ite_eq_right fun ⟨u', h1, _⟩ => hu ⟨u', h1⟩, zero_mul]) fun u' => ?_
    by_cases hx : x = N'.l u' <;> simp [hx, he.eq_iff, hc]
  · obtain ⟨u, rfl⟩ := zIdentity_29 hz
    obtain ⟨u', rfl, rfl⟩ := (key x u).1 fun v => (ite_ne_right_iff.1 (hA v)).1
    simpa using hw u'

theorem aevalEqC (e : N'.U → N.U) (hs : Function.Surjective e) (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := injectiveInProof_242 fun u u' v => (hl u u' v).1
  have hi := Function.surjInv_eq hs
  refine le_antisymm (valuationLeMul_2 φ o e hc (fun u u' v => (hl u u' v).1) (fun u _ => hs u) h0
    fun u => (hw u).le) (valuationLeMul_2 φ o (Function.surjInv hs) (fun u => by rw [← hc, hi])
    (fun u u' v h => ?_) (fun u _ => ⟨e u, he (hi _)⟩) ?_ fun u => le_of_eq (by rw [hw, hi]))
  · rw [← hi u, ← hi u']
    exact (hl _ _ v).2 h
  · obtain ⟨u, hu⟩ := h0
    exact ⟨e u, by rwa [hc]⟩

theorem injectiveInjEq (e : N'.U → N.U) (hs : ∀ u ∉ Set.range e, N.c u = 0)
    (hc : ∀ u, N.c (e u) = N'.c u)
    (hl : ∀ u u' v, N.l (e u) v = N.l (e u') v ↔ N'.l u v = N'.l u' v) (h0 : ∃ u, N'.c u ≠ 0)
    {w' : N'.X → ℝ} {w : N.X → ℝ} (hw : ∀ u, w' (N'.l u o) = w (N.l (e u) o)) :
    N'.val φ o w' = N.val φ o w := by
  have he := injectiveInProof_242 fun u u' v => (hl u u' v).1
  let N₀ : InjInjectiveCatData V := { U := N'.U, X := N.X, c := N'.c, l := N.l ∘ e, inj := N.inj.comp he }
  have ht : N₀.evalEqSum = N.evalEqSum := funext fun z => by
    unfold evalEqSum
    exact Fintype.sum_of_injective e he _ _ (fun u hu => by simp [hs u hu])
      fun u => by simp [N₀, hc]
  rw [aevalEqC φ o (N := N₀) (N' := N') id Function.surjective_id (fun _ => rfl) hl h0 hw]
  exact congrArg (fun T => φ.sSupInProof_2 T _) ht

section cat
variable {M : Type} [Fintype M] [DecidableEq M] (N) (b : N.X → Bool) {o} {S : Finset V}
  (ho : o ∈ S) (m₀ : M)

include ho in
theorem injectiveGt_14 : Function.Injective fun (p : {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀})
    (v : V) => (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀) := by
  intro p q h
  have h' := fun v => Prod.ext_iff.1 (congrFun h v)
  exact Subtype.ext (Prod.ext (N.inj (funext fun v => (h' v).1)) (by simpa [ho] using (h' o).2))

def cat : InjInjectiveCatData V where
  U := {p : N.U × M // b (N.l p.1 o) ∨ p.2 = m₀}
  X := N.X × M
  c p := N.c p.1.1
  l p v := (N.l p.1.1 v, if v ∈ S then p.1.2 else m₀)
  inj := N.injectiveGt_14 b ho m₀

variable {N b} (hb : ∀ u v, b (N.l u v) = b (N.l u o))

private theorem catIdentity_2 (p : (N.cat b ho m₀).U) :
    finrankBoundIffToSubring (fun _ => b) o S m₀ N.evalEqSum ((N.cat b ho m₀).l p) = N.c p.1.1 := by
  obtain ⟨⟨u, m⟩, hp⟩ := p
  dsimp only at hp
  simp only [finrankBoundIffToSubring, cat, sumEqSingleIteEqRightEq]
  split_ifs with h1 h2
  · rw [equalityTensor, ite_eq_left fun a ha c hc => by simp [ha, hc], mul_one]
  · rw [mul_one]
  · exact absurd (fun v => by simp [hp.resolve_left h1]) h2

include hb in
private theorem catIdentity (x : V → N.X × M) (hx : ∀ v, v ∉ S → b (x v).1 → (x v).2 = m₀) :
    (N.cat b ho m₀).evalEqSum x = finrankBoundIffToSubring (fun _ => b) o S m₀ N.evalEqSum x := by
  by_cases hc : ∃ p, x = (N.cat b ho m₀).l p
  · obtain ⟨p, rfl⟩ := hc
    rw [sumEqSingleIteEqRightEq, catIdentity_2]
    rfl
  have h1 : (N.cat b ho m₀).evalEqSum x = 0 := by_contra fun h => hc (zIdentity_29 h)
  rw [h1, eq_comm]
  by_contra hm
  apply hc
  simp only [finrankBoundIffToSubring] at hm
  obtain ⟨u, hu⟩ := zIdentity_29 (left_ne_zero_of_mul hm)
  have h2 := right_ne_zero_of_mul hm
  have hxv : ∀ v, (x v).1 = N.l u v := fun v => congrFun hu v
  split_ifs at h2 with hb0Impl hm0
  · refine ⟨⟨(u, (x o).2), Or.inl (by rw [← hxv]; exact hb0Impl)⟩,
      funext fun v => Prod.ext (hxv v) ?_⟩
    unfold equalityTensor at h2
    by_cases hvImpl : v ∈ S
    · simpa [cat, hvImpl] using (iteNeRightIff h2) v hvImpl o ho
    · simpa [cat, hvImpl] using hx v hvImpl (by rw [hxv v, hb u v, ← hxv o]; exact hb0Impl)
  · exact ⟨⟨(u, m₀), Or.inr rfl⟩, funext fun v => Prod.ext (hxv v) (by simp [cat, hm0 v])⟩
  · exact absurd rfl h2

include hb in
theorem catEqLog (h0 : ∃ u, N.c u ≠ 0) (w : N.X → ℝ) :
    (N.cat b ho m₀).val φ o (fun a => w a.1) =
      N.val φ o fun a => w a + if b a then φ.g S * Real.log (Fintype.card M) else 0 := by
  have hT := valueNeZero_31 h0
  obtain ⟨u₀, minimalPeriodInProof⟩ := h0
  have e1 : (N.cat b ho m₀).val φ o (fun a => w a.1) =
      φ.sSupInProof_2 (finrankBoundIffToSubring (fun _ => b) o S m₀ N.evalEqSum) fun v a => if v = o then w a.1 else 0 := by
    refine le_antisymm (sSupBound_16 φ (fun _ a => a) (fun v a => v ∉ S → b a.1 → a.2 = m₀)
      (fun x hx => catIdentity ho m₀ hb x hx) (fun x hx => by_contra fun h => hx ?_)
      (valueNeZero_31 ⟨⟨(u₀, m₀), Or.inr rfl⟩, minimalPeriodInProof⟩) fun _ _ => le_rfl)
      (φ.sSupBound_2 (fun v a => (a.1, if v ∉ S ∧ b a.1 then m₀ else a.2)) (fun x => ?_)
        (valueNeZero_139 hT) fun _ _ => le_rfl)
    · obtain ⟨p, rfl⟩ := zIdentity_29 h
      intro v hvImpl _
      simp [cat, hvImpl]
    rw [catIdentity ho m₀ hb _ fun v hvImpl hbv => by simp_all]
    simp only [finrankBoundIffToSubring]
    by_cases h : N.evalEqSum (fun v => (x v).1) = 0
    · simp [h]
    obtain ⟨u, hu⟩ := zIdentity_29 h
    have hbx : ∀ v, b (x v).1 = b (x o).1 := fun v => by rw [congrFun hu v, congrFun hu o, hb]
    cases hbo : b (x o).1
    · simp [fun v => (hbx v).trans hbo]
    · simp (config := {contextual := true}) [hbo, equalityTensor]
  refine e1.trans ((logIdentity_40 φ hT (b := fun _ => b) (S := S) (m₀ := m₀)
    (fun x hx v => by obtain ⟨u, rfl⟩ := zIdentity_29 hx; exact hb u v)
    fun v a => if v = o then w a else 0).trans ?_)
  exact congrArg (φ.sSupInProof_2 N.evalEqSum)
    (funext fun v => funext fun a => by by_cases hvImpl : v = o <;> simp [hvImpl])

end cat
end InjInjectiveCatData
end ArithmeticProofFramework.FlatRealization.ArbitraryCatTheory

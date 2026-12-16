module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Matrix
public import Q.WittVectorsAndTensors.TensorValuationMetrics.Cone

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z]

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.trans {S : (V → X) → K} {T : (V → Y) → K} {R : (V → Z) → K}
    (h : MeasureSubgroupEquivCondition S T) (h' : MeasureSubgroupEquivCondition T R) : MeasureSubgroupEquivCondition S R := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y * B v y z, fun x => ?_⟩
  simp_rw [hA, hB, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul, Finset.prod_mul_distrib,
    mul_assoc]
  exact Finset.sum_comm

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.intermediateFieldGt {S : (V → X) → K} {T : (V → Y) → K} (a : V → X → K) (g : V → X → Y)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : MeasureSubgroupEquivCondition S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0, fun x => by
    simp [h, Finset.prod_ite_zero, ← funext_iff]⟩

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.sub' {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (h : ∀ x, S x = T fun v => g v (x v)) : MeasureSubgroupEquivCondition S T := by
  exact MeasureSubgroupEquivCondition.intermediateFieldGt (fun _ _ => 1) g fun x => by simp [h]

lemma MeasureSubgroupEquivCondition.reflImpl (S : (V → X) → K) : MeasureSubgroupEquivCondition S S := by
  exact MeasureSubgroupEquivCondition.sub' (fun _ x => x) fun _ => rfl

omit [Fintype X] in
lemma MeasureSubgroupEquivCondition.detLog {S : (V → X) → K} {T : (V → Y) → K} (o : V) (a : X → K) (g : V → X → Y)
    (h : ∀ x, S x = a (x o) * T fun v => g v (x v)) : MeasureSubgroupEquivCondition S T := by
  exact MeasureSubgroupEquivCondition.intermediateFieldGt (fun v x => if v = o then a x else 1) g fun x => by simp [h]

def kroneckerMapEqTrace (S : (V → X) → K) (T : (V → Y) → K) (z : V → X × Y) : K :=
  S (fun v => (z v).1) * T fun v => (z v).2

lemma MeasureSubgroupEquivCondition.mul {X' Y' : Type} {S : (V → X') → K} {S' : (V → Y') → K} {T : (V → X) → K}
    {T' : (V → Y) → K} (h : MeasureSubgroupEquivCondition S T) (h' : MeasureSubgroupEquivCondition S' T') : MeasureSubgroupEquivCondition (kroneckerMapEqTrace S S') (kroneckerMapEqTrace T T') := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  refine ⟨fun v p q => A v p.1 q.1 * B v p.2 q.2, fun z => ?_⟩
  rw [kroneckerMapEqTrace, hA, hB, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => X) fun _ => Y).symm
    _ _ fun p => ?_
  simp [kroneckerMapEqTrace, Equiv.arrowProdEquivProdArrow, Finset.prod_mul_distrib] <;> ring

def comapIdentity_2 (o : V) (G : X → (V → Y) → K) (z : V → X × Y) : K := G (z o).1 fun v => (z v).2

lemma MeasureSubgroupEquivCondition.sumGt_2 (o : V) (a : Y → X → K) (G : X → (V → Y) → K) :
    MeasureSubgroupEquivCondition (fun z : V → Y => ∑ t, a (z o) t * G t z) (comapIdentity_2 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · have : Nonempty V := ⟨o⟩
    exact ⟨0, fun z => by simp⟩
  refine ⟨fun v y p => if p = (if v = o then p.1 else t0, y) then
    (if v = o then a y p.1 else 1) else 0, fun z => ?_⟩
  refine Fintype.sum_of_injective (fun t v => (if v = o then t else t0, z v))
    (fun t1 t2 h => by simpa using congrFun h o) _ _ (fun w hw => ?_) fun t => ?_
  · by_contra hNeInProof
    refine hw ⟨(w o).1, funext fun v => ?_⟩
    have hvImpl := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeInProof) v (Finset.mem_univ v)
    dsimp only at hvImpl ⊢
    have hv' : w v = (if v = o then (w v).1 else t0, z v) :=
      Classical.byContradiction fun hc => hvImpl (if_neg hc)
    rw [hv']
    by_cases hvo : v = o <;> simp [hvo]
  · dsimp only [comapIdentity_2]
    rw [Fintype.prod_eq_single o]
    · simp
    intro v hvImpl
    simp [hvImpl]

lemma MeasureSubgroupEquivCondition.comapIdentity_14 (o : V) (a : Y → X → K) {G : X → (V → Y) → K} {S : (V → Y) → K}
    (h : ∀ z, S z = ∑ t, a (z o) t * G t z) : MeasureSubgroupEquivCondition S (comapIdentity_2 o G) := by
  rw [funext h]
  exact MeasureSubgroupEquivCondition.sumGt_2 o a G

open Classical in
noncomputable def adjoinEqTop (p : Prop) : K := if p then 1 else 0
lemma indepInProof_5 (p : Prop) [Decidable p] : (adjoinEqTop p : K) = if p then 1 else 0 := by
  by_cases hp : p <;> simp [adjoinEqTop, hp]
@[simp] lemma oneIdentity_4 : (adjoinEqTop True : K) = 1 := by
  simp [adjoinEqTop]
@[simp] lemma valueEqZero_75 : (adjoinEqTop False : K) = 0 := by
  simp [adjoinEqTop]
lemma mulIdentity_11 (p q : Prop) : (adjoinEqTop p * adjoinEqTop q : K) = adjoinEqTop (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [adjoinEqTop, hp, hq]
lemma prodIdentity (p : X → Prop) : (∏ i, adjoinEqTop (p i) : K) = adjoinEqTop (∀ i, p i) := by
  classical
  simp [indepInProof_5, Fintype.prod_boole]
@[simp] lemma sumEqCountP (a : X) (f : X → K) : ∑ i, adjoinEqTop (a = i) * f i = f a := by
  classical
  simp [indepInProof_5]
@[simp] lemma sumIdentity_4 (a : X) (f : X → K) : ∑ i, adjoinEqTop (i = a) * f i = f a := by
  classical
  simp [indepInProof_5]

structure DerivationConstLinOrdCases (K V : Type) : Type 1 where
  X : Type
  [fin : Fintype X]
  f : (V → X) → K
attribute [instance] DerivationConstLinOrdCases.fin
abbrev matrixInProof_26 (f : (V → X) → K) : DerivationConstLinOrdCases K V := ⟨X, f⟩
instance : Mul (DerivationConstLinOrdCases K V) := ⟨fun S T => matrixInProof_26 (kroneckerMapEqTrace S.f T.f)⟩
instance : One (DerivationConstLinOrdCases K V) := ⟨matrixInProof_26 fun _ : V → Unit => 1⟩
scoped notation:50 S:51 " ≼ " T:51 => MeasureSubgroupEquivCondition (DerivationConstLinOrdCases.f S) (DerivationConstLinOrdCases.f T)

private lemma mulIdentity_383 (S T : DerivationConstLinOrdCases K V) : (S * T).f = kroneckerMapEqTrace S.f T.f := rfl
private lemma oneIdentity_111 : (1 : DerivationConstLinOrdCases K V).f = fun _ => 1 := rfl

structure ProjectiveVarietiesCondition_2 (ψ : DerivationConstLinOrdCases K V → ℝ) : Prop where
  mono : ∀ S T, S ≼ T → ψ S ≤ ψ T
  add : ∀ (X : Type) [Fintype X] (F G : (V → X) → K), ψ (matrixInProof_26 (F + G)) ≤ ψ (matrixInProof_26 F) + ψ (matrixInProof_26 G)
  zero : ∀ (X : Type) [Fintype X], ψ (matrixInProof_26 (0 : (V → X) → K)) = 0

variable {ψ φ : DerivationConstLinOrdCases K V → ℝ}

lemma ProjectiveVarietiesCondition_2.finrankBound (h : ProjectiveVarietiesCondition_2 ψ) {S : (V → X) → K} {T : (V → Y) → K} (H : MeasureSubgroupEquivCondition S T) :
    ψ (matrixInProof_26 S) ≤ ψ (matrixInProof_26 T) := by
  exact h.mono (matrixInProof_26 S) (matrixInProof_26 T) H
lemma ProjectiveVarietiesCondition_2.intermediateFieldGt (h : ProjectiveVarietiesCondition_2 ψ) {S : (V → X) → K} {T : (V → Y) → K} (g : V → X → Y)
    (H : ∀ x, S x = T fun v => g v (x v)) : ψ (matrixInProof_26 S) ≤ ψ (matrixInProof_26 T) := by
  exact h.finrankBound (MeasureSubgroupEquivCondition.sub' g H)

lemma ProjectiveVarietiesCondition_2.mprInProof (h : ProjectiveVarietiesCondition_2 ψ) {ι : Type*} (s : Finset ι) (F : ι → (V → X) → K) :
    ψ (matrixInProof_26 (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (matrixInProof_26 (F i)) := by
  classical
  refine Finset.induction_on s (by simpa using (h.zero X).le) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (h.add X _ _).trans (add_le_add le_rfl ih)

lemma ProjectiveVarietiesCondition_2.infinitePlaceLeLogHeight (h : ProjectiveVarietiesCondition_2 ψ) {ι : Type*} [Fintype ι] {G : (V → X) → K} (F : ι → (V → X) → K)
    (hG : ∀ x, G x = ∑ i, F i x) {b : ℝ} (hb : ∀ i, ψ (matrixInProof_26 (F i)) ≤ b) :
    ψ (matrixInProof_26 G) ≤ Fintype.card ι * b := by
  obtain rfl : G = ∑ i, F i := funext fun x => by simp [hG]
  exact (h.mprInProof _ F).trans ((Finset.sum_le_sum fun i _ => hb i).trans (by simp))

variable [Inhabited V]

lemma ProjectiveVarietiesCondition_2.valueNonneg_3 (h : ProjectiveVarietiesCondition_2 ψ) (T) : 0 ≤ ψ T := by
  have := h.mono (matrixInProof_26 (0 : (V → T.X) → K)) T
    (MeasureSubgroupEquivCondition.detLog default (fun _ => 0) (fun _ x => x) fun x => by simp)
  rwa [h.zero] at this

open Classical in
lemma defaultProdMulDistribGt (F : (V → X) → K) (y : V → X) (T : (V → Y) → K) (t : V → Y) (ht : T t ≠ 0) :
    MeasureSubgroupEquivCondition (fun x => if x = y then F y else 0) T := by
  classical
  exact MeasureSubgroupEquivCondition.intermediateFieldGt (fun v x => if x = y v then (if v = default then F y / T t else 1) else 0)
    (fun v _ => t v) fun x => by
      by_cases hx : x = y <;> simp [hx, Finset.prod_ite_zero, ← funext_iff, div_mul_cancel₀ _ ht]

lemma ProjectiveVarietiesCondition_2.valuationLePow (h : ProjectiveVarietiesCondition_2 ψ) (T : DerivationConstLinOrdCases K V) : ψ T ≤ Fintype.card (V → T.X) * ψ 1 := by
  classical
  exact h.infinitePlaceLeLogHeight (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y =>
    h.mono _ 1 (defaultProdMulDistribGt T.f y (fun _ : V → Unit => 1) (fun _ => ()) one_ne_zero)

lemma coneCard : Cone (fun T : DerivationConstLinOrdCases K V => (Fintype.card (V → T.X) : ℝ)) {ψ | ProjectiveVarietiesCondition_2 ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun f hf U => ⟨hf.valueNonneg_3 U, hf.valuationLePow U⟩⟩
  · have e : {ψ : DerivationConstLinOrdCases K V → ℝ | ProjectiveVarietiesCondition_2 ψ} = {ψ | _} ∩ ({ψ | _} ∩ {ψ | _}) :=
      Set.ext fun ψ => ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    simp only [Set.ofPred_forall]
    refine .inter ?_ (.inter ?_ ?_) <;> repeat refine isClosed_iInter fun _ => ?_
    exacts [isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop),
      isClosed_eq (by fun_prop) (by fun_prop)]
  · intro f hf g hg
    refine ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h), ?_, ?_⟩
    · intro X _ F G
      simp only [Pi.add_apply]
      linarith [hf.add X F G, hg.add X F G]
    · intro X _
      simp [hf.zero, hg.zero]
  · intro f hf a ha
    refine ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha, ?_, ?_⟩
    · intro X _ F G
      exact (mul_le_mul_of_nonneg_left (hf.add X F G) ha).trans_eq (mul_add _ _ _)
    · intro X _
      simp [hf.zero]
  · intro f hf S
    refine ⟨fun U U' h => hf.mono _ _ (MeasureSubgroupEquivCondition.mul (MeasureSubgroupEquivCondition.reflImpl S.f) h), ?_, ?_⟩
    · intro X _ F G
      exact (hf.add _ (kroneckerMapEqTrace S.f F) (kroneckerMapEqTrace S.f G)).trans_eq'
        (congrArg (fun H => f (matrixInProof_26 H)) (funext fun z => (mul_add _ _ _).symm))
    · intro X _
      exact (congrArg (fun H => f (matrixInProof_26 H)) (funext fun z => mul_zero _)).trans (hf.zero _)
  · intro f hf S T U
    refine le_antisymm (hf.mono _ _ ?_) (hf.mono _ _ ?_) <;>
      exact MeasureSubgroupEquivCondition.sub' (fun _ p => (p.2.1, p.1, p.2.2)) fun x => by simp only [mulIdentity_383, kroneckerMapEqTrace]; ring
  · intro f hf S
    exact le_antisymm (hf.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ p => p.1) fun x => by simp [mulIdentity_383, kroneckerMapEqTrace, oneIdentity_111]))
      (hf.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ a => (a, ())) fun x => by simp [mulIdentity_383, kroneckerMapEqTrace, oneIdentity_111]))

structure submoduleAddSubmonoid (φ : DerivationConstLinOrdCases K V → ℝ) : Prop extends ProjectiveVarietiesCondition_2 φ where
  one : φ 1 = 1
  mul : ∀ S T, φ (S * T) = φ S * φ T

theorem ProjectiveVarietiesCondition_2.aevalIdentity_2 (h : ProjectiveVarietiesCondition_2 ψ) (h1 : ψ 1 = 1) (R : Set (ℝ × DerivationConstLinOrdCases K V × ℝ × DerivationConstLinOrdCases K V))
    (hR : ∀ r ∈ R, ∀ U, r.1 * ψ (r.2.1 * U) ≤ r.2.2.1 * ψ (r.2.2.2 * U)) :
    ∃ φ, submoduleAddSubmonoid φ ∧ ∀ r ∈ R, r.1 * φ r.2.1 ≤ r.2.2.1 * φ r.2.2.2 := by
  obtain ⟨φ, ⟨hφ, hRangeMembership⟩, h1Impl, hm⟩ := (coneCard.aevalEqRange R).finInf (f := ψ) ⟨h, hR⟩ h1
  refine ⟨φ, ⟨hφ, h1Impl, hm⟩, fun r hr => ?_⟩
  simpa [coneCard.one φ hφ] using hRangeMembership r hr 1

lemma submoduleAddSubmonoid.mul' (h : submoduleAddSubmonoid φ) (S : (V → X) → K) (T : (V → Y) → K) :
    φ (matrixInProof_26 (kroneckerMapEqTrace S T)) = φ (matrixInProof_26 S) * φ (matrixInProof_26 T) := by
  exact h.mul (matrixInProof_26 S) (matrixInProof_26 T)

lemma submoduleAddSubmonoid.logBound_2 (h : submoduleAddSubmonoid φ) (T : (V → X) → K) (t) (ht : T t ≠ 0) : 1 ≤ φ (matrixInProof_26 T) := by
  rw [← h.one]
  exact h.mono 1 (matrixInProof_26 T) (MeasureSubgroupEquivCondition.detLog (S := fun _ : V → Unit => (1 : K)) default (fun _ => (T t)⁻¹)
    (fun v _ => t v) fun x => by simp [ht])

lemma submoduleAddSubmonoid.logHeightLeFinrank_4 (h : submoduleAddSubmonoid φ) (o : V) (a : X → K) : φ (matrixInProof_26 fun z : V → X => a (z o)) ≤ 1 := by
  exact (h.mono _ 1 (MeasureSubgroupEquivCondition.detLog (T := fun _ : V → Unit => (1 : K)) o a (fun _ _ => ())
    fun x => by simp)).trans h.one.le

def finrankEqSubmodule (n : ℕ) (T : (V → X) → K) (z : V → Fin n → X) : K := ∏ i, T fun v => z v i

lemma submoduleAddSubmonoid.pow (h : submoduleAddSubmonoid φ) (T : (V → X) → K) (n : ℕ) : φ (matrixInProof_26 (finrankEqSubmodule n T)) = φ (matrixInProof_26 T) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm ((h.mono _ 1 (MeasureSubgroupEquivCondition.sub' (T := fun _ : V → Unit => (1 : K)) (fun _ _ => ())
      fun x => by simp [finrankEqSubmodule])).trans h.one.le) (h.logBound_2 _ (fun _ => Fin.elim0) (by simp [finrankEqSubmodule]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    exact le_antisymm (h.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ z => (z 0, Fin.tail z)) fun z => by
      simp [finrankEqSubmodule, kroneckerMapEqTrace, Fin.prod_univ_succ, Fin.tail]))
      (h.mono _ _ (MeasureSubgroupEquivCondition.sub' (fun _ p => Fin.cons p.1 p.2) fun z => by
        simp [finrankEqSubmodule, kroneckerMapEqTrace, Fin.prod_univ_succ]))

end MulUnusedSectionVarsTheory

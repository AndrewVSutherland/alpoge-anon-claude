module
public import P.Framework.DyadicCycleBound.EqualityGadgets.Guard

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace UnusedVariablesUnusedSectionVarsTheory

def elimEncodeBound : Bool ⊕ Unit → addMonoidAlgebra := Sum.elim some fun _ => none
def EncodeBoundActCondition (b : Bool ⊕ Unit → F) : Prop := ∃ s, ∀ t, b t = 1 ↔ t = s
def encodeBound_2 (act : Prop) (g : addMonoidAlgebra → submoduleInProof_3) (b : Bool ⊕ Unit → F) : submoduleInProof_3 :=
  adjoinEqTop ((act → EncodeBoundActCondition b) ∧ (¬ act → ∀ t, b t ≠ 1)) * ∏ t, if act ∧ b t = 1 then g (elimEncodeBound t) else 1

private lemma encodeBoundIdentity_4 {act : Prop} (ha : act) (g : addMonoidAlgebra → submoduleInProof_3) {b : Bool ⊕ Unit → F} (s : Bool ⊕ Unit)
    (hb : ∀ t, b t = 1 ↔ t = s) : encodeBound_2 act g b = g (elimEncodeBound s) := by
  unfold encodeBound_2
  rw [oneIdentity_2 ⟨fun _ => ⟨s, hb⟩, fun h => absurd ha h⟩, one_mul,
    prod_eq_single s (fun t _ ht => by simp [(hb t).not.2 ht]) (by simp)]
  simp [ha, (hb s).2 rfl]

private lemma encodeBoundEqZero_2 {act : Prop} (ha : act) (g : addMonoidAlgebra → submoduleInProof_3) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : encodeBound_2 act g b = 0 := by
  unfold encodeBound_2
  rw [valueEqZero_9, zero_mul]
  rintro ⟨h, -⟩
  obtain ⟨s, hs⟩ := h ha
  exact hb s ((hs s).2 rfl)

private lemma encodeBoundEqOne {act : Prop} (ha : ¬ act) (g : addMonoidAlgebra → submoduleInProof_3) {b : Bool ⊕ Unit → F}
    (hb : ∀ t, b t ≠ 1) : encodeBound_2 act g b = 1 := by
  unfold encodeBound_2
  rw [oneIdentity_2 ⟨fun h => absurd h ha, fun _ => hb⟩, one_mul]
  simp [ha]

private lemma encodeBoundEqZero_4 {act : Prop} (ha : ¬ act) (g : addMonoidAlgebra → submoduleInProof_3) {b : Bool ⊕ Unit → F} (t : Bool ⊕ Unit)
    (hb : b t = 1) : encodeBound_2 act g b = 0 := by
  unfold encodeBound_2
  rw [valueEqZero_9 fun h => h.2 ha t hb, zero_mul]

private lemma encodeBoundEqZero_3 (act : Prop) (g : addMonoidAlgebra → submoduleInProof_3) {b : Bool ⊕ Unit → F} {t t' : Bool ⊕ Unit} (ht : t ≠ t')
    (h : b t = 1) (h' : b t' = 1) : encodeBound_2 act g b = 0 := by
  unfold encodeBound_2
  rw [valueEqZero_9, zero_mul]
  rintro ⟨h2, h3⟩
  by_cases ha : act
  · obtain ⟨s, hs⟩ := h2 ha
    exact ht (((hs _).1 h).trans ((hs _).1 h').symm)
  · exact h3 ha _ h

lemma encodeBoundEqZero (act : Prop) (g : addMonoidAlgebra → submoduleInProof_3) {b : Bool ⊕ Unit → F} (h0 : b (.inl false) = 1)
    (h1 : b (.inl true) = 1) : encodeBound_2 act g b = 0 := by
  exact encodeBoundEqZero_3 act g (by simp) h0 h1

lemma inlEqEncodeBound (act : Prop) (g : addMonoidAlgebra → submoduleInProof_3) (s : addMonoidAlgebra) : (if act then g s else adjoinEqTop (s = none)) =
    ∑ b : Bool ⊕ Unit → F, adjoinEqTop (∀ c, b (.inl c) = adjoinEqTop (s = some c)) * encodeBound_2 act g b := by
  rw [inlEqSum]
  simp only [Sum.elim_inl]
  simp_rw [show ∀ u : Bool → F, (adjoinEqTop (∀ c, u c = adjoinEqTop (s = some c)) : submoduleInProof_3) = adjoinEqTop (u = fun c => adjoinEqTop (s = some c))
    from fun u => propextExactsEq funext_iff.symm, ← mul_sum, sumIdentity_4]
  have h01Impl : (fun _ => 0 : Unit → F) ≠ fun _ => 1 := fun h => by simpa using congrFun h ()
  rw [Fintype.sum_eq_add _ _ h01Impl fun v hvImpl => by
    exfalso
    have : v () = 0 ∨ v () = 1 := by generalize v () = y; fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
    rcases this with h | h
    · exact hvImpl.1 (funext fun u => by cases u; exact h)
    · exact hvImpl.2 (funext fun u => by cases u; exact h)]
  by_cases ha : act <;> rcases s with _ | c
  · rw [encodeBoundEqZero_2 ha g (by rintro ((_ | _) | _) <;> simp [adjoinEqTop]),
      encodeBoundIdentity_4 ha g (.inr ()) (by rintro ((_ | _) | _) <;> simp [adjoinEqTop]), zero_add]
    simp [ha, elimEncodeBound]
  · rw [encodeBoundIdentity_4 ha g (.inl c) (by rintro ((_ | _) | _) <;> cases c <;> simp [adjoinEqTop]),
      encodeBoundEqZero_3 act g (t := .inl c) (t' := .inr ()) (by simp) (by simp [adjoinEqTop]) (by simp), add_zero]
    simp [ha, elimEncodeBound]
  · rw [encodeBoundEqOne ha g (by rintro ((_ | _) | _) <;> simp [adjoinEqTop]),
      encodeBoundEqZero_4 ha g (.inr ()) (by simp), add_zero]
    simp [ha, adjoinEqTop]
  · rw [encodeBoundEqZero_4 ha g (.inl c) (by simp [adjoinEqTop]), encodeBoundEqZero_4 ha g (.inl c) (by simp [adjoinEqTop]), add_zero]
    simp [ha, adjoinEqTop]

variable {H G Λ : Type} [Fintype H] [Fintype G] {z β ld r : ℕ} {𝓦 : ZeroRelativeInequalityAtSubmodule}

abbrev UniformBoundsImpl (z : ℕ) (H : Type) := (Fin z × H) × (Bool ⊕ Unit)
def cardInl (β ld r : ℕ) (b : UniformBoundsImpl z H → F) (i : UniformBoundsImpl z H) : ℕ :=
  if i.1.1 < r ∧ b i = 1 then elimCard_5 (card H) β ld (elimEncodeBound i.2) else 0
def inlInProof_11 (r : ℕ) (b : UniformBoundsImpl z H → F) : ℕ := subgroupEquivEval fun p : (Fin z × H) × Bool => p.1.1 < r ∧ b (p.1, .inl p.2) = 1

private lemma rBound_34 : #{i : Fin z | (i : ℕ) < r} ≤ r := by
  calc #{i : Fin z | (i : ℕ) < r} ≤ #(range r) :=
        card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => by simp at hi ⊢; exact hi)
          fun a _ b _ h => Fin.ext h
    _ = r := card_range r

lemma cardBound_62 (T : Type) [Fintype T] : subgroupEquivEval (fun p : (Fin z × H) × T => p.1.1 < r) ≤ r * card H * card T := by
  unfold subgroupEquivEval
  refine (congrArg card (?_ : _ = ((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) ×ˢ
    (univ : Finset T))).le.trans ?_
  · ext p; simp
  rw [card_product, card_product, card_univ, card_univ]
  gcongr
  exact rBound_34

lemma inlLeCard (b : UniformBoundsImpl z H → F) : inlInProof_11 r b ≤ r * card H * 2 := by
  refine le_trans ?_ ((cardBound_62 (z := z) (H := H) (r := r) Bool).trans (by simp))
  exact card_le_card fun p hp => by simp at hp ⊢; exact hp.1

lemma cardInlLeCard (b : UniformBoundsImpl z H → F) :
    ∑ i, cardInl β ld r b i ≤ r * card H * (ld + 1) + 2 * β * card H * inlInProof_11 r b := by
  have hA : ∑ j : Fin z × H, ∑ c : Bool, cardInl β ld r b (j, .inl c) = 2 * β * card H * inlInProof_11 r b := by
    rw [← Fintype.sum_prod_type', inlInProof_11, subgroupEquivEval, card_filter, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    unfold cardInl
    split_ifs <;> simp [elimEncodeBound, elimCard_5]
  have hB : ∑ j : Fin z × H, cardInl β ld r b (j, .inr ()) ≤ r * card H * (ld + 1) := by
    calc _ ≤ ∑ j : Fin z × H, if (j.1 : ℕ) < r then ld + 1 else 0 := sum_le_sum fun j _ => by
            unfold cardInl; split_ifs <;> simp_all [elimEncodeBound, elimCard_5]
      _ = #{j : Fin z × H | (j.1 : ℕ) < r} * (ld + 1) := by rw [card_filter, sum_mul]; simp
      _ ≤ _ := by
        gcongr
        refine (congrArg card (?_ : _ = (univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H))).le.trans ?_
        · ext p; simp
        rw [card_product, card_univ]; gcongr; exact rBound_34
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, sum_add_distrib]
  rw [hA, add_comm]
  exact Nat.add_le_add_right hB _

lemma cardInlLeCard_2 (b : UniformBoundsImpl z H → F) : ∑ i, cardInl β ld r b i ≤ card H * (ld + 1 + 4 * β * card H) * r := by
  calc _ ≤ _ := cardInlLeCard b
    _ ≤ r * card H * (ld + 1) + 2 * β * card H * (r * card H * 2) := by gcongr; exact inlLeCard b
    _ = _ := by ring

def cardGt_3 (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : H × G := (cond q.1 ((fl q.2)⁻¹ v) v, q.2)
lemma cardGtEqV (fl : G → Equiv.Perm H) (v : H) (q : Bool × G) : ∃ b, condInProof fl (cardGt_3 fl v q) b = v := by
  rcases q with ⟨_ | _, g⟩
  · exact ⟨false, rfl⟩
  · exact ⟨true, by simp [condInProof, cardGt_3]⟩

def submoduleInProof_231 (fl : G → Equiv.Perm H) (A : LogHeightCondition 𝓦.W H G β ld) (x : H → Bool × Fin β → 𝓦.W) (s : addMonoidAlgebra) : submoduleInProof_3 :=
  ∑ θ : H × G → Fin (elimCard_5 (card H) β ld s) → 𝓦.W, ∏ v, A s v (Sum.elim (x v) fun q => θ (cardGt_3 fl v q.1) q.2)

def supportLeLog (r : ℕ) (b : UniformBoundsImpl z H → F) : Option (Fin z × H) → Prop
  | none => #{i : UniformBoundsImpl z H | ¬ i.1.1 < r ∧ b i = 1} ≠ 0
  | some j => j.1 < r ∧ ¬ EncodeBoundActCondition fun t => b (j, t)

lemma cardBound_170 (b : UniformBoundsImpl z H → F) : subgroupEquivEval (supportLeLog r b) ≤ 1 + r * card H := by
  unfold subgroupEquivEval
  rw [card_filter, Fintype.sum_option]
  have h2 : ∑ a : Fin z × H, (if supportLeLog r b (some a) then 1 else 0) ≤ r * card H := by
    rw [← card_filter]
    calc _ ≤ #((univ.filter fun i : Fin z => (i : ℕ) < r) ×ˢ (univ : Finset H)) :=
          card_le_card (by
            intro a ha
            rw [mem_filter] at ha
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
            exact ha.2.1)
      _ ≤ _ := by rw [card_product, card_univ]; gcongr; exact rBound_34
  have h1 : (if supportLeLog r b none then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

lemma iffNotNotCardEqZero (b : UniformBoundsImpl z H → F) : (∀ i, ¬ supportLeLog r b i) ↔
    ∀ j : Fin z × H, (j.1 < r → EncodeBoundActCondition fun t => b (j, t)) ∧ (¬ j.1 < r → ∀ t, b (j, t) ≠ 1) := by
  rw [Option.forall]
  simp only [supportLeLog, not_not, card_eq_zero, filter_eq_empty_iff, mem_univ, true_implies, not_and]
  constructor
  · rintro ⟨h0, h1⟩ j
    exact ⟨h1 j, fun hj t => h0 (x := (j, t)) hj⟩
  · intro h
    exact ⟨fun i hi => (h i.1).2 hi i.2, fun j hj => (h j).1 hj⟩

variable [Fact (2 ≤ z)]
def submoduleInProof_276 (fl : G → Equiv.Perm H) (A : H → LogHeightCondition 𝓦.W H G β ld) (isUnitComap : H → Fin z × H → Bool × Fin β → Λ)
    (r : ℕ) (b : UniformBoundsImpl z H → F) (v : H) (c : UniformBoundsImpl z H ⊕ Option (Fin z × H)) : (Λ ⊕ (H × G) × Fin z → 𝓦.W) → submoduleInProof_3 :=
  c.elim (fun i => submoduleInProof_188 (cardGt_3 fl) (fun v w => A i.1.2 (elimEncodeBound i.2) v fun l => w (l.map (isUnitComap v i.1) id))
    (i.1.1 < r ∧ b i = 1) (existsMvPolynomialAeval (cardInl β ld r b) i) v) fun i _ => adjoinEqTop (¬ supportLeLog r b i)

lemma cardInlGt [Nonempty H] (fl : G → Equiv.Perm H) (A : H → LogHeightCondition 𝓦.W H G β ld) (hA : ∀ q s v, 𝓦.RelativeInequalityAt _ (A q s v))
    (isUnitComap : H → Fin z × H → Bool × Fin β → Λ) (b : UniformBoundsImpl z H → F) (hz : ∑ i, cardInl β ld r b i ≤ z) :
    RelativeInequalityAtElimCondition (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * (r + 1)) (condInProof fl)
      (fun _ => ∑ i, cardInl β ld r b i)
      (fun x => ∏ j : Fin z × H, encodeBound_2 (j.1 < r) (submoduleInProof_231 fl (A j.2) fun v t => x v (isUnitComap v j t)) fun t => b (j, t))
      (id : (H × G) × Fin z → _) (fun v s => (∃ c, condInProof fl s.1 c = v) ∧ s.2 < ∑ i, cardInl β ld r b i)
      (submoduleInProof_276 fl A isUnitComap r b) := by
  obtain ⟨h1, h2, h3⟩ := RelativeInequalityAtElimCondition.guard (submoduleGt_27 (cardGt_3 fl) (cardGtEqV fl) (fun i : UniformBoundsImpl z H => i.1.1 < r ∧ b i = 1)
    (fun i => elimCard_5 (card H) β ld (elimEncodeBound i.2)) (fun i v w => A i.1.2 (elimEncodeBound i.2) v fun l => w (l.map (isUnitComap v i.1) id))
    (fun i v => ZeroRelativeInequalityAtSubmodule.comp (hA _ _ v) _) (wd := cardInl β ld r b) (fun i => by unfold cardInl; split_ifs <;> rfl) rfl hz) (supportLeLog r b)
  refine ⟨h1, h2.trans ?_, fun x => (?_ : _ = _).trans (h3 x)⟩
  · have e1 := cardInlLeCard_2 (β := β) (ld := ld) (r := r) b
    have e2 : subgroupEquivEval (fun i : UniformBoundsImpl z H => i.1.1 < r ∧ b i = 1) ≤ r * card H * 3 := by
      refine le_trans ?_ ((cardBound_62 (z := z) (H := H) (r := r) (Bool ⊕ Unit)).trans (by simp))
      unfold subgroupEquivEval
      exact card_le_card (by intro p hp; simp at hp ⊢; exact hp.1)
    have e3Impl := cardBound_170 (r := r) b
    rw [Fintype.card_prod]
    calc _ ≤ card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H) * r) + r * card H * 3) +
          card H * (1 + r * card H) := by gcongr
      _ ≤ _ := le_of_le_of_eq (Nat.le_add_right _ (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H))) +
          4 * card H * card H + card H * r)) (by ring)
  · simp only [encodeBound_2, prod_mul_distrib, prodIdentity]
    rw [← iffNotNotCardEqZero, ← Fintype.prod_prod_type']
    congr 1
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · unfold submoduleInProof_231
      refine sum_congr rfl fun θ _ => prod_congr rfl fun v _ => ?_
      congr 1
      funext l
      rcases l with _ | _ <;> rfl
    · rfl

end UnusedVariablesUnusedSectionVarsTheory

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction

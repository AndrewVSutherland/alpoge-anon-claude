module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CenterInvariant

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleInProof_23 submoduleInProof_49 : Type}

abbrev subalgebraInProof (𝓛 : MatrixSubmoduleSrcData) := zMod 𝓛.T × (𝓛.matrixSubmodule ⊕ Fin 𝓛.matrixInProof_10)
abbrev ElimInrCondition_2 (𝓛 : MatrixSubmoduleSrcData) := zMod 𝓛.T × Fin 𝓛.SubmoduleMatrixCondition

structure SubmoduleEquivFinInjGetLeftData {matrixSubmodule_2 submoduleInProof_25 I : Type} (tg : matrixSubmodule_2 → submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (equivFinInProof_2 : I → Option submoduleInProof_49) : Prop where
  inj : ∀ i i' t, equivFinInProof_2 i = some t → equivFinInProof_2 i' = some t → i = i'
  used : ∀ t, (∃ i, equivFinInProof_2 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛) (equivFinInProof_2 : ElimInrCondition_2 𝓛 → Option submoduleInProof_49)
def submoduleInProof_110 (n : 𝓛.matrixInProof_2) : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (equivFinInProof_2 (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def matrixInProof_57 (z : submoduleInProof_23 ⊕ submoduleInProof_49 × Bool) : Option 𝓛.matrixInProof_2 :=
  if h : ∃ n, submoduleInProof_110 ν equivFinInProof_2 n = some z then some h.choose else none
def bindMatrix (leCiSupBddAboveRangeLe : 𝓛.matrixSubmodule_2 → 𝓛.Ls → F) (tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) : ShapeKindData 𝓛 :=
  ⟨leCiSupBddAboveRangeLe, fun j s => (tg j s).bind (matrixInProof_57 ν equivFinInProof_2)⟩
def inlTop (o : Option submoduleInProof_23) : F := adjoinEqTop (∃ w : zMod 𝓛.T × 𝓛.matrixSubmodule, o = some (ν.symm (w.1, .inl w.2)))
def topInProof_2 (o : subalgebraInProof 𝓛) : 𝓛.matrixInProof_2 := (o.1, o.2.map id .inr)

lemma submoduleEqInl_2 (o : submoduleInProof_23) : submoduleInProof_110 ν equivFinInProof_2 (topInProof_2 (ν o)) = some (.inl o) := by
  rcases hx : ν o with ⟨g, q | a⟩ <;> simp [submoduleInProof_110, topInProof_2, ← hx]
lemma topInProof_28 : (topInProof_2 (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ h <;> simp_all [topInProof_2]

variable {ν equivFinInProof_2} {leCiSupBddAboveRangeLe : 𝓛.matrixSubmodule_2 → 𝓛.Ls → F} {tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)} (ho : SubmoduleEquivFinInjGetLeftData tg equivFinInProof_2)
include ho

lemma nIdentity_27 {n n' z} (h : submoduleInProof_110 ν equivFinInProof_2 n = some z) (h' : submoduleInProof_110 ν equivFinInProof_2 n' = some z) : n = n' := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;> rcases z with o | ⟨t, c⟩ <;>
    simp [submoduleInProof_110] at h h' <;> first | (have := ho.inj _ _ _ h.1 h'.1; simp_all) | (subst h; simp_all)

lemma matrixIffSubmodule {z n} : matrixInProof_57 ν equivFinInProof_2 z = some n ↔ submoduleInProof_110 ν equivFinInProof_2 n = some z := by
  unfold matrixInProof_57
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun hn => congrArg some (nIdentity_27 ho h.choose_spec hn)⟩
  · exact ⟨fun e => absurd e (by simp), fun hn => absurd ⟨n, hn⟩ h⟩

lemma bindMatrixIffSubmodule_2 {j s n} : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ submoduleInProof_110 ν equivFinInProof_2 n = some z := by
  simp only [bindMatrix, Option.bind_eq_some_iff, matrixIffSubmodule ho]

lemma matrixEqTop_3 (o : submoduleInProof_23) : matrixInProof_57 ν equivFinInProof_2 (.inl o) = some (topInProof_2 (ν o)) := by
  exact (matrixIffSubmodule ho).2 (submoduleEqInl_2 ν equivFinInProof_2 o)
lemma matrixEqInr {i t} (h : equivFinInProof_2 i = some t) (b) :
    matrixInProof_57 ν equivFinInProof_2 (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := by
  exact (matrixIffSubmodule ho).2 (by simp [submoduleInProof_110, h])

variable [Fintype submoduleInProof_49] {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} {v : (submoduleInProof_23 → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3} (hw : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
include hw

omit ho in
lemma jIdentity_3 {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  have key : ((j, s) : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) = (j', s') := by
    rcases z with o | ⟨t, b⟩
    · exact (hw.1 o).unique h h'
    · exact (((hw.2.1 t).resolve_right fun hn => hn b j s h) b).unique h h'
  simpa using key

lemma equivFinIffInr (t b) : (∃ i, equivFinInProof_2 i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  rw [ho.used t]
  rcases hw.2.1 t with h | h
  · exact ⟨fun _ => (h b).exists.elim fun _ hs => ⟨_, _, hs⟩, fun _ => (h true).exists.elim fun _ hs => ⟨_, _, hs⟩⟩
  · exact ⟨fun ⟨j, s, hs⟩ => (h true j s hs).elim, fun ⟨j, s, hs⟩ => (h b j s hs).elim⟩

lemma existsSubmodule_4 {n z} (h : submoduleInProof_110 ν equivFinInProof_2 n = some z) : ∃ j s, tg j s = some z := by
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [submoduleInProof_110] at h
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩
  · obtain ⟨t, ht, rfl⟩ := h; exact (equivFinIffInr ho hw t b).1 ⟨_, ht⟩
  · subst h; exact (hw.1 _).exists.elim fun _ hs => ⟨_, _, hs⟩

private lemma jIdentity_17 {j s j' s' n} (h : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s = some n)
    (h' : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j' s' = some n) : j = j' ∧ s = s' := by
  obtain ⟨z, hz, hn⟩ := (bindMatrixIffSubmodule_2 ho).1 h
  obtain ⟨z', hz', hn'⟩ := (bindMatrixIffSubmodule_2 ho).1 h'
  obtain rfl : z = z' := Option.some.inj (hn.symm.trans hn')
  exact jIdentity_3 hw hz hz'

lemma bindMatrixIdentity {j s n} (h : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s = some n) :
    (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = some j.2.1 := by
  have he : ∃ s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src s.1 s.2 = some n := ⟨(j, s), h⟩
  rw [ShapeKindData.matrixSubmoduleSubmodule, dite_eq_left he, (jIdentity_17 ho hw he.choose_spec h).1]

lemma bindMatrixIffSubmodule {n} : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = none ↔ submoduleInProof_110 ν equivFinInProof_2 n = none := by
  refine ⟨fun h => by_contra fun hn => ?_, fun h => dite_eq_right fun ⟨⟨j, s⟩, hs⟩ => ?_⟩
  · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨j, s, hs⟩ := existsSubmodule_4 ho hw hz
    simp [bindMatrixIdentity ho hw ((bindMatrixIffSubmodule_2 ho).2 ⟨z, hs, hz⟩)] at h
  · obtain ⟨z, -, hz⟩ := (bindMatrixIffSubmodule_2 ho).1 hs
    simp [h] at hz

lemma submoduleIdentity_122 {n c} (h : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = submoduleInProof_110 ν equivFinInProof_2 n := by
  have hNeInProof : submoduleInProof_110 ν equivFinInProof_2 n ≠ none := fun hn => by simp [(bindMatrixIffSubmodule ho hw).2 hn] at h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hNeInProof
  obtain ⟨j, s, hs⟩ := existsSubmodule_4 ho hw hz
  refine ⟨j, s, ?_, hs.trans hz.symm⟩
  rw [bindMatrixIdentity ho hw ((bindMatrixIffSubmodule_2 ho).2 ⟨z, hs, hz⟩)] at h
  exact Option.some.inj h

omit ho in
lemma inlTopLePow : ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have hsum : ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) =
      #{x : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | inlTop ν ((tg x.1 x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #((univ : Finset (zMod 𝓛.T × 𝓛.matrixSubmodule)).image
        fun w => (some (.inl (ν.symm (w.1, .inl w.2))) : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool))) := by
        refine card_le_card_of_injOn (fun x => tg x.1 x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and, inlTop, pIff, Option.bind_eq_some_iff,
            Sum.getLeft?_eq_some_iff] at hx
          obtain ⟨w, z, hz, rfl⟩ := hx
          simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
          exact ⟨w, hz.symm⟩
        · simp only [mem_coe, mem_filter, mem_univ, true_and, inlTop, pIff, Option.bind_eq_some_iff] at hx
          obtain ⟨w, z, hz, -⟩ := hx
          obtain ⟨h1, h2⟩ := jIdentity_3 hw hz (by rw [← show tg x.1 x.2 = tg y.1 y.2 from hxy]; exact hz)
          exact Prod.ext h1 h2
    _ ≤ #(univ : Finset (zMod 𝓛.T × 𝓛.matrixSubmodule)) := card_image_le
    _ = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by simp

lemma bindMatrixLeInlTop (c) : #{o : zMod 𝓛.T × 𝓛.matrixSubmodule | (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule (o.1, .inl o.2) = some c} ≤
    ∑ a : zMod 𝓛.T × 𝓛.TwoNegCondition, wt fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have hsum : ∑ a : zMod 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{x : (zMod 𝓛.T × 𝓛.TwoNegCondition) × 𝓛.submoduleInProof_25 | inlTop ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, Finset.card_filter, Fintype.sum_prod_type]
  rw [hsum]
  calc _ ≤ #(((univ : Finset ((zMod 𝓛.T × 𝓛.TwoNegCondition) × 𝓛.submoduleInProof_25)).filter
        fun x => inlTop ν ((tg (x.1.1, c, x.1.2) x.2).bind Sum.getLeft?) = 1).image
        fun x => tg (x.1.1, c, x.1.2) x.2) := by
        refine card_le_card_of_injOn (fun o => (some (.inl (ν.symm (o.1, .inl o.2))) : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)))
          (fun o ho' => ?_) (fun o _ o' _ h => ?_)
        · simp only [mem_coe, mem_filter, mem_univ, true_and] at ho'
          obtain ⟨j, s, rfl, hs⟩ := submoduleIdentity_122 ho hw ho'
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image]
          refine ⟨((j.1, j.2.2), s), ?_, hs.trans (by simp [submoduleInProof_110])⟩
          simp only [inlTop, pIff]
          exact ⟨o, by simp [hs, submoduleInProof_110]⟩
        · simpa [Prod.ext_iff] using h
    _ ≤ _ := card_image_le

lemma bindMatrixEquivFin (h4 : card 𝓛.submoduleInProof_25 ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : zMod 𝓛.T × 𝓛.TwoNegCondition, wt (fun s => inlTop ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => inlTop ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.submoduleInProof_25) :
    (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).SubringLamCondition := by
  refine ⟨fun n j s j' s' h h' => jIdentity_17 ho hw h h', fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · simp [bindMatrixIffSubmodule ho hw, submoduleInProof_110]
  · simp [bindMatrixIffSubmodule ho hw, submoduleInProof_110]
  · simp [bindMatrixIffSubmodule ho hw, submoduleInProof_110]
  · refine (bindMatrixLeInlTop ho hw c).trans (Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 𝓛.H))
    calc _ ≤ _ := hb c
      _ ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + (𝓛.H + 1) * 2 ^ 𝓛.T :=
        Nat.add_le_add (inlTopLePow hw) (Nat.mul_le_mul_left _ h4)
      _ = (𝓛.H + 1) * ((𝓛.π + 1) * 2 ^ 𝓛.T) := by ring

lemma bindMatrixIdentity_2 (w : subalgebraInProof 𝓛 → submoduleInProof_6 (𝓛.l + 1)) : (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).val E w = v fun o => w (ν o) := by
  have hEquivFinIff : ∀ i, (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).matrixSubmoduleSubmodule (i.1, .inr (.inl (i.2, false))) = none ↔ equivFinInProof_2 i = none :=
    fun i => by rw [bindMatrixIffSubmodule ho hw]; simp [submoduleInProof_110]
  have infInProof_4 : ∀ (y : submoduleInProof_49 → submoduleInProof_6 (𝓛.l + 1)) j s, ((bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s).elim 0
      (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => (equivFinInProof_2 (n.1, r.1)).elim 0 y) fun a => w (n.1, .inr a))) =
      (tg j s).elim 0 (Sum.elim (fun o => w (ν o)) fun t => y t.1) := by
    intro y j s
    rcases hz : tg j s with _ | o | ⟨t, b⟩
    · simp [bindMatrix, hz]
    · rw [show (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s = some (topInProof_2 (ν o)) by simp [bindMatrix, hz, matrixEqTop_3 ho]]
      rcases hx : ν o with ⟨g, q | a⟩ <;> simp [topInProof_2, hx]
    · obtain ⟨i, hi⟩ := (equivFinIffInr ho hw t b).2 ⟨j, s, hz⟩
      rw [show (bindMatrix ν equivFinInProof_2 leCiSupBddAboveRangeLe tg).src j s = some (i.1, .inr (.inl (i.2, b))) by simp [bindMatrix, hz, matrixEqInr ho hi]]
      simp [hi]
  rw [hw.2.2, ShapeKindData.val]
  symm
  refine sumIdentity_68 (fun y i => (equivFinInProof_2 i).elim 0 y) (fun y _ => ⟨fun i hi => ?_, ?_⟩) (fun a b ha hb hab => ?_)
    (fun y' hy' => ?_)
  · simp [(hEquivFinIff i).1 hi]
  · refine Finset.prod_congr rfl fun j _ => congrArg E (funext fun p => ?_)
    rcases p with _ | ⟨s, k⟩
    · rfl
    · exact congrFun (infInProof_4 y j s) k
  · funext t
    by_cases ht : ∃ i, equivFinInProof_2 i = some t
    · obtain ⟨i, hi⟩ := ht
      simpa [hi] using congrFun hab i
    · have hn : ∀ b' j s, tg j s ≠ some (.inr (t, b')) := fun b' j s h => ht ((equivFinIffInr ho hw t b').2 ⟨j, s, h⟩)
      rw [ha t hn, hb t hn]
  · refine ⟨fun t => if h : ∃ i, equivFinInProof_2 i = some t then y' h.choose else 0, fun t ht => ?_, funext fun i => ?_⟩
    · dsimp only
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      obtain ⟨j, s, h⟩ := (equivFinIffInr ho hw t true).1 ⟨i, hi⟩
      exact ht true j s h
    · rcases hi : equivFinInProof_2 i with _ | t
      · exact (hy' i ((hEquivFinIff i).2 hi)).symm
      · have h : ∃ i, equivFinInProof_2 i = some t := ⟨i, hi⟩
        simp only [Option.elim, dite_eq_left h]
        rw [ho.inj _ _ t h.choose_spec hi]

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound

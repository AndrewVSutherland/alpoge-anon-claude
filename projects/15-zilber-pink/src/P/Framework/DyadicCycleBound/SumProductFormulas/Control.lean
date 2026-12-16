module
public import P.Framework.DyadicCycleBound.SumProductFormulas.GetLeftBind
public import P.Framework.DyadicCycleBound.SumProductFormulas.ActUse
public import P.Framework.DyadicCycleBound.SumProductFormulas.DisjointUnion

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
variable {𝓛 : MatrixSubmoduleSrcData} {submoduleInProof_23 submoduleInProof_49 subgroupInProof ι κ : Type}

def elimEncodeBound_2 (z : Option 𝓛.matrixInProof_2) : Option 𝓛.submoduleSubmonoidEnd → F := z.elim 0 fun n k => k.elim 1 (𝓛.encodeBound_2 n)
def elimInProof_10 (z : Option (Fin (𝓛.H + 1))) : Option (Fin 𝓛.b) → F := z.elim 0 fun c k => k.elim 1 (valuationLeOne 𝓛.b c)

private lemma elimGt_52 {A K : Type} {e : A → K → F} (he : e.Injective) :
    (fun o : Option A => o.elim 0 fun t (k : Option K) => k.elim 1 (e t)).Injective := by
  intro o o' h
  have h0 := congrFun h none
  cases o <;> cases o' <;> simp at h0 ⊢
  exact he (funext fun k => by simpa using congrFun h (some k))

lemma injectiveEncodeBound : (𝓛.encodeBound_2).Injective := fun _ _ h =>
  Prod.ext (funext fun k => congrFun h (.inl k)) (𝓛.cn.injective (funext fun k => congrFun h (.inr k)))
lemma injectiveAbsurd : (elimEncodeBound_2 (𝓛 := 𝓛)).Injective := elimGt_52 injectiveEncodeBound

def submoduleInProof_204 (ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛) : Option submoduleInProof_23 ↪ (Bool ⊕ 𝓛.submoduleSubmonoidEnd → F) where
  toFun o k := k.elim (fun b => cond b (elimEncodeBound_2 (o.map fun o => topInProof_2 (ν o)) none) (inlTop ν o))
    fun k => elimEncodeBound_2 (o.map fun o => topInProof_2 (ν o)) (some k)
  inj' o o' h := Option.map_injective (topInProof_28.comp ν.injective) (injectiveAbsurd (funext fun k => by
    cases k; exacts [congrFun h (.inl true), congrFun h (.inr _)]))
lemma submoduleEqZero_9 (ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛) : submoduleInProof_204 ν none = 0 := by
  funext k
  rcases k with (_ | _) | _ <;> simp [submoduleInProof_204, elimEncodeBound_2, inlTop]

lemma existsSubmoduleSubgroup [Fintype submoduleInProof_49] [Fintype subgroupInProof] (h : card submoduleInProof_49 ≤ 2 ^ card subgroupInProof) :
    ∃ padicIntDistinct : Option submoduleInProof_49 ↪ (Option subgroupInProof → F), padicIntDistinct none = 0 ∧ ∀ t, padicIntDistinct (some t) none = 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := submoduleInProof_49) (β := subgroupInProof → F) (by simpa using h)
  exact ⟨⟨_, elimGt_52 e.injective⟩, rfl, fun _ => rfl⟩

def inrInlSubgroup_2 {inrInl : Type} (algebraMapInProof : Option submoduleInProof_23 → inrInl → F) (padicIntDistinct : Option submoduleInProof_49 → subgroupInProof → F) (z : Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) :
    inrInl ⊕ subgroupInProof ⊕ Unit → F :=
  Sum.elim (algebraMapInProof (z.bind Sum.getLeft?)) (Sum.elim (padicIntDistinct ((z.bind Sum.getRight?).map Prod.fst)) fun _ =>
    adjoinEqTop ((z.bind Sum.getRight?).map Prod.snd = some true))
lemma algebraMapInjective_5 {inrInl : Type} (algebraMapInProof : Option submoduleInProof_23 ↪ (inrInl → F)) (padicIntDistinct : Option submoduleInProof_49 ↪ (subgroupInProof → F)) :
    (inrInlSubgroup_2 algebraMapInProof padicIntDistinct).Injective := by
  intro z z' h
  have h1 := algebraMapInProof.injective (funext fun k => congrFun h (.inl k))
  have h2 := padicIntDistinct.injective (funext fun k => congrFun h (.inr (.inl k)))
  have h3 := congrFun h (.inr (.inr ()))
  rcases z with _ | _ | ⟨t, b⟩ <;> rcases z' with _ | _ | ⟨t', b'⟩ <;> simp_all [inrInlSubgroup_2, indepInProof_5]
  cases b <;> cases b' <;> simp_all

def submoduleInProof_320 (tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)) (i : ElimInrCondition_2 𝓛) : Option submoduleInProof_49 :=
  (canonicalHeights_9 (fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true)
    (Fintype.equivFin _ i)).bind fun s => ((tg s.1 s.2).bind Sum.getRight?).map Prod.fst

lemma submoduleInProof_260 [Fintype submoduleInProof_49] {leCiSupBddAboveRangeLe : 𝓛.matrixSubmodule_2 → 𝓛.Ls → F} {tg : 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
    {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} {v : (submoduleInProof_23 → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3} (hw : MatrixSubmoduleSubmoduleCondition E leCiSupBddAboveRangeLe tg v)
    (h : #{s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | ∃ t, tg s.1 s.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T) :
    SubmoduleEquivFinInjGetLeftData tg (submoduleInProof_320 tg) := by
  have key : ∀ i t, submoduleInProof_320 tg i = some t ↔ ∃ p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25, tg p.1 p.2 = some (.inr (t, true)) ∧
      finrankLeMinpoly (fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p =
        Fintype.equivFin _ i := by
    intro i t
    simp only [submoduleInProof_320, Option.bind_eq_some_iff, canonicalHeightsIff]
    constructor
    · rintro ⟨p, ⟨hS, hr⟩, hp⟩
      refine ⟨p, ?_, hr⟩
      rcases e : tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp_all
    · rintro ⟨p, hp, hr⟩
      exact ⟨p, ⟨by simp [hp], hr⟩, by simp [hp]⟩
  refine ⟨fun i i' t h h' => ?_, fun t => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨j, s, hs⟩ => ?_⟩⟩
  · obtain ⟨p, hp, hr⟩ := (key i t).1 h
    obtain ⟨p', hp', hr'⟩ := (key i' t).1 h'
    obtain ⟨e1, e2⟩ := jIdentity_3 hw hp hp'
    obtain rfl : p = p' := Prod.ext e1 e2
    exact (Fintype.equivFin _).injective (Fin.ext (hr.symm.trans hr'))
  · obtain ⟨p, hp, -⟩ := (key i t).1 hi
    exact ⟨p.1, p.2, hp⟩
  · have hS : (fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) (j, s) := by
      simp [hs]
    have hc : #{p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | ((tg p.1 p.2).bind Sum.getRight?).map Prod.snd = some true} ≤
        card (ElimInrCondition_2 𝓛) := by
      refine le_trans (card_le_card fun p => ?_) (h.trans ?_)
      · simp only [mem_filter, mem_univ, true_and]
        rcases tg p.1 p.2 with _ | _ | ⟨t', b⟩ <;> simp
      · simp [ElimInrCondition_2, mul_comm]
    exact ⟨(Fintype.equivFin _).symm ⟨_, (cardLtCardEquivFinLt (S := fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 =>
      ((tg s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) hS).trans_le (by convert hc)⟩,
      (key _ t).2 ⟨(j, s), hs, by rw [Equiv.apply_symm_apply]⟩⟩

variable [Fintype submoduleInProof_49] [Fintype subgroupInProof] {ν : submoduleInProof_23 ≃ subalgebraInProof 𝓛} {padicIntDistinct : Option submoduleInProof_49 ↪ (Option subgroupInProof → F)} {TwoFamGenSymData : (ι → F) → Prop}
  {leCiSupBddAboveRangeLe : (ι → F) → 𝓛.matrixSubmodule_2 → 𝓛.Ls → F} {tg : (ι → F) → 𝓛.matrixSubmodule_2 → 𝓛.submoduleInProof_25 → Option (submoduleInProof_23 ⊕ submoduleInProof_49 × Bool)}
  {E : (𝓛.submoduleInProof_38 → F) → submoduleInProof_3} {v : (ι → F) → (submoduleInProof_23 → submoduleInProof_6 (𝓛.l + 1)) → submoduleInProof_3} {a : (ι → F) → κ → F} {s N q σ : ℕ}
  {equivFinInProof_2 : (ι → F) → ElimInrCondition_2 𝓛 → Option submoduleInProof_49}

lemma powGtElim_3 (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (c0 : padicIntDistinct none = 0) (rk : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 → (Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit → κ)
    (hk : ∀ x, TwoFamGenSymData x → ∀ p k, a x (rk p k) = inrInlSubgroup_2 (submoduleInProof_204 ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1 : card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + card (ElimInrCondition_2 𝓛) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 10 ^ 5 ≤ q) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof =>
      padicIntDistinct (submoduleInProof_320 (tg x) ((Fintype.equivFin _).symm p.1)) p.2 := by
  have : Fact (2 ≤ q) := ⟨by omega⟩
  refine h.addGtElim ((submoduleInProof_4.submoduleGtAct (n := card (ElimInrCondition_2 𝓛)) (h1.trans h2) (fun j => rk j (.inr (.inr ())))
    fun j k => rk j (.inr (.inl k))).le (by simp only [Fintype.card_option]; nb) fun _ => rfl) fun x hx => ?_
  funext p
  have hS : (fun j => a x (rk j (.inr (.inr ()))) = 1) =
      fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true := by
    funext j
    rw [hk x hx]
    exact pIdentity_11 _
  rw [hS, canonicalHeightsIdentity_3]
  simp only [submoduleInProof_320, Equiv.apply_symm_apply, hk x hx]
  cases canonicalHeights_9 (fun s : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 => ((tg x s.1 s.2).bind Sum.getRight?).map Prod.snd = some true) p.1 <;>
    simp [inrInlSubgroup_2, c0]

variable (hw : ∀ x, TwoFamGenSymData x → MatrixSubmoduleSubmoduleCondition E (leCiSupBddAboveRangeLe x) (tg x) (v x)) (ho : ∀ x, TwoFamGenSymData x → SubmoduleEquivFinInjGetLeftData (tg x) (equivFinInProof_2 x))
  (c0 : padicIntDistinct none = 0) (c1 : ∀ t, padicIntDistinct (some t) none = 1) (toPArithmeticAction : ElimInrCondition_2 𝓛 → Option subgroupInProof → κ)
  (hr : ∀ x, TwoFamGenSymData x → ∀ i k, a x (toPArithmeticAction i k) = padicIntDistinct (equivFinInProof_2 x i) k)
include hw ho c0 c1 hr

lemma powGtElim_2 (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (k₀ : κ)
    (rk : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 → (Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit → κ)
    (hk : ∀ x, TwoFamGenSymData x → ∀ p k, a x (rk p k) = inrInlSubgroup_2 (submoduleInProof_204 ν) padicIntDistinct (tg x p.1 p.2) k)
    (h1 : 2 * (card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + card (ElimInrCondition_2 𝓛)) ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : card subgroupInProof + 4 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd =>
      elimEncodeBound_2 ((bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1.1 p.1.2) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine h.submoduleFrame_4 (D := 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 ⊕ ElimInrCondition_2 𝓛 × Bool) (fun y j k => y (rk j k))
    (fun y d k => d.elim (fun j => Sum.elim (fun c => y (rk j (.inl c))) (fun _ => 0) k)
      fun i => Sum.elim (fun _ => 0) (Sum.elim (fun w => y (toPArithmeticAction i.1 w)) fun _ => cond i.2 (y (toPArithmeticAction i.1 none)) 0) k)
    (fun y d k => d.elim (fun j => y (rk j (.inl (k.elim (.inl true) .inr))))
      fun i => y (toPArithmeticAction i.1 none) * elimEncodeBound_2 (some (i.1.1, .inr (.inl (i.1.2, i.2)))) k)
    (fun j k => CompCondition.existsArithmeticAbelianHeights _) ?_ ?_ (algebraMapInjective_5 (submoduleInProof_204 ν) padicIntDistinct) (fun x z k => elimEncodeBound_2 (z.bind (matrixInProof_57 ν (equivFinInProof_2 x))) k)
    (fun x j => tg x j.1 j.2)
    (fun x d => d.elim (fun j => ((tg x j.1 j.2).bind Sum.getLeft?).map .inl)
      fun i => (equivFinInProof_2 x i.1).map fun t => .inr (t, i.2))
    (fun x hx j => funext (hk x hx j)) ?_ ?_ ?_ h2 ?_ h4 (by omega)
  · rintro (j | ⟨i, b⟩) (c | w | u)
    all_goals first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.const _ | exact (CompCondition.existsArithmeticAbelianHeights (toPArithmeticAction i none)).map fun v => cond b v 0
  · rintro (j | ⟨i, b⟩) k
    exacts [CompCondition.existsArithmeticAbelianHeights _, (CompCondition.existsArithmeticAbelianHeights _).map (· * _)]
  · rintro x hx (j | ⟨i, b⟩)
    · rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩ <;> constructor <;> funext k <;>
        rcases k with (_ | _) | _ | _ <;> simp [inrInlSubgroup_2, hk x hx, e, c0, submoduleInProof_204, elimEncodeBound_2, matrixEqTop_3 (ho x hx)]
    · rcases e : equivFinInProof_2 x i with _ | t
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [inrInlSubgroup_2, hr x hx, e, c0, elimEncodeBound_2, submoduleEqZero_9]
      · constructor <;> funext k <;> rcases k with (_ | _) | _ | _ <;>
          simp [inrInlSubgroup_2, hr x hx, e, c1, submoduleEqZero_9, matrixEqInr (ho x hx) e, indepInProof_5]
  · intro x hx j
    rcases e : tg x j.1 j.2 with _ | o | ⟨t, b⟩
    · exact ⟨.inl j, by simp [e]⟩
    · exact ⟨.inl j, by simp [e]⟩
    · obtain ⟨i, hi⟩ := (equivFinIffInr (ho x hx) (hw x hx) t b).2 ⟨j.1, j.2, e⟩
      exact ⟨.inr (i, b), by simp [hi]⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at h1 ⊢
    omega
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Fintype.card_unit]
    omega

lemma powGtElim_4 (h : SubmoduleElimCondition_2 TwoFamGenSymData s a) (k₀ : κ) (submoduleInProof_2 : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 → Option 𝓛.submoduleSubmonoidEnd → κ)
    (hs : ∀ x, TwoFamGenSymData x → ∀ p k, a x (submoduleInProof_2 p k) = elimEncodeBound_2 ((bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2) k)
    (h1 : card 𝓛.matrixInProof_2 + card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + 1 ≤ N) (h2 : N ≤ 2 ^ σ) (h3 : 𝓛.b + 2 * 𝓛.T + 1000 ≤ q)
    (h4 : σ + 1 ≤ q) : SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 4) fun x => Sum.elim (a x) fun p : 𝓛.matrixInProof_2 × Option (Fin 𝓛.b) =>
      elimInProof_10 ((bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).matrixSubmoduleSubmodule p.1) p.2 := by
  have : Nonempty κ := ⟨k₀⟩
  refine (h.submoduleFrame_4 (Q := 𝓛.matrixInProof_2) (D := Option (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25))
    (fun y n k => n.2.elim (fun _ => 1) (Sum.elim (fun r => y (toPArithmeticAction (n.1, r.1) none)) fun _ => 1) * elimEncodeBound_2 (some n) k)
    (fun y d k => d.elim 0 fun p => y (submoduleInProof_2 p k)) (fun y d k => d.elim 0 fun p => y (submoduleInProof_2 p none) * elimInProof_10 (some p.1.2.1) k)
    ?_ ?_ ?_ injectiveAbsurd (fun x z k => elimInProof_10 (z.bind (bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).matrixSubmoduleSubmodule) k)
    (fun x n => if submoduleInProof_110 ν (equivFinInProof_2 x) n = none then none else some n)
    (fun x d => d.bind fun p => (bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2) ?_ ?_ ?_ ?_ h2 ?_ h4
    (by omega)).le le_rfl ?_
  · rintro ⟨g, q | ⟨r, b⟩ | c⟩ k
    all_goals first | exact CompCondition.const _ | exact (CompCondition.existsArithmeticAbelianHeights (toPArithmeticAction (g, r) none)).map (· * _)
  · rintro (_ | p) k
    exacts [CompCondition.const _, CompCondition.existsArithmeticAbelianHeights _]
  · rintro (_ | p) k
    exacts [CompCondition.const _, (CompCondition.existsArithmeticAbelianHeights (submoduleInProof_2 p none)).map (· * _)]
  · rintro x hx ⟨g, q | ⟨r, b⟩ | c⟩
    · simp [submoduleInProof_110]
    · funext k
      rcases e : equivFinInProof_2 x (g, r) with _ | t <;> simp [submoduleInProof_110, hr x hx, e, c0, c1, elimEncodeBound_2]
    · simp [submoduleInProof_110]
  · rintro x hx (_ | p)
    · constructor <;> funext k <;> simp [elimEncodeBound_2, elimInProof_10]
    · refine ⟨funext (hs x hx p), funext fun k => ?_⟩
      rcases e : (bindMatrix ν (equivFinInProof_2 x) (leCiSupBddAboveRangeLe x) (tg x)).src p.1 p.2 with _ | n
      · simp [hs x hx, e, elimEncodeBound_2, elimInProof_10]
      · simp [hs x hx, e, elimEncodeBound_2, elimInProof_10, bindMatrixIdentity (ho x hx) (hw x hx) e]
  · intro x hx n
    by_cases hn : submoduleInProof_110 ν (equivFinInProof_2 x) n = none
    · exact ⟨none, by simp [hn]⟩
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨j, s, hj⟩ := existsSubmodule_4 (ho x hx) (hw x hx) hz
      exact ⟨some (j, s), by simp [hn, (bindMatrixIffSubmodule_2 (ho x hx)).2 ⟨z, hj, hz⟩]⟩
  · simp only [Fintype.card_option]
    omega
  · simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  · intro x hx
    funext p
    rcases p with k | ⟨n, k⟩
    · rfl
    · by_cases hn : submoduleInProof_110 ν (equivFinInProof_2 x) n = none
      · simp [hn, (bindMatrixIffSubmodule (ho x hx) (hw x hx)).2 hn]
      · simp [hn]

omit ho toPArithmeticAction hr in
theorem control (hF : submoduleInProof_4 s fun x => elimAlgebraMap_3 (submoduleInProof_204 ν) padicIntDistinct (leCiSupBddAboveRangeLe x) (tg x))
    (hc : ∀ x, TwoFamGenSymData x → #{p : 𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25 | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.SubmoduleMatrixCondition * 2 ^ 𝓛.T)
    (h1 : CardSubmoduleCondition 𝓛 N) (h2 : 3 * N ≤ 2 ^ σ) (h3 : card subgroupInProof + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q) :
    SubmoduleElimCondition_2 TwoFamGenSymData (s + N * q ^ 100) fun x (y : zMod 𝓛.T × Option _) =>
      y.2.elim 1 ((bindMatrix ν (submoduleInProof_320 (tg x)) (leCiSupBddAboveRangeLe x) (tg x)).submoduleMatrixSubmodule y.1) := by
  have hs := h1.cardLeN
  have hn := h1.cardLeMul
  have ho : ∀ x, TwoFamGenSymData x → SubmoduleEquivFinInjGetLeftData (tg x) (submoduleInProof_320 (tg x)) := fun x hx => submoduleInProof_260 (hw x hx) (hc x hx)
  have h0 := hF.on.addGtElim (TwoFamGenSymData := TwoFamGenSymData) (submoduleInProof_4.submoduleGt_11 (Empty.elim : Empty → _) fun _ => (1 : F))
    (g := fun _ (_ : Unit) => 1) fun _ _ => rfl
  have hA := powGtElim_3 (ν := ν) (N := 3 * N) (q := q) (σ := σ) h0 c0 (fun p k => .inl (p.1, .inr (p.2, k)))
    (fun _ _ _ _ => rfl) (by omega) h2 (by omega)
  have hB := powGtElim_2 (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inr (Fintype.equivFin _ i, k))
    (fun _ _ _ _ => by simp) hA (.inl (.inr ())) (fun p k => .inl (.inl (p.1, .inr (p.2, k)))) (fun _ _ _ _ => rfl)
    (by omega) h2 (by omega) (by omega)
  have hC := powGtElim_4 (N := 3 * N) (q := q) (σ := σ) hw ho c0 c1 (fun i k => .inl (.inr (Fintype.equivFin _ i, k)))
    (fun _ _ _ _ => by simp) hB (.inl (.inl (.inr ()))) (fun p k => .inr (p, k)) (fun _ _ _ _ => rfl) (by omega) h2
    (by omega) (by omega)
  refine (hC.proj fun y => y.2.elim (.inl (.inl (.inl (.inr ())))) fun k => k.elim
    (fun k => k.2.elim (fun l => .inl (.inl (.inl (.inl ((y.1, k.1), .inl l)))))
      fun z => .inl (.inr (((y.1, k.1), z.1), z.2)))
    fun k => .inr ((y.1, k.1), k.2)).le (h1.disjointUnionImpl (by omega)) fun x _ => ?_
  funext ⟨g, o⟩
  rcases o with _ | ⟨⟨c, w⟩, l | ⟨sl, valueEqZero_48⟩⟩ | ⟨u, cardFactorial⟩ <;> try rfl
  · rcases e : (bindMatrix ν (submoduleInProof_320 (tg x)) (leCiSupBddAboveRangeLe x) (tg x)).src (g, c, w) sl with _ | n <;>
      simp [ShapeKindData.submoduleMatrixSubmodule, elimEncodeBound_2, e]
  · rcases e : (bindMatrix ν (submoduleInProof_320 (tg x)) (leCiSupBddAboveRangeLe x) (tg x)).matrixSubmoduleSubmodule (g, u) with _ | n <;> simp [ShapeKindData.submoduleMatrixSubmodule, elimInProof_10, e]

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound

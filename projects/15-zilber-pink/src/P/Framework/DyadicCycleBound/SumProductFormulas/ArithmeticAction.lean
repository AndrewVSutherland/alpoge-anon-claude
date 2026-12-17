module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ArgsOps

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section

variable {l a n cardFactorial : ℕ} {𝓜 : IntermediateFieldBaseSubmoduleSum l} (e : ∀ k, 𝓜.NumberFieldFinrankCondition_4 k ↪ Fin (a + 1)) (cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F)

lemma oneIdentity_169 {cd : 𝓜.intermediateFieldInProof_6 → Fin cardFactorial → F} (h0 : ∀ k, cd k ≠ 0) (sh : Fin (a + 1) × Fin l → F)
    (u : Fin (a + 1) → submoduleInProof_6 l) : toExtInProof_2 e cd 0 sh u = 1 :=
  prod_eq_one fun k _ => ite_eq_right (h0 k).symm

lemma elimIdentity_65 (Λ : Type) (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) :
    ∃ (cardFactorial_24 : Fin cardFactorial → F) (sh : Fin (a + 1) × Fin l → F) (analyticAtGtPolynomial : Fin (a + 1) → Option Λ),
      cd.Injective → 𝓜.IsShiftedBaseInstance Λ f → ∀ w, f w = toExtInProof_2 e cd cardFactorial_24 sh fun r => (analyticAtGtPolynomial r).elim 0 w := by
  by_cases hf : 𝓜.IsShiftedBaseInstance Λ f
  · obtain ⟨k, arg, s, hs⟩ := hf
    exact ⟨cd k, fun q => Function.extend (e k) s 0 q.1 q.2, Function.extend (e k) arg default,
      fun hc _ w => by simp [hs, toExtInProof_2, hc.eq_iff, (e k).injective.extend_apply]⟩
  · exact ⟨0, 0, default, fun _ h => absurd h hf⟩

def cardFactorial_11 {Λ : Type} (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Fin cardFactorial → F := (elimIdentity_65 e cd Λ f).choose
def elimIdentityInjective_2 {Λ : Type} (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Fin (a + 1) × Fin l → F := (elimIdentity_65 e cd Λ
    f).choose_spec.choose
def elimIdentityInjective {Λ : Type} (f : (Λ → submoduleInProof_6 l) → submoduleInProof_3) : Fin (a + 1) → Option Λ :=
  (elimIdentity_65 e cd Λ f).choose_spec.choose_spec.choose
lemma cardFactorialIdentity_3 {Λ : Type} {f : (Λ → submoduleInProof_6 l) → submoduleInProof_3} (hc : cd.Injective) (h : 𝓜.IsShiftedBaseInstance Λ f) (w : Λ → submoduleInProof_6
    l) :
    f w = toExtInProof_2 e cd (cardFactorial_11 e cd f) (elimIdentityInjective_2 e cd f) fun r => (elimIdentityInjective e cd f r).elim 0 w :=
  (elimIdentity_65 e cd Λ f).choose_spec.choose_spec.choose_spec hc h w

variable {Λ C T : Type} (st : Λ → Option (Option T)) (op : C → (Λ → submoduleInProof_6 l) → submoduleInProof_3)

def integrableOnGtNorm : C ⊕ Λ → Option T := Sum.elim (fun _ => none) fun i => (st i).join
def arithmeticActionImpl (b : Bool) (j : C ⊕ Λ) : Prop := cond b (integrableOnGtNorm st j ≠ none) (j.elim (op · ≠ 1) (st · ≠ none))
def subtypeEqA (j : C ⊕ Λ) (r : Fin (a + 1)) : Option Λ :=
  j.elim (fun c => if (elimIdentityInjective e cd (op c) r).map st = some none then none else elimIdentityInjective e cd (op c) r) some
def cardFactorial_9 (cn : Option Λ ↪ (Fin n → F)) (j : C ⊕ Λ) : CoeffConstantZeroCondition cardFactorial l (a + 1) n → F :=
  Sum.elim (j.elim (fun c => cardFactorial_11 e cd (op c)) 0) (Sum.elim (j.elim (fun c => elimIdentityInjective_2 e cd (op c)) 0)
    fun p => cn (subtypeEqA e cd st op j p.1) p.2)

lemma elimInlArithmeticActionNe {i : Λ} (hi : st i = none) {b : Bool} {j : C ⊕ Λ} (hj : arithmeticActionImpl st op b j) (r : Fin (a
    + 1)) :
    subtypeEqA e cd st op j r ≠ some i := by
  rcases j with c | j
  · simp only [subtypeEqA, Sum.elim_inl]; split_ifs with h <;> aesop
  · rintro ⟨⟩; cases b <;> simp [arithmeticActionImpl, integrableOnGtNorm, hi] at hj

lemma cardFactorialIdentity_2 {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) {c : C} (h : 𝓜.IsShiftedBaseInstance Λ (op c)) {w : Λ
    → submoduleInProof_6 l}
    (hw : ∀ i, st i = none → w i = 0) :
    toExtInProof_2 e cd (fun k => cardFactorial_9 e cd st op cn (.inl c) (.inl k)) (fun k => cardFactorial_9 e cd st op cn (.inl c)
      (.inr (.inl k)))
      (fun r => (subtypeEqA e cd st op (.inl c) r).elim 0 w) = op c w := by
  rw [cardFactorialIdentity_3 e cd hc h w]; congr 1; funext r; simp only [subtypeEqA, Sum.elim_inl]; split_ifs <;> aesop

variable {matrixSubmoduleZMod_3 subInProof_46 : Type} [Fintype matrixSubmoduleZMod_3] [Fintype subInProof_46] (siImpl : matrixSubmoduleZMod_3 → Option (C ⊕ Λ)) (topIdentity_2 : subInProof_46 → Option (C ⊕
    Λ))

def elimBind : matrixSubmoduleZMod_3 × Fin (a + 1) ⊕ subInProof_46 → Option Λ :=
  Sum.elim (fun j => (siImpl j.1).bind (subtypeEqA e cd st op · j.2)) fun s => (topIdentity_2 s).bind (subtypeEqA e cd st op · 0)

lemma elimBindIff (hi : ∀ j, arithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j) (ho : ∀ j, arithmeticActionImpl st op true j ↔ ∃ s,
    topIdentity_2 s = some j)
    (i : Λ) : (∀ j, elimBind e cd st op siImpl topIdentity_2 j ≠ some i) ↔ st i = none := by
  refine ⟨fun H => by_contra fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    exact H (.inl (s, 0)) (by simp [elimBind, hs', subtypeEqA])
  · rintro (⟨s, r⟩ | s) hj <;> obtain ⟨j, h1, h2⟩ := Option.bind_eq_some_iff.1 hj
    exacts [elimInlArithmeticActionNe e cd st op hs ((hi j).2 ⟨s, h1⟩) r h2, elimInlArithmeticActionNe e cd st op hs ((ho j).2
      ⟨s, h1⟩) 0 h2]

lemma elimEqProd_4 [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hc : cd.Injective) (h0 : ∀ k,
    cd k ≠ 0)
    (h : ∀ c, op c = 1 ∨ 𝓜.IsShiftedBaseInstance Λ (op c)) (hi : ∀ j, arithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j)
    (hu : ∀ s s' j, siImpl s = some j → siImpl s' = some j → s = s') {w : Λ → submoduleInProof_6 l} (hw : ∀ i, st i = none →
      w i = 0) :
    ∏ s, toExtInProof_2 e cd (fun k => (siImpl s).elim 0 (cardFactorial_9 e cd st op cn) (.inl k))
      (fun k => (siImpl s).elim 0 (cardFactorial_9 e cd st op cn) (.inr (.inl k)))
      (fun r => (elimBind e cd st op siImpl topIdentity_2 (.inl (s, r))).elim 0 w) = ∏ c, op c w := by
  trans ∏ s, (siImpl s).elim 1 (Sum.elim (op · w) 1)
  · refine prod_congr rfl fun s _ => ?_
    rcases hs : siImpl s with _ | c | i <;> try exact oneIdentity_169 e h0 _ _
    simp only [elimBind, Sum.elim_inl, hs]
    exact cardFactorialIdentity_2 e cd st op hc ((h c).resolve_left ((hi _).2 ⟨s, hs⟩)) hw
  rw [← prod_filter_ne_one]
  refine (prod_image (f := fun o : Option (C ⊕ Λ) => o.elim 1 (Sum.elim (op · w) 1))
    fun s hs s' _ h' => ?_).symm.trans ((prod_subset (subset_univ _) fun o _ ho => ?_).trans
    (by simp))
  · rcases hj : siImpl s with _ | j; · simp [hj] at hs
    exact hu s s' j hj (h' ▸ hj)
  · rcases o with _ | c | i <;> try rfl
    by_contra hNeInProof
    obtain ⟨s, hs⟩ := (hi (.inl c)).1 fun h1 => hNeInProof (by simp [h1])
    exact ho (mem_image.2 ⟨s, by simpa [hs] using hNeInProof, hs⟩)

lemma bindIdentity_3 (ho : ∀ j, arithmeticActionImpl st op true j ↔ ∃ s, topIdentity_2 s = some j) (x : T → submoduleInProof_6 l) (w : Λ → submoduleInProof_6 l) :
    (∀ i, IsSaturatedImpl x (st i) (w i)) ↔ (∀ i, st i = none → w i = 0) ∧
      ∀ s, ((topIdentity_2 s).bind (integrableOnGtNorm st)).elim 0 x = (elimBind e cd st op siImpl topIdentity_2 (.inr s)).elim 0 w := by
  constructor
  · refine fun H => ⟨fun i hi => by simpa [hi, IsSaturatedImpl] using H i, fun s => ?_⟩
    rcases hs : topIdentity_2 s with _ | _ | i
    · simp [elimBind, hs]
    · simpa [arithmeticActionImpl, integrableOnGtNorm] using (ho _).2 ⟨s, hs⟩
    · have h1 := (ho _).2 ⟨s, hs⟩; have h2 := H i
      rcases hst : st i with _ | _ | t <;> simp_all [arithmeticActionImpl, integrableOnGtNorm, elimBind, subtypeEqA, IsSaturatedImpl]
  · rintro ⟨h1, h2⟩ i; rcases hst : st i with _ | _ | t
    iterate 2 simp_all [IsSaturatedImpl]
    · obtain ⟨s, hs⟩ := (ho (.inr i)).1 (by simp [arithmeticActionImpl, integrableOnGtNorm, hst])
      simpa [elimBind, hs, integrableOnGtNorm, subtypeEqA, hst, IsSaturatedImpl, eq_comm] using h2 s

lemma subringEqIsSaturated [Fintype Λ] [Fintype C] {cn : Option Λ ↪ (Fin n → F)} (hcnImpl : cn none = 0) (hc :
    cd.Injective)
    (h0 : ∀ k, cd k ≠ 0) (h : ∀ c, op c = 1 ∨ 𝓜.IsShiftedBaseInstance Λ (op c))
    (hi : ∀ j, arithmeticActionImpl st op false j ↔ ∃ s, siImpl s = some j) (ho : ∀ j, arithmeticActionImpl st op true j ↔ ∃ s, topIdentity_2 s =
      some j)
    (hu : ∀ s s' j, siImpl s = some j → siImpl s' = some j → s = s') (x : T → submoduleInProof_6 l) :
    subringInProof_10 e cd (fun s => (siImpl s).elim 0 (cardFactorial_9 e cd st op cn))
      (fun s k => (topIdentity_2 s).elim 0 (cardFactorial_9 e cd st op cn) (.inr (.inr (0, k)))) (fun s => ((topIdentity_2 s).bind
        (integrableOnGtNorm st)).elim 0 x) =
      ∑ w, adjoinEqTop (∀ i, IsSaturatedImpl x (st i) (w i)) * ∏ c, op c w := by
  have hS := bindIdentity_3 e cd st op siImpl topIdentity_2 ho x
  simp only [subringInProof_10, adjoinEqTop, ite_mul, one_mul, zero_mul, ← sum_filter]
  refine (congrArg (Finset.sum · _) (?_ : _ = image (fun w J => (elimBind e cd st op siImpl topIdentity_2 (.inl J)).elim
    0 w)
    (filter (fun w => ∀ i, IsSaturatedImpl x (st i) (w i)) univ))).trans ((sum_image fun w hw w' hw' h =>
    funext fun i => ?_).trans (sum_congr rfl fun w hw =>
    elimEqProd_4 e cd st op siImpl topIdentity_2 hc h0 h hi hu ((hS w).1 (mem_filter.1 hw).2).1))
  · ext u; simp only [mem_filter, mem_univ, true_and, mem_image]
    refine (Iff.of_eq (congrArg (ElimZeroCondition · _) (funext₂ fun J k => ?_))).trans
      ((elimIdentity_26 hcnImpl (elimBind e cd st op siImpl topIdentity_2) _).trans ?_)
    · rcases J with ⟨s, r⟩ | s <;> simp only [elimBind, Sum.elim_inl, Sum.elim_inr] <;>
        [cases siImpl s; cases topIdentity_2 s] <;> simp [cardFactorial_9, hcnImpl]
    simp only [elimBindIff e cd st op siImpl topIdentity_2 hi ho]
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, hS, funext_iff, eq_comm, and_assoc, and_comm,
      and_left_comm]
  by_cases hs : st i = none
  · rw [((hS w).1 (by simpa using hw)).1 i hs, ((hS w').1 (by simpa using hw')).1 i hs]
  · obtain ⟨s, hs'⟩ := (hi (.inr i)).1 hs
    simpa [elimBind, hs', subtypeEqA] using congrFun h (s, 0)

end
end ArithmeticProofFramework.DyadicCycleBound.ParDisjointSpanSpanData

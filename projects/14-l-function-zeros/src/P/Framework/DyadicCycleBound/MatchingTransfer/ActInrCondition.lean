module

public import P.Framework.DyadicCycleBound.MatchingTransfer.Transfer

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

abbrev dEqAdd (x : ℕ) := Bool ⊕ Fin (x + 1)
abbrev intermediateFieldInProof_6 (x : ℕ) := Bool × Fin (x + 2)
abbrev intermediateFieldMatrix (x : ℕ) := dEqAdd x ⊕ intermediateFieldInProof_6 x
abbrev matrixInProof_45 (x w : ℕ) := intermediateFieldMatrix x ⊕ dEqAdd x × Fin w
abbrev matrixAddSubgroup (x w : ℕ) := Bool → (matrixInProof_45 x w ⊕ (addSubgroupInProof x w ⊕ submoduleInProof_7 x w) ⊕ Bool × addSubgroupInProof x w → F) → submoduleInProof_3
abbrev submoduleInProof_75 (J T : Type) (x w : ℕ) := (J × inlInProof_16 (x + 1)) × ((Bool ⊕ T) ⊕ Fin w)
abbrev addSubgroupSubmodule (J submoduleSubmonoidEnd T : Type) (x w : ℕ) :=
  ∀ c : Fin (x + 2), ((J × (Bool ⊕ submoduleSubmonoidEnd) ⊕ J × addSubgroupInProof c w) ⊕ submoduleInProof_75 J T x w → F) → submoduleInProof_3

variable {x w : ℕ} {J submoduleSubmonoidEnd T L : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T] [Fintype L]
  (A : matrixAddSubgroup x w) (IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w) (etaleLam : submoduleSubmonoidEnd ↪ T) (em : intermediateFieldMatrix x ↪ Fin w) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)

def submoduleInProof_94 (t : Bool × L → F) : submoduleInProof_3 := adjoinEqTop (∀ k, t (false, k) = t (true, k))
def matrixInProof_23 (b : J → F) (p : J × (Bool ⊕ submoduleSubmonoidEnd)) : F :=
  p.2.elim (cond · (b p.1) (c p.1 (.inl false))) fun k => c p.1 (.inr k)
def finiteDimensionalNeIsIntegral (u : J → matrixInProof_45 x w → F) (o : Option (dEqAdd x)) (p : J × ((Bool ⊕ T) ⊕ Fin w)) : F :=
  p.2.elim (Sum.elim (cond · (o.elim (c p.1 (.inl true)) fun r => u p.1 (.inl (.inl r)))
      (c p.1 (.inl false)))
    (Function.extend etaleLam (fun k => c p.1 (.inr k)) 0))
    (o.elim (Function.extend em (fun k => u p.1 (.inl k)) 0) fun r i => u p.1 (.inr (r, i)))
def existsMatrixTrace (c : Bool ⊕ submoduleSubmonoidEnd → F) (u : matrixInProof_45 x w → F) (σ : submoduleInProof_7 x w → F)
    (y : addSubgroupInProof x w → F) (t : Bool × addSubgroupInProof x w → F) : submoduleInProof_3 :=
  if c (.inl true) = 1 then
    if c (.inl false) = 1 then A false (Sum.elim u (Sum.elim (Sum.elim y σ) t))
    else A true (Sum.elim u (Sum.elim (Sum.elim y σ) t)) * submoduleInProof_94 t
  else adjoinEqTop (u = 0 ∧ σ = 0) * submoduleInProof_94 t
def algebraicIndependentEqZero (m : J → intermediateFieldMatrix x → F) (σ : J → submoduleInProof_7 x w → F) (κ : intermediateFieldInProof_6 x) (y : submoduleInProof_75 J T x w → F) : submoduleInProof_3 :=
  IsOpenIsConnectedCondition κ.2 (Sum.elim (Sum.elim (matrixInProof_23 c fun j => m j (.inr κ)) fun p => σ p.1 (κ.1, ⟨κ.2, p.2⟩)) y)
def fderivIdentityInl : J → J := (fderivIdentity c).choose
def InlCondition (j : J) : Prop := c j (.inl true) = 1 → c j (.inl false) = 1

def ElimCondition : Prop := ∀ b a m θ y σ t,
    A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
  (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
  (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hvImpl a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hvImpl a
def ElimActCondition : Prop := ∀ u y t t',
  A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))
def ActInrCondition (act : F) (m : intermediateFieldMatrix x → F) : Prop :=
  (act ≠ 1 → m = 0) ∧ (∀ h, wt (fun c => m (.inr (h, c))) ≤ 1) ∧
  hvImpl (fun r => m (.inl r)) ≤ 1 ∧ wt (fun r => m (.inl r)) ≤ 1 + (x + 1) * hvImpl fun r => m (.inl r)

lemma castEqOne {a : F} : a ≠ 1 ↔ a = 0 := by
  revert a; decide
lemma fderivIdentity_4 (h : rangeRenaming c) : IsAlgebraicInlIdentityCondition c (fderivIdentityInl c) := by
  exact (fderivIdentity c).choose_spec h

variable {A c} {π : J → J}
lemma inlConditionIff (h : IsAlgebraicInlIdentityCondition c π) (j) :
    π (π j) = j ∧ (π j = j → InlCondition c j) ∧ (π j ≠ j → (InlCondition c (π j) ↔ ¬ InlCondition c j)) := by
  refine ⟨(h j).1, fun e a => (((h j).2.2 a).1 (by rw [e])).elim, fun n => ?_⟩
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  simp only [InlCondition, a1, ((m _).2 (.inr rfl)).2.1, true_implies]
  revert d; generalize c j (.inl false) = p, c (π j) (.inl false) = q; revert p q; decide
lemma inlIdentity_16 (h : IsAlgebraicInlIdentityCondition c π) {j} (n : π j ≠ j) (a : InlCondition c j) : c j (.inl true) = 1 ∧
    c j (.inl false) = 1 ∧ c (π j) (.inl true) = 1 ∧ c (π j) (.inl false) ≠ 1 := by
  have a1 := by_contra fun a' => n ((h j).2.1 a')
  obtain ⟨d, m⟩ := (h j).2.2 a1
  exact ⟨a1, a a1, ((m _).2 (.inr rfl)).2.1, fun e => d (by rw [a a1, e])⟩
lemma inlNeOne (h : IsAlgebraicInlIdentityCondition c π) {j} (n : π j = j) : c j (.inl true) ≠ 1 := by
  exact fun a => ((h j).2.2 a).1 (by rw [n])
lemma inlEqOne_2 (h : IsAlgebraicInlIdentityCondition c π) {j} (a : c j (.inl true) = 1) : c (π j) (.inl true) = 1 := by
  exact ((((h j).2.2 a).2 _).2 (.inr rfl)).2.1
lemma iffRangeRenamingMatrix_2 (h : IsAlgebraicInlIdentityCondition c π) {b : J → F} (a : ∀ j, (c j (.inl true) ≠ 1 → b j = 0) ∧ b j = b (π j)) :
    rangeRenaming (fun j k => matrixInProof_23 c b (j, k)) ∧ ∀ y : J → L → F, (∀ i j, InlInrCondition (fun j k => matrixInProof_23 c b (j, k)) i j →
      ∀ k, y i k = y j k) ↔ ∀ i, b i = 1 → ∀ k, y i k = y (π i) k := by
  refine h.intermediateFieldGt _ (fun i e => ?_) (fun _ => rfl) fun _ _ => Iff.rfl
  change b i = 1 at e
  exact ⟨by_contra fun n => by simp [(a i).1 n] at e, (a i).2.symm.trans e⟩
lemma iffInl (h : IsAlgebraicInlIdentityCondition c π) (y : J → L → F) :
    (∀ i j, InlInrCondition c i j → ∀ k, y i k = y j k) ↔
      ∀ i, c i (.inl true) = 1 → ∀ k, y i k = y (π i) k := by
  exact (h.intermediateFieldGt c (fun _ e => ⟨e, inlEqOne_2 h e⟩) (fun _ => rfl) fun _ _ => Iff.rfl).2 y

lemma valueEqZero_7 (h1 : ElimCondition A) {c : Bool ⊕ submoduleSubmonoidEnd → F} {u σ y t} (h : existsMatrixTrace A c u σ y t ≠ 0) :
    ActInrCondition (c (.inl true)) (fun k => u (.inl k)) ∧
    (∀ j i, u (.inl (.inl j)) = 0 → u (.inr (j, i)) = 0) ∧
    ∀ h c i, u (.inl (.inr (h, c))) = 0 → σ (h, ⟨c, i⟩) = 0 := by
  unfold existsMatrixTrace at h
  split_ifs at h with h₁ h₂
  on_goal 3 =>
    obtain ⟨rfl, rfl⟩ := DyadicCycleBound.prodIdentityIndep (left_ne_zero_of_mul h)
    simp [ActInrCondition, hvImpl, wt, funext_iff]
  on_goal 2 => replace h := left_ne_zero_of_mul h
  all_goals
    rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr (u ∘ _)] at h
    have S := h1 _ _ _ _ y σ t h
    exact ⟨⟨(absurd h₁ ·), S.2.2.1, S.2.2.2⟩, S.1, S.2.1⟩

lemma etaleLamEqRangeRenaming_2 {u : J → matrixInProof_45 x w → F} (z : ∀ j, ActInrCondition (c j (.inl true)) (fun k => u j (.inl k)) ∧
    ∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) :
    ∏ o, PrImpl (finiteDimensionalNeIsIntegral etaleLam em c u o) = adjoinEqTop (rangeRenaming c ∧ ∀ j, u j = u (fderivIdentityInl c j)) := by
  have S := fun π (hI : IsAlgebraicInlIdentityCondition c π) o
      (hm : ∀ r, o = some r → ∀ i, u i (.inl (.inl r)) = u (π i) (.inl (.inl r))) =>
    hI.intermediateFieldGt (V := Fin w) (fun j k => finiteDimensionalNeIsIntegral etaleLam em c u o (j, .inl k)) (fun i a => by
      rcases o with _ | r
      exacts [⟨a, inlEqOne_2 hI a⟩, ⟨by_contra fun n => castEqOne.2 (congrFun ((z i).1.1 n) (.inl r)) a,
        (hm r rfl i).symm.trans a⟩])
      (fun _ => rfl) fun i j => extendIff etaleLam (c i ∘ Sum.inr) (c j ∘ Sum.inr)
  simp only [PrImpl, prodIdentity]
  refine propextExactsEq ⟨fun H => ?_, fun ⟨hvImpl, hu⟩ o => ?_⟩
  · have hvImpl : rangeRenaming c := by simpa [rangeRenaming, InlInrCondition, finiteDimensionalNeIsIntegral, extendIff] using (H none).1
    have hI := fderivIdentity_4 c            hvImpl
    have hm : ∀ j k, u j (.inl k) = u (fderivIdentityInl c j) (.inl k) := fun j k => by
      by_cases a : c j (.inl true) = 1
      · exact (extendIff em (u j ∘ Sum.inl) (u (fderivIdentityInl c j) ∘ Sum.inl)).1
          (((S _ hI none fun _ => nofun).2 _).1 (H none).2 j a) k
      · rw [(hI j).2.1 a]
    refine ⟨hvImpl, fun j => funext ?_⟩
    rintro (k | ⟨r, i⟩)
    · exact hm j k
    by_cases b : u j (.inl (.inl r)) = 1
    · exact ((S _ hI _ fun _ e i => by cases e; exact hm i _).2 _).1 (H (some r)).2 j b i
    · rw [(z j).2 r i (castEqOne.1 b), (z _).2 r i (castEqOne.1 (by rwa [hm] at b))]
  · have T := S _ (fderivIdentity_4 c hvImpl) o fun _ _ i => congrFun (hu i) _
    exact ⟨T.1, (T.2 _).2 fun i _ k => by simp [finiteDimensionalNeIsIntegral, hu i]⟩

lemma iffRangeRenamingMatrix (h : IsAlgebraicInlIdentityCondition c π) {m : J → intermediateFieldMatrix x → F} (z : ∀ j, ActInrCondition (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (π j))
    (κ : intermediateFieldInProof_6 x) : rangeRenaming (fun j k => matrixInProof_23 c (fun j => m j (.inr κ)) (j, k)) ∧ ∀ y : J → L → F,
      (∀ i j, InlInrCondition (fun j k => matrixInProof_23 c (fun j => m j (.inr κ)) (j, k)) i j → ∀ k, y i k = y j k) ↔
      ∀ i, m i (.inr κ) = 1 → ∀ k, y i k = y (π i) k := by
  exact iffRangeRenamingMatrix_2 h fun j => ⟨fun n => by simp [(z j).1 n], congrFun (e j) _⟩

lemma intermediateFieldIff_2 (h : IsAlgebraicInlIdentityCondition c π) {m : J → intermediateFieldMatrix x → F} {σ : J → submoduleInProof_7 x w → F}
    (z : ∀ j, ActInrCondition (c j (.inl true)) (m j))
    (z' : ∀ j h c i, m j (.inr (h, c)) = 0 → σ j (h, ⟨c, i⟩) = 0) (e : ∀ j, m j = m (π j)) :
    (∀ j, σ j = σ (π j)) ↔
    ∀ κ : intermediateFieldInProof_6 x, ∀ i j, InlInrCondition (fun j k => matrixInProof_23 c (fun j => m j (.inr κ)) (j, k)) i j →
      ∀ k, σ i (κ.1, ⟨κ.2, k⟩) = σ j (κ.1, ⟨κ.2, k⟩) := by
  refine ⟨fun H κ => ((iffRangeRenamingMatrix h z e κ).2 _).2 fun i _ k => congrFun (H i) _,
    fun H j => funext fun ⟨b, c, k⟩ => ?_⟩
  by_cases a : m j (.inr (b, c)) = 1
  · exact ((iffRangeRenamingMatrix h z e (b, c)).2 _).1 (H (b, c)) j a k
  · rw [z' j b c k (castEqOne.1 a), z' _ b c k (castEqOne.1 (by rwa [e j] at a))]

end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory

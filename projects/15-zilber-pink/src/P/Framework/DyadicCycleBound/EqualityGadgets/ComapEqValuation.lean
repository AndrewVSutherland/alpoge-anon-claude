module
public import P.Framework.DyadicCycleBound.EqualityGadgets.ElimComp
public import P.Framework.DyadicCycleBound.EqualityGadgets.ValLeftNeZeroOfMul

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma pIff_2 {p : Prop} : (adjoinEqTop p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [adjoinEqTop, h]
lemma iffR {p : Prop} : (adjoinEqTop p : F) = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [adjoinEqTop, h]

def elimInProof_36 (t : addMonoidAlgebra) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => adjoinEqTop (t = some c)) fun r => adjoinEqTop (∃ j, e j = r)

lemma elimIff_3 {t t' : addMonoidAlgebra} {e : J → R} : InlCondition_2 (elimInProof_36 t e) t' ↔ t = t' := by
  simp only [InlCondition_2, elimInProof_36, Sum.elim_inl]
  refine ⟨fun h => ?_, by rintro rfl; simp⟩
  have h1 := h false
  have h2 := h true
  rcases t with _ | _ | _ <;> rcases t' with _ | _ | _ <;> simp_all [adjoinEqTop]
lemma tIdentity_4 {J' : Type} {t t' : addMonoidAlgebra} {e : J → R} {e' : J' → R} (h : elimInProof_36 t e = elimInProof_36 t' e') : t = t' := by
  exact (elimIff_3.1 (h ▸ (elimIff_3.2 rfl : InlCondition_2 (elimInProof_36 t e) t))).symm
lemma elimEqZero_3 (e : J → R) : hvImpl (elimInProof_36 none e) = 0 := by
  simp [hvImpl, wt, elimInProof_36, adjoinEqTop]
lemma elimEqOne (b : Bool) (e : J → R) : hvImpl (elimInProof_36 (some b) e) = 1 := by
  simp only [hvImpl, wt, elimInProof_36, Sum.elim_inl, pIff_2, Option.some.injEq]
  exact Finset.card_eq_one.2 ⟨b, by ext; simp [eq_comm]⟩
lemma elimIdentity_10 [Fintype R] [Fintype J] (t : addMonoidAlgebra) {e : J → R} (he : e.Injective) :
    wt (elimInProof_36 t e) = hvImpl (elimInProof_36 t e) + card J := by
  simp only [wt, hvImpl, Finset.card_filter, Fintype.sum_sum_type]
  congr 1
  simp only [elimInProof_36, Sum.elim_inr, pIff_2, ← Finset.card_filter]
  rw [← Finset.card_univ (α := J), ← Finset.card_image_of_injective _ he]
  congr 1; ext r; simp

def IsLeftCondition (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma subgroupGt_2 [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, CompCondition (a · k))
    (hθ : ∀ k, CompCondition (θ · k)) : subgroupInProof_3 D i ((2 + card R) * w) fun z => adjoinEqTop (IsLeftCondition (a z) (θ z)) := by
  unfold IsLeftCondition
  exact subgroupInProof_3.fderivBound (submoduleInProof_27 (submoduleGt fun q => submoduleGt_2 (ha q.1) (hθ q) (ha q.1) fun u v _ => u = 0 ∨ q.1.isLeft → v = 0)
    (by simp [Fintype.card_sum, Fintype.card_prod]))

def inrInProof_2 (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma elimEqSum [Fintype R] [Fintype J] (t : addMonoidAlgebra) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → submoduleInProof_3) :
    ∑ θ, adjoinEqTop (IsLeftCondition (elimInProof_36 t e) θ) * H (inrInProof_2 e θ) = ∑ z, H z := by
  rw [← rangeIdentity_6 (0 : F) (Prod.map (Sum.inr ∘ e) id : J × Fin w → (Bool ⊕ R) × Fin w)
    (by
      rintro ⟨a, k⟩ ⟨a', k'⟩ h
      simp only [Prod.map, Function.comp, id, Prod.mk.injEq, Sum.inr.injEq] at h
      rw [he h.1, h.2]) H]
  refine Finset.sum_congr rfl fun θ _ => congrArg (· * H (inrInProof_2 e θ)) (propextExactsEq (forall_congr' fun ⟨q, k⟩ => ?_))
  refine imp_congr_left ?_
  rcases q with c | r <;> simp [elimInProof_36, iffR]

def comapEqValuation [Fintype M] (maskSubmodule : M → K → F) (a : K → F) (B : M → submoduleInProof_3) : submoduleInProof_3 := ∑ m, adjoinEqTop (a = maskSubmodule m) * B m

section
variable [Fintype M] {maskSubmodule : M → K → F} {a : K → F} {B : M → submoduleInProof_3}
lemma maskSubmoduleIdentity (h : maskSubmodule.Injective) (m : M) : comapEqValuation maskSubmodule (maskSubmodule m) B = B m := by
  simp only [comapEqValuation, h.eq_iff, sumEqCountP]
lemma aEqMaskSubmodule (h : comapEqValuation maskSubmodule a B ≠ 0) : ∃ m, a = maskSubmodule m := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, prodIdentityIndep (left_ne_zero_of_mul hm)⟩
lemma subgroupGtMaskSubmodule [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → submoduleInProof_3} (ha : ∀ k, CompCondition (a · k))
    (h : ∀ m, subgroupInProof_3 D i s (B · m)) :
    subgroupInProof_3 D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => comapEqValuation maskSubmodule (a z) (B z) := by
  refine subgroupInProof_3.xGtFromCols fun m => subgroupInProof_3.mul (s := card K) ?_ (h m)
  refine subgroupInProof_3.fderivBound (p := fun z => a z = maskSubmodule m) (submoduleInProof_40 (submoduleInProof_27 (submoduleGt fun k =>
    submoduleGt_2 (ha k) (ha k) (ha k) fun u _ _ => u = maskSubmodule m k) (by simp)) fun z => propextExactsEq funext_iff)
lemma sumEqMaskSubmodule [Fintype K] (h : maskSubmodule.Injective) {f : (K → F) → submoduleInProof_3} (hf : ∀ a, f a ≠ 0 → ∃ m, a = maskSubmodule m) :
    ∑ a, f a = ∑ m, f (maskSubmodule m) := by
  refine (Fintype.sum_of_injective maskSubmodule h _ f (fun a ha => ?_) fun _ => rfl).symm
  by_contra hNeInProof
  obtain ⟨m, rfl⟩ := hf a hNeInProof
  exact ha ⟨m, rfl⟩
end

lemma sumEqElim_2 {n : ℕ} (t : addMonoidAlgebra) (f : Fin n → submoduleInProof_3) (g : Bool → submoduleInProof_3) :
    ∑ c, adjoinEqTop (none = t) * f c + ∑ b, adjoinEqTop (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cutOutInWeightGtSum [Fintype A] {T : (A → F) → (Λ → F) → submoduleInProof_3} (h : ∀ u, CutOutInWeightImpl sd b (T u)) :
    CutOutInWeightImpl sd (b + card A) fun x => ∑ u, T u x := by
  exact CutOutInWeightImpl.algebraMapIff (by simp) h
lemma cutOutInWeightGt_4 (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → submoduleInProof_3) :
    CutOutInWeightImpl sd 0 fun x => T fun a => x (r a) := by
  exact CutOutInWeightImpl.detLog p fun x y hxy => congrArg T (funext fun a => hxy _ (hr a))
lemma cutOutInWeightGt_3 {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → submoduleInProof_3) : CutOutInWeightImpl sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) := by
  exact CutOutInWeightImpl.detLog p fun x y hxy => congrArg₂ T (funext fun a => hxy _ (hr a)) (funext fun a => hxy _ (hr' a))
lemma cutOutInWeightGtR {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (rInProof_3 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → submoduleInProof_3) :
    CutOutInWeightImpl sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) := by
  refine CutOutInWeightImpl.detLog p fun x y hxy => ?_
  have e : ∀ {B : Type} (q : B → Λ), (∀ a, sd (q a) = p) → (fun a => x (q a)) = fun a => y (q a) :=
    fun q hq => funext fun a => hxy _ (hq a)
  rw [e r hr, e r' hr', e r'' rInProof_3]
lemma cutOutInWeightGt_2 [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → submoduleInProof_3}
    (h : ∀ u, CutOutInWeightImpl sd 0 (T u)) : CutOutInWeightImpl sd (card A) fun x => T (fun a => x (r a)) x := by
  refine ((cutOutInWeightGtSum fun u => (cutOutInWeightGt_4 r p hr fun v => adjoinEqTop (u = v)).mul (h u)).mono (by simp)).congr fun x => ?_
  exact (sumIdentity_4 _ fun u => T u x).symm
end

end
end ArithmeticProofFramework.DyadicCycleBound.matrixAddSubgroup

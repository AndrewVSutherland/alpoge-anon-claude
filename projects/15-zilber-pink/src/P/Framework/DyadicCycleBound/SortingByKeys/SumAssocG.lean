module

public import P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aevalEqZero_2

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def SubmoduleCardCondition_10 (s a : ℕ) (f : (ι → F) → submoduleInProof_3) (g : (κ → F) → submoduleInProof_3) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → submoduleInProof_3) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    SubmoduleValCondition s L ∧ (∀ x, SignTypeExactsCondition (L x)) ∧ (∀ k, CompCondition (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def InrInlCondition_7 (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → submoduleInProof_3) : Prop :=
  SubmoduleCardCondition_10 s a (fun x : ι ⊕ μ → F => adjoinEqTop ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def evalEqZero (f : (ι → F) → submoduleInProof_3) (g : (κ → F) → submoduleInProof_3) (x : ι ⊕ κ → F) : submoduleInProof_3 :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def existsCardValuationCondition (Q : Type) [Fintype Q] (f : (ι → F) → submoduleInProof_3) (x : Q × ι → F) : submoduleInProof_3 := ∏ q, f fun i => x (q, i)

lemma ownGt {f : (κ → F) → F} (hf : CompCondition f) {r : (ι → F) → κ → F} (hr : ∀ k, CompCondition (r · k)) :
    CompCondition fun x => f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x => (e _).trans (e' x)⟩

namespace SubmoduleCardCondition_10
variable {f f' : (ι → F) → submoduleInProof_3} {g : (κ → F) → submoduleInProof_3} {g' : (κ' → F) → submoduleInProof_3}

lemma mono (H : SubmoduleCardCondition_10 s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : SubmoduleCardCondition_10 s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, submoduleInProof_27 hL h1, R⟩

lemma congr (H : SubmoduleCardCondition_10 s a f g) (e : ∀ x, f' x = f x) : SubmoduleCardCondition_10 s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x => (e x).trans (h x)⟩

lemma subringLinearMap [IsEmpty κ] (H : SubmoduleValCondition s f) (hf : ∀ x, SignTypeExactsCondition (f x)) (hg : ∀ y, g y = 1) : SubmoduleCardCondition_10 s 0 f g := by
  refine ⟨Empty, inferInstance, fun x => f fun i => x (.inl i), fun _ => isEmptyElim, by simp,
    submoduleGt_5 H Sum.inl, fun _ => hf _, isEmptyElim, fun x => ?_⟩
  simp [hg]

lemma comp (H : SubmoduleCardCondition_10 s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, CompCondition (ρ · i)) :
    SubmoduleCardCondition_10 s a (fun x => f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hσ : ∀ j, CompCondition fun y : ι' ⊕ A → F => Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hρ i).supportEqAlgebraMap _, .existsArithmeticAbelianHeights _]
  ⟨A, _, fun y => L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y => r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, submoduleInProof_14.comp hL hσ,
    fun _ => hs _, fun k => ownGt (hr k) hσ, fun x => e (ρ x)⟩

lemma target (H : SubmoduleCardCondition_10 s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, CompCondition (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    SubmoduleCardCondition_10 s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x => ρ (r x), hA, hL, hs, fun k => ownGt (hρ k) hr,
    fun x => by simp [e, e']⟩

lemma mul (H : SubmoduleCardCondition_10 s a f g) (H' : SubmoduleCardCondition_10 s' a' f' g') :
    SubmoduleCardCondition_10 (s + s') (a + a') (fun x => f x * f' x) (evalEqZero g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y => L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y => Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, submoduleInProof_14.mul (submoduleGt_5 hL _) (submoduleGt_5 hL' _),
    fun y => (hs _).mul (hs' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(hr k).supportEqAlgebraMap _, (hr' k).supportEqAlgebraMap _]
  · dsimp only
    rw [e, e', sum_mul_sum, inlEqSum]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [Sum.elim_comp_map, evalEqZero]
    ring

lemma mprInProof [Fintype μ] {f : (ι ⊕ μ → F) → submoduleInProof_3} (H : SubmoduleCardCondition_10 s a f g) :
    SubmoduleCardCondition_10 s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j => Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    funext j; rcases j with (_ | _) | _ <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y => L fun j => y (Equiv.sumAssoc ι μ A j),
    fun y => r fun j => y (Equiv.sumAssoc ι μ A j), by simp; omega,
    submoduleGt_5 hL (Equiv.sumAssoc ι μ A), fun _ => hs _, fun k => (hr k).supportEqAlgebraMap (Equiv.sumAssoc ι μ A),
    fun x => ?_⟩
  simp only [e, inlEqSum, h]

lemma inlMemInr (Q : Type) [Fintype Q] (H : SubmoduleCardCondition_10 s a f g) :
    SubmoduleCardCondition_10 (card Q * s) (card Q * a) (existsCardValuationCondition Q f) (existsCardValuationCondition Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y => ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p => r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    submoduleGtProd fun q => submoduleGt_5 hL (Sum.map (q, ·) (q, ·)), fun _ => SignTypeExactsCondition.inlMemInr fun _ => hs _,
    fun p => (hr p.2).supportEqAlgebraMap (Sum.map (p.1, ·) (p.1, ·)), fun x => ?_⟩
  simp only [existsCardValuationCondition, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sumIdentity_8, ← sumIdentity_10]
  rfl

lemma prodGt_18 (T : ℕ) (H : SubmoduleCardCondition_10 s a f g) :
    SubmoduleCardCondition_4 s 0 a (fun x : zMod T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x => ∏ c, L (x c), r, hA, StarCastGtCondition.detLog hL, fun _ => SignTypeExactsCondition.inlMemInr fun _ => hs _, hr,
    fun x => ?_⟩
  simp only [e, ← sumIdentity_8, prod_mul_distrib]

lemma mvPolynomialEqAlgebraMap_3 (H : SubmoduleCardCondition_10 s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, CompCondition (ρ · i)) :
    SubmoduleCardCondition_10 (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : CompCondition fun y : ι' ⊕ Unit → F => y (.inr ()) := .existsArithmeticAbelianHeights _
  have Z : SubmoduleCardCondition_10 1 0 (fun y : ι' ⊕ Unit → F => adjoinEqTop (y (.inr ()) = 0))
      fun _ : Empty → F => (1 : submoduleInProof_3) :=
    subringLinearMap (submoduleGt_2 v v v fun b _ _ => b = 0) (fun _ => SignTypeExactsCondition.adjoinEqTop _) fun _ => rfl
  refine ((((Z.mul (H.comp ρ hρ)).mprInProof).target (fun y k => y (.inr k)) (fun k => .existsArithmeticAbelianHeights _)
    fun y => by simp [evalEqZero]).mono le_rfl (by simp)).congr fun x => (sumIdentity_4 (0 : Unit → F)
    fun b => f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma elimInProof {realInProof_77 : Type} {g'' : (realInProof_77 → F) → submoduleInProof_3} (H : SubmoduleCardCondition_10 s a f (evalEqZero g (evalEqZero g' g''))) :
    SubmoduleCardCondition_10 s a f (evalEqZero (evalEqZero g g') g'') :=
  H.target (fun y j => y (Equiv.sumAssoc κ κ' realInProof_77 j)) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun y => by
    simp [evalEqZero, mul_assoc]

lemma logGtRec {r : ℕ} (H : SubmoduleCardCondition_10 s a f (evalEqZero g (existsCardValuationCondition (Fin r) g))) :
    SubmoduleCardCondition_10 s a f (existsCardValuationCondition (Fin (r + 1)) g) :=
  H.target (fun y p => y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ => .existsArithmeticAbelianHeights _) fun y => by simp [evalEqZero, existsCardValuationCondition, Fin.prod_univ_succ]
end SubmoduleCardCondition_10

lemma InrInlCondition_7.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → submoduleInProof_3} {g : (κ → F) → submoduleInProof_3}
    {g' : (κ' → F) → submoduleInProof_3} (H : InrInlCondition_7 s a φ g) (H' : SubmoduleCardCondition_10 s' a' f g') :
    SubmoduleCardCondition_10 (s + s') (card μ + (a + a')) (fun x => f (φ x)) (evalEqZero g g') :=
  (SubmoduleCardCondition_10.mprInProof (SubmoduleCardCondition_10.mul H (H'.comp (fun x k => x (Sum.inr k)) fun k => .existsArithmeticAbelianHeights _))).congr
    fun x => (sumIdentity_4 (φ x) f).symm

end
end ArithmeticProofFramework.DyadicCycleBound.CompUnusedVariablesTheory

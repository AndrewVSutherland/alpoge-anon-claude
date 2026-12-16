module
public import P.Framework.DyadicCycleBound.EqualityGadgets.MvPolynomialIdentity
public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.FailCompTheory
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G Bl matrixInProof_2 N : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype matrixInProof_2] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : MatrixSubmoduleGoodFailData H G matrixInProof_2 ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : Bl × N ≃ zMod l) (v₀ : H) (i₀ : G)
  (e : MatrixSubmoduleSrcData κ H Bl matrixInProof_2 ((Bool × Fin β) × N) (zMod l)) (e' : H × Bool × Fin β ≃ Fin r)

def expIntegral (x : H → Bool × Fin β → submoduleInProof_6 l) (b : Bl) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def rowCond (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → submoduleInProof_6 l) : submoduleInProof_3 :=
  adjoinEqTop (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.pNeNatDegree e (a (.inr ((false, i₀), 0))) else 1) * T.existsIdealMvPolynomial e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def inlInProof_11 (κ : ℕ) (s : addMonoidAlgebra) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → submoduleInProof_6 l) : submoduleInProof_3 :=
  adjoinEqTop (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (adjoinEqTop (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.inlGt fl κ s (expIntegral ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def submoduleInProof_506 : ((Bl → (H × G) × Fin ld × N → F) × (H × G → submoduleInProof_6 l)) ≃ (H × G → Fin (ld + 1) → submoduleInProof_6 l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma submoduleEqInlGt_2 (h : submonoidMatrix fl) (x : H → Bool × Fin β → submoduleInProof_6 l) :
    ∑ θ : H × G → Fin (ld + 1) → submoduleInProof_6 l, ∏ v, rowCond T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (evalEqZero_2 fl v q.1) q.2) =
      T.inlGt fl κ none (expIntegral ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (submoduleInProof_506 ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [rowCond, submoduleInProof_506, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  refine (prodEqSum_5 h i₀ fun v y => (if v = v₀ then T.pNeNatDegree e y else 1) *
    T.existsIdealMvPolynomial e v y (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (evalEqZero_2 fl v p.1, p.2)).trans ?_
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rfl

variable {fl} in
lemma submoduleEqInlGt_3 (h : submonoidMatrix fl) (s : addMonoidAlgebra) (x : H → Bool × Fin β → submoduleInProof_6 l) :
    ∑ θ : H × G → Fin r → submoduleInProof_6 l, ∏ v, inlInProof_11 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (evalEqZero_2 fl v q.1) q.2) =
      T.inlGt fl κ s (expIntegral ε x) := by
  have : Nonempty H := ⟨v₀⟩
  refine (prodEqSum_5 h i₀ fun v (Θ : Fin r → submoduleInProof_6 l) => adjoinEqTop (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.inlGt fl κ s (expIntegral ε fun u t => Θ (e' (u, t))) else 1).trans ?_
  have key : ∀ Θ : Fin r → submoduleInProof_6 l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun i => x (e'.symm i).1 (e'.symm i).2 := by
    refine fun Θ => ⟨fun hΘ => funext fun i => ?_, by rintro rfl v t; simp⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := e'.surjective i
    simp [hΘ]
  simp only [Finset.prod_mul_distrib, prodIdentity, Fintype.prod_ite_eq', key, sumIdentity_4, Equiv.symm_apply_apply]

variable [Val] {T} (hd : submoduleInProof_14 1 T.TotalDegreeValuationSubringCondition_2) (hvImpl : ∀ v, submoduleInProof_14 1 (T.artinLSeriesFilter v))
  (hF : MatrixPosCardBitsData H G Bl matrixInProof_2 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma submoduleGt_91 {ι : Type} {s : ℕ} {Φ : (ι → F) → submoduleInProof_3} (h : submoduleInProof_14 s Φ) (p : Prop) [Decidable p] :
    submoduleInProof_14 s fun x => if p then Φ x else 1 := by
  by_cases hp : p
  · exact submoduleInProof_40 h fun x => by simp [hp]
  · exact submoduleInProof_40 oneGt fun x => by simp [hp]

include hd hvImpl hF
lemma cardRowCond (v : H) :
    submoduleBinaryPolynomial ((2 * card G + 1) * 2 ^ l + 400404 * mvPolynomialIdentity (card Bl) R σ) (rowCond T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × zMod l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  unfold submoduleBinaryPolynomial
  refine submoduleInProof_14.mono (submoduleInProof_14.mul (submoduleGt fun p => submoduleGt_8 (f := fun x q => x (.inr (p, 0), q))
      (g := fun x q => x (.inr ((false, i₀), 0), q)) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)
    (submoduleInProof_14.mul (submoduleGt_91 (submoduleGt_39 hd hF e (Θ := fun x q => x (.inr ((false, i₀), 0), q)) fun _ => CompCondition.existsArithmeticAbelianHeights _) (v = v₀))
      (submoduleCard_5 hvImpl hF e v (Θ := fun x q => x (.inr ((false, i₀), 0), q))
        (x := fun x b p => x (.inl p.1, ε (b, p.2))) (w := fun x b p => x (.inr (p.1, p.2.1.succ), ε (b, p.2.2)))
        (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) fun _ _ => CompCondition.existsArithmeticAbelianHeights _))) (le_of_eq ?_) fun x => rfl
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

lemma cardInl_2 (t₀ : Fin β) (s : addMonoidAlgebra) (v : H) :
    submoduleBinaryPolynomial ((2 * card G * r + 2 * β) * 2 ^ l + 402 * mvPolynomialIdentity (card Bl) R σ) (inlInProof_11 T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × zMod l) := ⟨(.inl (true, t₀), 0)⟩
  unfold submoduleBinaryPolynomial
  refine submoduleInProof_14.mono (submoduleInProof_14.mul (submoduleGt fun p => submoduleGt fun t => submoduleGt_8 (f := fun x q => x (.inr (p, t), q))
      (g := fun x q => x (.inr ((false, i₀), t), q)) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)
    (submoduleInProof_14.mul (submoduleGt fun t => submoduleGt_8 (f := fun x q => x (.inr ((false, i₀), e' (v, t)), q))
      (g := fun x q => x (.inl t, q)) (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _)
      (submoduleGt_91 (submoduleGtInlGt hd hvImpl hF fl s (X := fun x b k => x (.inr ((false, i₀), e' (k.1, k.2.1)), ε (b, k.2.2)))
        fun _ _ => CompCondition.existsArithmeticAbelianHeights _) (v = v₀)))) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  · simp only [inlInProof_11]
    congr 1
    exact propextExactsEq (forall_congr' fun p => funext_iff.symm)

include ε v₀ i₀ e in
lemma submoduleEqInlGt {fl} (h : submonoidMatrix fl) (hβ : 0 < β) : ∃ A : LevelReduction.LogHeightCondition (submoduleInProof_6 l) H G β ld,
    (∀ (x : H → Bool × Fin β → submoduleInProof_6 l) s, ∑ θ : H × G → Fin (LevelReduction.elimCard_5 (card H) β ld s) → submoduleInProof_6 l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (evalEqZero_2 fl v q.1) q.2) = T.inlGt fl κ s (expIntegral ε x)) ∧
    ∀ s v, submoduleBinaryPolynomial ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * mvPolynomialIdentity (card Bl) R σ) (A s v) := by
  have hc : card (H × Bool × Fin β) = 2 * β * card H := by simp [Fintype.card_prod]; ring
  let e' := Fintype.equivFinOfCardEq hc
  refine ⟨fun s => match s with
    | none => rowCond T ε v₀ i₀ e
    | some c => inlInProof_11 T fl ε v₀ i₀ e' κ (some c), fun x s => ?_, fun s v => ?_⟩
  · cases s with
    | none => exact submoduleEqInlGt_2 T ε v₀ i₀ e h x
    | some c => exact submoduleEqInlGt_3 T ε v₀ i₀ e' h (some c) x
  · cases s with
    | none =>
      refine submoduleInProof_27 (cardRowCond ε v₀ i₀ e hd hvImpl hF v) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
      nlinarith
    | some c =>
      refine submoduleInProof_27 (cardInl_2 fl ε v₀ i₀ e' hd hvImpl hF ⟨0, hβ⟩ (some c) v) (add_le_add (Nat.mul_le_mul_right _ ?_) (by omega))
      nlinarith

end
end ArithmeticProofFramework.DyadicCycleBound.FailCompTheory

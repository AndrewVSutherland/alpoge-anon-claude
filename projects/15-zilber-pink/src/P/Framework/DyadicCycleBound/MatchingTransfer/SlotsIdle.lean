module

public import P.Framework.DyadicCycleBound.SortingByKeys.InlIdentityInlCondition
public import P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev submoduleInProof_75 (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev submoduleInProof_25 (R : Type) := Bool ⊕ Bool × Option R
abbrev submoduleInProof_49 (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev BtImpl (R : Type) (τ w : ℕ) := (Bool ⊕ submoduleInProof_49 R τ) ⊕ Fin w
abbrev submoduleInProof_23 (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev submoduleInProof_66 (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × submoduleInProof_75 R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3
    × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (submoduleInProof_75 R w ⊕ Bool × L → F) → submoduleInProof_3)

def toLinearMapToAddMonoidHom (u : Bool × Fin 3 × Fin k → F) (b i) := normedFieldEqNorm fun j => u (b, i, j)
def cbImpl (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (adjoinEqTop (toLinearMapToAddMonoidHom u false 0 < e)) fun p => adjoinEqTop (cond p.2 (toLinearMapToAddMonoidHom u false 1 < toLinearMapToAddMonoidHom u p.1 2) (toLinearMapToAddMonoidHom u p.1 2 <
    toLinearMapToAddMonoidHom u false 1)))
def extendCond (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def evalEqUniv (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × submoduleInProof_75 R w → F)
    (g : Option (Bool × Bool) → F) : submoduleInProof_25 R → BtImpl R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (adjoinEqTop b)) (Sum.elim (adjoinEqTop <| none = ·) fun i => c (b,
    i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g
      (p.1, true)))
      (Sum.elim (adjoinEqTop <| some p = ·) (extendCond e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def existsNumberFieldMvPolynomial (g g' : F) (m : submoduleInProof_75 R w → F) (x : Bool × L → F) : submoduleInProof_3 :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else adjoinEqTop (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def SubmoduleCondition_50 (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : submoduleInProof_25 R × BtImpl R τ w → F) (u : Bool × Fin 3 ×
    Fin k → F)
    (m : Bool × submoduleInProof_75 R w → F) : Prop :=
  (∀ p, y p = evalEqUniv e₁ e₂ e₃ c u m (cbImpl e u) p.1 p.2) ∧ ComplIsComplStepRevData e (toLinearMapToAddMonoidHom u true) (toLinearMapToAddMonoidHom u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def existsIdealMvPolynomial (e : ℕ) (x : submoduleInProof_23 τ L ⊕ submoduleInProof_25 R × BtImpl R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × submoduleInProof_75 R w → F) : submoduleInProof_3 :=
  adjoinEqTop (SubmoduleCondition_50 e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, existsNumberFieldMvPolynomial A (cbImpl e u (s, true)) (cbImpl e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def argInProof_2 (e : ℕ) (x : submoduleInProof_23 τ L ⊕ submoduleInProof_25 R × BtImpl R τ w → F) : submoduleInProof_3 := ∑ u, ∑ v, ∑ m, existsIdealMvPolynomial e₁ e₂ e₃ A e x u v m

lemma submoduleGt_73 {ι : Type} [Nonempty ι] (hA : ∀ b, submoduleInProof_14 s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → submoduleInProof_75
    R w → F}
    {x : (ι → F) → Bool × L → F} (hg : CompCondition g) (hg' : CompCondition g') (hm : ∀ j, CompCondition (m · j)) (hx : ∀ j, CompCondition
      (x · j)) :
    submoduleInProof_14 (10 * s + 10 * (10 * s + 10 * (card (submoduleInProof_75 R w) + card L))) fun z => existsNumberFieldMvPolynomial A (g z) (g' z) (m z)
      (x z) := by
  have hy : ∀ i, CompCondition fun z => Sum.elim (m z) (x z) i := Sum.rec hm hx
  exact submoduleInProof_40 (submoduleIdentity_8 hg ((hA true).comp hy) (submoduleIdentity_8 hg' ((hA false).comp hy)
    (submoduleGt_3 (submoduleGt_8 (K := submoduleInProof_75 R w) hm fun _ => CompCondition.const 0)
      (submoduleGt_8 (K := L) (fun i => hx (false, i)) fun i => hx (true, i))))) fun z => rfl

lemma cardInProof_89 {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    submoduleInProof_4 (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => cbImpl e fun p => x (r p) := by
  letI := Val.aevalEqZero_2
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, CompCondition (a · i)) →
      (∀ i, CompCondition (b · i)) → submoduleInProof_14 (5 * k + 1) fun x => adjoinEqTop (x (.inr o) = adjoinEqTop (normedFieldEqNorm (a x) < normedFieldEqNorm (b x))) :=
    fun o ha hb => submoduleInProof_40 (submoduleSubmoduleGt_5.submoduleGt_7 k ha hb (CompCondition.const 0) (CompCondition.existsArithmeticAbelianHeights (.inr o))) fun x =>
      propextExactsEq <| iffAIdentity.trans <| iff_congr Iff.rfl
        ⟨Or.inl, fun h => h.resolve_right fun h' => absurd h'.2 (by decide)⟩
  refine submoduleInProof_40 (submoduleGt fun o => ?_) fun x => propextExactsEq funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [cbImpl, toLinearMapToAddMonoidHom, cond, Option.elim]
  · simpa only [kIdentity he] using hc (a := fun x j => x (.inl (r (false, 0, j))))
      (b := fun _ => valuationLeOne k e) none (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.const _
  all_goals exact hc _ (fun _ => CompCondition.existsArithmeticAbelianHeights _) fun _ => CompCondition.existsArithmeticAbelianHeights _

lemma powIdentityGt {ι : Type} (rc : Option (Bool × Fin τ) → ι) (powIdentity_6 : Bool × Fin 3 × Fin k → ι) (zMod_10 :
    Bool × submoduleInProof_75 R w → ι)
    (coeffIffRange : Option (Bool × Bool) → ι) (o : ι) (p : submoduleInProof_25 R × BtImpl R τ w) : submoduleInProof_14 128 fun x : ι → F => adjoinEqTop (x
      o =
      evalEqUniv e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (powIdentity_6 i)) (fun i => x (zMod_10 i)) (fun i => x (coeffIffRange i))
        p.1 p.2) := by
  haveI : Nonempty ι := ⟨o⟩
  have hl : ∀ {f : (ι → F) → F}, CompCondition f → submoduleInProof_14 128 fun x : ι → F => adjoinEqTop (x o = f x) := fun hf =>
    submoduleGt_10 (CompCondition.existsArithmeticAbelianHeights o) hf (CompCondition.const 0) (CompCondition.const 0) fun a b _ _ => a = b
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [evalEqUniv, extendCond, Sum.elim_inl, Sum.elim_inr, cond, Option.elim]
  all_goals first
    | exact hl (by first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.const _ | exact extendGt _ _ _)
    | exact submoduleGt_10 (CompCondition.existsArithmeticAbelianHeights o) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) (by first | exact CompCondition.existsArithmeticAbelianHeights _ | exact CompCondition.const _)
        fun a b c e => a = (b + c) * e
    | exact submoduleGt_10 (CompCondition.existsArithmeticAbelianHeights o) (CompCondition.existsArithmeticAbelianHeights _) (extendGt _ _ _) (extendGt _ _ _)
        fun a b c e => a = if b = 1 then c else e

lemma submoduleEqPowIdentity {ι : Type} {e : ℕ} (he : e < 2 ^ k) (powIdentity_6 : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → submoduleInProof_3, submoduleInProof_14 (200 * k + 100) Φ ∧ ∀ x, x g = adjoinEqTop (toLinearMapToAddMonoidHom (fun i => x (powIdentity_6 i)) false 0 < e) →
      Φ x = adjoinEqTop (ComplIsComplStepRevData e (toLinearMapToAddMonoidHom (fun i => x (powIdentity_6 i)) true) (toLinearMapToAddMonoidHom (fun i => x (powIdentity_6 i)) false)) := by
  haveI : Nonempty ι := ⟨g⟩
  have h0 : normedFieldEqNorm (valuationLeOne k 0) = 0 := kIdentity (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, CompCondition fun x : ι → F => x (powIdentity_6 (b, i, j)) := fun _ _ _ => CompCondition.existsArithmeticAbelianHeights _
  have c : ∀ n, ∀ j : Fin k, CompCondition fun _ : ι → F => valuationLeOne k n j := fun _ _ => CompCondition.const _
  refine ⟨_, submoduleInProof_27 ((submoduleGt_8 (l false 0) (l true 0)).mul (submoduleIdentity_8 (CompCondition.existsArithmeticAbelianHeights g)
    ((submoduleGtAdd k (l true 1) (c 0) (l false 1) (CompCondition.const 1)).depGt
      (submoduleGtAdd k (l false 2) (c 0) (l true 2) (CompCondition.const 1)))
    ((submoduleGt_8 (l false 0) (c e)).depGt ((submoduleGt_8 (l false 1) (c 0)).depGt (submoduleGt_8 (l true 2) (c 0))))))
    (by simp; omega), fun x hx => ?_⟩
  rw [submoduleInProof_163, mulIdentity_11]
  refine propextExactsEq ?_
  simp only [hx, pIff, ComplIsComplStepRevData, toLinearMapToAddMonoidHom, ← injectiveInProof.eq_iff, kIdentity he, h0, h1, add_zero]
  omega

lemma submoduleCard_5 (hA : ∀ b, submoduleInProof_14 s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    submoduleInProof_14 (1000 * (s + card (submoduleInProof_25 R × BtImpl R τ w) + card (submoduleInProof_66 R k w L) + 1)) (argInProof_2 e₁ e₂ e₃ A e) := by
  obtain ⟨Φ, hΦ, hvImpl⟩ := submoduleEqPowIdentity (ι := ((submoduleInProof_23 τ L ⊕ submoduleInProof_25 R × BtImpl R τ w) ⊕ submoduleInProof_66 R k w L) ⊕
    Option (Bool × Bool)) he (fun i => .inl (.inr (.inl i))) (.inr none)
  refine submoduleInProof_27 (submoduleInProof_40 (submoduleCard (submoduleInProof_4.use (cardInProof_89 he fun p => .inr (.inl p)) (submoduleInProof_14.mul (submoduleInProof_14.mul
    (submoduleInProof_14.mul (submoduleGt fun q => powIdentityGt e₁ e₂ e₃ (fun i => .inl (.inl (.inl (.inl i))))
      (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr (.inr i)))) .inr
      (.inl (.inl (.inr q))) q) hΦ) (submoduleGt fun q : Fin 3 × Fin k =>
      submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (.inl (.inl (.inl (.inl none))))) (CompCondition.existsArithmeticAbelianHeights (.inl (.inr (.inl (true, q)))))
        (CompCondition.existsArithmeticAbelianHeights (.inl (.inr (.inl (false, q))))) fun a b c => a ≠ 1 → b = c))
    (submoduleGtProd fun t => submoduleGt_73 A hA (m := fun z j => z (.inl (.inr (.inr (.inr (t, j))))))
      (x := fun z p => z (if p.1 = t then .inl (.inl (.inl (.inr p))) else
        .inl (.inr (.inr (.inl p.2)))))
      (CompCondition.existsArithmeticAbelianHeights (.inr (some (t, true)))) (CompCondition.existsArithmeticAbelianHeights (.inr (some (t, false)))) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
      fun _ => CompCondition.existsArithmeticAbelianHeights _))))
    fun x => ?_) ?_
  · simp only [argInProof_2, existsIdealMvPolynomial, inlEqSum, apply_ite, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [hvImpl]
    · simp only [SubmoduleCondition_50, mulIdentity_11, and_assoc, imp_forall_iff, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hAx : card (submoduleInProof_66 R k w L) = 6 * k + card L + 2 * card (submoduleInProof_75 R w) := by
      simp only [submoduleInProof_66, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h5 : card (Option (Bool × Bool)) = 5 := rfl
    have h3 : card (Fin 3 × Fin k) = 3 * k := by simp
    have h2 : card Bool = 2 := rfl
    rw [h5, h3, h2, hAx]
    omega

variable {D i : ℕ}
lemma addLePow_59 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    CoeffSupportCondition i (i + 1) (existsNumberFieldMvPolynomial A g g' m x) ∧ idealEqLog D (existsNumberFieldMvPolynomial A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold existsNumberFieldMvPolynomial
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(SignTypeExactsCondition.adjoinEqTop _).epImpl, (oneBound_3 _).trans (one_le_pow₀ (by norm_num))⟩]

lemma sumLeCard_23 {B : Type} [Fintype B] {f : (B → F) → submoduleInProof_3} {n : ℕ} (h : ∀ b, idealEqLog D (f b) ≤ 2 ^ n) :
    idealEqLog D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (sumBound_2 _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq ?_)
  simp [Fintype.card_fun, ZMod.card, pow_add, nsmul_eq_mul]
lemma prodLeCard_2 {B : Type} [Fintype B] {f : B → submoduleInProof_3} {n : ℕ} (h : ∀ b, idealEqLog D (f b) ≤ 2 ^ n) :
    idealEqLog D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (prodBound _ _).trans
    ((Finset.prod_le_prod₀ (fun b _ => valueNonneg _ _) fun b _ => h b).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
lemma mulBoundInProof_38 {p : Prop} {a : submoduleInProof_3} : idealEqLog D (adjoinEqTop p * a) ≤ idealEqLog D a := by
  exact mulLeCard.trans
    (by simpa using mul_le_mul_of_nonneg_right (oneBound_3 (D := D) p) (valueNonneg D a))

lemma addLeCard_5 (hA : ∀ b y, CoeffSupportCondition i (i + 1) (A b y) ∧ idealEqLog D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    CoeffSupportCondition i (i + 1) (argInProof_2 e₁ e₂ e₃ A e x) ∧ idealEqLog D (argInProof_2 e₁ e₂ e₃ A e x) ≤ 2 ^ (card (submoduleInProof_66 R k w L) + 4 * s)
      := by
  unfold argInProof_2 existsIdealMvPolynomial
  refine ⟨CoeffSupportCondition.mprInProof fun u _ => CoeffSupportCondition.mprInProof fun v _ => CoeffSupportCondition.mprInProof fun m _ =>
    (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun b _ => (addLePow_59 A hA _ _ _ _).1), ?_⟩
  refine (sumLeCard_23 fun u => sumLeCard_23 fun v => sumLeCard_23 fun m => mulBoundInProof_38.trans
    (prodLeCard_2 fun b => (addLePow_59 A hA _ _ _ _).2)).trans_eq ?_
  congr 1
  simp only [submoduleInProof_66, Fintype.card_sum, Fintype.card_bool]
  ring

end
end ArithmeticProofFramework.DyadicCycleBound.HeightTransferImpl

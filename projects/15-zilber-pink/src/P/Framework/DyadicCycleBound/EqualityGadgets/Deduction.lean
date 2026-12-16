module

public import P.Framework.DyadicCycleBound.EqualityGadgets.ArgVal
public import Mathlib.GroupTheory.Perm.Cycle.Basic

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma existsEquivPerm (α : Type) [Fintype α] : ∃ c : Equiv.Perm α,
    ∀ (β : Type) (f : α → β), (∀ a, f a = f (c a)) →
    ∀ a b, f a = f b := by
  obtain ⟨c, hc, -⟩ := (univ : Finset α).exists_cycleOn
  refine ⟨c, fun β f hf a b => ?_⟩
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq (mem_univ a) (mem_univ b)
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

lemma existsEquivPerm_3 {Y Z : Type} [Fintype Y] (v : Y → Z) : ∃ σ : Equiv.Perm Y, (∀ p, v (σ p) = v p) ∧
    ∀ (β : Type) (w : Y → β), (∀ p, w p = w (σ p)) → ∀ p q, v q = v p → w p = w q := by
  choose c hc using fun z : Z => existsEquivPerm {p // v p = z}
  refine ⟨(Equiv.sigmaFiberEquiv v).permCongr (Equiv.Perm.sigmaCongrRight c), fun p => (c _ _).2,
    fun β w hw p q hq => ?_⟩
  have key z (s t : {p // v p = z}) : w s = w t :=
    hc z β (fun s => w s.1) (by rintro ⟨y, rfl⟩; exact hw y) s t
  exact key _ ⟨p, rfl⟩ ⟨q, hq⟩

abbrev argInProof_2 (C A Pl U : Type) := C × A ⊕ Option (Pl ⊕ U)

namespace argInProof_2
variable {C A Pl U : Type} {T T' l : ℕ} (ε : zMod T' × zMod l ≃+ zMod T)
  (arg : C → A → zMod T × (Pl ⊕ U))

def inrGt_3 : argInProof_2 C A Pl U → Option (Pl ⊕ U) := Sum.elim (fun p => some (arg p.1 p.2).2) id
def existsMvPolynomialAeval : argInProof_2 C A Pl U → zMod T' := Sum.elim (fun p => (ε.symm (arg p.1 p.2).1).1) 0
def aevalIdentity_12 (ρ : Equiv.Perm A) : Equiv.Perm (argInProof_2 C A Pl U) :=
  ((Equiv.refl C).prodCongr ρ).sumCongr (.refl _)
def mulEqDiagonal : argInProof_2 C A Pl U × zMod T' → Option A → Option (Option (Pl × zMod T'))
  | (.inl _, _), _ => some none
  | (.inr (some (.inl o)), g), none => some (some (o, g))
  | (.inr (some (.inr _)), _), none => some none
  | (.inr none, _), none => none
  | (.inr _, _), some _ => none

lemma existsInrInl_2 (o : Pl × zMod T') :
    ∃! p : (argInProof_2 C A Pl U × zMod T') × Option A, mulEqDiagonal p.1 p.2 = some (some o) := by
  refine ⟨((.inr (some (.inl o.1)), o.2), none), rfl, ?_⟩
  rintro ⟨⟨(_ | (_ | (_ | _))), g⟩, _ | _⟩ h <;> simp [mulEqDiagonal] at h
  subst h; rfl

variable (x : Pl × zMod T' → submoduleInProof_6 l)
def derivMemW (u : zMod T → U → F) : Option (Pl ⊕ U) → zMod T' → submoduleInProof_6 l
  | none, _ => 0
  | some (.inl o), g => x (o, g)
  | some (.inr j), g => fun q => u (ε (g, q)) j
def adjoinEqMvPolynomial (u : zMod T → U → F) (p : argInProof_2 C A Pl U) (g : zMod T') : submoduleInProof_6 l :=
  derivMemW ε x u (inrGt_3 arg p) (g + existsMvPolynomialAeval ε arg p)
def argInl (u : zMod T → U → F) : argInProof_2 C A Pl U × zMod T' → Option A → submoduleInProof_6 l
  | (p, g), none => adjoinEqMvPolynomial ε arg x u p g
  | (.inl c, g), some r => adjoinEqMvPolynomial ε arg x u (.inl (c.1, r)) g
  | (.inr _, _), some _ => 0

structure DeductionImpl (σ : Equiv.Perm (argInProof_2 C A Pl U)) (ρ : Equiv.Perm A)
    (a : argInProof_2 C A Pl U × zMod T' → Option A → submoduleInProof_6 l) :
    Prop where
  sat : ∀ v i, IsSaturatedImpl x (mulEqDiagonal v i) (a v i)
  own : ∀ c t g, a (.inl (c, t), g) (some t) = a (.inl (c, t), g) none
  var : ∀ p g, a (p, g) none = a (σ p, g + (existsMvPolynomialAeval ε arg p - existsMvPolynomialAeval ε arg (σ p))) none
  fac : ∀ p g r, a (p, g) (some r) = a (aevalIdentity_12 ρ p, g) (some r)

variable {σ : Equiv.Perm (argInProof_2 C A Pl U)} {ρ : Equiv.Perm A}
lemma argInlArg : (argInl ε arg x).Injective := by
  intro u u' h
  funext G j
  simpa [argInl, adjoinEqMvPolynomial, derivMemW, inrGt_3, existsMvPolynomialAeval] using
    congr($h (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2)

lemma deductionArg (s1 : ∀ p, inrGt_3 arg (σ p) = inrGt_3 arg p) (u : zMod T → U → F) :
    DeductionImpl ε arg x σ ρ (argInl ε arg x u) :=
  ⟨by rintro ⟨(_ | (_ | (_ | _))), g⟩ (_ | _) <;> simp [IsSaturatedImpl, mulEqDiagonal, argInl, adjoinEqMvPolynomial, derivMemW, inrGt_3, existsMvPolynomialAeval],
    fun _ _ _ => rfl, fun p g => by simp only [argInl, adjoinEqMvPolynomial, s1, add_assoc, sub_add_cancel],
    fun p g r => by cases p <;> rfl⟩

variable {ε arg x} in
lemma DeductionImpl.aEqArgInl {a} (h : DeductionImpl ε arg x σ ρ a)
    (s2 : ∀ (β : Type) (w : argInProof_2 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, inrGt_3 arg q = inrGt_3 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t') :
    a = argInl ε arg x fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2 := by
  set u := fun G j => a (.inr (some (.inr j)), (ε.symm G).1) none (ε.symm G).2
  have hvImpl v g' : a (.inr v, g') none = derivMemW ε x u v g' := by
    have := h.sat (.inr v, g') none
    rcases v with _ | (_ | _) <;> simpa [IsSaturatedImpl, mulEqDiagonal, derivMemW, u] using this
  have hnone p g : a (p, g) none = argInProof_2.adjoinEqMvPolynomial ε arg x u p g := by
    have e := congrFun (s2 _ (fun q g' => a (q, g' - existsMvPolynomialAeval ε arg q) none)
      (fun q => funext fun g' => by rw [h.var q]; congr 3; abel) p (.inr (inrGt_3 arg p)) rfl)
      (g + existsMvPolynomialAeval ε arg p)
    simp [existsMvPolynomialAeval] at e
    rw [e, hvImpl]; rfl
  ext ⟨p, g⟩ (_ | r) : 2
  · exact hnone p g
  rcases p with ⟨c, t⟩ | v
  · rw [r2 _ (fun t' => a (.inl (c, t'), g) (some r)) (fun t' => h.fac _ g r) t r,
      h.own, hnone]; rfl
  · simpa [IsSaturatedImpl, mulEqDiagonal, argInl] using h.sat (.inr v, g) (some r)

variable [Fintype C] [Fintype A] [Fintype Pl] [Fintype U]
lemma argInlEqDeduction (s1 : ∀ p, inrGt_3 arg (σ p) = inrGt_3 arg p)
    (s2 : ∀ (β : Type) (w : argInProof_2 C A Pl U → β), (∀ p, w p = w (σ p)) →
      ∀ p q, inrGt_3 arg q = inrGt_3 arg p → w p = w q)
    (r2 : ∀ (β : Type) (w : A → β), (∀ t, w t = w (ρ t)) → ∀ t t', w t = w t')
    (Φ : (argInProof_2 C A Pl U × zMod T' → Option A → submoduleInProof_6 l) → submoduleInProof_3) :
    ∑ u, Φ (argInl ε arg x u) = ∑ a, adjoinEqTop (DeductionImpl ε arg x σ ρ a) * Φ a := by
  refine Fintype.sum_of_injective _ (argInlArg ε arg x) _ _
    (fun a ha => by rw [valueEqZero_9 fun hc => ha ⟨_, (hc.aEqArgInl s2 r2).symm⟩, zero_mul])
    fun u => by rw [oneIdentity_2 (deductionArg ε arg x s1 u), one_mul]

lemma argInlEqElim (φ : C → (A → F) → submoduleInProof_3) (t₀ : A) (u : zMod T → U → F) :
    ∏ g, ∏ c, ∏ q, φ c (fun r => argInl ε arg x u (.inl (c, t₀), g) (some r)
      (q + (ε.symm (arg c r).1).2)) =
      ∏ G, ∏ c, φ c fun r =>
        Sum.elim (fun o => x (o, (ε.symm (G + (arg c r).1)).1) (ε.symm (G + (arg c r).1)).2)
        (u (G + (arg c r).1)) (arg c r).2 := by
  rw [← ε.toEquiv.prod_comp, Fintype.prod_prod_type]
  refine prod_congr rfl fun g _ => ?_
  rw [prod_comm]
  refine prod_congr rfl fun q _ => prod_congr rfl fun c _ => ?_
  congr 1; funext r
  have e2 a : ε (g + (ε.symm a).1, q + (ε.symm a).2) = ε (g, q) + a := by simp [← Prod.mk_add_mk]
  rcases hh : (arg c r).2 with o | j <;> simp [argInl, adjoinEqMvPolynomial, derivMemW, inrGt_3, existsMvPolynomialAeval, hh, map_add, e2]

end argInProof_2
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction

import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.IsAdmissible
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.DerivationIntermediateFieldCondition

namespace ExplicitAbelianVarieties.ComputableConditionCondition

open ThetaCharacteristics.K Matrix GaloisIsCommMonObjOfIsProperOfTheory ComputableAlgebraicNumbers.affineHeightIdeal

def finFunctionFinEquivProdCongr (g r : ℕ) : toLexInProof (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def signType (r c i : ℕ) : ℕ := c / r ^ i % r

def lift (g r c : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => signType r (c / r ^ g) i, fun i => signType r (c % r ^ g) i)

theorem signTypeIdentity {d m : ℕ} (μ : Fin d → Fin m) (j : Fin d) : signType m (finFunctionFinEquiv μ) j = μ j := by
  rw [signType, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem liftIdentity_7 {g r : ℕ} (b : toLexInProof (Fin g) r) : SpanBoundArithmeticActionCondition.up b = lift g r (finFunctionFinEquivProdCongr g r b) := by
  have := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)
  have u : (finFunctionFinEquivProdCongr g r b : ℕ) / r ^ g = finFunctionFinEquiv b.1 := congrArg (·.1.1) this
  have v : (finFunctionFinEquivProdCongr g r b : ℕ) % r ^ g = finFunctionFinEquiv b.2 := congrArg (·.2.1) this
  simp only [lift, u, v, signTypeIdentity, SpanBoundArithmeticActionCondition.up]

variable {ι A : Type} {t : ℕ} (e : ι ≃ Fin t)

theorem rangeIff_5 {p : ℕ → Prop} : (∀ b, p (e b)) ↔ ∀ c ∈ List.range t, p c :=
  (e.surjective.forall (p := fun c => p c)).symm.trans (by simp [Fin.forall_iff])

theorem rangeIff_9 {p : ℕ → Prop} : (∃ b, p (e b)) ↔ ∃ c ∈ List.range t, p c :=
  (e.surjective.exists (p := fun c => p c)).symm.trans (by simp [Fin.exists_iff])

theorem rangeIdentity_82 (f : ℕ → A) (d : A) (c : Fin t) : ((List.range t).map f).getD c d = f c := by simp

theorem pointsNeMvPolynomial {B : Type} {l : List A} {ρ : A → B} {w : ι → B} (d : A) (h : ∀ b, ∃ a ∈ l, ρ a = w b) :
    ∃ u ∈ ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.flatMapInProof l t, (fun b => ρ (u.getD (e b) d)) = w := by
  choose f m o using h
  exact ⟨List.ofFn fun c => f (e.symm c),
    ComputableAlgebraicNumbers.OptionToListOptionSomeIffTheory.flatMapIff.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => m _⟩, funext fun b => by simp [o]⟩

noncomputable def subInProof_8 (w : List AlgebraicNumbers) (b : ι) : AlgebraicNumbers := w.getD (e b) 0

theorem depMemSubmodule {v : Fin t → AlgebraicNumbers} {S : Set (List AlgebraicNumbers)} :
    v ∘ e ∈ Submodule.span AlgebraicNumbers (subInProof_8 e '' S) ↔ v ∈ Submodule.span AlgebraicNumbers (matrixIdentity_127 t '' S) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := (LinearEquiv.funCongrLeft AlgebraicNumbers AlgebraicNumbers e).toLinearMap)
    (LinearEquiv.injective _), Set.image_image]
  rfl

theorem submoduleIff_49 [Fintype ι] {L : List (List AlgebraicNumbers)} {S : Set (List AlgebraicNumbers)} :
    (∀ v, (∀ r ∈ L, v ⬝ᵥ subInProof_8 e r = 0) ↔ v ∈ Submodule.span AlgebraicNumbers (subInProof_8 e '' S)) ↔
      ∀ v, (∀ r ∈ L, v ⬝ᵥ matrixIdentity_127 t r = 0) ↔ v ∈ Submodule.span AlgebraicNumbers (matrixIdentity_127 t '' S) :=
  (e.injective.surjective_comp_right).forall.trans (forall_congr' fun v => iff_congr
    (forall₂_congr fun r _ => Eq.congr_left (comp_equiv_dotProduct_comp_equiv v (matrixIdentity_127 t r) e)) (depMemSubmodule e))

variable {α : Type} [Primcodable α] {g r s x y : α → ℕ}

section
variable {β σ : Type} [Primcodable β] [Primcodable σ] {l : α → List β} {p : α × β → Prop}

theorem computablePredGt_7 (hp : ComputablePred p) (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, p (a, b) :=
  computablePredGt_3 (r := fun a b => p (a, b)) hp hl

theorem computableGtFilter_2 [DecidablePred p] (hl : Computable l) (hp : ComputablePred p) :
    Computable fun a => (l a).filter fun b => p (a, b) := computableGtFilter hl (h := fun a b => decide (p (a, b))) hp.decide

theorem computableGt_12 {f : α × β → σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).map fun b => f (a, b) := map hl (h := fun a b => f (a, b)) hf

theorem computableGtFlatMap_2 {f : α × β → List σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).flatMap fun b => f (a, b) := computableGtFlatMap hl (h := fun a b => f (a, b)) hf

end

@[fun_prop] theorem computableGtSignType (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable fun a => signType (r a) (x a) (y a) := isIntegralIdeal (evalLePow hx (pow hr hy)) hr

theorem computableGtRange_3 (hg : Computable g) (hr : Computable r) :
    Computable fun a => List.range (r a ^ g a * r a ^ g a) := computableGtRange (mul (pow hr hg) (pow hr hg))

variable (hg : Computable g) (hr : Computable r) (hs : Computable s) (hx : Computable x) (hy : Computable y)
include hg hr hs hx hy

theorem computablePredEqLift {c q : α → ℕ} (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • (lift (g a) (s a) (y a) + q a • t) := by
  have k {u v : α → ℕ} (hu : Computable u) (hvImpl : Computable v) := computablePredGt_3 (r := fun a i => ((c a * q a : ℕ) : ℤ) ∣
    signType (r a) (u a) i - c a * signType (s a) (v a) i) (computablePredGt_8 (by fun_prop) (by fun_prop)) (computableGtRange hg)
  refine (computablePredGt_2 (k (evalLePow hx (pow hr hg)) (evalLePow hy (pow hs hg))) (k (isIntegralIdeal hx (pow hr hg)) (isIntegralIdeal hy (pow hs hg)))).of_eq
    fun a => ?_
  simp only [← rangeIff_5 (Equiv.refl (Fin (g a)))]
  simp [dvd_def, Classical.skolem, sub_eq_iff_eq_add', lift, Prod.ext_iff, funext_iff, mul_assoc]

theorem computableGtLift : Computable fun a => (lift (g a) (r a) (x a)).1 ⬝ᵥ (lift (g a) (s a) (y a)).2 -
    (lift (g a) (r a) (x a)).2 ⬝ᵥ (lift (g a) (s a) (y a)).1 := by
  have k {u v : α → ℕ} (hu : Computable u) (hvImpl : Computable v) :
      Computable fun a => ∑ i : Fin (g a), (signType (r a) (u a) i : ℤ) * signType (s a) (v a) i :=
    (computableGtSum_5 (map (computableGtRange hg) (h := fun a i => (signType (r a) (u a) i : ℤ) * signType (s a) (v a) i) (by fun_prop))).of_eq
      fun a => Finset.sum_range _
  exact computableGtSub_3 (k (evalLePow hx (pow hr hg)) (isIntegralIdeal hy (pow hs hg))) (k (isIntegralIdeal hx (pow hr hg)) (evalLePow hy (pow hs hg)))

end ExplicitAbelianVarieties.ComputableConditionCondition

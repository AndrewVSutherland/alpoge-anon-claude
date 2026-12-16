import P.NumberFieldAbc.DenominatorBounds.EffectiveFormExplicitInequalities
import P.NumberFieldAbc.DenominatorBounds.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (Bounded)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.FiniteOfDegreeEqTotalDegreeTheory (boundedDegreeMvPolynomial boundedDegree_21)
open Arithmetic.V.EffectiveForm.SizeCalculus.PolynomialMvPolynomialCondition_5 (boundedDegree_6 boundedDegree_3 boundedDegree)
open Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialIsHomogeneousCondition_11 (boundedDegreeRename)
open Arithmetic.V.DegreeOneTransfer.SubstitutionMonTheory (renameIdentity)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.NormAlgebraMapMulSuccTheory (boundedDegreeMvPolynomial_2)

variable {γ α β κ : Type}

def mvPolynomialInProof_351 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) : Option (β ⊕ κ) → MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ
  | some (.inl l) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | some (.inr i) => rename (Sum.map id (Sum.inl ∘ Sum.inl)) (ρ i)
  | none => X (.inr (.inr true)) - (1 + X (.inr (.inr false)) * rename
              (Sum.map id (Sum.inl ∘ Sum.inl)) den)

theorem mvPolynomialIdentity_110 {R : Type} [CommRing R] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) (c : γ → R)
    (i : Option (β ⊕ κ)) :
    specialize c (mvPolynomialInProof_351 den num ρ i) =
      mvPolynomialInProof_88 (specialize c den) (fun l => specialize c (num l))
          (fun i => specialize c (ρ i)) i := by
  have hX : ∀ v : (α ⊕ β) ⊕ Bool, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = X v :=
    fun v => by simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have haddImpl : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have honeImpl : specialize c (1 : MvPolynomial (γ ⊕ ((α ⊕ β) ⊕ Bool)) ℤ) = 1 := map_one _
  rcases i with _ | l | i
  · simp only [mvPolynomialInProof_351, mvPolynomialInProof_88, hsub, haddImpl, hmul, honeImpl, hX, renameIdentity]
  · simp only [mvPolynomialInProof_351, mvPolynomialInProof_88, hsub, hmul, hX, renameIdentity]
  · simp only [mvPolynomialInProof_351, mvPolynomialInProof_88, renameIdentity]

theorem boundedDegreeMvPolynomial_28 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (ρ : κ → MvPolynomial (γ ⊕ α) ℤ) {g : ℕ} (hden : Bounded g den) (hnum : ∀ l, Bounded g (num l))
    (hρ : ∀ i, Bounded g (ρ i)) (i : Option (β ⊕ κ)) :
        Bounded (2 * g + 4) (mvPolynomialInProof_351 den num ρ i) := by
  rcases i with _ | l | i
  · simp only [mvPolynomialInProof_351]
    have h1 := boundedDegree_3 (boundedDegreeMvPolynomial (Sum.inr (Sum.inr false) : γ ⊕ ((α ⊕ β) ⊕ Bool)))
      (boundedDegreeRename (Sum.map id (Sum.inl ∘ Sum.inl)) hden)
    have h2 := boundedDegree_6 (boundedDegree (Nat.zero_le (1 + g)) boundedDegreeMvPolynomial_2) h1
    exact boundedDegree (by omega) (boundedDegree_21
        (boundedDegree (by omega : 1 ≤ 1 + g + 1) (boundedDegreeMvPolynomial _)) h2)
  · simp only [mvPolynomialInProof_351]
    exact boundedDegree (by omega) (boundedDegree_21 (boundedDegree_3 (boundedDegreeRename _ hden) (boundedDegreeMvPolynomial _))
      (boundedDegree (by omega) (boundedDegreeRename _ (hnum l))))
  · simp only [mvPolynomialInProof_351]
    exact boundedDegree (by omega) (boundedDegreeRename _ (hρ i))

theorem evalEqZero_41 {R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R)
    (ρ : κ → MvPolynomial α R) (x : (α ⊕ β) ⊕ Bool → R)
    (hw : ∀ l, eval (fun a => x (.inl (.inl a))) den * x (.inl (.inr l)) =
        eval (fun a => x (.inl (.inl a))) (num l))
    (hρ : ∀ i, eval (fun a => x (.inl (.inl a))) (ρ i) = 0)
    (hU : x (.inr true) = 1 + x (.inr false) * eval (fun a => x (.inl (.inl a))) den)
    (i : Option (β ⊕ κ)) :
    eval x (mvPolynomialInProof_88 den num ρ i) = 0 := by
  have hr : ∀ P : MvPolynomial α R, eval x (rename (Sum.inl ∘ Sum.inl) P) =
      eval (fun a => x (.inl (.inl a))) P :=
    fun P => by rw [eval_rename]; rfl
  rcases i with _ | l | i
  · simp only [mvPolynomialInProof_88, map_sub, map_add, map_mul, map_one, eval_X, hr, hU, sub_self]
  · simp only [mvPolynomialInProof_88, map_sub, map_mul, eval_X, hr, hw, sub_self]
  · simp only [mvPolynomialInProof_88, hr, hρ]

end Arithmetic.FixedDegree

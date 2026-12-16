import P.EffectiveAbelianVarieties.HermiteReduction.IsCompactDomainCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SymIsRat

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix ThetaCharacteristics.K QExpansionSystems

variable {R : Type} [CommRing R] [DecidableEq R] {g : ℕ}

def rangeCard {α β : Type} [Fintype α] [Fintype β] (A : α → β → R) : ℕ := (range (Fintype.card β + 1)).sup fun r =>
  if ∃ (i : Fin r → α) (j : Fin r → β), (of fun a b => A (i a) (j b)).det ≠ 0 then r else 0

def RealZMODCondition (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Prop := ∀ i, (q : ℤ) ∣ x.1 i - y.1 i ∧ (q : ℤ) ∣ x.2 i - y.2 i

instance (q : ℕ) (x y : (Fin g → ℤ) × (Fin g → ℤ)) : Decidable (RealZMODCondition q x y) := by
  unfold RealZMODCondition
  infer_instance

variable {M : ℕ} (ζ : R) (y : toLexInProof (Fin g) M → R)

def evalIdentity_2 (l u : (Fin g → ℤ) × (Fin g → ℤ)) : R := ∑ r with RealZMODCondition M (l + u) (SpanBoundArithmeticActionCondition.up r),
  let q := fun i => (l + u).1 i / M
  let q' := fun i => (l + u).2 i / M
  ζ ^ ((u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q ⬝ᵥ q') + M * ((SpanBoundArithmeticActionCondition.up r).1 ⬝ᵥ q' - (SpanBoundArithmeticActionCondition.up r).2 ⬝ᵥ q)) % (2 * M ^ 2)).toNat * y r

def piFinsetIcc {D t : ℕ} (d : Fin g → Fin g → Fin (t + 1)) (μ : Fin D → toLexInProof (Fin g) M) : R :=
  ∑ v ∈ Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t with
    (∀ j i, (M : ℤ) ∣ v j i - (SpanBoundArithmeticActionCondition.up (μ j)).1 i) ∧ ∀ i i', ∑ j, (v j i + v j i').natAbs ^ 2 = (d i i').1,
      ζ ^ (2 * ((∑ j, v j ⬝ᵥ (SpanBoundArithmeticActionCondition.up (μ j)).2) % M ^ 2).toNat)

def FactorialIooCondition : Prop :=
  let D := systemInProof (factorialInProof_29 g M)
  let mvPolynomialIffEval := piFinsetIcc (g := g) (M := M) (D := D) (t := factorialInProof_29 g M ^ 3 * D) ζ
  (ζ ^ (2 * M ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * M ^ 2), ζ ^ j ≠ 1) ∧
    (∀ a : toLexInProof (Fin g) 4, ∃ b, RealZMODCondition (M / 2) (SpanBoundArithmeticActionCondition.up b) ((M / 4) • SpanBoundArithmeticActionCondition.up a) ∧ y b ≠ 0) ∧
      rangeCard (fun o : Option _ => o.elim (fun μ => ∏ j, ζ ^ (∑ i, ((μ j).1 i : ℕ) * (μ j).2 i) * y (μ j)) mvPolynomialIffEval) =
        rangeCard mvPolynomialIffEval

instance : Decidable (FactorialIooCondition ζ y) := by
  unfold FactorialIooCondition
  infer_instance

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

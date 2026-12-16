import Mathlib

namespace Arithmetic.Parshin

open Module

structure NumberFieldLogHeightCondition (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] where
  B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ
  f : N
  H : N
  EffectiveFormImpl : N → Prop
  c : Submodule K W → N
  ch : Submodule K W → ℝ

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

noncomputable def finrankLeMinpoly (A A' : Submodule K W) : ℝ := (finrank K A' : ℝ) - finrank K A

structure NumberFieldLogHeightCondition.ModelCondition (Z : NumberFieldLogHeightCondition K W N) : Prop where
  fin : Module.Finite K W
  symm : ∀ D D', Z.B D D' = Z.B D' D
  iso : Z.B Z.f Z.f = 0
  rat : ∀ D, ∃ q : ℚ, Z.B Z.f D = q
  mvPolynomialIdentity_30 : ∀ D, Z.B Z.f D = 0 → Z.B D D ≤ 0
  zero : Z.EffectiveFormImpl 0
  add : ∀ D D', Z.EffectiveFormImpl D → Z.EffectiveFormImpl D' → Z.EffectiveFormImpl (D + D')
  smul : ∀ (q : ℚ) D, 0 ≤ q → Z.EffectiveFormImpl D → Z.EffectiveFormImpl (q • D)
  finInProof_2 : ∀ D, Z.EffectiveFormImpl D → 0 ≤ Z.B Z.f D ∧ 0 ≤ Z.B Z.H D
  mNePolynomial : 0 < Z.B Z.H Z.H ∧ 0 ≤ Z.B Z.f Z.H
  bot : Z.c ⊥ = 0 ∧ Z.ch ⊥ = 0
  step : ∀ A A', A ≤ A' → finrankLeMinpoly A A' = 1 → Z.ch A' - Z.ch A = Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  bound : ∃ C : ℝ, ∀ A, Z.B Z.f (Z.c A) ≤ C
  hABound : ∀ A A', A ≤ A' → (∀ A'', A ≤ A'' → A'' ≤ A' →
    finrankLeMinpoly A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ finrankLeMinpoly A A'' * Z.B Z.f (Z.c A' - Z.c A)) →
      finrankLeMinpoly A A' * (Z.ch A' - Z.ch A) ≤ Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  two : ∀ (Q : Submodule K W) X, finrank K Q = 2 → 0 < Z.B Z.f X → Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X →
    ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) ∧
      (Z.EffectiveFormImpl (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q - X)) ∨
        Z.EffectiveFormImpl (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q + X)))
  line : ∀ (l : Submodule K W) P, finrank K l = 1 → Z.EffectiveFormImpl (Z.c l - P) → 0 < Z.B Z.f P → Z.B P P ≤ 0
  pos : ∀ A, Z.B Z.H (Z.c A) ≤ Z.B Z.H (Z.c ⊤)

def ModelConditionCondition_5 : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : NumberFieldLogHeightCondition K W N), Z.ModelCondition → 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2

end Arithmetic.Parshin

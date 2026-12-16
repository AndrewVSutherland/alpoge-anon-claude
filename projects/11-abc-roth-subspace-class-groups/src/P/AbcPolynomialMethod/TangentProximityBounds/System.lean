import P.AbcPolynomialMethod.VanishingRuleSystems.Point
import P.EffectiveVojtaInequality.HeightBounds.ComputableCondition

noncomputable section
namespace ExplicitBounds.valuationInProof
open AbcStatement NumberField Height MvPolynomial Module

structure System : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [leadInProof_10 : Fintype σ]
  [leadInProof_12 : DecidableEq σ]
  [leadInProof_11 : Fintype ν]
  [leadInProof_15 : DecidableEq ν]
  [leadInProof_13 : Fintype B]
  [leadInProof_14 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

attribute [instance] System.leadInProof_10 System.leadInProof_12 System.leadInProof_11 System.leadInProof_15 System.leadInProof_13
    System.leadInProof_14

namespace System
variable (S : System)

def UnivDerivationCondition {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def inlInProof_3 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def ackCondition {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, IsWeightedHomogeneousLogHeightTheory.logHeightInProof S.β x (S.β (.inl s)) + ε * ∑ b, IsWeightedHomogeneousLogHeightTheory.logHeightInProof S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ExceptionalImpl {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def NumberFieldFinrankCondition_5 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.UnivDerivationCondition x v → S.ExceptionalImpl e x ∨ logHeight (S.inlInProof_3 v) ≤ S.ackCondition ε C x

def InlLeadCondition_2 (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def InlLeadCondition_3 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def NumberFieldOrderReductionCondition_2 (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.UnivDerivationCondition x v → S.InlLeadCondition_3 lead x →
      S.ExceptionalImpl e x ∨ logHeight (S.inlInProof_3 v) ≤ S.ackCondition ε C x

abbrev LeadInlCarrier (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def inlElim_2 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame)
    (t : S.LeadInlCarrier lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def matrixLead_2 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) (k : S.Frame) : F :=
  (Matrix.of fun s t : S.LeadInlCarrier lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.inlElim_2 lead x k t).det

structure ModelInProof (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  leadEqSubmatrix : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  inlEqValueNonpos_2 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.LeadInlCarrier lead
  dual : ∀ j s, P.aevalEqPolynomial j (X (.inl s)) = if (free j).1 = s then 1 else 0

def ModelInProof.fieldEqRange {S : System} {lead : S.B → S.σ} (M : S.ModelInProof lead) (l : S.σ ⊕ S.ν) :
    Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def ModelLeadCondition (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.ModelInProof lead), ∀ G : (j : Fin k) → Finset (M j).P.K,
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
        S.UnivDerivationCondition x v → S.InlLeadCondition_3 lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
        ∃ (j : Fin k) (z : Arithmetic.V.PointImpl (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧
          (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧ ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end System

open ExplicitBounds.valuationInProof.System

def SystemValuationCondition_2 : Prop :=
  (∀ S : System, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.NumberFieldFinrankCondition_5 ε e C) → IsWeightedHomogeneousLogHeightTheory.valuationInProof

def SystemLeadCondition_15 : Prop := ∀ (S : System) (ε : ℝ), 0 < ε →
  (∀ lead, S.InlLeadCondition_2 lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.NumberFieldOrderReductionCondition_2 lead ε e C) →
    ∃ (e : ℕ) (C : ℕ → ℝ), S.NumberFieldFinrankCondition_5 ε e C

def _root_.Arithmetic.V.valuationInProof.SystemOrderReductionHypotheses : Prop := ∀ (S : System) (F : Type) [Field F]
    (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F),
  S.UnivDerivationCondition x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def ModelIsAdmissibleCondition : Prop := ∀ (S : System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead →
  ∃ (k : ℕ) (M : Fin k → S.ModelInProof lead), ∀ (F : Type) [Field F] [NumberField F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.UnivDerivationCondition x v → S.InlLeadCondition_3 lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F),
      ∀ l, φ ((M j).fieldEqRange l) = x l

def TopologicalSpaceCharpolyIdentity : Prop := ∀ (S : System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead →
  ∀ (M : S.ModelInProof lead) (G : Finset M.P.K),
    ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition (S.β ∘ Sum.inl) e H ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
        aeval (fun s => φ (M.fieldEqRange (.inl s))) H ≠ 0 →
          ∃ z : Arithmetic.V.PointImpl M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
          (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.fieldEqRange l)

def SystemLeadCondition_18 : Prop := ModelIsAdmissibleCondition → TopologicalSpaceCharpolyIdentity →
  ∀ (S : System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → S.ModelLeadCondition lead

def SystemLeadCondition_11 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.UnivDerivationCondition x v → S.InlLeadCondition_3 lead x →
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixLead_2 lead x v (a w) ≠ 0 ∧ ∀ t, S.inlElim_2 lead x (a w) t ≠ 0) ∧
      (∀ w, S.matrixLead_2 lead x v (b w) ≠ 0 ∧ ∀ t, S.inlElim_2 lead x (b w) t ≠ 0) ∧
      logHeight (S.inlInProof_3 v) ≤
        Arithmetic.V.infinitePlaceMult (S.matrixLead_2 lead x v) (S.inlElim_2 lead x) a b +
        ∑ s, IsWeightedHomogeneousLogHeightTheory.logHeightInProof S.β x (S.β (.inl s)) + c * finrank ℚ F

def NumberFieldLogHeightCondition_11 : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F]
    [NumberField F] (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F),
  y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) → (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) →
    logHeight y ≤ ∑ b, IsWeightedHomogeneousLogHeightTheory.logHeightInProof β x b

end ExplicitBounds.valuationInProof

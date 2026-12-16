import Mathlib

noncomputable section
namespace Arithmetic.FourTermSeventhPowers
open Classical

abbrev Γ := WithZero (Multiplicative (ℝ ×ₗ ℤ))

def logLeNatAbs (γ : Γ) : ℝ := if h : γ = 0 then 0 else (ofLex (Multiplicative.toAdd (WithZero.unzero h))).1
def primrecSucc (γ : Γ) : ℤ := if h : γ = 0 then 0 else -(ofLex (Multiplicative.toAdd (WithZero.unzero h))).2

variable (p : ℕ) (K F : Type) [Field K] [Field F] [Algebra K F]

structure IsHomogeneousSubalgebraCondition {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w p * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w p * (w g * w h)
  prime : w (δ p - p) ≤ w p * w p

structure DualNumberInProof (D : Derivation K F F) where
  finsuppStrictBound : Valuation F Γ
  δ0 : F → F
  Dir : Type
  w : Dir → Valuation F Γ
  δ : Dir → F → F
  small : finsuppStrictBound p < 1
  hPrimrecSuccEqZero : ∀ g, primrecSucc (finsuppStrictBound g) = 0
  size : ∀ d g, logLeNatAbs (w d g) = logLeNatAbs (finsuppStrictBound g)
  const : ∀ d (c : K), primrecSucc (w d (algebraMap K F c)) = 0
  scale : ∀ g, ∃ c : K, finsuppStrictBound g = finsuppStrictBound (algebraMap K F c)
  value : ∀ d g, w d g ≤ 1 → ∃ c : K, w d (g - algebraMap K F c) < 1
  fin : ∀ g, {d | primrecSucc (w d g) ≠ 0}.Finite
  sum : ∀ g, ∑ᶠ d, primrecSucc (w d g) = 0
  regular : ∀ g, (∀ d, w d g ≤ 1) → ∃ c : K, finsuppStrictBound (g - algebraMap K F c) < 1
  subgroupEquivIdentity : IsHomogeneousSubalgebraCondition p finsuppStrictBound δ0
  ap : ∀ d, IsHomogeneousSubalgebraCondition p (w d) (δ d)
  compat : ∀ d, ∃ φ : F, ∀ g, finsuppStrictBound (δ d g - δ0 g - φ * D g) ≤ finsuppStrictBound p * finsuppStrictBound g

variable {p K F} {D : Derivation K F F}

def DualNumberInProof.AlgOfSizeQuotOfSizeCondition (S : DualNumberInProof p K F D) : Prop :=
  ∃ s : F, (∀ P : Polynomial K, S.finsuppStrictBound (Polynomial.aeval s P) =
      P.support.sup fun n => S.finsuppStrictBound (algebraMap K F (P.coeff n))) ∧
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial K, S.finsuppStrictBound (g - Polynomial.aeval s P / Polynomial.aeval s Q) < S.finsuppStrictBound g

def DualNumberInProof.LeadInlCarrier (S : DualNumberInProof p K F D) (base : Set F) (d : S.Dir) : Prop :=
  ∃ R : Subalgebra K F, (∀ g ∈ base, g ∈ R ∧ g⁻¹ ∈ R) ∧
    ∀ g ∈ R, D g ∈ R ∧ S.δ d g ∈ R ∧ 0 ≤ primrecSucc (S.w d g)

def DualNumberInProof.AddSubgroupRealCondition (S : DualNumberInProof p K F D) (algebraMapIff : Set F) (n : ℤ) (d : S.Dir) : Prop :=
  ∃ u : Valuation F Γ, (∀ g, logLeNatAbs (u g) = 0) ∧ (∀ c : K, primrecSucc (u (algebraMap K F c)) = 0) ∧
    (∀ g, D g ≠ 0 → (0 ≤ primrecSucc (u g) → n ≤ primrecSucc (u (D g))) ∧ n - 1 ≤ primrecSucc (u (D g)) - primrecSucc (u g)) ∧
    (∀ g, u (S.δ d g) ≤ u g) ∧
    ∀ g ∈ algebraMapIff, primrecSucc (S.w d g) = primrecSucc (u g) ∧ (S.w d g ≤ 1 → u g ≤ 1)

variable (p K F D)

structure Complex (base : Set F) (algebraMapIff : (F → F) → Set F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DualNumberInProof p K F D
  Edge : (Σ x, (S x).Dir) → (Σ x, (S x).Dir) → Prop
  symm : ∀ e e', Edge e e' → Edge e' e
  kinds : ∀ x d, (∃ e', Edge ⟨x, d⟩ e') ∨ (S x).LeadInlCarrier base d ∨
    ∃ n : ℤ, 0 ≤ n ∧ (S x).AddSubgroupRealCondition (algebraMapIff ((S x).δ d)) n d
  edge : ∀ e e', Edge e e' → (S e.1).δ e.2 = (S e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
    ∀ g ∈ algebraMapIff ((S e.1).δ e.2), primrecSucc ((S e'.1).w e'.2 g) = -primrecSucc ((S e.1).w e.2 g) ∧
      logLeNatAbs ((S e'.1).w e'.2 g) = logLeNatAbs ((S e.1).w e.2 g) - len * primrecSucc ((S e.1).w e.2 g) ∧
      ((S e.1).w e.2 g ≤ 1 ↔ (S e'.1).w e'.2 g ≤ 1)
  conn : ∀ x, Relation.ReflTransGen (fun y z => ∃ d d', Edge ⟨y, d⟩ ⟨z, d'⟩) root x

variable {p K F D}

structure Complex.SubalgebraIdealCondition_2 {base : Set F} {algebraMapIff : (F → F) → Set F} (C : Complex p K F D base algebraMapIff)
    (R : Subalgebra K F) where
  up : ∀ x, (C.S x).Dir
  height : C.V → ℕ
  mvPolynomialDistinct : ∀ x, (C.S x).AlgOfSizeQuotOfSizeCondition
  top : (C.S C.root).AddSubgroupRealCondition (algebraMapIff ((C.S C.root).δ (up C.root))) 2 (up C.root)
  parent : ∀ x, x ≠ C.root → ∃ y d, d ≠ up y ∧ C.Edge ⟨x, up x⟩ ⟨y, d⟩ ∧ height x < height y
  child : ∀ x d e', d ≠ up x → C.Edge ⟨x, d⟩ e' → e'.2 = up e'.1 ∧ height e'.1 < height x
  edgeInProof_3 : ∀ x e', C.Edge ⟨x, up x⟩ e' → e'.2 ≠ up e'.1
  poly : ∀ x, ∀ g ∈ R, D g ∈ R ∧ (C.S x).δ0 g ∈ R ∧
    ∀ d, (C.S x).δ d g ∈ R ∧ (d ≠ up x → 0 ≤ primrecSucc ((C.S x).w d g))

def univImage (N : ℕ) (L : List F) : Set F :=
  {g | ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ g = ∏ i, L.get i ^ e i}

def PrimePadicAlgClCondition : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ l : PadicAlgCl p → PadicAlgCl p,
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : PadicAlgCl p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : PadicAlgCl p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : PadicAlgCl p)‖

def IsAlgClosedCharZeroCondition : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∃ D : Derivation (PadicAlgCl p) (RatFunc (PadicAlgCl p)) (RatFunc (PadicAlgCl p)), D RatFunc.X = 1 ∧
  ∀ (base : Set (RatFunc (PadicAlgCl p))) (algebraMapIff : (_ → _) → Set (RatFunc (PadicAlgCl p))),
    base.Finite → (∀ δ, (algebraMapIff δ).Finite) →
    ∃ C : Complex p (PadicAlgCl p) (RatFunc (PadicAlgCl p)) D base algebraMapIff,
      Nonempty (C.SubalgebraIdealCondition_2 (Algebra.adjoin (PadicAlgCl p) {RatFunc.X}))

def UniformCondition : Prop := PrimePadicAlgClCondition → IsAlgClosedCharZeroCondition

def PrimeIsAlgClosedCondition_12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (w : Valuation F Γ) (δ : F → F) (n : ℕ) (a : Fin n → F), Odd p → w p < 1 → IsHomogeneousSubalgebraCondition p w δ →
  ∑ i, a i ^ p = 0 →
  w (∑ i, a i ^ (p - 1) * δ (a i) - (∑ i, a i) ^ p / p) ≤ w p * (Finset.univ.sup fun i => w (a i)) ^ p

def PrimeCharZeroCondition : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharZero F] (w : Valuation F Γ)
  (δ : F → F) (s : F), Odd p → w p < 1 → IsHomogeneousSubalgebraCondition p w δ → w s < 1 →
  w (δ (1 + (s - 1) ^ p) / p - (s - 1) ^ (p - 1) * δ s - (1 + (s - 1) ^ p - s ^ p) / p) ≤
    max (w (1 + (s - 1) ^ p)) (w p * w s)

def ZetaCondition : Prop := PrimeIsAlgClosedCondition_12 ∧ PrimeCharZeroCondition

end Arithmetic.FourTermSeventhPowers

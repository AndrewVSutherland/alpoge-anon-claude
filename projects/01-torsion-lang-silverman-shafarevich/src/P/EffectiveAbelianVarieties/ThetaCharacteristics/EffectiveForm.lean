import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace AlgebraicNumberSetting

open Height Polynomial

inductive VarNatNegPairCases
  | var (i : ℕ)
  | nat (n : ℕ)
  | add (a b : VarNatNegPairCases)
  | mul (a b : VarNatNegPairCases)
  | neg (a : VarNatNegPairCases)
  | inv (a : VarNatNegPairCases)

inductive BaseIntNotPairCases
  | eq (a b : VarNatNegPairCases)
  | base (a : VarNatNegPairCases)
  | int (a : VarNatNegPairCases)
  | not (φ : BaseIntNotPairCases)
  | and (φ ψ : BaseIntNotPairCases)
  | ex (φ : BaseIntNotPairCases)
  | supportEqAlgebraMap (l : List ℕ) (φ : BaseIntNotPairCases)

def VarNatNegPairCases.encodeBound_2 : VarNatNegPairCases → ℕ
  | var i => Nat.pair 0 i
  | nat n => Nat.pair 1 n
  | add a b => Nat.pair 2 (Nat.pair a.encodeBound_2 b.encodeBound_2)
  | mul a b => Nat.pair 3 (Nat.pair a.encodeBound_2 b.encodeBound_2)
  | neg a => Nat.pair 4 a.encodeBound_2
  | inv a => Nat.pair 5 a.encodeBound_2

def BaseIntNotPairCases.encodeBound_2 : BaseIntNotPairCases → ℕ
  | eq a b => Nat.pair 0 (Nat.pair a.encodeBound_2 b.encodeBound_2)
  | base a => Nat.pair 1 a.encodeBound_2
  | int a => Nat.pair 2 a.encodeBound_2
  | not φ => Nat.pair 3 φ.encodeBound_2
  | and φ ψ => Nat.pair 4 (Nat.pair φ.encodeBound_2 ψ.encodeBound_2)
  | ex φ => Nat.pair 5 φ.encodeBound_2
  | supportEqAlgebraMap l φ => Nat.pair 6 (Nat.pair (Encodable.encode l) φ.encodeBound_2)

def VarNatNegPairCases.eval {Ω : Type} [Field Ω] (v : ℕ → Ω) : VarNatNegPairCases → Ω
  | var i => v i
  | nat n => n
  | add a b => a.eval v + b.eval v
  | mul a b => a.eval v * b.eval v
  | neg a => -a.eval v
  | inv a => (a.eval v)⁻¹

def BaseIntNotPairCases.IsSaturatedImpl (p : ℕ) [Fact p.Prime] : BaseIntNotPairCases → (ℕ → PadicAlgCl p) → Prop
  | eq a b, v => a.eval v = b.eval v
  | base a, v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | int a, v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = a.eval v
  | not φ, v => ¬ φ.IsSaturatedImpl p v
  | and φ ψ, v => φ.IsSaturatedImpl p v ∧ ψ.IsSaturatedImpl p v
  | ex φ, v => ∃ x, φ.IsSaturatedImpl p fun i => Nat.casesOn i x v
  | supportEqAlgebraMap l φ, v => φ.IsSaturatedImpl p fun i => v (l.getD i 0)

abbrev primeAlgebraicNumbers := ∀ (p : ℕ) [Fact p.Prime], AlgebraicNumbers →+* PadicAlgCl p

structure EffectiveFormImpl [Primcodable AlgebraicNumbers] (e : primeAlgebraicNumbers) : Prop where
  add : Computable₂ fun a b : AlgebraicNumbers => a + b
  mul : Computable₂ fun a b : AlgebraicNumbers => a * b
  conj : ComputablePred fun x : List AlgebraicNumbers × List AlgebraicNumbers => ∃ g : RingAut AlgebraicNumbers, x.1.map g = x.2
  frob : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime)
    (g : RingAut AlgebraicNumbers), SubalgebraMatrixCondition (e x.1.1) x.1.2 g ∧ x.2.1.map g = x.2.2
  sat : ComputablePred fun x : (ℕ × ℕ) × List AlgebraicNumbers => ∃ (_ : Fact x.1.1.Prime) (φ : BaseIntNotPairCases),
    φ.encodeBound_2 = x.1.2 ∧ φ.IsSaturatedImpl x.1.1 fun i => e x.1.1 (x.2.getD i 0)

def ElimExpCondition (b : ℕ) : Set AlgebraicNumbers :=
  {z | ∃ g : ℤ[X], g ≠ 0 ∧ g.natDegree ≤ b ∧ (∀ i, (g.coeff i).natAbs ≤ b) ∧ aeval z g = 0}

def ComputableEncodeBoundCondition {A : Type} [Primcodable A]
    (P : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop) : Prop :=
  ∃ φ : A → BaseIntNotPairCases, Computable (fun a => (φ a).encodeBound_2) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), P a p v ↔ (φ a).IsSaturatedImpl p v

end AlgebraicNumberSetting

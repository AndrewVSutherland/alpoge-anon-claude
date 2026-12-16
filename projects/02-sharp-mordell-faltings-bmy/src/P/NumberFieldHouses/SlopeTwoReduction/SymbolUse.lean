import P.AbcPolynomialMethod.AllDegreesAbc.IsForm

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Defs
variable (p : ℕ) [Fact p.Prime]
def depInProof_6 : MvPolynomial (Fin 2) (PrimeFieldClosure p) :=
  (WittVector.teichmuller p (X 0 : MvPolynomial (Fin 2) (PrimeFieldClosure p)) + WittVector.teichmuller p (X 1)).coeff 1
variable {p} {S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
def addZeroUnfold (x y : WittVector p S) : S := x.coeff 0 ^ p * y.coeff 1 - y.coeff 0 ^ p * x.coeff 1
def natDegreeLtDerivative (B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (x y : WittVector p S) : S :=
  aeval ![x.coeff 0, y.coeff 0] B * addZeroUnfold x y + x.coeff 0 ^ p * y.coeff 0 ^ p * aeval ![x.coeff 0, y.coeff 0] A
def EtaleCoordinatesCondition_8 (B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)) : Prop :=
  ∃ δ : ℕ, B.IsHomogeneous δ ∧ A.IsHomogeneous δ ∧ p ≤ 2 * δ + 1 ∧ 2 * δ ≤ p + 1
variable (p) in
def submoduleSubfield_25 {ι σ 𝒲 : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ) (D : ℕ)
    (E : ℝ) (V : 𝒲 → ℝ) : Submodule (PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (PrimeFieldClosure p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (submoduleDep p _ _ 1 D ⊓ submoduleDep p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))
end Defs

abbrev FrameTopSideSideData (r : ℕ) : Type := Fin 3 × Bool × Fin (r ^ 2) × Fin (r ^ 3 + 1) ⊕ Fin 3
abbrev IhCases (r : ℕ) : Type := Fin 2 ⊕ FrameTopSideSideData r × Fin 5
namespace FrameTopSideSideData
variable {r : ℕ} (f : FrameTopSideSideData r)
def fieldIdentity : Fin 3 := f.elim (·.1) id
def shift : Bool := f.elim (·.2.1) fun _ => false
def e : ℕ := f.elim (fun x => x.2.2.1 + 1) fun _ => 1
def k : ℕ := f.elim (fun x => x.2.2.2) fun _ => r
def expBound : Fin 5 → ℕ := f.elim (fun _ => ![7 * f.e, 14 * f.k + 20, 21 * f.k + 20, 7, 7]) fun _ => ![1, 2, r + 2, 7, 7]
def sizeZMod (i : Fin 5) : MvPolynomial (IhCases r) ℤ := X (.inr (f, i))
def computableGt : MvPolynomial (IhCases r) ℤ := ![X (.inl 0), X (.inl 1), X (.inl 0) + X (.inl 1)] f.fieldIdentity
def snd : MvPolynomial (IhCases r) ℤ := ![X (.inl 1), X (.inl 0), X (.inl 0)] f.fieldIdentity
def mvPolynomialIdentity : MvPolynomial (IhCases r) ℤ := if f.shift then f.sizeZMod 3 else 1
def top : MvPolynomial (IhCases r) ℤ := if f.shift then f.sizeZMod 3 * f.computableGt - f.sizeZMod 4 * f.snd else f.computableGt
def hNeBoundedDegree : MvPolynomial (IhCases r) ℤ :=
  (f.sizeZMod 2 * f.top) ^ f.e - f.sizeZMod 0 ^ f.k * (f.sizeZMod 1 * (f.mvPolynomialIdentity * f.snd)) ^ f.e
def natDegreeIdentity : Fin 6 → MvPolynomial (IhCases r) ℤ := ![f.computableGt, f.snd, f.top, f.sizeZMod 0, f.sizeZMod 1, f.sizeZMod 2]
def inlInProof_13 : Fin 6 → ℕ := ![1, 1, if f.shift then 8 else 1, f.expBound 0, f.expBound 1, f.expBound 2]
def lead : MvPolynomial (IhCases r) ℤ := f.mvPolynomialIdentity ^ 2 * f.sizeZMod 2 ^ f.e * f.top ^ (f.e - 1)
def shiftExpBound : ℕ := (if f.shift then 14 else 0) + f.e * f.expBound 2 + (f.e - 1) * f.inlInProof_13 2
def leastShift (o : Fin 6 → ℝ) : ℝ := f.e * o 5 + (f.e - 1) * o 2
structure LeastShiftRelSymbolData (o : Fin 6 → ℝ) (G : ℝ) : Prop where
  nonneg : ∀ s, 0 ≤ o s
  least : o 1 ≤ o 0 ∧ o 1 ≤ o 2 ∧ (f.shift = false → o 2 = o 0)
  rel : f.e * (o 5 + o 2) = f.k * o 3 + f.e * (o 4 + o 1)
  mvPolynomialInProof_4 : G + o 3 ≤ o 2 + o 1 ∧ G + o 4 ≤ o 2 + o 1 ∧ G + o 5 ≤ o 2 + o 1 ∧ (f.shift = true → G ≤ 2 * o 1)
end FrameTopSideSideData
def expBound (r : ℕ) : IhCases r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.expBound x.2
def symbolInProof (r : ℕ) : ℕ := 8 * (r + 1) ^ 3

def PrimeDepCondition_10 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (depInProof_6 p).IsHomogeneous p ∧
  ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (x y : WittVector p S),
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (depInProof_6 p) ∧
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 ∧ (-x).coeff 1 = -x.coeff 1
def PrimeMvPolynomialCondition_65 : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (B A : Fin 2 → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (c : PrimeFieldClosure p), c ≠ 0 ∧
  (∀ i, EtaleCoordinatesCondition_8 (B i) (A i) ∧ (X 0 + X 1) ^ p ∣ X 1 ^ p * A i - B i * depInProof_6 p) ∧
  B 1 * A 0 - B 0 * A 1 = C c * (X 0 + X 1) ^ p
def SpacePtsConditionCondition : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ B A : Fin 2 → Fin 3 → MvPolynomial (Fin 2) (PrimeFieldClosure p),
  (∀ i v, EtaleCoordinatesCondition_8 (B i v) (A i v)) ∧ (∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (a b : WittVector p S) i v,
    natDegreeLtDerivative (B i v) (A i v) (![a, b, a + b] v) (![b, a, a] v) = natDegreeLtDerivative (B i 0) (A i 0) a b) ∧
  ∀ a b : WittVectorSubfieldCarrier p, IsUnit (a * b * (a + b)) → ∃ i, natDegreeLtDerivative (B i 0) (A i 0) a b ≠ 0
def PrimeMvPolynomialCondition_32 : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι κ 𝒲 : Type) (w : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ)
  (g : Fin 6 → MvPolynomial ι ℤ) (m : Fin 6 → ℕ) (o : 𝒲 → Fin 6 → ℝ) (D T k E' : ℕ) (E : ℝ) (V : 𝒲 → ℝ)
  (Λ : MvPolynomial ι ℤ) (P : ExpSymSubmoduleValuationSubringData p 2 ι) (use : Finset (Fin 6 → Fin (T * D + 1))), (∀ v s, 0 ≤ o v s) →
  (∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) → mvPolynomialSubfield p 2 Λ * P ∈ submoduleDep p _ _ 1 D →
  mvPolynomialSubfield p 2 Λ * P ∈ submoduleSubfield_25 p w g m o D E V ⊔ submoduleInProof_57 p 2 D ρ → T * E ≤ E' → 3 * T * D + 12 ≤ k →
  (∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) →
  InfinitePlaceFinitePlaceCondition p 2 k ρ w (Λ ^ T) (fun ψ => ∏ s, g s ^ (ψ s : ℕ)) (fun ψ => ∑ s, (ψ s : ℕ) * m s) use E' (P ^ T)
def NumberFieldFinrankCondition_27 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (f : FrameTopSideSideData r) (𝒲 : Type) (o : 𝒲 → Fin 6 → ℝ) (G : 𝒲 → ℝ)
  (B A : MvPolynomial (Fin 2) (PrimeFieldClosure p)), p ≠ 2 → f.e < p → EtaleCoordinatesCondition_8 B A → (∀ v, f.LeastShiftRelSymbolData (o v) (G v)) →
  natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 3 ∧
  mvPolynomialSubfield p 2 f.lead * natDegreeLtDerivative B A (symbol p 2 f.computableGt) (symbol p 2 f.snd) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (symbolInProof r) ⊓
    (submoduleSubfield_25 p (expBound r) f.natDegreeIdentity f.inlInProof_13 o (symbolInProof r) (f.shiftExpBound + 5 / 2 + 1 / (2 * p))
      (fun v => f.leastShift (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔ submoduleInProof_57 p 2 (symbolInProof r) FrameTopSideSideData.hNeBoundedDegree)
def ModelAlgIccCondition : Prop := ∀ (r T k : ℕ) (f : FrameTopSideSideData r), 0 < T → 50 * T * symbolInProof r ≤ k →
  (∀ l, 0 < expBound r l ∧ expBound r l ≤ k) ∧ (∃ D, IsFormImpl k (expBound r) f.hNeBoundedDegree D) ∧
  IsFormImpl k (expBound r) (f.lead ^ T) (T * f.shiftExpBound) ∧
  (∀ s, (f.natDegreeIdentity s).totalDegree ≤ 2 ∧ (f.natDegreeIdentity s).IsWeightedHomogeneous (expBound r) (f.inlInProof_13 s)) ∧
  ∀ ψ : Fin 6 → Fin (T * symbolInProof r + 1),
    IsFormImpl k (expBound r) (∏ s, f.natDegreeIdentity s ^ (ψ s : ℕ)) (∑ s, (ψ s : ℕ) * f.inlInProof_13 s)

def SymbolCondition : Prop := PrimeDepCondition_10 → PrimeMvPolynomialCondition_65
def CardConditionCondition : Prop := PrimeDepCondition_10 → PrimeMvPolynomialCondition_65 → SpacePtsConditionCondition
def ArithmeticFixedDegreeCondition_4 : Prop := PrimeDepCondition_10 → NumberFieldFinrankCondition_27

end Arithmetic.Flat.SlopeTwoReduction

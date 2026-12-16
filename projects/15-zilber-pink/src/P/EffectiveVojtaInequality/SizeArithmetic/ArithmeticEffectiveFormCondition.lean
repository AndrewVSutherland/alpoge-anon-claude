module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

def AlgOfSizeNatAbsCondition_2 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (g : ℕ) (a : K),
  (AlgOfSize g y a → AlgOfSize g y (-a) ∧ AlgOfSize (2 * g) y a⁻¹) ∧ (∀ i, AlgOfSize 1 y (y i)) ∧
    ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (g + 1) y (m : K)

def AlgOfSizeMvPolynomialCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (a : E.K), AlgOfSize g E.y a →
  ∃ (c : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded g c ∧ aeval E.y c ≠ 0 ∧ W.Monic ∧
    NatDegreeBoundedDegreeCondition (g * g) W ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y c * a) = 0

def MatrixMvPolynomialCondition_11 : Prop := ∀ {τ ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (MvPolynomial τ ℤ)) (s : ℕ),
  (∀ i j, Bounded s (M i j)) → NatDegreeBoundedDegreeCondition ((Fintype.card ι + s + 1) ^ 2) M.charpoly

def PolynomialMvPolynomialCondition_5 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (n : ℕ) (V W : Polynomial (MvPolynomial τ ℤ))
  (α β : K), V.Monic → W.Monic → NatDegreeBoundedDegreeCondition n V → NatDegreeBoundedDegreeCondition n W → V.eval₂ (aeval y).toRingHom α = 0 →
    W.eval₂ (aeval y).toRingHom β = 0 → ∃ (N : ℕ) (S P : Matrix (Fin N) (Fin N) (MvPolynomial τ ℤ)), N ≤ n ^ 2 ∧
      (∀ i j, Bounded (2 * n) (S i j) ∧ Bounded (2 * n) (P i j)) ∧
      S.charpoly.eval₂ (aeval y).toRingHom (α + β) = 0 ∧ P.charpoly.eval₂ (aeval y).toRingHom (α * β) = 0

def MvPolynomialPolynomialCondition_6 : Prop := ∀ {τ K : Type} [Field K] (y : τ → K) (s : ℕ) (c : MvPolynomial τ ℤ)
  (W : Polynomial (MvPolynomial τ ℤ)) (x : K), Bounded s c → aeval y c ≠ 0 → W.Monic → NatDegreeBoundedDegreeCondition s W →
    W.eval₂ (aeval y).toRingHom (aeval y c * x) = 0 → AlgOfSize ((s + 2) ^ 2) y x

def ArithmeticEffectiveFormCondition_19 : Prop :=
  AlgOfSizeNatAbsCondition_2 → AlgOfSizeMvPolynomialCondition → MatrixMvPolynomialCondition_11 → PolynomialMvPolynomialCondition_5 → MvPolynomialPolynomialCondition_6 → LiftCountCondition_6

end Arithmetic.V.EffectiveForm.SizeCalculus

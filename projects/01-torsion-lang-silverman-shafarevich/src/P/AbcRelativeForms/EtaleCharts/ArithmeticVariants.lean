module
public import P.AbcRelativeForms.EtaleCharts.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.One

def MvPolynomialBoundedDegreeCondition_3 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded g h → aeval y h = 0 → aeval w h = 0

abbrev ArithmeticHyperbolicCarrier (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def evalEqUniv {ι S : Type} {s s' r' : ℕ} (z : PrimeSubfieldCondition ι s s' r' S) : ArithmeticHyperbolicCarrier ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mvPolynomialInProof_83 (ι : Type) (s s' r' : ℕ) : PrimeSubfieldCondition ι s s' r' (MvPolynomial (ArithmeticHyperbolicCarrier ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def arithmeticVariants_3 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def arithmeticAbelianHeights_6 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def arithmeticVariants_2 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def arithmeticVariants (N g W D l' : ℕ) : ℕ := 4 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + N * N + 4)

end Arithmetic.Variants.Toolkit.ChartSizes

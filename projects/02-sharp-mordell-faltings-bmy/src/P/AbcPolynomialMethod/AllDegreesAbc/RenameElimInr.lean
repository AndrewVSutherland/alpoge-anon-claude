import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard

abbrev ArithmeticAllDegreesFormCarrier_2 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev ArithmeticAllDegreesFormCarrier_3 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def elimInProof_25 (z : ι → R) (U V : Fin s → R) : ArithmeticAllDegreesFormCarrier_2 ι s → R := Sum.elim z (Sum.elim U V)

def mvPolynomialInProof_129 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : ArithmeticAllDegreesFormCarrier_3 κ s → MvPolynomial (ArithmeticAllDegreesFormCarrier_2 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def inrInl_11 (u : ℕ → ι) (s : ℕ) : ℕ → ArithmeticAllDegreesFormCarrier_2 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def elimInProof_28 (τ : ι → ℝ) : ArithmeticAllDegreesFormCarrier_2 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def arithmeticAllDegreesForm_12 (k : ℕ) : ℕ := 8 * k ^ 2

def finrankExp_3 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (cfInProof F)

def InfinitePlaceFinrankExpCondition {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, finrankExp_3 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * finrankExp_3 F * c

def renameElimInr (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    idealMvPowerSeries K (fun _ : ι => n) →ₐ[K] idealMvPowerSeries K (fun _ : ι' => n) :=
  rename fun v : elimInr (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : elimInr (fun _ : ι' => n))

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition

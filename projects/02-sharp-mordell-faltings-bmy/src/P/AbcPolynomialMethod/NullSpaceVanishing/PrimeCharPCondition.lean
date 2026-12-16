import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticAllDegreesFormCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def valuationBoundDep (p : ℕ) [Fact p.Prime] (n : ℕ) (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) {d : ℕ}
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) : Pt p ι (idealMvPowerSeries K fun _ : Fin d => n) :=
  Pt.valuationBound_3 (fun l => n - dep l) fun l => eval₂ (WittVector.map C) (aevalIdentity p (fun _ : Fin d => n) K) (Ξ l)

def PrimeCharPCondition_89 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) (dep : ι → ℕ) (d n : ℕ)
    (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (z : Fin d → WittVector p K) (R : idealMvPowerSeries K dep), (∀ l, dep l ≤ n) →
    ev K (fun _ : Fin d => n) z (ev K dep (valuationBoundDep p n K dep Ξ) R) =
      ev K dep (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval z (Ξ l)) R

def PrimeCharPCondition_111 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n e₀ : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (N : ℝ) (R : idealMvPowerSeries K dep), (∀ l, dep l ≤ n) →
    (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ submoduleDep p dep K 1 N →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ submoduleDep p (fun _ : Fin d => n) K 1 (e₀ * N)

def PrimeCharPCondition_90 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (d n : ℕ) (Ξ : ι → MvPolynomial (Fin d) (WittVector p K)) (y : Fin d → WittVector p K) (θ : ℝ) (R : idealMvPowerSeries K dep),
    (∀ l, dep l ≤ n) → R ∈ submoduleDep_4 dep K (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval y (Ξ l)) 1 θ →
    ev K dep (valuationBoundDep p n K dep Ξ) R ∈ submoduleDep_4 (fun _ : Fin d => n) K y 1 θ

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.DepMapCoeffTheory

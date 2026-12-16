module
public import P.FaltingsHeightBounds.ThetaAffineCharts.KaehlerDifferential

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial KaehlerDifferential

def PrimeCharPCondition_198 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), AlgebraicIndependent k x →
    IntermediateField.adjoin k (Set.range x) = ⊤ → Function.Bijective (arithmeticAbelianHeights_223 p x)

def PrimeCharPCondition_211 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E L : Type) [Field E] [Field L] [Algebra E L] [CharP E p]
    [Algebra.IsSeparable E L] (g : ℕ) (x : Fin g → E),
    Function.Bijective (arithmeticAbelianHeights_223 p x) →
    Function.Bijective (arithmeticAbelianHeights_223 p fun j => algebraMap E L (x j))

def PrimeCharPCondition_202 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsTranscendenceBasisIsSeparable k x →
    Function.Bijective (arithmeticAbelianHeights_223 p x)

def ArithmeticAbelianHeightsCondition_430 : Prop := PrimeCharPCondition_198 → PrimeCharPCondition_211 → PrimeCharPCondition_202

def AlgebraicIndependentIntermediate_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    AlgebraicIndependent k x → IntermediateField.adjoin k (Set.range x) = ⊤ →
    LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def IsSeparableLinearIndependent : Prop :=
  ∀ (k E L : Type) [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra.IsSeparable E L] (g : ℕ) (y : Fin g → E),
    LinearIndependent E (fun j => D k E (y j)) →
    Submodule.span E (Set.range fun j => D k E (y j)) = ⊤ →
    LinearIndependent L (fun j => D k L (algebraMap E L (y j))) ∧
      Submodule.span L (Set.range fun j => D k L (algebraMap E L (y j))) = ⊤

def LinearIndependentSubmoduleCondition_3 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (x : Fin g → K),
    IsTranscendenceBasisIsSeparable k x → LinearIndependent K (fun j => D k K (x j)) ∧
      Submodule.span K (Set.range fun j => D k K (x j)) = ⊤

def ArithmeticAbelianHeightsCondition_280 : Prop := AlgebraicIndependentIntermediate_2 → IsSeparableLinearIndependent → LinearIndependentSubmoduleCondition_3

def PrimeIooCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [CommRing k] [CommRing K] [Algebra k K] (f g : K), (f + g) ^ (p - 1) • D k K (f + g) =
      f ^ (p - 1) • D k K f + g ^ (p - 1) • D k K g +
        D k K (∑ i ∈ Finset.Ioo 0 p, ((p.choose i / p : ℕ) : K) * f ^ i * g ^ (p - i))

def PrimeCharPCondition_215 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsTranscendenceBasisIsSeparable k x →
    ∀ f : K, D k K f = 0 ↔ ∃ h : K, h ^ p = f

def ArithmeticAbelianHeightsCondition_447 : Prop := PrimeCharPCondition_202 → LinearIndependentSubmoduleCondition_3 → PrimeCharPCondition_215

def PrimeCharPCondition_221 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Field K] [Algebra k K] [CharP K p]
    [PerfectField k] (g : ℕ) (x : Fin g → K), IsTranscendenceBasisIsSeparable k x →
    ∃ C : Ω[K⁄k] →+ Ω[K⁄k], MapExactKaehlerDifferentialWittData k K p C ∧
      ∀ (j : Fin g) (a : Fin g → ℕ), (∀ i, a i < p) → ∀ c : K,
        C ((c ^ p * ∏ i, x i ^ a i) • D k K (x j)) =
          if a = Pi.single j (p - 1) then c • D k K (x j) else 0

def ArithmeticAbelianHeightsCondition_419 : Prop :=
  PrimeCharPCondition_202 → LinearIndependentSubmoduleCondition_3 → PrimeIooCondition → PrimeCharPCondition_221

def PrimeMvPolynomialCondition_66 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] (F : MvPolynomial σ (WittVector p k)),
    mvPolynomialInProof_558 p k F 0 = depthInProof_2 k (mvPolynomialValuation p k F)

def PrimeCharPCondition_208 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    pderiv (j, 1) (mvPolynomialInProof_558 p k F 1) = depthInProof_2 k (pderiv j (mvPolynomialValuation p k F)) ^ p

def PrimeCharPCondition_210 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k σ : Type) [CommRing k] [CharP k p]
    (F : MvPolynomial σ (WittVector p k)) (j : σ),
    mvPolynomialInProof_608 p k j (mvPolynomialInProof_558 p k F 1) =
      -(mvPolynomialInProof_558 p k F 0) ^ (p - 1) * pderiv (j, 0) (mvPolynomialInProof_558 p k F 0)

def PrimeCharPCondition_204 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    MvPolynomialWittVectorIntermediate p k ξ G →
    Function.Injective (submoduleCarrier_4 p k ξ G) ∧
    LinearMap.range (submoduleCarrier_4 p k ξ G) = LinearMap.ker (submoduleCarrier_5 p k ξ G) ∧
    Function.Surjective (submoduleCarrier_5 p k ξ G) ∧
    Module.finrank K (SubmoduleLinearMapCarrier p k ξ G) = Module.finrank K Ω[K⁄k] ∧
    ∃ φ : Ω[K⁄k] →+ SubmoduleLinearMapCarrier p k ξ G, Function.Injective φ ∧
      (∀ (f : K) (ω : Ω[K⁄k]), φ (f • ω) = f ^ p • φ ω) ∧
      Submodule.span K (Set.range φ) = ⊤ ∧
      ∀ F : MvPolynomial σ (WittVector p k),
        submoduleCarrier_5 p k ξ G (submoduleCarrier_2 p k ξ G F) = φ (D k K (subalgebraMetric p k ξ F))

def ArithmeticAbelianHeightsCondition_458 : Prop := PrimeCharPCondition_208 → PrimeCharPCondition_204

def ModelIsAdmissibleCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ κ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (G : κ → MvPolynomial σ (WittVector p k)),
    MvPolynomialWittVectorIntermediate p k ξ G → ∀ (g : ℕ) (F' : Fin g → MvPolynomial σ (WittVector p k)),
    LinearIndependent K (fun j => D k K (subalgebraMetric p k ξ (F' j))) →
    Submodule.span K (Set.range fun j => D k K (subalgebraMetric p k ξ (F' j))) = ⊤ →
    LinearIndependent K
        (Fin.cons (submoduleCarrier_4 p k ξ G 1) (fun j => submoduleCarrier_2 p k ξ G (F' j)) : Fin (g + 1) → _) ∧
      Submodule.span K (Set.range
        (Fin.cons (submoduleCarrier_4 p k ξ G 1) (fun j => submoduleCarrier_2 p k ξ G (F' j)) : Fin (g + 1) → _)) = ⊤ ∧
      ∀ (F : MvPolynomial σ (WittVector p k)) (c : Fin g → K),
        D k K (subalgebraMetric p k ξ F) = ∑ j, c j • D k K (subalgebraMetric p k ξ (F' j)) →
        submoduleCarrier_2 p k ξ G F - ∑ j, c j ^ p • submoduleCarrier_2 p k ξ G (F' j) ∈ LinearMap.range (submoduleCarrier_4 p k ξ G)

def WittVectorCondition : Prop := PrimeCharPCondition_204 → ModelIsAdmissibleCondition_4

def PrimeCharPCondition_201 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (ξ : σ → K) (F : MvPolynomial σ (WittVector p k)),
    kaehlerDifferential p k ξ (wittVectorMvPolynomial_4 p k ξ F) =
      (-(subalgebraMetric p k ξ F ^ (p - 1) • D k K (subalgebraMetric p k ξ F)), 0)

def ArithmeticAbelianHeightsCondition_439 : Prop :=
  PrimeMvPolynomialCondition_66 → PrimeCharPCondition_208 → PrimeCharPCondition_210 → PrimeCharPCondition_201

def PrimeCharPCondition_200 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K σ : Type) [Field k] [Field K] [Algebra k K] [CharP k p]
    [Fintype σ] (C : Ω[K⁄k] →+ Ω[K⁄k]), MapExactKaehlerDifferentialWittData k K p C →
    ∀ (ξ : σ → K) (n : ℕ) (u : Fin n → K) (V : Fin n → MvPolynomial σ (WittVector p k)),
      (kaehlerDifferential p k ξ (∑ i, u i ^ p • wittVectorMvPolynomial_4 p k ξ (V i))).2 = 0 ∧
      C (kaehlerDifferential p k ξ (∑ i, u i ^ p • wittVectorMvPolynomial_4 p k ξ (V i))).1 =
        -∑ i, u i • D k K (subalgebraMetric p k ξ (V i))

def ArithmeticAbelianHeightsCondition_425 : Prop := PrimeCharPCondition_201 → PrimeCharPCondition_200

def ArithmeticAbelianHeightsCondition_462 : Prop :=
  PrimeCharPCondition_215 ∧ PrimeCharPCondition_221 ∧ PrimeMvPolynomialCondition_66 ∧ PrimeCharPCondition_208 ∧
    PrimeCharPCondition_210 ∧ PrimeCharPCondition_204 ∧ ModelIsAdmissibleCondition_4 ∧ PrimeCharPCondition_201 ∧ PrimeCharPCondition_200

end Arithmetic.AbelianHeights

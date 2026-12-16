import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition3
import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

def CardPrimeCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι Unit s k) (N : ℝ),
    MaxSubgroupCondition x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (maxInProof_6 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ submoduleSubfield_8 p n k (evalWittVector p n ρ) τ γ (fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s), R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (subgroupElim κ n x i)
          ((∏ a, supIdentity (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def CardPrimeCondition_8 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (DA : ℝ),
      3 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 B → A ∈ submoduleDep p _ _ 1 DA → k * asIdealEqP p 1 B + DA < N →
      DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (singleIdentityLeD κ n i ⊓ natAddZeta κ n)
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n
          (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) * A)

def CardPrimeCondition_3 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldInProof_2 k s) * N < E → A ∈ submoduleDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
        (singleIdentityLeD κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + intermediateFieldInProof_2 k s)))
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl i))) ^ E * A)

def CardPrimeCondition_7 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N →
    ∀ (i : Fin s) (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (ElimCardValuationSubringCondition DA : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition → A ∈ submoduleDep p _ _ 1 DA → ElimCardValuationSubringCondition + DA < N →
      ∃ S : Finset (ProjectiveVarietiesCondition (fun _ : ι => n)), (∀ J ∈ S, asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              submoduleDep p _ _ 1 ElimCardValuationSubringCondition ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i')) (2 * intermediateFieldInProof_2 k s * N)) ∧
        DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (singleIdentityLeD κ n i) (supIdentity (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)

def PrimeMvPolynomialCondition_14 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → supIdentity (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl j))) ∈
      submoduleDep p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) 1 k) ∧
  ∀ B : ProjectiveVarietiesCondition (fun _ : κ => n), supIdentity (κ := κ) (φ := Unit) (s := s) p n
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) ∈
    submoduleDep p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B)

def ArithmeticAllDegreesFormCondition_40 : Prop := PrimeDepCondition_4 → ConstantSizeCIntermediateField → CardPrimeCondition_2 → PrimeMvPolynomialCondition_14 → CardPrimeCondition_8 → CardPrimeCondition_3 → CardPrimeCondition_7 → CardPrimeCondition

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2

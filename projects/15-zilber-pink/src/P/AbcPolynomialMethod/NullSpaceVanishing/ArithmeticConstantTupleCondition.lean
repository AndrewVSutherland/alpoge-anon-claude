import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} (p : ℕ) [Fact p.Prime] (N : ℝ)

def SupportRangeCondition (y : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ) (w : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) : Prop :=
  ∃ h : Q ∈ submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N, (⟨Q, h⟩ : submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleSubmodule_3 p _ N y w

variable (n) in
def elimInrSubgroup_2 (i : Fin s) (v : elimInr (fun _ : ι => n)) : elimInr (subgroupInProof_11 ι κ φ n s) := ⟨(.inr (.inr (.inr (.inl (i, v.1.1)))), v.1.2), v.2⟩
def subfieldSubgroup (i : Fin s) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s) :=
  rename (elimInrSubgroup_2 (κ := κ) (φ := φ) n i)
def subgroupSubfield : Pt p (subgroupInProof ι κ φ s) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) := aevalIdentity p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
def totalDegreeLeAeval (i : Fin s) : Pt p ι (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inl l) - subgroupSubfield (κ := κ) (φ := φ) (n := n) p (.inr (.inr (.inr (.inl (i, l)))))
end

def CardPrimeCondition_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCondition x g τ γ → (constantSizeC k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolynomialBound k s (i + 1) * N → (∀ a, P a ∈ submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ τ (γ i)) →
    ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        submoduleDep_6 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (fun l => (subgroupInProof_25 κ x i l : ℝ)) (intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) * N)

def CardMvPolynomialCondition_6 : Prop := PrimeDepCondition_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) (DA : ℝ),
      3 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 B → A ∈ submoduleDep p _ _ 1 DA → k * asIdealEqP p 1 B + DA < N →
      SupportRangeCondition p N y' (singleIdentityLeD κ n i ⊓ natAddZeta κ n) (supIdentity (κ := κ) (φ := φ) (s := s) p n
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def CardMvPolynomialCondition_7 : Prop := PrimeDepCondition_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldInProof_2 k s) * N < E → A ∈ submoduleDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      SupportRangeCondition p N y' (singleIdentityLeD κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + intermediateFieldInProof_2 k s)))
        (supIdentity (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def CardMvPolynomialCondition_8 : Prop := PrimeDepCondition_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ),
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) (ElimCardValuationSubringCondition DA : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition → A ∈ submoduleDep p _ _ 1 DA → ElimCardValuationSubringCondition + DA < N →
      ∃ S : Finset (ProjectiveVarietiesCondition (fun _ : ι => n)), (∀ J ∈ S, asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) ∈
              submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i')) (2 * intermediateFieldInProof_2 k s * N)) ∧
        SupportRangeCondition p N y' (singleIdentityLeD κ n i) (supIdentity (κ := κ) (φ := φ) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := n) p i) (monomial J 1) * A)

def MvPolynomialPrimeCondition_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime], 0 < n → (∀ c, (ρ c).totalDegree ≤ k) →
    (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
  (∀ j, j < s → ∀ f, supIdentity (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f))) ∈
      submoduleDep p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) 1 k) ∧
  ∀ B : ProjectiveVarietiesCondition (fun _ : κ => n), supIdentity (κ := κ) (φ := φ) (s := s) p n
      (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) (monomial B 1)) ∈
    submoduleDep p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) 1 (k * asIdealEqP p 1 B)

def ArithmeticConstantTupleCondition : Prop := PrimeDepCondition_5 → ConstantSizeCIntermediateField → CardPrimeCondition_2 → MvPolynomialPrimeCondition_2 → CardMvPolynomialCondition_6 → CardMvPolynomialCondition_7 → CardMvPolynomialCondition_8 → CardMvPolynomialCondition

end Arithmetic.ConstantTuple

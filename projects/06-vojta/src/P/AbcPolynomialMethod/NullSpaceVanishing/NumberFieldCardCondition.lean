import P.AbcPolynomialMethod.NullSpaceVanishing.CardPrimeCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.DepTotalDegree

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2 modularFormCard
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

variable [CardNatAbsCondition]

def CardPrimeCondition_8 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (DA : ℝ),
      3 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 B → A ∈ submoduleDep p _ _ 1 DA → k * asIdealEqP p 1 B + DA < N →
      DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (singleIdentityLeD κ n i ⊓ natAddZeta κ n)
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n
          (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) * A)

def CardPrimeCondition_3 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldInProof_2 k s) * N < E → A ∈ submoduleDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
        (singleIdentityLeD κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + intermediateFieldInProof_2 k s)))
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl i))) ^ E * A)

def CardPrimeCondition_7 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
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


def CardPrimeCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι Unit s k) (N : ℝ),
    MaxSubgroupCondition x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (maxInProof_6 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ submoduleSubfield_8 p n k (evalWittVector p n ρ) τ γ (fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s), R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (subgroupElim κ n x i)
          ((∏ a, supIdentity (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def ArithmeticAllDegreesFormCondition_40 : Prop := PrimeDepCondition_4 → CardPrimeCondition_2 → PrimeMvPolynomialCondition_14 → CardPrimeCondition_8 → CardPrimeCondition_3 → CardPrimeCondition_7 → CardPrimeCondition

def CardPrimeCondition_4 : Prop := PrimeDepCondition_7 → PrimeDepCondition_4 → PrimeDepCondition_8 CardNatAbsCondition.normLePow → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (x : CardZModCondition ι Unit s k) (N : ℝ) (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCondition_3 x dq →
    E.RulesSumCondition (subgroupElim_2 ι κ Unit n s k x) (evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)) dp (1 / (CardNatAbsCondition.sz k : ℝ)) →
    ∀ i : Fin s, evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) ≤ arithmeticConstantTuple k s i / CardNatAbsCondition.sz k

def CardPrimeCondition_5 : Prop := PrimeDepCondition_7 → PrimeDepCondition_12 → PrimeDepCondition_4 → PrimeDepCondition_8 CardNatAbsCondition.normLePow → CardPrimeCondition → CardPrimeCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι Unit s k) (N : ℝ)
    (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCondition_3 x dq →
    E.RulesSumCondition (subgroupElim_2 ι κ Unit n s k x) (evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)) dp (1 / (CardNatAbsCondition.sz k : ℝ)) →
    MaxSubgroupCondition x (fun j _ => g j) τ γ → SubmoduleSubfieldSubfieldCondition p n s k z ρ pl g τ γ

def RulesConditionSubgroupElimCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CardZModCondition ι Unit s k),
  RulesCondition (subgroupElim_2 ι κ Unit n s k x)

def NumberFieldCardCondition_5 : Prop := NumberFieldMvPolynomialCondition_24 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCondition ι Unit s k),
    (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normFinrank (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) * (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCondition k ((Q + 1) * CardNatAbsCondition.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → MaxSubgroupCondition x (fun j _ => g j) τ γ →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)

end Arithmetic.ConstantTuple.RuleSystem.Over

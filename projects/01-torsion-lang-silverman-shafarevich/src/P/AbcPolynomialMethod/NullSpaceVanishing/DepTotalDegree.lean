import P.AbcPolynomialMethod.TowerConstants.SubgroupElim
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialPrimeCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open Arithmetic.E Arithmetic.E.ConstantHAbcStatementCondition

variable [CardNatAbsCondition]

def C2Impl : Prop := ∀ (d n M : ℕ) (p : ℕ) [Fact p.Prime], CardNatAbsCondition.normLePow d n M < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ CardNatAbsCondition.normLePow d n M) →
        Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval z (Ξ l)) (valuationLtOne_2 T) θ'

def CardMvPolynomialCondition_6 : Prop := PrimeDepCondition_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ), (∀ c, (ρ c).totalDegree ≤ k) →
    CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) (DA : ℝ),
      3 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 B → A ∈ submoduleDep p _ _ 1 DA → k * asIdealEqP p 1 B + DA < N →
      SupportRangeCondition p N y' (singleIdentityLeD κ n i ⊓ natAddZeta κ n) (supIdentity (κ := κ) (φ := φ) (s := s) p n
        (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c))
          (monomial B 1)) * A)

def CardMvPolynomialCondition_7 : Prop := PrimeDepCondition_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ), (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (f : φ) (gg : ℝ) (E : ℕ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldInProof_2 k s) * N < E → A ∈ submoduleDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      SupportRangeCondition p N y' (singleIdentityLeD κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (gg + intermediateFieldInProof_2 k s)))
        (supIdentity (κ := κ) (φ := φ) (s := s) p n (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) ^ E * A)

def CardMvPolynomialCondition_8 : Prop := PrimeDepCondition_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ),
    CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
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


section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def MaxSubgroupCondition (x : CardZModCondition ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / CardNatAbsCondition.sz k) ∧
  (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalIdentity x i)

open Classical in
def FilterExpCondition_3 (x : CardZModCondition ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) + mvPolynomialBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolynomialBound k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def CardSubgroupElimCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ φ n s k →
  k < CardNatAbsCondition.sz k ∧ ∀ x : CardZModCondition ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArithmeticBoundConditionCondition

def CardCondition_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealIdentity_2 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealIdentity_2 j f ∧ natIdealIdentity_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * natIdealIdentity_2 j f) →
    ∃ x : CardZModCondition ι φ s k, MaxSubgroupCondition x g τ γ ∧ FilterExpCondition_3 x (fun i f => natIdealIdentity_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (CardNatAbsCondition.sz k : ℝ) ≤ natIdealIdentity_2 i f)

def CardMvPolynomialCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ),
    MaxSubgroupCondition x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (maxInProof_6 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ submoduleSubfield_8 p n k (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        ∃ h : (∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N,
          (⟨_, h⟩ : submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (subgroupElim κ n x i)

def evalDistinct_5 : Prop := MvPolynomialAlgebraicNumbers → PrimeDepCondition_5 → C2Impl → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ) (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → FilterExpCondition_3 x dq →
    (subgroupElim_2 ι κ φ n s k x).RulesSumCondition_2 p N y' dp →
    ∀ i : Fin s, comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) ≤ arithmeticConstantTuple k s i / CardNatAbsCondition.sz k

def EvalDistinctCardCondition : Prop := MvPolynomialAlgebraicNumbers → PrimeDepCondition_11 → PrimeDepCondition_5 → C2Impl → CardMvPolynomialCondition → evalDistinct_5 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ φ n s k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ) (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → FilterExpCondition_3 x dq →
    (subgroupElim_2 ι κ φ n s k x).RulesSumCondition_2 p N y' dp →
    MaxSubgroupCondition x g τ γ → NullSubfieldCondition n s k p z ρ u g τ γ

def CardPrimeCondition_2 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    MaxSubgroupCondition x g τ γ → (CardNatAbsCondition.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
    (m : ℝ) ≤ mvPolynomialBound k s (i + 1) * N → (∀ a, P a ∈ submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ τ (γ i)) →
    ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
      (∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        submoduleDep_6 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (fun l => (subgroupInProof_25 κ x i l : ℝ)) (intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) * N)

def ArithmeticConstantTupleCondition : Prop := PrimeDepCondition_5 → CardPrimeCondition_2 → MvPolynomialPrimeCondition_2 → CardMvPolynomialCondition_6 → CardMvPolynomialCondition_7 → CardMvPolynomialCondition_8 → CardMvPolynomialCondition

def SubgroupElimCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ) (x : CardZModCondition ι φ s k), 1 ≤ k →
  ∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1

def CardMvPoCondition : Prop := MvPolynomialCardCondition_23 → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ φ n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ) (q : ℕ)
    (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ) (x : CardZModCondition ι φ s k),
    (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ intLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f'))) →
    ¬ (q : ℤ) ∣ M →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) * (intLogHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, CharZeroCondition k ((Q + 1) * CardNatAbsCondition.sz k) J (ρ i)) → (∀ j < s, ∀ f, y (pl j f) = w j f) → MaxSubgroupCondition x g τ γ →
    AdmLogSmallRulesData (subgroupElim_2 ι κ φ n s k x) Q J q (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl) (elimTraceEnd_5 (s := s) (k := k) n e pl)

end Arithmetic.ConstantTuple.RuleSystem

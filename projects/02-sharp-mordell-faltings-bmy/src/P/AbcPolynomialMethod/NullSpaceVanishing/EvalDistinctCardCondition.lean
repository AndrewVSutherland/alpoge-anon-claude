import P.NumberFieldHouses.EffectiveCurveHeights.PreAtom
import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition2
import P.AbcPolynomialMethod.NullSpaceVanishing.DepCharP
import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeDepCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def MaxSubgroupCondition (x : CardZModCondition ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + eCImpl k / k ≤ maxSubgroup x l ∧ (maxSubgroup x l : ℝ) ≤ τ l + eCImpl k / k + 3 / constantSizeC k) ∧
  (∀ i : Fin s, γ i + 2 * eCImpl k ≤ subEvalIdentity x i)

open Classical in
def FilterExpCondition_3 (x : CardZModCondition ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) + mvPolynomialBound k s (i + 1) * eCImpl k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) ≤ mvPolynomialBound k s (i + 1) * (k : ℝ) ^ 2 / 3)

def MatrixPosCardBitsData (x : CardZModCondition ι φ s k) (J : ℝ) (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) : Prop :=
  MaxSubgroupCondition x g τ γ ∧ FilterExpCondition_3 x (fun i f => intLogHeight (eval z (u i f)) / J)

def CoreCondition (p n : ℕ) {V L : Type} (y y' : V → L → ℤ) : Prop := ∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ n]

def submoduleSubfield_8 (p : ℕ) [Fact p.Prime] (n k : ℕ) (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) (j : ℕ) : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι => n) :=
  submoduleDep p _ _ 1 k ⊓ submoduleDep p _ _ τ (γ j) ⊓
    ⨅ f, (Submodule.span _ {U j f} ⊔ submoduleInProof_15 p _ n k r ⊔ null p _ n k r τ γ U j) * submoduleDep p _ _ 1 k
end

def ConstantSizeCIntermediateField : Prop := ∀ k s : ℕ, 1 ≤ k → s ≤ k →
  arithmeticConstantTuple k s s / constantSizeC k < (intermediateFieldInProof_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ∧ 0 < intermediateFieldInProof_2 k s ∧ 2 ≤ intermediateFieldInProof_2 k s * constantSizeC k ∧
  intermediateFieldIoc_2 k s 0 < 1 ∧ (∀ d n : ℕ, d ≤ k → n ≤ k → gBImpl d n k s < constantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((gBImpl d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((gBImpl d n k s + 2) ^ k + 8) ≤ constantSizeC k) ∧
  (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k ∧
  (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3)

def CardSubgroupElimCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  k < constantSizeC k ∧ ∀ x : CardZModCondition ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArithmeticBoundConditionCondition

def CardCondition_14 : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k → Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (natIdealIdentity_2 : ℕ → φ → ℝ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ natIdealIdentity_2 j f ∧ natIdealIdentity_2 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * natIdealIdentity_2 j f) →
    ∃ x : CardZModCondition ι φ s k, MaxSubgroupCondition x g τ γ ∧ FilterExpCondition_3 x (fun i f => natIdealIdentity_2 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (constantSizeC k : ℝ) ≤ natIdealIdentity_2 i f)

def MvPolynomialCardCondition_23 : Prop := ∀ (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (x : ι → ℕ),
  Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → CharZeroCondition k Q J F →
  intLogHeight (eval (fun m => (x m : ℤ)) F) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def CardMvPolynomialCondition_18 : Prop := MvPolynomialCardCondition_23 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J →
    EvalPairwiseCondition s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ → MaxSubgroupCondition x g τ γ →
    (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 1 / (constantSizeC k : ℝ) ≤ intLogHeight (eval z (u i f)) / J) →
    (subgroupElim_2 ι κ φ n s k x).Val Q J (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)

def CardMvPolynomialCondition_20 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ), (((Q + 1) * constantSizeC k : ℕ) : ℝ) ≤ J → EvalPairwiseCondition s k ((Q + 1) * constantSizeC k) J z ρ u g τ γ →
    ∃ x : CardZModCondition ι φ s k, (subgroupElim_2 ι κ φ n s k x).Val Q J (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) ∧ MatrixPosCardBitsData x J z u g τ γ

def CardMvPolynomialCondition : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ),
    MaxSubgroupCondition x g τ γ → (∀ i, (ρ i).totalDegree ≤ k) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    ∀ (i : Fin s) (P : Fin (maxInProof_6 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ submoduleSubfield_8 p n k (fun c => aeval (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ c)) τ γ
          (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s), R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        ∃ h : (∏ a, supIdentity (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N,
          (⟨_, h⟩ : submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N) ∈ submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (subgroupElim κ n x i)

def evalDistinct_5 : Prop := MvPolynomialAlgebraicNumbers → PrimeDepCondition_5 → C2Impl → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ) (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → FilterExpCondition_3 x dq →
    (subgroupElim_2 ι κ φ n s k x).RulesSumCondition_2 p N y' dp →
    ∀ i : Fin s, comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) ≤ arithmeticConstantTuple k s i / constantSizeC k

def EvalDistinctCardCondition : Prop := MvPolynomialAlgebraicNumbers → PrimeDepCondition_11 → PrimeDepCondition_5 → C2Impl → CardMvPolynomialCondition → evalDistinct_5 → ConstantSizeCIntermediateField → ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ)
    (y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ) (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℝ)
    (dq : Fin s → φ → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) → (∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) →
    constantSizeC k < p → (constantSizeC k : ℝ) ≤ N → N ^ 3 ≤ p → CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u) →
    (∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) → FilterExpCondition_3 x dq →
    (subgroupElim_2 ι κ φ n s k x).RulesSumCondition_2 p N y' dp →
    MaxSubgroupCondition x g τ γ → NullSubfieldCondition n s k p z ρ u g τ γ

end Arithmetic.ConstantTuple

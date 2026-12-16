module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableComputableCondition
public import P.EffectiveHeightBounds.WittMinpolySplitting.ArithmeticAbelianHeightsCondition
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular
public import P.EffectiveHeightBounds.PrimrecPolynomials.OthersZip
public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer
public import P.EffectiveHeightBounds.WittVectorHeights.ComputableCondition
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

def MvPolynomialAevalCondition_49 (T C : ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (s : ℕ), V.CardEqnCondition s →
    ∀ (K : Type) [Field K] (f : MvPolynomial ι K),
      (∀ (S : Type) [Field S] [Algebra K S] (x : ι → S), (∀ i, aeval x (V.eqn i) = 0) →
        aeval x V.Δ ≠ 0 → aeval x f = 0) →
      ∃ c : V.dependent → MvPolynomial ι K,
        (∀ i, (c i).totalDegree ≤ C s * (f.totalDegree + 1)) ∧
        map (Int.castRingHom K) V.Δ ^ (T s * (f.totalDegree + 1)) * f =
          ∑ i, c i * map (Int.castRingHom K) (V.eqn i)

def ArithmeticCondition_563 : Prop :=
  MvPolynomialAevalCondition_34 → ∀ G : ℕ → ℕ, Arithmetic.EffectiveAlgebra.CharZeroIsAlgClosedCondition_21 G →
    MvPolynomialAevalCondition_49 (fun s => G (2 * s) + 1) (fun s => G (2 * s) + (G (2 * s) + 1) * s)

def PrimeSubfieldCondition_43 (T k₁ p₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (s k : ℕ), V.CardEqnCondition s →
    ∀ (p : ℕ) [Fact p.Prime], p₀ s k < p →
    ∀ A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2), A ∈ submoduleDep p _ _ 1 k →
      (∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
        ev (ResidueGeometry.PrimeFieldClosure p) _ x A = 0) →
      ∃ B : V.dependent → Fin 2 → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
        (∀ i j, B i j ∈ submoduleDep p _ _ 1 (k₁ s k)) ∧
        V.subfieldInProof_11 p ^ T s k * A = ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j

def DependentCondition_4 : Prop :=
  ∀ T C : ℕ → ℕ, MvPolynomialAevalCondition_49 T C →
    PrimeSubfieldCondition_43 (dependentInProof_2 T) (dependentInProof T C)
      (fun _ _ => 0)

def EvalEqnCondition_3 (J₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι) (N k n : ℕ),
    V.CardEqnCondition N → 0 < k → k ≤ N →
    ∀ (J : ℝ) (z : ι → ℤ) (τ : ι → ℝ) (u : ι) (γ : ℝ) (M : ℤ),
      (J₀ N n : ℝ) ≤ J → (∀ l, intLogHeight (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
      (∀ i, eval z (V.eqn i) = 0) → 0 < z u → 0 ≤ γ → M ≠ 0 → eval z V.Δ ∣ M → intLogHeight M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
        ∃ P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
          P ∈ submoduleDep p _ _ 1 k ∧ R ∈ submoduleDep p _ _ 1 k ∧ P ∈ submoduleDep p _ _ τ γ ∧
          ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0 ∧
          ∀ (S : Type) [Field S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p ι S), V.IsPointInProof x →
            ev (ResidueGeometry.PrimeFieldClosure p) _ x P = ev (ResidueGeometry.PrimeFieldClosure p) _ x (grpOver p _ _ (X u) * R)) →
      intLogHeight (z u) ≤ (γ + 1 / (n + 1 : ℝ)) * J

def arithmeticAbelianHeights_138 (T k₁ : ℕ → ℕ → ℕ) (N : ℕ) : ℕ := N + 1 + T N (N + 1) + k₁ N (N + 1)

def arithmeticAbelianHeights_109 (C₀ : ℕ → ℕ) (T k₁ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  (C₀ (arithmeticAbelianHeights_138 T k₁ N) + 1) * (n + 1) + 1

def arithmeticAbelianHeights_117 (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  N + k' (arithmeticAbelianHeights_138 T k₁ N) (arithmeticAbelianHeights_109 C₀ T k₁ N n) + arithmeticAbelianHeights_109 C₀ T k₁ N n +
    p₀ N (N + 1) + p₁ (arithmeticAbelianHeights_138 T k₁ N) + 2 * N + 2

def arithmeticAbelianHeights_84 (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ)
    (k' : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  B (arithmeticAbelianHeights_117 T k₁ p₀ C₀ p₁ k' N n) * (N + 1) + 1

def CardConditionCondition_35 : Prop :=
  ∀ (B : ℕ → ℕ) (T k₁ p₀ : ℕ → ℕ → ℕ) (C₀ p₁ : ℕ → ℕ) (k' : ℕ → ℕ → ℕ),
    CardCondition_5 B → PrimeSubfieldCondition_43 T k₁ p₀ → PrimeMaxCondition C₀ p₁ k' →
      EvalEqnCondition_3 (arithmeticAbelianHeights_84 B T k₁ p₀ C₀ p₁ k')

def arithmeticAbelianHeights_6 (g : ℕ) : ℕ := 2 ^ g + 2 * g

def ArithmeticEffectiveFormCondition_15 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : Arithmetic.CurveReduction.EffectiveFormImpl.NormedAddCommGroupInnerProduct ι) (g : ℕ), 𝒟.SizedImpl g →
    ∃ V : DependentEqnMvPolynomialDependent ι, V.CardEqnCondition (arithmeticAbelianHeights_6 g) ∧ V.Δ = 𝒟.E ∧
      Ideal.span (Set.range V.eqn) = Ideal.span (Set.range 𝒟.rel)

def MvPolynomialTotalDegreeCondition_57 (subgroupInProof_15 : ℕ → ℕ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (ρ : κ → MvPolynomial ι ℤ)
    (D : MvPolynomial ι ℤ) (N : ℕ), CardTotalDegreeCondition ρ N → D.totalDegree ≤ N →
    (∀ a, |D.coeff a| ≤ N) → ∀ z : ι → ℤ, (∀ j, eval z (ρ j) = 0) → eval z D ≠ 0 →
    ∃ V : DependentEqnMvPolynomialDependent ι, V.CardEqnCondition (subgroupInProof_15 N) ∧ (∀ i, eval z (V.eqn i) = 0) ∧ eval z V.Δ ≠ 0 ∧
      ∀ (R : Type) [CommRing R] (x : ι → R), (∀ i, aeval x (V.eqn i) = 0) →
        IsUnit (aeval x V.Δ) → (∀ j, aeval x (ρ j) = 0) ∧ IsUnit (aeval x D)

def arithmeticAbelianHeights_113 (N : ℕ) : ℕ := N * N + 2 * N + 2

def arithmeticAbelianHeights_93 (G₁ G₂ T : ℕ → ℕ) (N : ℕ) : ℕ :=
  arithmeticAbelianHeights_6 (G₁ (arithmeticAbelianHeights_113 N)) +
    G₂ ((T (arithmeticAbelianHeights_6 (G₁ (arithmeticAbelianHeights_113 N))) * (N + 1) + 1) *
        (arithmeticAbelianHeights_6 (G₁ (arithmeticAbelianHeights_113 N)) + 1) * (arithmeticAbelianHeights_113 N + 1) + 2) ^ N *
      2 ^ arithmeticAbelianHeights_6 (G₁ (arithmeticAbelianHeights_113 N))

def ArithmeticEffectiveFormCondition_21 : Prop :=
  ∀ (G₁ G₂ T C : ℕ → ℕ), Arithmetic.CurveReduction.EffectiveFormImpl.ArithmeticConditionCondition_2 G₁ → ArithmeticEffectiveFormCondition_15 →
    MvPolynomialAevalCondition_49 T C → Arithmetic.EffectiveAlgebra.MatrixMvPolynomialCondition_5 G₂ →
      MvPolynomialTotalDegreeCondition_57 (arithmeticAbelianHeights_93 G₁ G₂ T)

def subgroupInProof_53 (subgroupInProof_15 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ) (N n : ℕ) : ℕ :=
  J₀ (subgroupInProof_15 N + N + 1) n + 8 * (subgroupInProof_15 N + 1) ^ 2

def SubgroupCondition_9 : Prop :=
  ∀ (subgroupInProof_15 : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ), MvPolynomialTotalDegreeCondition_57 subgroupInProof_15 → EvalEqnCondition_3 J₀ →
    MvPolynomialTotalDegreeCondition_28 (subgroupInProof_53 subgroupInProof_15 J₀)


def arithmeticAbelianHeights_78 (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (MvPolynomialTotalDegreeCondition : ℕ → ℕ → ℕ → ℕ → ℕ) (subalgebraValuationSubring : ℕ → ℕ) (N d n : ℕ) : ℕ :=
  let N' := N + d
  let a := a₁ n + 1
  let b' := a' N' a
  let c := MvPolynomialTotalDegreeCondition N' n a b' + 1
  let f := F N' a b'
  let k := 1 + a * N + b' + 2 + N + p₀ N' a + f + f * (f + 1)
  let j := J₀ (k + f) (64 * c * (n + 1)) + 4 * (n + 1) * b' * c + 1
  (c + 1) * (N' + 1) * (N' * j + subalgebraValuationSubring N' + 1)

def ConeConditionCondition_14 : Prop :=
  ∀ (J₀ : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ) (a' p₀ : ℕ → ℕ → ℕ) (a₁ : ℕ → ℕ)
    (MvPolynomialTotalDegreeCondition : ℕ → ℕ → ℕ → ℕ → ℕ) (subalgebraValuationSubring : ℕ → ℕ),
    MvPolynomialTotalDegreeCondition_28 J₀ → ConeMvPolynomialCondition_3 → ConeMvPolynomialCondition_2 F → ConePrimeCondition →
    ConePrimeCondition_4 a' p₀ → ConePrimeCondition_5 → ConePrimeCondition_3 →
    ConePrimeCondition_2 → ConeNumberFieldCondition_4 a₁ MvPolynomialTotalDegreeCondition → ConeCondition_5 →
    ConeNumberFieldCondition_5 subalgebraValuationSubring → ConeCondition_7 (arithmeticAbelianHeights_78 J₀ F a' p₀ a₁ MvPolynomialTotalDegreeCondition subalgebraValuationSubring)

def ConeCondition_8 (G M₀ : ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 2 ≤ g → 0 < M₀ g ∧ ∀ M : ℕ, 0 < M → M₀ g ∣ M →
    ∃ 𝒞 : Cone, ∃ b ≤ G (g + M), 𝒞.AddSubmonoidModelCondition g M ∧ 𝒞.CardEqnCondition (G (g + M)) ∧
      𝒞.PrimeSubfieldCondition_5 g (g * arithmeticAbelianHeights_2 g - 2) b fun _ => G (g + M)

def arithmeticAbelianHeights_70 (G F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n

def ConeConditionCondition_11 : Prop :=
  ∀ (G M₀ F : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ), ConeCondition_8 G M₀ → ConeCondition_7 C →
    ConeMatrixCondition F → NumberFieldAlgebraMapCondition_4 →
      ArithmeticAbelianHeightsCondition_37 M₀ (arithmeticAbelianHeights_70 G F C)

end Arithmetic.AbelianHeights

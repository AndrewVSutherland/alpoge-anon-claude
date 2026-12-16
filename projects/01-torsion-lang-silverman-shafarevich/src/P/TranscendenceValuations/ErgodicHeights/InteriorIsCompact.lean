import Mathlib

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.K
open MeasureTheory Filter Topology Metric Set
open scoped ComplexOrder ContDiff NNReal ENNReal
open Function (Injective Bijective update)

section uniformMordellCountSharpEqRoot
variable {κ : Type} [Fintype κ] [DecidableEq κ]
def endInProof_2 (u : (κ → ℂ) → ℂ) (a : κ) (z : κ → ℂ) : ℂ :=
  (fderiv ℝ u z (Pi.single a 1) - Complex.I * fderiv ℝ u z (Pi.single a Complex.I)) / 2
def subMembership (u : (κ → ℂ) → ℝ) (z : κ → ℂ) : Matrix κ κ ℂ := fun a b => endInProof_2 (fun y => star (endInProof_2 (fun x => (u x : ℂ)) b y)) a z
def normLeBoundedContinuousFunction (H : κ → Matrix κ κ ℂ) : ℝ := (2 / Real.pi) ^ Fintype.card κ *
  (∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ i, H i (σ i) (τ i)).re
def charpolyIdentity (u : κ → (κ → ℂ) → ℝ) (z : κ → ℂ) : ℝ := normLeBoundedContinuousFunction fun i => subMembership (u i) z
def arithmeticActionSubring (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ContDiffOn ℝ ∞ u U ∧ ∀ z ∈ U, (subMembership u z).PosSemidef
def expAevalIdentity (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) (w : ℕ → (κ → ℂ) → ℝ) : Prop := (∀ l, arithmeticActionSubring U (w l)) ∧ TendstoLocallyUniformlyOn w u atTop U
def TopologicalSpaceContinuousCondition_2 (U : Set (κ → ℂ)) (u : (κ → ℂ) → ℝ) : Prop := ∃ w, expAevalIdentity U u w
def polynomialMvPolynomial_31 (U : Set (κ → ℂ)) (h : (κ → ℂ) → ℝ) : Prop := arithmeticActionSubring U h ∧ arithmeticActionSubring U (-h)
def IsCompactContDiffCondition {X : Type} [TopologicalSpace X] (U : Set X) (χ : X → ℝ) : Prop := Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
def ToMultisetCondition {X : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (m : Measure X) : Prop :=
  m Uᶜ = 0 ∧ ∀ K ⊆ U, IsCompact K → m K < ⊤
def TendstoAtTopCondition_3 {X I : Type} [TopologicalSpace X] [MeasurableSpace X] (U : Set X) (F : Filter I) (m : I → Measure X) (m' : Measure X) : Prop :=
  ∀ χ, IsCompactContDiffCondition U χ → Tendsto (fun i => ∫ z, χ z ∂m i) F (𝓝 (∫ z, χ z ∂m'))
def TendstoCharpolyIdentityCondition (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)) : Prop := ToMultisetCondition U m ∧
  ∀ w : κ → ℕ → (κ → ℂ) → ℝ, (∀ i, expAevalIdentity U (u i) (w i)) → ∀ χ, IsCompactContDiffCondition U χ →
    Tendsto (fun l => ∫ z, χ z * charpolyIdentity (w · l) z) atTop (𝓝 (∫ z, χ z ∂m))
def measureInProof_2 (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Measure (κ → ℂ) := Classical.epsilon (TendstoCharpolyIdentityCondition U u)
def SubringLamCondition (U : Set (κ → ℂ)) (u : κ → (κ → ℂ) → ℝ) : Prop := IsOpen U ∧ ∀ i, TopologicalSpaceContinuousCondition_2 U (u i)
def sNeMass {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2
def isHomogeneousMemAlgebraMap {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (sNeMass z) / 2
def finiteDimensionalAdjoin {ι : Type} [Fintype ι] (z : ι → ℂ) : ℝ := Real.log (1 + sNeMass z) / 2
def IsOpenAnalyticOnNhdCondition {ι : Type} [Fintype ι] (D : Set (κ → ℂ)) (γ : (κ → ℂ) → ι → ℂ) (M : Set (ι → ℂ)) : Prop :=
  IsOpen D ∧ AnalyticOnNhd ℂ γ D ∧ MapsTo γ D M
def finrankLeMinpoly {ι : Type} [Fintype ι] (γ : (κ → ℂ) → ι → ℂ) (z : κ → ℂ) : ℕ := Module.finrank ℂ (LinearMap.range (fderiv ℂ γ z).toLinearMap)
end uniformMordellCountSharpEqRoot
def ForAllDataInProof (P : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Prop) : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ], P κ

def ForAllDataMatrixCondition : Prop := ForAllDataInProof fun κ _ _ => ∀ H : κ → Matrix κ κ ℂ, (∀ σ : Equiv.Perm κ, normLeBoundedContinuousFunction (H ∘ σ) = normLeBoundedContinuousFunction H) ∧ ((∀ i, (H i).PosSemidef) → 0 ≤ normLeBoundedContinuousFunction H) ∧
  (∀ A : Matrix κ κ ℂ, normLeBoundedContinuousFunction (fun i => A * H i * A.conjTranspose) = ‖A.det‖ ^ 2 * normLeBoundedContinuousFunction H) ∧
  (∀ i A (c : ℝ), normLeBoundedContinuousFunction (update H i (H i + (c : ℂ) • A)) = normLeBoundedContinuousFunction H + c * normLeBoundedContinuousFunction (update H i A)) ∧
  ∀ (s : Finset κ) (W : Submodule ℂ (κ → ℂ)), (∀ i, (H i).PosSemidef) → (∀ i ∈ s, ∀ v ∈ W, Matrix.vecMul v (H i) = 0) →
    (Fintype.card κ < Module.finrank ℂ W + s.card → normLeBoundedContinuousFunction H = 0) ∧ ((∀ i ∉ s, (H i).PosDef) → (∀ i ∈ s, ∀ v, Matrix.vecMul v (H i) = 0 → v ∈ W) →
      Module.finrank ℂ W + s.card ≤ Fintype.card κ → 0 < normLeBoundedContinuousFunction H)
def ForAllDataIsOpenCondition : Prop := ForAllDataInProof fun κ _ _ => ForAllDataInProof fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ u, IsOpen U → IsOpenAnalyticOnNhdCondition D γ U →
  (ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (u ∘ γ) D ∧ ∀ z ∈ D, ∀ A : Matrix κ ι ℂ, (∀ a i, A a i = fderiv ℂ γ z (Pi.single a 1) i) →
    subMembership (u ∘ γ) z = A * subMembership u (γ z) * A.conjTranspose) ∧ (arithmeticActionSubring U u → arithmeticActionSubring D (u ∘ γ)) ∧ (TopologicalSpaceContinuousCondition_2 U u → TopologicalSpaceContinuousCondition_2 D (u ∘ γ))
def ForAllDataSubMembershipCondition : Prop := ForAllDataInProof fun κ _ _ => (∀ z : κ → ℂ, subMembership sNeMass z = 1 ∧ (subMembership finiteDimensionalAdjoin z).PosDef) ∧ arithmeticActionSubring {z : κ → ℂ | z ≠ 0} isHomogeneousMemAlgebraMap ∧ arithmeticActionSubring (univ : Set (κ → ℂ)) (sNeMass - finiteDimensionalAdjoin) ∧
  (∀ z : κ → ℂ, z ≠ 0 → ∀ v, Matrix.vecMul v (subMembership isHomogeneousMemAlgebraMap z) = 0 ↔ v ∈ ℂ ∙ z) ∧ ∀ U : Set (κ → ℂ), IsOpen U →
  (∀ p : (κ → ℂ) → ℂ, AnalyticOnNhd ℂ p U → polynomialMvPolynomial_31 U (fun z => (p z).re) ∧ ((∀ z ∈ U, p z ≠ 0) → polynomialMvPolynomial_31 U fun z => Real.log ‖p z‖)) ∧
  ∀ u v, arithmeticActionSubring U u → arithmeticActionSubring U v → (∀ c ≥ (0 : ℝ), arithmeticActionSubring U (u + c • v)) ∧ ∀ ε > (0 : ℝ), arithmeticActionSubring U fun z => ε * Real.log (Real.exp (u z / ε) + Real.exp (v z / ε))
def SubalgebraIsTranscendenceBasis : Prop := ForAllDataInProof fun κ _ _ => ∀ (A : Type) [CommRing A] [Algebra ℂ A] (D : κ ⊕ κ → Derivation ℂ A A) (J : Ideal A) (φ : A →+ ℂ),
  (∀ c c' x, D c (D c' x) = D c' (D c x)) → (∀ c, ∀ x ∈ J, D c x ∈ J ∧ φ (D c x) = 0) →
    let valuationBound := fun u : κ → A => ∑ σ : Equiv.Perm κ, ∑ τ : Equiv.Perm κ, ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤˣ) : ℤ) * ∏ j, D (.inl (σ j)) (D (.inr (τ j)) (u j))
    ∀ a ∈ J, ∀ u i, φ (a * valuationBound u) = φ (u i * valuationBound (update u i a))
def ForAllDataIsOpenCondition_2 : Prop := ForAllDataInProof fun κ _ _ => ∀ (U : Set (κ → ℂ)) a (u : κ → (κ → ℂ) → ℝ) i, IsOpen U → IsCompactContDiffCondition U a → ContDiff ℝ ∞ a →
  (∀ j, ContDiffOn ℝ ∞ (u j) U) → ∫ z, a z * charpolyIdentity u z = ∫ z, u i z * charpolyIdentity (update u i a) z
def ForAllDataIsOpenCondition_3 : Prop := ForAllDataInProof fun κ _ _ => ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧ K ⊆ interior K' ∧
  ∀ (u : κ → (κ → ℂ) → ℝ) (M : κ → ℝ), (∀ i, arithmeticActionSubring (interior K') (u i) ∧ ∀ z ∈ interior K', |u i z| ≤ M i) → ∫ z in K, charpolyIdentity u z ≤ C * ∏ i, M i
def ContainsSpecialLinearCondition : Prop := ForAllDataInProof fun κ _ _ => ∀ (U : Set (κ → ℂ)) χ, IsOpen U → IsCompactContDiffCondition U χ → ContDiff ℝ ∞ χ → ∃ (K' : Set (κ → ℂ)) (C : ℝ), IsCompact K' ∧ K' ⊆ U ∧
  tsupport χ ⊆ interior K' ∧ ∀ (u u' : κ → (κ → ℂ) → ℝ) (M δ : ℝ), 0 ≤ M → 0 ≤ δ → (∀ i, arithmeticActionSubring (interior K') (u i) ∧ arithmeticActionSubring (interior K') (u' i) ∧
    ∀ z ∈ interior K', |u i z| ≤ M ∧ |u' i z| ≤ M ∧ (¬ (χ =ᶠ[𝓝 z] fun _ => χ z) → |u i z - u' i z| ≤ δ)) →
      |(∫ z, χ z * charpolyIdentity u z) - ∫ z, χ z * charpolyIdentity u' z| ≤ C * δ * (1 + M) ^ Fintype.card κ
def BijectiveFderivCondition : Prop := ForAllDataInProof fun κ _ _ => ∀ U : Set (κ → ℂ), IsOpen U → (∀ m m', ToMultisetCondition U m → ToMultisetCondition U m' →
    (∀ χ, IsCompactContDiffCondition U χ → ContDiff ℝ ∞ χ → 0 ≤ χ → ∫ z, χ z ∂m ≤ ∫ z, χ z ∂m') → m ≤ m') ∧
  ∀ m : ℕ → Measure (κ → ℂ), (∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ l in atTop, m l K ≤ C) →
    ((∀ χ, IsCompactContDiffCondition U χ → ContDiff ℝ ∞ χ → CauchySeq fun l => ∫ z, χ z ∂m l) → ∃ m', ToMultisetCondition U m' ∧ TendstoAtTopCondition_3 U atTop m m') ∧
    ∀ m', ToMultisetCondition U m' → TendstoAtTopCondition_3 U atTop m m' → (∀ O ⊆ U, IsOpen O → m' O ≤ liminf (m · O) atTop) ∧ ∀ K ⊆ U, IsCompact K → limsup (m · K) atTop ≤ m' K
def MA : Prop := ForAllDataInProof fun κ _ _ => ∀ (U : Set (κ → ℂ)) u, SubringLamCondition U u → TendstoCharpolyIdentityCondition U u (measureInProof_2 U u) ∧ (∀ m, TendstoCharpolyIdentityCondition U u m → m = measureInProof_2 U u) ∧
  (∀ V u', IsOpen V → V ⊆ U → (∀ i, polynomialMvPolynomial_31 V (u' i - u i)) → SubringLamCondition V u' ∧ measureInProof_2 V u' = (measureInProof_2 U u).restrict V) ∧
  (∀ σ : Equiv.Perm κ, measureInProof_2 U (u ∘ σ) = measureInProof_2 U u) ∧ ((∀ i, arithmeticActionSubring U (u i)) → measureInProof_2 U u = (volume.restrict U).withDensity fun z => .ofReal (charpolyIdentity u z)) ∧
  ∀ i v (c c' : ℝ≥0), TopologicalSpaceContinuousCondition_2 U v → measureInProof_2 U (update u i ((c : ℝ) • u i + (c' : ℝ) • v)) = c • measureInProof_2 U u + c' • measureInProof_2 U (update u i v)
def ForAllDataIsCompactCondition : Prop := ForAllDataInProof fun κ _ _ => (∀ (U : ℕ → Set (κ → ℂ)) (u : ℕ → κ → (κ → ℂ) → ℝ) U' u', (∀ l, SubringLamCondition (U l) (u l)) → SubringLamCondition U' u' → (∀ K ⊆ U', IsCompact K → (∀ᶠ l in atTop, K ⊆ U l) ∧
    ∀ i, TendstoUniformlyOn (u · i) (u' i) atTop K) → TendstoAtTopCondition_3 U' atTop (fun l => measureInProof_2 (U l) (u l)) (measureInProof_2 U' u')) ∧
  ∀ U K : Set (κ → ℂ), IsOpen U → IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ u (M : κ → ℝ), SubringLamCondition U u → (∀ i, ∀ z ∈ U, |u i z| ≤ M i) → (measureInProof_2 U u).real K ≤ C * ∏ i, M i
def MatrixPullCondition : Prop := ForAllDataInProof fun κ _ _ => ForAllDataInProof fun ι _ _ => ∀ (D : Set (κ → ℂ)) (U : Set (ι → ℂ)) γ, IsOpen U → IsOpenAnalyticOnNhdCondition D γ U →
  (∀ (e : κ ≃ ι) u, SubringLamCondition U u → InjOn γ D → (∀ z ∈ D, Injective (fderiv ℂ γ z)) → ∀ A ⊆ D, MeasurableSet A → measureInProof_2 D (fun i => u (e i) ∘ γ) A = measureInProof_2 U u (γ '' A)) ∧
  ∀ (s : Finset κ) u, SubringLamCondition D u → (∀ z ∈ D, finrankLeMinpoly γ z < s.card) → (∀ i ∈ s, ∃ v, TopologicalSpaceContinuousCondition_2 U v ∧ u i = v ∘ γ) → measureInProof_2 D u = 0
def CharZeroMvPolynomialCondition_43 : Prop := ForAllDataInProof fun κ _ _ => ∀ (U : Set (κ → ℂ)) u (p : (κ → ℂ) → ℂ), SubringLamCondition U u → AnalyticOnNhd ℂ p U → (∀ z ∈ U, ∃ᶠ y in 𝓝 z, p y ≠ 0) →
  measureInProof_2 U u {z | p z = 0} = 0
def ForAllDataMatrixCondition_4 : Prop := ForAllDataInProof fun κ _ _ => ForAllDataInProof fun ι _ _ => ∀ (H : κ → Matrix κ κ ℂ) (G : ι → Matrix (κ ⊕ ι) (κ ⊕ ι) ℂ), (∀ a, (H a).IsHermitian) →
  normLeBoundedContinuousFunction (Sum.elim (fun a => Matrix.fromBlocks (H a) 0 0 0) G) = normLeBoundedContinuousFunction H * normLeBoundedContinuousFunction fun i => (G i).toBlocks₂₂
def SubringExtCondition : Prop := ForAllDataInProof fun κ _ _ => ForAllDataInProof fun ι _ _ => ∀ (U : Set (κ → ℂ)) (D : Set (κ ⊕ ι → ℂ)) v (u : ι → (κ ⊕ ι → ℂ) → ℝ), SubringLamCondition U v → IsOpen D →
  MapsTo (· ∘ Sum.inl) D U → (∀ i, TopologicalSpaceContinuousCondition_2 D (u i)) → ∀ g : (κ ⊕ ι → ℂ) → ℝ≥0∞, Measurable g →
    ∫⁻ z, g z ∂measureInProof_2 D (Sum.elim (fun a z => v a (z ∘ Sum.inl)) u) =
      ∫⁻ y, ∫⁻ x, g (Sum.elim y x) ∂measureInProof_2 {x | Sum.elim y x ∈ D} (fun i x => u i (Sum.elim y x)) ∂measureInProof_2 U v
def SubringPullCondition_2 : Prop := ForAllDataInProof fun κ _ _ => (∃ c > (0 : ℝ), ∀ z : κ → ℂ, charpolyIdentity (fun _ => finiteDimensionalAdjoin) z = c / (1 + sNeMass z) ^ (Fintype.card κ + 1) ∧
    charpolyIdentity (fun i z => ‖z i‖ ^ 2) z = (2 / Real.pi) ^ Fintype.card κ) ∧
  IsProbabilityMeasure (measureInProof_2 (univ : Set (κ → ℂ)) fun _ => finiteDimensionalAdjoin) ∧ ∫⁻ z, .ofReal (∑ i, |Real.log ‖z i‖|) ∂measureInProof_2 (univ : Set (κ → ℂ)) (fun _ => finiteDimensionalAdjoin) ≠ ⊤
def ForAllDataMeasureCondition : Prop := ForAllDataInProof fun κ _ _ => ForAllDataInProof fun ι _ _ => ∀ c : (ι → ℕ) → ℝ≥0, ∀ φ : κ → ι, ∃ c' : ℝ≥0, ∀ (U : Set (κ → ℂ)) (v : ι → (κ → ℂ) → ℝ) (m : Measure (κ → ℂ)),
  IsOpen U → (∀ j, TopologicalSpaceContinuousCondition_2 U (v j)) → (∀ s : ι → ℕ, measureInProof_2 U (fun _ => ∑ j, ((s j + 1 : ℕ) : ℝ) • v j) = c s • m) → measureInProof_2 U (v ∘ φ) = c' • m

end ErgodicHeights.K

module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

def LinearOrderIdealCondition : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] [Algebra B T] [LinearOrder ι]
    (𝔞 : Ideal (MvPolynomial ι B)) (q m : ℕ),
    UniformCechExactness.CardFilterCardCondition (UniformCechExactness.endMvPolynomial 𝔞 (Unit →₀ T)) (UniformCechExactness.submoduleMvPolynomial_3 𝔞 (Unit →₀ T)) q m →
      LinearMapMulLeftCondition (𝔞.map (MvPolynomial.map (algebraMap B T))) q m

def InjectiveFlatCondition : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] (y : ι → K) (j : T →ₐ[B] L), Function.Injective j →
    (∀ c, Module.Flat B (chartImpl B y c)) → ChartMembershipChartCondition B L y → ChartMembershipChartCondition B T y

def ArithmeticAbelianHeightsCondition_399 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K),
    (∀ a, y a ≠ 0) → ChartMembershipChartCondition B T y → InjectiveTensorProductCondition B T y

def ChartAlgebraMapCondition : Prop :=
  ∀ (B K ι T A : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing A] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι) (x : T →+* A) (e : chartImpl B y o →+* A),
    InjectiveTensorProductCondition B T y → (∀ b, e (algebraMap B _ b) = x (algebraMap B T b)) →
      ∃ e' : subalgebraInProof_24 T (unitsTensorProduct B T hy o) o →+* A, ∀ w, e' (algebraMap T _ w) = x w

def RingHomKerCondition_4 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (c : ι), (∀ a, y a ≠ 0) → MvPolynomialAevalCondition_11 B y →
    RingHom.ker (aeval (R := T) fun a =>
      (1 : T) ⊗ₜ[B] (⟨_, chartMembership y a c⟩ : chartImpl B y c)) =
        idealMvPolynomial_18 B T y ⊔ Ideal.span {X c - 1}

def SystemLeadCondition : Prop :=
  ∀ (T ι : Type) [CommRing T] (𝔟 : Ideal (MvPolynomial ι T)) (c : ι) (d : ℕ)
    (G : MvPolynomial ι T), (∀ H ∈ 𝔟, ∀ m, homogeneousComponent m H ∈ 𝔟) → G.IsHomogeneous d →
    G ∈ 𝔟 ⊔ Ideal.span {X c - 1} → ∃ N : ℕ, X c ^ N * G ∈ 𝔟

def IdealMvPolynomialCondition_75 : Prop :=
  ∀ (B T ι : Type) [CommRing B] [CommRing T] (φ : B →+* T) (𝔞 : Ideal (MvPolynomial ι B)),
    (∀ H ∈ 𝔞, ∀ m, homogeneousComponent m H ∈ 𝔞) →
      ∀ H ∈ 𝔞.map (MvPolynomial.map φ), ∀ m, homogeneousComponent m H ∈ 𝔞.map (MvPolynomial.map φ)

def ArithmeticAbelianHeightsCondition_424 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι), MvPolynomialAevalCondition_11 B y → InjectiveTensorProductCondition B T y →
      IdealMvPolynomialAevalEqZeroLinear (idealMvPolynomial_18 B T y) (unitsTensorProduct B T hy o)

def ArithmeticAbelianHeightsCondition_336 : Prop :=
  RingHomKerCondition_4 → SystemLeadCondition → IdealMvPolynomialCondition_75 → ArithmeticAbelianHeightsCondition_424

def MvPolynomialIsHomogeneousCondition_78 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ), MvPolynomialAevalCondition_11 B y →
    (∀ G : MvPolynomial ι T, G.IsHomogeneous m →
      aeval (fun a => (unitsTensorProduct B T hy o a : T ⊗[B] submoduleLeSum B y)) G = 0 →
        G ∈ idealMvPolynomial_18 B T y) →
      Function.Injective ((iteratedPreimage_2 B y o m).baseChange T)

def LinearMapRangeCondition_4 : Prop :=
  ∀ (B K ι T : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T] (y : ι → K)
    (hy : ∀ a, y a ≠ 0) (o : ι) (m : ℕ) (z : T ⊗[B] submoduleLeSum B y),
    (z ∈ LinearMap.range ((iteratedPreimage_2 B y o m).baseChange T) ↔ ∃ G : MvPolynomial ι T,
      G.IsHomogeneous m ∧ aeval (fun a => (unitsTensorProduct B T hy o a : T ⊗[B] submoduleLeSum B y)) G = z) ∧
    (z ∈ LinearMap.range ((iteratedPreimage_2 B y o m).baseChange T) → ∀ c,
      (((unitsTensorProduct B T hy o c)⁻¹ : (T ⊗[B] submoduleLeSum B y)ˣ) : T ⊗[B] submoduleLeSum B y) ^ m * z ∈
        subalgebraInProof_24 T (unitsTensorProduct B T hy o) c)

def LinearOrderChartCondition : Prop :=
  ∀ (B K ι T L : Type) [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]
    [CommRing L] [Algebra B L] [Fintype ι] [LinearOrder ι] (y : ι → K) (hy : ∀ a, y a ≠ 0) (o : ι)
    (n : ℕ) (j : T →ₐ[B] L) (e : chartImpl B y o →+* L), Function.Injective j →
    (∀ b, e (algebraMap B _ b) = algebraMap B L b) → MvPolynomialAevalCondition_11 B y →
    (∀ c, Module.Flat B (chartImpl B y c)) → ChartMembershipChartCondition B L y →
    (∀ q m, n ≤ m → LinearMapMulLeftCondition (idealMvPolynomial_18 B T y) q m) → IsSmoothIsSaturatedCondition B T hy o n

theorem arithmeticAbelianHeights_150 (h₁ : InjectiveFlatCondition) (h₂ : ArithmeticAbelianHeightsCondition_399) (h₃ : ChartAlgebraMapCondition)
    (h₄ : ArithmeticAbelianHeightsCondition_424) (h₅ : MvPolynomialIsHomogeneousCondition_78) (h₆ : LinearMapRangeCondition_4) (h₇ : LinearOrderIdealCondition_3)
    (h₈ : LinearOrderIdealCondition_7) : LinearOrderChartCondition := by
  intro B K ι T L _ _ _ _ _ _ _ _ _ y hy o n j e hj he hg hf hr hvImpl
  have : Nonempty ι := ⟨o⟩
  have hc := h₂ B K ι T y hy (h₁ B K ι T L y j hj hf hr)
  have hx := h₄ B K ι T y hy o hg hc
  refine ⟨fun a b hab => ?_, hc, hx, hvImpl, fun m hm =>
    ⟨h₅ B K ι T y hy o m hg (h₈ _ _ _ _ _ m hx (hvImpl 0 m hm)), fun z =>
      ⟨fun hz => (h₆ B K ι T y hy o m z).1.2 (h₇ _ _ _ _ _ m hx (hvImpl 1 m hm) z hz),
        (h₆ B K ι T y hy o m z).2⟩⟩⟩
  obtain ⟨e', heImpl⟩ := h₃ B K ι T L y hy o j e hc fun b => by simp [he]
  refine hj ((heImpl a).symm.trans (Eq.trans ?_ (heImpl b)))
  exact congrArg e' (Subtype.ext hab)

end Arithmetic.AbelianHeights.MinorPatches

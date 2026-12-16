import P.ArithmeticMiyaokaYau.ResidueFieldModels.SmoothCurveHeightOneSpectrum
import P.ArithmeticMiyaokaYau.ResidueFieldModels.TowerConstants

noncomputable section

namespace Arithmetic.Parshin.DerivationIntermediateFieldCondition

open Module FunctionFieldCurves DynamicalSetting SmoothCurve Scheme IsLocalRing

set_option linter.unusedVariables false

def NumberFieldFinrankCondition_5 {B E : Type} [CommRing B] [Field E] (c : Set B) (δ : B → B) (Q : ValuationSubring E) : Prop :=
  ∀ (P : B →+* Q) (R : E) (ρ : B → Q), (∃ b, P (δ b) ≠ 0) → (∀ b, (ρ b : E) = R * P (δ b)) →
    (∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ a b, D (a * b) = P a • D b + P b • D a) →
      (∀ a ∈ c, D a = 0) → ∀ b b', ρ b • D b' = ρ b' • D b) → R ∈ Q

def DepSubalgebraEndDegreeDepData : Prop := ∀ (A B E : Type) [CommRing A] [CommRing B] [Field E] [Algebra A B] (δ : Derivation A B B)
  (Q : ValuationSubring E), IsDualising δ → IsNodal δ → NumberFieldFinrankCondition_5 (.range (algebraMap A B)) δ Q

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K)

def SupportedCondition (A B : Set K) : Prop := ∀ W : ValuationSubring K, A ⊆ W → B ⊆ W → ∀ a ∈ A, ∃ s ∈ B, s ∉ W.nonunits ∧ s * a ∈ B

variable {n : ℕ} (B : Fin n → Subalgebra O K) (θ : Fin n → K) (δ : ∀ i, B i → B i)

structure MatrixCondition_4 : Prop where
  patch : ∀ i, IsHomogeneousPtsSubringGenData O d (B i) (θ i)
  cover : ∀ W : ValuationSubring K, Scheme.HermiteCondition O W → ∃ i, (B i : Set K) ⊆ W
  aevalEqPolynomial : ∀ i b, (δ i b : K) = d b / θ i
  bound : ∀ i (Q : ValuationSubring AlgebraicClosureCarrier), NumberFieldFinrankCondition_5 (.range (algebraMap O (B i))) (δ i) Q
  gen : ∀ i (W : ValuationSubring K), SmoothCurve.Over F W → (B i : Set K) ⊆ W → ∃ b ∈ B i, d b / θ i ∉ W.nonunits
  relBound_6 : ∀ i j, SupportedCondition (B i : Set K) (B j) ∧
    ∀ W : ValuationSubring K, (B i : Set K) ⊆ W → (B j : Set K) ⊆ W → θ i / θ j ∈ W
  reduceInProof : ∀ W : ValuationSubring K, Scheme.HermiteCondition O W → ∃ (w : ℕ) (s : K) (A : Subring K),
    (∀ i, s / θ i ^ w ∈ B i ∧ SupportedCondition (B i) (A : Set K)) ∧
    (A : Set K) ⊆ W ∧ ∀ (V : ValuationSubring K) i, (B i : Set K) ⊆ V → ((A : Set K) ⊆ V ↔ s / θ i ^ w ∉ V.nonunits)

end

def ValuationSubringAlgebraMapCondition_11 (p : ∀ {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F AlgebraicClosureCarrier] [Algebra K₀ K]
    [Algebra AlgebraicClosureCarrier K] (_ : Frame AlgebraicClosureCarrier K) (_ : Derivation F K₀ K₀) (O : ValuationSubring F) (Q : ValuationSubring AlgebraicClosureCarrier),
    (O →+* Q) → Prop) : Prop := FrameDerivationCondition_4 fun {F _ _} _ _ _ _ _ _ _ _ X d => ∀ (O : ValuationSubring F)
  (Q : ValuationSubring AlgebraicClosureCarrier) (ι : O →+* Q), O ≠ ⊤ → (∀ a, algebraMap F AlgebraicClosureCarrier a ∈ Q ↔ a ∈ O) →
    (∀ a, (ι a : AlgebraicClosureCarrier) = algebraMap F AlgebraicClosureCarrier a) → p X d O Q ι

def submoduleInProof_80 : Prop := ValuationSubringAlgebraMapCondition_11 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, IsHomogeneousPtsSubringGenData O d B θ →
  ∀ e : B →+* ResidueField Q, (∀ a, e (algebraMap O B a) = residue Q (ι a)) → ∃ (P : PlaceImpl AlgebraicClosureCarrier K) (π : B →+* Q),
    ∀ b : B, P.oneLeFinrank 0 (algebraMap K₀ K b) ∧ P.val (algebraMap K₀ K b) = π b ∧ residue Q (π b) = e b

def ring {K₀ : Type} (K : Type) [Field K₀] [Field K] [Algebra K₀ K] [Algebra AlgebraicClosureCarrier K] (B : Set K₀)
    (Q : ValuationSubring AlgebraicClosureCarrier) : Subring K := .closure (algebraMap K₀ K '' B ∪ algebraMap AlgebraicClosureCarrier K '' Q)

def UltrafilterTendstoAtTopRepData : Prop := ValuationSubringAlgebraMapCondition_11 fun {_ K₀ K} _ _ _ _ _ _ _ _ d O Q ι => ∀ B θ, IsHomogeneousPtsSubringGenData O d B θ →
  ((∃ W : ValuationSubring K₀, Scheme.HermiteCondition O W ∧ (B : Set K₀) ⊆ W) → ∀ h : K, h ≠ 0 →
    (∀ P : PlaceImpl AlgebraicClosureCarrier K, (∀ b ∈ B, P.oneLeFinrank 0 (algebraMap K₀ K b)) → P.oneLeFinrank 0 h) → ∃ (κ : AlgebraicClosureCarrier)
      (_ : κ • h ∈ ring K (B : Set K₀) Q), (∃ e : ring K (B : Set K₀) Q →+* ResidueField Q,
        (∀ (a : Q) ha, e ⟨algebraMap AlgebraicClosureCarrier K a, ha⟩ = residue Q a) ∧ e ⟨κ • h, ‹_›⟩ ≠ 0) ∧
      ∃ W : ValuationSubring K, (∀ a, algebraMap AlgebraicClosureCarrier K a ∈ W ↔ a ∈ Q) ∧ (∀ b ∈ B, algebraMap K₀ K b ∈ W) ∧
        κ • h ∉ W.nonunits ∧ ∃ b ∈ B, ∀ a ∈ Q, algebraMap K₀ K b - algebraMap AlgebraicClosureCarrier K a ∉ W.nonunits) ∧
  ∀ (M : Type) [AddCommGroup M] [Module Q M] (D : B →+ M), (∀ (a : O) b, D (a • b) = ι a • D b) →
    ∀ (r : ℕ) (a : Fin r → Q) (b : Fin r → B), ∑ l, (a l : AlgebraicClosureCarrier) • algebraMap K₀ K (b l) = 0 → ∑ l, a l • D (b l) = 0

def Core : Prop := ValuationSubringAlgebraMapCondition_11 fun {_ K₀ K} _ _ _ _ _ _ _ X d O Q ι => ∀ (n : ℕ) (B : Fin n → Subalgebra O K₀) θ δ,
  MatrixCondition_4 O d B θ δ →
  ∀ (N : ℕ) (G : Fin N → K₀) (g : ∀ i, Fin N → B i), BijectiveOfRealCondition O d B θ 2 G → (∀ i j, (g i j : K₀) = G j / θ i ^ 2) →
  ∀ (r : ℕ) (i : Fin r → Fin n) (e : ∀ l, B (i l) →+* ResidueField Q),
    (∀ l, (∀ a, e l (algebraMap O _ a) = residue Q (ι a)) ∧ ∀ b, e l (δ _ b) = 0) →
    (∀ l l', (∀ b : B (i l), ∃ s a : B (i l'), e l' s ≠ 0 ∧ (s : K₀) * b = a ∧ e l' s * e l b = e l' a) → l = l') →
      LinearIndependent (ResidueField Q) fun l j => e l (g (i l) j)

def SchemeSettingIsCMConditionCondition : Prop := DepSubalgebraEndDegreeDepData
def SubmoduleCoreCondition_3 : Prop := CMFieldPropertiesCentreSmoothCurve → CardInjectiveSupportMonomialPrimes → submoduleInProof_80
def SubmoduleCoreCondition : Prop := CMFieldPropertiesCentreSmoothCurve → CardInjectiveSupportMonomialPrimes → UltrafilterTendstoAtTopRepData
def PositivityCountCondition : Prop := CMFieldPropertiesCentreSmoothCurve → CardInjectiveSupportMonomialPrimes → submoduleInProof_80 → UltrafilterTendstoAtTopRepData → Core

end Arithmetic.Parshin.DerivationIntermediateFieldCondition

import P.AbcPolynomialMethod.TangentProximityBounds.MonotoneConditionCondition
import P.AbcPolynomialMethod.WittRootLifting.ArithmeticEffectiveFormCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module
  Arithmetic.V.EffectiveForm MvPolynomialPolynomialMonicRootData
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

section Rational
open MvPolynomial

def mvPolynomialIteratedPreimage {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ S : Type} [CommRing S] [Algebra (PrimeFieldClosure p) S]
    (β : WittVector p S)
    (R : idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n) (z : Pt p ζ S) : S := β.coeff 0 ^ p ^ (n - 1) * ev (PrimeFieldClosure p) _ z R

def SubfieldMvPolynomialCondition {γ σ ν ζ φ : Type} (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k e
    : ℕ)
    (c : γ → WittVector p (PrimeFieldClosure p)) : Prop :=
  ∃ (m : ℕ) (A : Fin m → idealMvPowerSeries (PrimeFieldClosure p) fun _ : σ => n) (R : Fin m → φ → idealMvPowerSeries (PrimeFieldClosure p) fun _ : ζ => n)
    (h : MvPolynomial σ (PrimeFieldClosure p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧
        (∀ i, A i ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDep p _ _ 1 k) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S)
        (Θ : WittVector p S)
      (β : φ → WittVector p S) (Z : φ → Pt p ζ S),
          let c' := fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)
      (mvPolynomialInProof_13 c' x 𝒜.D).coeff 0 ≠ 0 → evalMvPolynomial c' x Θ 𝒜.W = 0 →
      (∀ f i, mvPolynomialInProof_13 c' x 𝒜.D * Z f i = evalMvPolynomial c' x Θ (𝒜.z f i)) →
      (∀ f, mvPolynomialInProof_13 c' x 𝒜.D * β f = evalMvPolynomial c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = mvPolynomialIteratedPreimage (β f) (R i f) (Z f)) ∧
        ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (grpOver p (fun _ : σ => n) _ h) =
          ∑ i, ev (PrimeFieldClosure p) _ (fun l => x (.inl l)) (A i) * q i

def IdealMvPolynomialCondition_23 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
      (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g Q : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n →
        n + card σ + d ≤ a →
    𝒜.IsIntegralAlgebraMapCondition I → (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AevalCondition_3 I c → SubfieldMvPolynomialCondition 𝒜 p n
        k e c) →
    k + e + card γ + card ν + card ζ + card φ ≤ g → EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g 𝒜 → 1 ≤
        g * δ → C ≤ g → 1 ≤
      (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧ EffectiveFormSteps.NumberFieldInfinitePlaceCondition_3 𝒜 I d e δ C r ρ

def CardCondition_18 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s y k : ℕ),
  d + card ι + card κ + n + s ≤ y → y ≤ k → 0 < n →
      NumberFieldFinrankCondition_11 d ι κ n s k ((k + 2) ^ G y) ((k + 2) ^ G y)

def CardNumberFieldCondition_2 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ (k + 2) ^ G (d + card ι + card κ + n + s) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (Arithmetic.intLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
        M ≠ 0 → Arithmetic.intLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧ (∀ x, ∏ i, σ i x =
          ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def DenMvPolynomialCondition : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d b a' κ E g Q : ℕ)
  (r : ℝ), card σ + d ≤ a → 0 < n → n + k + d + b + a' + κ + E + card γ + card α + card β + card σ ≤
      g → Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤
        b * Arithmetic.intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      SharpInequalityReduction.aevalIdentityInl_4 p _ n (β := β) (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) den) ≠ 0 →
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.SubmoduleDenCondition p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) den)
      (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) (num l)) e u τ γ' b a' κ E k) →
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.MvPolynomialIsHomogeneousCondition_24 κ (r * J) fun i => z (.inl (e i))

def DenMvPolynomialCondition_2 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g Q : ℕ) (r : ℝ),
  card σ + d ≤ a → 0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
      Bounded g den →
  (∀ l, Bounded g (num l)) → 1 ≤ (Q + 1) * r → ∃ ρ : ℝ, 1 ≤ (Q + 2) ^ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.NumberFieldDenMvPolynomialCofData den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤
        Arithmetic.intLogHeight (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p),
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.SizedFibreCondition p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) den)
          (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    AbcToolkit.AlgOfSizeQuotOfSizeCondition.MvPolynomialIsHomogeneousCondition_24 κ (r * J) fun i => z (.inl (e i))

def DenCofCondition_2 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    [Nonempty φ]
  (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
      AbcToolkit.AlgOfSizeQuotOfSizeCondition.XIdentityGetCondition 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → EffectiveFormSteps.ArithmeticEffectiveFormCondition_5 g 𝒜 →
      Bounded g den →
      Bounded g cof →
  (∀ l, Bounded g (num l)) → ∀ (p : ℕ) [Fact p.Prime]
      (c' : Option γ → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), (∀ g, c' (some g) = c' none * c g) →
        SubfieldMvPolynomialCondition 𝒜 p n k e c →
    ∀ (τ : AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier (σ ⊕ ν) φ ⊕ AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_7 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s
        →
      (∀ f, τ (.inl (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f true)) ≤ s ∧ τ (.inl (.inr (.inl (f, 2))))
          ≤ s' ∧ ∀ i,
          τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, AbcToolkit.AlgOfSizeQuotOfSizeCondition.SizedFibreCondition p _ n (AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' den)
        (fun l => AbcToolkit.AlgOfSizeQuotOfSizeCondition.specialize c' (num l)) AbcToolkit.AlgOfSizeQuotOfSizeCondition.ArithmeticFixedDegreeCarrier.isOfFinOrderEqValuationIdentity
        (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def PrimeCharPCondition_28 : Prop := ∀ s n k : ℕ, s + n ≤ a → 0 < n → ∃ e ≤ G k,
  ∀ (p : ℕ) [Fact p.Prime], e < p → ∀ (K : Type) [Field K] [CharP K p] [Infinite K]
    (Q : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Fin s)), Q ≠ 0 → Q ∈ submoduleDep p _ K 1 k → ∃ (m : ℕ) (J : Fin m → ProjectiveVarietiesCondition
        fun _ : Fin s =>
      n) (A : Fin m → SharpInequalityReduction.ExplicitBoundsCarrier_2 K n (Fin s)) (h : MvPolynomial (Fin s) K), h ≠ 0 ∧
          h.totalDegree ≤ e ∧
      grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧ ∀ i, asIdealEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧
              A i ∈ submoduleDep p _ K 1 e

end Rational

section Covers
open Polynomial

def PrimeCharPCondition_68 : Prop := ∀ N c n : ℕ, n ≤ a → ∃ c' ≤ G (N + c),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p]
  (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
  (θ : WittVector p S)
  (u : S), g.natDegree ≤ N → (∀ k, elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (g.coeff k)) → g.eval θ = 0 →
    u * ((derivative g).eval θ).coeff 0 = 1 →
        elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
    elimIdentity_128.CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p u) → elimIdentity_128.CoeffSubmoduleCondition_2 p K n x
        c' θ

def PrimeCharPCondition_147 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤
  G (N + M + k) ∧ 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω)
      (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (b : ζ → Fin (M + 1) → η) (R : idealMvPowerSeries K fun _ : ζ => n),
    (∀ i, (elimIdentity_128.derivativeEval ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j =
        x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (b w j) * ε i ^ (M - j)) → R ∈ submoduleDep p _ K 1 k →
    ∑ i, (elimIdentity_128.derivativeEval ε i ^ E).coeff 0 ^ p ^ (n - 1) * ev K _ (Z i) R ∈
        elimIdentity_128.submoduleInProof_17 p K n x k'

def IdealMvPolynomialCondition_31 : Prop := ∀ N M n k : ℕ, n ≤ a → 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + k) ∧
  0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) [Fintype φ] [Nonempty φ] (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
        (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.IsIntegralAlgebraMapCondition I →
            elimIdentity_128.MvPolynomialAevalCondition_6 E τ →
    elimIdentity_128.MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (PrimeFieldClosure p)) (e :
        ℕ), AevalCondition_3 I c →
      SubfieldMvPolynomialCondition 𝒜 p n k e c → SubfieldMvPolynomialCondition ℬ p n k' e c
end Covers

def IntermediateFieldSubmoduleMatrixData (P : (ℕ → ℕ) → Prop) : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → P G'

structure HeightResidueShortCoversData : Prop where
  height : IntermediateFieldSubmoduleMatrixData Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition
  formallySmoothIsLocalRing : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.MvPolynomialBoundedDegreeCondition_2
  residue : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.NumberFieldFinrankCondition_36
  short : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.CardNumberFieldCondition_8
  algebra : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.PrimeDenCondition
  numBoundInProof : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.PrimeCharPCondition_23
  merge : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.CardNumberFieldCondition
  matrixCard : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.NatDegreeCardCondition
  weights : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.MvPolynomialBoundedDegreeCondition_5
  base : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.MvPolynomialNatDegreeCondition
  wittVector_9 : IntermediateFieldSubmoduleMatrixData EffectiveFormSteps.ModelIdealCondition
  input : IntermediateFieldSubmoduleMatrixData DenCofCondition_2

def ExplicitInequalitiesEffectiveForm_2 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → CardCondition_18 G → CardNumberFieldCondition_2 G'
def ExplicitInequalitiesEffectiveForm_3 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → (∀ b Q, G (b + Q) ≤ (Q + 2) ^ G b) →
  CardNumberFieldCondition_2 G → EffectiveFormSteps.PrimeDenCondition G → EffectiveFormSteps.CardNumberFieldCondition_8 G →
      EffectiveFormSteps.MvPolynomialBoundedDegreeCondition_2 G →
      DenMvPolynomialCondition a G'
def EffectiveFormExplicitInequalities : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → EffectiveFormSteps.PrimeCharPCondition_23 G →
    EffectiveFormSteps.MvPolynomialBoundedDegreeCondition_2 G →
  DenMvPolynomialCondition a G → DenMvPolynomialCondition_2 a G'
def ExplicitInequalitiesEffectiveForm : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → DenMvPolynomialCondition_2 a G → EffectiveFormSteps.CardNumberFieldCondition G →
  EffectiveFormSteps.NatDegreeCardCondition G → DenCofCondition_2 G → EffectiveFormSteps.MvPolynomialBoundedDegreeCondition_2 G →
      Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G →
      IdealMvPolynomialCondition_23 a G' (· = 1)
def ArithmeticCondition_26 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PrimeCharPCondition_68 a G'
def ArithmeticCondition_31 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PrimeCharPCondition_68 a G → PrimeCharPCondition_147 a G'
def ArithmeticCondition_29 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PrimeCharPCondition_147 a G → IdealMvPolynomialCondition_31 a G'
def ExplicitInequalitiesEffectiveForm_4 : Prop := EffectiveFormSteps.IdealMvPolynomialCondition_9 → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' →
    EffectiveFormSteps.MvPolynomialBoundedDegreeCondition_5 G →
  EffectiveFormSteps.MvPolynomialNatDegreeCondition G → IdealMvPolynomialCondition_31 a G → IdealMvPolynomialCondition_23 a G (· = 1) →
      IdealMvPolynomialCondition_23 a G' fun _ => True
def ArithmeticCondition_16 : Prop := ∀ a i b Q, (arithmeticInProof a)^[i + 1] (b + Q) ≤ (Q + 2) ^ (arithmeticInProof a)^[i + 1] b

end ExplicitBounds.NumberFieldAbc.GrowthSteps

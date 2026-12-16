import P.AbcPolynomialMethod.WittRootLifting.ArithmeticEffectiveFormCondition2
import P.AbcPolynomialMethod.WittRootLifting.IsAlgClosedSubfieldCondition
import P.AbcPolynomialMethod.GrowthSteps.SizedFibreCondition

noncomputable section
namespace ExplicitBounds.EffectiveFormSteps

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials NumberField Module _root_.AbcStatement
open Fintype (card)
open elimIdentity_128 SharpInequalityReduction AbcToolkit WittVectorMonotoneTheory
variable (G : ℕ → ℕ)

section Covers
open Polynomial

def PrimeCharPCondition_120 : Prop :=
  ∀ N c n : ℕ, ∃ c' ≤ G (N + c + n),
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
      (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S)
      (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
      g.natDegree ≤ N → (∀ k, CoeffSubmoduleCondition_2 p K n x c (g.coeff k)) → g.eval θ = 0 →
      u * ((derivative g).eval θ).coeff 0 = 1 →
      CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) →
      CoeffSubmoduleCondition_2 p K n x c (WittVector.teichmuller p u) → CoeffSubmoduleCondition_2 p K n x c' θ

def PrimeCharPCondition_122 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : idealMvPowerSeries K fun _ : ζ => n)
      (y : Ω),
      (∀ i, (derivativeEval ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDep p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivativeEval ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleInProof_17 p K n x k'

def MvPolynomialBoundedDegreeCondition_5 : Prop :=
  ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, Arithmetic.V.EffectiveForm.Bounded (G (N + E)) τ ∧ MvPolynomialAevalCondition_6 E τ

def MvPolynomialNatDegreeCondition : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (M g : ℕ)
    (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), M + card ζ + card φ ≤ g →
    ArithmeticEffectiveFormCondition_5 g 𝒜 → Arithmetic.V.EffectiveForm.Bounded g τ →
    ∃ ℬ, ArithmeticEffectiveFormCondition_5 (G g) ℬ ∧ MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ

def IdealMvPolynomialCondition_40 : Prop :=
  ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, E + k' ≤ G (N + M + n + k) ∧ 0 < E ∧ k ≤ k' ∧
    ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ,
      𝒜.W.natDegree = N → (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) →
      𝒜.IsIntegralAlgebraMapCondition I → MvPolynomialAevalCondition_6 E τ → MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ →
      ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) f Q₀,
        AevalCondition_3 I c →
        IsAlgClosedSubfieldCondition 𝒜 p n k c f Q₀ →
          ∃ R' ∈ submoduleDep p _ (ResidueGeometry.PrimeFieldClosure p) 1 k', ℬ.NumberFieldFormConditionCondition p n c f Q₀ R'

def IdealMvPolynomialCondition_9 : Prop :=
  ∀ (γ σ ν ζ φ : Type) (𝒜 : MvPolynomialPolynomialMonicRootData γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (M E : ℕ) τ ℬ (d e : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.IsIntegralAlgebraMapCondition I → MvPolynomialAevalCondition_6 E τ →
        MvPolynomialNatDegreeValuesWittData 𝒜 M τ ℬ →
    NumberFieldInfinitePlaceCondition_3 ℬ I d e δ C r ρ → NumberFieldInfinitePlaceCondition_3 𝒜 I d e δ C r ρ

end Covers

open MvPolynomial

def ModelIdealCondition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalConditionIsUnitCondition_3 𝓜 I → AevalConditionIsUnitCondition_4 𝓜 I →
    CardArithmeticCondition g 𝓜 → ∃ N ≤ G g,
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ) (c : γ → WittVector p K),
      0 < n → AevalCondition_3 I c →
      ∃ ρ : Pt p Φ (idealMvPowerSeries (ExplicitBoundsCarrier_2 K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ submoduleDep p _ K 1 (N * asIdealEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
        (v : Pt p Φ A),
        IsUnitMvPolynomialCondition_2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjectiveVarietiesCondition fun _ : Fin s => n, t ≤ asIdealEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierInProof : WittVector p A) (v' : Pt p Φ A),
          IsUnitMvPolynomialCondition_2 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierInProof v' ∧
          ∀ f, CoeffCondition_7 n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def ModelIdealCondition_18 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalConditionIsUnitCondition_3 𝓜 I → AevalConditionIsUnitCondition_4 𝓜 I →
    CardArithmeticCondition g 𝓜 → ∀ n t : ℕ, 0 < n → ∃ D' ≤ G (g + n + t),
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)), AevalCondition_3 I c →
      ∀ (κ : icc_4 Φ B s) (l E k : ℕ) Q R, R ∈ submoduleDep p _ _ 1 k → κ.SubfieldWittVectorCondition 𝓜 l E p n c Q R →
      ∀ J, asIdealEqP p 1 J ≤ t →
        ∃ R', R' ∈ submoduleDep p _ _ 1 (k + D' : ℕ) ∧ κ.SubfieldWittVectorCondition 𝓜 l (E + D') p n c (D p _ J Q) R'

def PrimeCharPCondition_130 : Prop :=
  ∀ s n k : ℕ, 0 < n → ∃ e ≤ G (s + n + k), ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : ExplicitBoundsCarrier_2 K n (Fin s)), Q ≠ 0 →
    Q ∈ submoduleDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjectiveVarietiesCondition fun _ : Fin s => n) (A : Fin m → ExplicitBoundsCarrier_2 K n (Fin s))
      (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, asIdealEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ submoduleDep p _ K 1 e

def ModelIdealCondition_12 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ), AevalConditionIsUnitCondition_3 𝓜 I → AevalConditionIsUnitCondition_4 𝓜 I →
    CardArithmeticCondition g 𝓜 → ∀ n : ℕ, 0 < n →
    ∃ D' ≤ G (g + n), ∀ k a : ℕ, ∃ e ≤ G (g + n + k + a), ∀ (p : ℕ) [Fact p.Prime], e < p →
      ∀ c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p), AevalCondition_3 I c →
      ∀ Q₀ : ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n (Fin s), Q₀ ≠ 0 → Q₀ ∈ submoduleDep p _ _ 1 k →
      ∃ (m : ℕ) (Q A : Fin m → ExplicitBoundsCarrier_2 (ResidueGeometry.PrimeFieldClosure p) n (Fin s))
        (h : MvPolynomial (Fin s) (ResidueGeometry.PrimeFieldClosure p)),
        h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
        ∀ i, A i ∈ submoduleDep p _ _ 1 e ∧
          ∀ (κ : icc_4 Φ B s) (l E : ℕ) R₀, R₀ ∈ submoduleDep p _ _ 1 k → κ.SubfieldWittVectorCondition 𝓜 l E p n c Q₀ R₀ →
            ∃ R, R ∈ submoduleDep p _ _ 1 e ∧
              icc_4.SubfieldWittVectorCondition 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def ModelIdealCondition_16 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B)
      (g₀ : ℕ),
    CardArithmeticCondition g₀ 𝓜 → ∃ g ρ : ℕ, g + ρ ≤ G g₀ ∧
    ∀ I : Ideal (MvPolynomial γ ℤ), AevalConditionIsUnitCondition_3 𝓜 I →
    ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), AevalCondition_3 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : GenFrRootJacData_2 Λ 𝒜 s g ρ Φ B),
      RootGenCondition 𝓜 c M

def NatAbsCondition_5 (g : ℕ) {Φ B : Type} {s : ℕ} (κ : icc_4 Φ B s) : Prop :=
  (∀ i, (κ.e i).natAbs ≤ g) ∧ κ.ε + κ.N ≤ g

def ModelCardCondition_2 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B)
    (φ : Type) [Fintype φ] (κ : φ → icc_4 Φ B s) (l D g : ℕ), CardArithmeticCondition g 𝓜 →
    l + D + card φ ≤ g → (∀ f, NatAbsCondition_5 g (κ f)) →
    ∃ 𝒜 : MvPolynomialPolynomialMonicRootData γ (Fin s ⊕ Bool) (TowerConstantsImpl Φ s) φ, ArithmeticEffectiveFormCondition_5 (G g) 𝒜 ∧
      (∀ I, AevalConditionIsUnitCondition_3 𝓜 I → 𝒜.IsIntegralAlgebraMapCondition I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResidueGeometry.PrimeFieldClosure p)) (f : φ) Q R,
        (κ f).SubfieldWittVectorCondition 𝓜 l D p n c Q R → 𝒜.NumberFieldFormConditionCondition p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        mvPolynomialInProof_13 c t 𝓜.dl ≠ 0 → evalMvPolynomial c t ϑ 𝓜.W = 0 →
        (∀ f, mvPolynomialInProof_13 c t 𝓜.dl * v f = evalMvPolynomial c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        mvPolynomialInProof_13 c x 𝒜.D ≠ 0 ∧ evalMvPolynomial c x ϑ 𝒜.W = 0 ∧
          (∀ f i, evalMvPolynomial c x ϑ (𝒜.z f i) / mvPolynomialInProof_13 c x 𝒜.D =
              (κ f).towerImpl 𝓜 v u i) ∧
          ∀ f, evalMvPolynomial c x ϑ (𝒜.β f) / mvPolynomialInProof_13 c x 𝒜.D = (κ f).mvPolynomialInProof_4 𝓜 l D v u

def CardNcardCondition : Prop :=
  ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ), s + card Φ + card B ≤ g →
    {κ : icc_4 Φ B s | NatAbsCondition_5 g κ}.Finite ∧
      {κ : icc_4 Φ B s | NatAbsCondition_5 g κ}.ncard ≤ G g

def ModelIdealCondition_14 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B) (g : ℕ),
    0 < s → CardArithmeticCondition g 𝓜 →
    ∃ D c : ℕ, D + c ≤ G g ∧ ∀ l : ℕ, ∃ n W k : ℕ, n + W + k ≤ G (g + l) ∧ 0 < n ∧
      ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), AevalConditionIsUnitCondition_3 𝓜 I →
        PrimeWittVectorCondition_4 𝓜 I {κ | κ.NatAbsMinCondition l c W A} l D n k (max k A)

def ModelIdealCondition_13 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (n k g : ℕ) (C : ℝ), AevalConditionIsUnitCondition_3 𝓜 I →
    AevalConditionIsUnitCondition_4 𝓜 I → CardArithmeticCondition g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (icc_4 Φ B s)) (l D p₀ d g' : ℕ) (C' r : ℝ),
      g + l + D + p₀ + d ≤ g' → C' ≤ g' → 1 ≤ g' * r → (∀ κ ∈ 𝒞, NatAbsCondition_5 g' κ) →
      PrimeWittVectorCondition_4 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
        (a : InfinitePlace F → icc_4 Φ B s) (b : FinitePlace F → icc_4 Φ B s),
        1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCondition_3 I c → (∀ g, ht (c g) ≤ ρ * J) →
        ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
        mvPolynomialInProof_13 c t 𝓜.dl ≠ 0 → evalMvPolynomial c t ϑ 𝓜.W = 0 →
        (∀ f, mvPolynomialInProof_13 c t 𝓜.dl * v f = evalMvPolynomial c t ϑ (𝓜.el f)) →
        (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).towerImpl 𝓜 v u i) ≤ 1) →
        (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).towerImpl 𝓜 v u i) ≤ 1) →
        d * J ≤ ExplicitBounds.infinitePlaceMult_2
            (fun κ : icc_4 Φ B s => κ.mvPolynomialInProof_4 𝓜 l D v u) a b → ExplicitBounds.MvPolynomialTotalDegreeCondition_4 e (r * J) t

def ArithmeticEffectiveFormCondition_31 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' → PrimeCharPCondition_120 G'

def ArithmeticEffectiveFormCondition_29 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → PrimeCharPCondition_120 G → PrimeCharPCondition_122 G'

def ArithmeticEffectiveFormCondition_42 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' → MvPolynomialBoundedDegreeCondition_5 G'

def ArithmeticEffectiveFormCondition_53 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → MvPolynomialNatDegreeCondition G'

def ArithmeticEffectiveFormCondition_47 : Prop :=
  PrimeWittVectorCondition → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → PrimeCharPCondition_122 G → IdealMvPolynomialCondition_40 G'

def ArithmeticEffectiveFormCondition_56 : Prop :=
  IdealMvPolynomialCondition_9 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → MvPolynomialBoundedDegreeCondition_5 G → MvPolynomialNatDegreeCondition G →
    IdealMvPolynomialCondition_40 G → Arithmetic.V.EffectiveForm.ModelProximityRelations.IdealMvPolynomialCondition_22 G (· = 1) →
      Arithmetic.V.EffectiveForm.ModelProximityRelations.IdealMvPolynomialCondition_22 G' fun _ => True

def ArithmeticEffectiveFormCondition_23 : Prop :=
  PrimeMvPolynomialCondition_29 → PrimeCharPCondition_139 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelIdealCondition G'

def ArithmeticEffectiveFormCondition_40 : Prop :=
  PrimeCharPCondition_52 → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelIdealCondition G → ModelIdealCondition_18 G'

def ArithmeticEffectiveFormCondition_35 : Prop :=
  PrimeCharPCondition_52 → ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' → PrimeCharPCondition_130 G'

def ArithmeticEffectiveFormCondition_52 : Prop :=
  ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelIdealCondition_18 G → PrimeCharPCondition_130 G → ModelIdealCondition_12 G'

def ArithmeticEffectiveFormCondition_51 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelIdealCondition_16 G'

def ArithmeticEffectiveFormCondition_26 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelCardCondition_2 G'

def ArithmeticEffectiveFormCondition_27 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → CardNcardCondition G'

def PrimeSubfieldCondition_45 : Prop :=
  ModelIdealCondition_5 → (∀ (p : ℕ) [Fact p.Prime], WittVectorCardCondition p (ResidueGeometry.PrimeFieldClosure p)) →
    ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelIdealCondition_16 G → ModelIdealCondition_14 G'

def ArithmeticEffectiveFormCondition_41 : Prop :=
  ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelIdealCondition_12 G → ModelCardCondition_2 G → CardNcardCondition G →
    (Arithmetic.V.EffectiveForm.ModelProximityRelations.IdealMvPolynomialCondition_22 G fun _ => True) → ModelIdealCondition_13 G'

def ArithmeticEffectiveFormCondition_59 : Prop :=
  ModelNumberFieldCondition → ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → ModelIdealCondition_14 G → ModelIdealCondition_13 G →
      Arithmetic.V.EffectiveForm.ModelIdealCondition_2 G'

end ExplicitBounds.EffectiveFormSteps

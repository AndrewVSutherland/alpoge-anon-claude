import P.IntegralShimuraModels.IntegralExpansions.RIsIntegralElem

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
open scoped Classical

variable {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ)
abbrev valuationSubringArithmeticAction (T : subgroupInProof) := T.R ≃ₐ[AlgebraicNumbersImpl] T.R
abbrev matrixInProof_7 (T : subgroupInProof) := T.R →ₐ[AlgebraicNumbersImpl] matrixInProof_9 T ℂ
def subringInProof (A : Subgroup T.G) : Prop := A ∈ T.Op ∧ A ≤ m.Γ ∧ (A.subgroupOf m.Γ).Normal
abbrev cjImpl (g : T.G) (A : Subgroup T.G) : Subgroup T.G := A.comap (MulAut.conj g).toMonoidHom
structure endInProof (q : ℕ) (s : ℂˣ) (g : T.G) (Φ : valuationSubringArithmeticAction T) (x : T.X) (I : toLexInProof m) (τ : matrixInProof_7 T) : Prop where
  isMaximalIffAlgebraMap : OverValuationCondition m V x I τ ∧ m.RationalPointInProof AlgebraicNumbersImpl x
  pb : PbImpl s g Φ ∧ s • g • x = x
  fr : ∀ i, subringInProof_21 V (τ (Φ (m.z i))) ∧ ∀ j, subringInProof_5 V (τ (Φ (m.z i) * m.z j ^ q - Φ (m.z j) * m.z i ^ q))
def IsAlgebraicCoeffCondition (q : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a ^ q) < 1
def toRingHomInProof (σ : ℂ ≃+* ℂ) (Ψ : T.R ≃+* T.R) (A : Subgroup T.G) (x : T.X) : Prop :=
  T.AlgebraicNumbersAlgebraMapCondition σ Ψ ∧ (∀ i, Ψ (m.z i) = m.z i) ∧ (∀ f, Ψ f ∈ T.aevalEqU A ↔ f ∈ T.aevalEqU A) ∧ T.SubgroupEquivSubmoduleCondition σ Ψ A x x
def submoduleInProof_3 (τ : matrixInProof_7 T) (w : ValuationSubring T.Ω) : Prop :=
  m.valuationInProof V w ∧ ∀ f, subringInProof_21 V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ subringInProof_5 V (τ f))
def subringInProof_3 (w : ValuationSubring T.Ω) (A : Subgroup T.G) (y : T.X) : Prop :=
  m.Pt V y ∧ ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → V.valuation (T.ev y f) < 1
def subringPadicAlgCl (Φ : valuationSubringArithmeticAction T) (A : Subgroup T.G) (y : T.X) : Prop := ∃ e ∈ m.B V A, V.valuation (T.ev y e) = 1 ∧ ∀ i, e * Φ (m.z i) ∈ m.B V A

namespace MBImpl
def ForAllDataIsLocalRingCondition : Prop := SubmoduleCharZeroCondition fun _ m V p => ∀ A, subringInProof m A → ¬ p ∣ A.relIndex m.Γ → m.Et V A
def SubgroupSubsemiringDepCondition : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) V p (g : T.G) A A', T.EvalIsCompactCondition → TwoFamGenSymData m V p → TwoFamGenSymData m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.Et V A →
  m'.Et V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.Pt V (s • x)) ↔ ∃ s : ℂˣ, m'.Pt V (s • g • x)) → m.subsemiringDep V m' g
def FullCondition_2 : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate), (∀ g, PrimeValuationSubringCondition fun _ V => m.subsemiringDep V m' g) ∧ ∀ x, m.RationalPointInProof AlgebraicNumbersImpl x → PrimeValuationSubringCondition fun _ V => m.Pt V x
def AlgSubfieldCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate), T.EvalIsCompactCondition → PrimeValuationSubringCondition fun p V => TwoFamGenSymData m V p
end MBImpl

def SubalgebraSubmoduleSubmodule : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) A, A ∈ T.Op → (∀ (L : Type) [CommRing L] [IsDomain L] (a b : T.R →+* L) B, B ≤ m.Γ →
    (∀ f ∈ T.aevalEqU B, a f = b f) → ∃ γ ∈ B, ∀ f ∈ T.aevalEqU A, a f = b (T.ρ γ f)) ∧
  ∀ a : T.R →ₐ[AlgebraicNumbersImpl] ℂ, (∃ c ∈ m.χ, a (m.optionEquivLeftEqZero c) ≠ 0) → ∃ y, ∀ f ∈ T.aevalEqU A, a f = T.ev y f
def SubgroupSubringCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) A, subringInProof m A → ∀ c ∈ m.χ, ∃ (N l : ℕ) (d : Fin l → ℕ) (a b : Fin l → T.R),
  (∀ i, a i ∈ T.aevalEqU A ∧ b i ∈ T.aevalEqU A ∧ T.matrixInProof_16 (d i) (a i)) ∧ ∀ γ ∈ m.Γ, ∑ i, a i * T.ρ γ (b i) = if γ ∈ A then m.optionEquivLeftEqZero c ^ N else 0
def SubalgebraExpSymCondition : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (E : Set T.R) f, E.Finite → (∀ γ ∈ m.Γ, (∀ e ∈ E, T.ρ γ e = e) → T.ρ γ f = f) →
  T.ι f ∈ KInProof T ⊤ (.range m.z ∪ E)
def GenNeBotCondition : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ A x I τ, A ∈ T.Op → A ≤ m.Γ → OverValuationCondition m V x I τ → ∀ τ' : matrixInProof_7 T,
  (∀ f ∈ T.aevalEqU A, constantCoeff (τ' f) = T.ev x f) → (∀ b, τ' (m.z (I b)) = τ (m.z (I b))) → ∀ f ∈ T.aevalEqU A, τ' f = τ f
def RationalPointAlgebraicNumbers : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ x I τ, OverValuationCondition m V x I τ → (m.RationalPointInProof AlgebraicNumbersImpl x → ∀ f a, coeff a (τ f) ∈ AlgebraicNumbersImpl) ∧
  ∀ σ Ψ, ∀ A ∈ T.Op, A ≤ m.Γ → T.AlgebraicNumbersAlgebraMapCondition σ Ψ → (∀ i, Ψ (m.z i) = m.z i) → T.SubgroupEquivSubmoduleCondition σ Ψ A x x → ∀ f ∈ T.aevalEqU A,
    τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f)
def ValuationSubringMvPowerSeries : Prop := ∀ (V : ValuationSubring ℂ) (r : ℕ) (F d : MvPowerSeries (Fin r) ℂ), d ≠ 0 → (∀ a, coeff a F ∈ AlgebraicNumbersImpl ∧ coeff a d ∈ AlgebraicNumbersImpl) →
  (∀ n, subringInProof_21 V (d * F ^ n)) → subringInProof_21 V F
def SubringIsDomainCondition : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.Et V A → (∀ x I τ, OverValuationCondition m V x I τ → ∀ f ∈ m.B V A, subringInProof_21 V (τ f)) ∧
  ∀ (L : Type) [CommRing L] [IsDomain L] (𝔪 : Ideal L) (a b : m.B V A →+* L), 𝔪 ≠ ⊤ → (∀ f, f.1 ∈ m.A V ⊤ → a f = b f) →
    (∃ c ∈ m.χ, ∀ f, f.1 = m.optionEquivLeftEqZero c → IsUnit (a f)) → (∀ f, a f - b f ∈ 𝔪) → a = b
def IsIntegralMatrixCondition : Prop := SubmoduleCharZeroCondition fun T m V _ => m.B V m.Γ = m.A V ⊤ ∧ ∀ A f, (f ∈ m.B V A ↔ f ∈ T.aevalEqU A ∧ IsIntegral (m.A V ⊤) f) ∧
  (f ∈ m.B V A → ∃ (N : ℕ) (u : ℕ → T.R), (∀ j, T.matrixInProof_16 j (u j) ∧ u j ∈ m.B V A) ∧ f = ∑ j ∈ Finset.range N, u j)
def SubmoduleValuationCondition : Prop := SubmoduleCharZeroCondition fun _ m V _ => ∀ x I τ, OverValuationCondition m V x I τ → ∃ w, submoduleInProof_3 m V τ w
def ValuationSubringCondition_5 : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ w, m.valuationInProof V w → ∀ A ∈ T.Op, ∀ y, m.Pt V y → ∃ γ ∈ m.Γ, subringInProof_3 m V w A (γ • y)

def RationalPointAlgebraicNumbers_3 : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ x I τ, OverValuationCondition m V x I τ → m.RationalPointInProof AlgebraicNumbersImpl x → ∀ E : Finset T.R,
  (∀ f ∈ E, ∀ γ ∈ m.Γ, subringInProof_21 V (τ (T.ρ γ f))) → ∃ A, subringInProof m A ∧ m.Et V A ∧ ∀ f ∈ E, f ∈ T.aevalEqU A
def ProConditionFamCondition : Prop := ProCondition fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ, FamImpl p r x s δ Φ φ →
  (∀ j l, (List.ofFn φ).prod (r (onePointSubfield m V j) / r (onePointSubfield m V l)) = (r (onePointSubfield m V j) / r (onePointSubfield m V l)) ^ p) → ∀ (t : ℂˣ) I τ,
    OverValuationCondition m V (t • x) I τ → m.RationalPointInProof AlgebraicNumbersImpl (t • x) → ∃ s' Φ', endInProof m V p s' (List.ofFn δ).prod Φ' (t • x) I τ

def StarCastGtCondition : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ s g Φ x I τ A, endInProof m V p s g Φ x I τ → subringInProof m A →
  (∀ γ ∈ m.Γ, (∀ f ∈ T.aevalEqU A, T.ρ (g * γ * g⁻¹) f = f) → γ ∈ A) → m.Et V A
def IsAlgClosedIsTranscendenceBasis (P : ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (_ : ValuationSubring ℂ) (_ : ℕ) (_ : ℂˣ) (_ : T.G) (_ : valuationSubringArithmeticAction T) (_ : matrixInProof_7 T)
    (_ : ℂ ≃+* ℂ) (_ : T.R ≃+* T.R), Subgroup T.G → Prop) : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ (e : ℕ) s g Φ x I τ σ Ψ A,
  endInProof m V (p ^ e) s g Φ x I τ → IsAlgebraicCoeffCondition V (p ^ e) σ → toRingHomInProof m σ Ψ A x → subringInProof m A → m.Et V A → P T m V (p ^ e) s g Φ τ σ Ψ A
def MatrixSubringCondition_6 : Prop := IsAlgClosedIsTranscendenceBasis fun T m V q _ _ Φ τ _ Ψ A => (∀ f, Ψ f ∈ m.B V A ↔ f ∈ m.B V A) ∧ ∀ j, ∀ f ∈ m.B V A, T.matrixInProof_16 j f →
  subringInProof_21 V (τ (Φ (Ψ f))) ∧ ∀ i, subringInProof_5 V (τ (m.z i ^ (q * j) * Φ (Ψ f) - Φ (m.z i) ^ j * f ^ q))
def TopCanonicalHeightsCondition : Prop := IsAlgClosedIsTranscendenceBasis fun T m V _ _ g _ _ _ Ψ A => m.DifferentiableExpCondition_2 V → ∀ γ ∈ m.Γ, ∃ d ∈ m.Γ ⊓ cjImpl g m.Γ,
  d⁻¹ * γ ^ (ixImpl m m g).factorial ∈ A ∧ ∀ f ∈ T.aevalEqU A, Ψ (T.ρ d f) = T.ρ (g * d * g⁻¹) (Ψ f)
def AddSubgroupMatrixCondition_4 : Prop := IsAlgClosedIsTranscendenceBasis fun T m V q s g Φ τ σ Ψ A => ∀ w A' y y', submoduleInProof_3 m V τ w → A' ≤ A ⊓ cjImpl g A → subringInProof_3 m V w A' y → m.Pt V (s • g • y) →
  subringPadicAlgCl m V Φ A' y → T.SubgroupEquivSubmoduleCondition σ Ψ A y y' → (∀ f ∈ m.B V A, V.valuation (σ (T.ev y f) - T.ev y f ^ q) < 1) →
    ∃ t : ℂˣ, m.expSym V A (t • g • y) y'

variable {m} in
def zilberPinkConjectureEqToL (x : T.X) (I : toLexInProof m) (τ : matrixInProof_7 T) (F : valuationSubringArithmeticAction T) : Matrix (Fin T.n) (Fin T.n) ℂ := of fun b c =>
  coeff (.single c.succ 1) (τ (F (m.z (I b.succ)))) - T.ev x (m.z (I b.succ)) * coeff (.single c.succ 1) (τ (F (m.z (I 0))))
def submoduleInProof_31 (p : ℕ) (Φ : valuationSubringArithmeticAction T) (τ : matrixInProof_7 T) : Prop := ∀ i j a, coeff a (τ (Φ (m.z i) * m.z j ^ p - Φ (m.z j) * m.z i ^ p)) / p ∈ V
def MatrixDimCondition : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ x I τ v, OverValuationCondition m V x I τ → T.ev x (m.z (I 0)) = 1 → submoduleInProof_49 m x v → ∃ P : Matrix _ _ ℂ, P.det ≠ 0 ∧
  ∀ s g F (l : Fin T.n → ℂ), PbImpl s g F → s • g • x = x → (∀ i f, v i (F f) = l i * v i f) → zilberPinkConjectureEqToL x I τ F * P = P * diagonal l
def ValuationSubringPrimeCondition_3 : Prop := ∀ (V : ValuationSubring ℂ) (p : ℕ) (a : ℂ), p.Prime → V.valuation p < 1 → a ∈ AlgebraicNumbersImpl → V.valuation a < 1 →
  (∀ σ, IsAlgebraicCoeffCondition V 1 σ → σ a = a) → a / p ∈ V
def SubringCoprimeCondition : Prop := ∀ (V : ValuationSubring ℂ) (p r : ℕ) (π : ℂ) (ψ : Fin r → MvPowerSeries (Fin r) ℂ) (S₀ : Fin r → ℂ)
  (𝒪 : Subring (MvPowerSeries (Fin r) ℂ)), p.Prime → V.valuation p < 1 → π ^ (p - 1) = -p →
  (∀ F, F ∈ 𝒪 ↔ subringInProof_21 V F ∧ ∀ a, coeff a F ∈ AlgebraicNumbersImpl) → (∀ b, ψ b ∈ 𝒪 ∧ constantCoeff (ψ b) = 0 ∧ S₀ b ∈ V ∧ S₀ b ∈ AlgebraicNumbersImpl ∧
    V.valuation (S₀ b ^ p - ∑ c, coeff (.single c 1) (ψ b) * S₀ c) < 1) →
  V.valuation (of fun b c => coeff (.single c 1) (ψ b)).det = 1 → ∃ ε : 𝒪 →+* ℂ, (∀ F a, F.1 = C a → ε F = a) ∧
    (∀ F G : 𝒪, F.1 = subst (fun b => MvPowerSeries.X b ^ p + p • ψ b) G.1 → ε F = constantCoeff G.1) ∧ ∀ F, ε F ∈ AlgebraicNumbersImpl →
      V.valuation ((ε F - constantCoeff F.1) / π - ∑ c, coeff (.single c 1) F.1 * S₀ c) < 1
def SubmoduleValuationCondition_2 : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ s g Φ x I τ A (π : ℂ) (S₀ : Fin T.n → ℂ), endInProof m V p s g Φ x I τ → submoduleInProof_31 m V p Φ τ →
  T.ev x (m.z (I 0)) = 1 → V.valuation ((p : ℂ)⁻¹ • zilberPinkConjectureEqToL x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ → (∀ f ∈ m.B V A, subringInProof_21 V (τ f)) →
  π ^ (p - 1) = -p → (∀ b, S₀ b ∈ V ∧ S₀ b ∈ AlgebraicNumbersImpl ∧ V.valuation (S₀ b ^ p - (((p : ℂ)⁻¹ • zilberPinkConjectureEqToL x I τ Φ) *ᵥ S₀) b) < 1) →
  ∃ y, (∃ a ∈ A, ∃ t : ℂˣ, t • g • y = a • x) ∧ m.RationalPointInProof AlgebraicNumbersImpl y ∧ ∀ f ∈ T.aevalEqU A, subringInProof_21 V (τ f) →
    V.valuation ((T.ev y f - T.ev x f) / π - ∑ c : Fin T.n, coeff (.single c.succ 1) (τ f) * S₀ c) < 1
def CardRangeCondition : Prop := SubmoduleCharZeroCondition fun T m V p => ∀ s g Φ x I τ A (π : ℂ) s' θ Θ σ, endInProof m V p s g Φ x I τ → submoduleInProof_31 m V p Φ τ → T.ev x (m.z (I 0)) = 1 →
  V.valuation ((p : ℂ)⁻¹ • zilberPinkConjectureEqToL x I τ Φ).det = 1 → A ∈ T.Op → A ≤ m.Γ ⊓ cjImpl θ m.Γ → (∀ f ∈ m.B V A, subringInProof_21 V (τ f)) → π ^ (p - 1) = -p →
  PbImpl s' θ Θ → s' • θ • x = x → (∀ i, subringInProof_21 V (τ (Θ (m.z i)))) → IsAlgebraicCoeffCondition V 1 σ → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
  (∀ a ∈ A, ∃ t : ℂ, ∀ i, σ (T.ev (g⁻¹ • a • x) (m.z i)) = t * T.ev (θ • g⁻¹ • a • x) (m.z i)) →
    ∀ b c, V.valuation (zilberPinkConjectureEqToL x I τ Θ b c - if b = c then σ π / π else 0) < 1

def AevalNormCondition (Δ : Subgroup T.G) (x : T.X) (f : T.R) : Prop := ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → V.valuation (T.ev (t • η • x) f) < 1
def MvPolynomialIsHomogeneousCondition_2 (Δ : Subgroup T.G) (x : T.X) : Prop := ∀ a : m.A V ⊤, AevalNormCondition V Δ x a.1 → a ∈ m.aevalIdentity_2 V ⊤
def ConeConditionCastAddCondition (f : T.R) : Prop := ∀ w, m.valuationInProof V w → w.valuation (T.ι f) < 1
def intermediateFieldAlgebraicClosure (Δ : Subgroup T.G) : Prop := ∀ η ∈ Δ, m.subsemiringDep V m η ∧ ∀ y I τ, OverValuationCondition m V y I τ → ∀ i, subringInProof_21 V (τ (T.ρ η (m.z i)))
def MatrixSubringCondition_4 : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ Δ x I τ, intermediateFieldAlgebraicClosure m V Δ → OverValuationCondition m V x I τ → (∀ j, ∀ f ∈ m.B V ⊥, T.matrixInProof_16 j f →
  (∀ y I τ, OverValuationCondition m V y I τ → subringInProof_21 V (τ f)) → AevalNormCondition V Δ x f → ∀ b, V.valuation (coeff (.single b 1) (τ f)) < 1) → MvPolynomialIsHomogeneousCondition_2 m V Δ x
def ValuationRationalPointCondition_2 : Prop := SubmoduleCharZeroCondition fun T m V _ => (∀ f ∈ m.B V ⊥, ConeConditionCastAddCondition m V f → ∀ y, m.Pt V y → V.valuation (T.ev y f) < 1) ∧
  ∀ Δ x, intermediateFieldAlgebraicClosure m V Δ → m.Γ ≤ Δ → m.Pt V x → MvPolynomialIsHomogeneousCondition_2 m V Δ x → (∀ f ∈ m.B V ⊥, AevalNormCondition V Δ x f → ConeConditionCastAddCondition m V f) ∧
    (m.DifferentiableExpCondition_2 V → m.RationalPointInProof AlgebraicNumbersImpl x → ∀ Δ' : Subgroup T.G, Δ'.relIndex Δ ≠ 0 → ∀ f ∈ m.B V ⊥, ∀ f' ∈ m.B V ⊥,
      (∀ y I τ, OverValuationCondition m V y I τ → m.RationalPointInProof AlgebraicNumbersImpl y → subringInProof_21 V (τ f) ∧ subringInProof_21 V (τ f')) → AevalNormCondition V Δ' x (f * f') → ConeConditionCastAddCondition m V f ∨ ConeConditionCastAddCondition m V f')
structure matrixInProof_25 (T T₁ : subgroupInProof) where
  l : T₁.X → T.X
  N : ℕ
  lam : Fin N → T.R →ₐ[AlgebraicNumbersImpl] T₁.R
  s : Fin N → T₁.X → ℂ
  b : ℕ
  ev : 0 < b ∧ ∀ a j f, T.matrixInProof_16 j f → T₁.matrixInProof_16 (b * j) (lam a f) ∧ ∀ y, T₁.ev y (lam a f) = s a y ^ j * T.ev (l y) f
  evalEqFderiv : ∀ y, ∃ a, s a y ≠ 0
def MvPolynomialSubgroupCondition : Prop := ∀ (T T₁ : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (m₁ : T₁.AlgebraicNumbersMatrixIntermediate) (L : matrixInProof_25 T T₁), (PrimeValuationSubringCondition fun _ V => (∀ a, ∀ f ∈ m.B V ⊥, L.lam a f ∈ m₁.B V ⊥) ∧
    ∀ y, m₁.Pt V y → ∃ a, ∃ t : ℂˣ, t.1 = L.s a y ∧ m.Pt V (t • L.l y)) ∧
  ∀ V p x I τ a y (t : ℂˣ) (τ₁ : matrixInProof_7 T₁), TwoFamGenSymData m V p → OverValuationCondition m V x I τ → t.1 = L.s a y → x = t • L.l y →
    (∀ f, constantCoeff (τ₁ f) = T₁.ev y f) → ∀ f c, coeff (.single c 1) (τ₁ (L.lam a f)) =
      ∑ b, coeff (.single b 1) (τ f) * coeff (.single c 1) (τ₁ (L.lam a (m.z (I b))))

def CharZeroMatrixCondition_2 : Prop := ∀ (T : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (E : Finset T.R), PrimeValuationSubringCondition fun _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.Pt V x →
  m.RationalPointInProof k x → (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    ∀ f ∈ E, σ (T.ev x f) = T.ev x f
structure Ext {T' : subgroupInProof} (m' : T'.AlgebraicNumbersMatrixIntermediate) where
  x : T'.X ≃ T.X
  g : T'.G ≃* T.G
  r : T.R →ₐ[AlgebraicNumbersImpl] T'.R
  κ : m'.κ ≃ m.κ
  n : T'.n = T.n
  act : ∀ y, (∀ t : ℂˣ, x (t • y) = t • x y) ∧ (∀ a, x (a • y) = g a • x y) ∧ ∀ f, T'.ev y (r f) = T.ev (x y) f
  minpolyIdentity : (∀ i, m'.z i = r (m.z (κ i))) ∧ (∀ a, a ∈ m'.Γ ↔ g a ∈ m.Γ) ∧ (∀ c, c ∈ m'.χ ↔ c.mapDomain κ ∈ m.χ) ∧
    ∀ I, m'.J I = r (m.J fun b => κ (I (b.cast (congrArg (· + 1) n.symm))))
def SubgroupExtCondition : Prop := ∀ (T T' : subgroupInProof) (m : T.AlgebraicNumbersMatrixIntermediate) (m' : T'.AlgebraicNumbersMatrixIntermediate) (e : Ext m m') V p, TwoFamGenSymData m V p → TwoFamGenSymData m' V p →
  (∀ y, m'.Pt V y ↔ m.Pt V (e.x y)) ∧ (m.DifferentiableExpCondition_2 V → m'.DifferentiableExpCondition_2 V) ∧ ∀ Δ, (intermediateFieldAlgebraicClosure m V Δ → intermediateFieldAlgebraicClosure m' V (Δ.comap e.g.toMonoidHom)) ∧
    ∀ y, MvPolynomialIsHomogeneousCondition_2 m V Δ (e.x y) → MvPolynomialIsHomogeneousCondition_2 m' V (Δ.comap e.g.toMonoidHom) y

end PureShimura.HeckeFrobenius

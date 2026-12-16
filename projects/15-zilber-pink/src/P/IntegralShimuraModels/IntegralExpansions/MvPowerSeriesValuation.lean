import P.IntegralShimuraModels.EtaleCompletions.AlgebraicNumbers

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralExpansions
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof

section
variable {Ω : Type} [Field Ω] (K L : Subfield Ω) (w : ValuationSubring Ω)
def TotalDegreeTopCondition (N : ℕ) : Prop := K ≤ L ∧ ∃ b : Fin N → Ω, ∀ y ∈ L, y ∈ Submodule.span K (Set.range b)
def LieSubtypeCondition (π : Ω) : Prop := π ∈ K ∧ π ≠ 0 ∧ w.valuation π < 1 ∧ (∀ a ∈ K, w.valuation a < 1 → w.valuation a ≤ w.valuation π) ∧
  ∀ y, ∃ j : ℕ, π ^ j * y ∈ w
def AlgebraicIndependentIntermediate {f : ℕ} (x : Fin f → Ω) : Prop := (∀ i, x i ∈ L ∧ x i ∈ w) ∧ ∀ c : Fin f → Ω, (∀ i, c i ∈ K ∧ c i ∈ w) →
  w.valuation (∑ i, c i * x i) < 1 → ∀ i, w.valuation (c i) < 1
def ToMultisetCondition (p : ℕ) (π : Ω) {ι : Type} (t : ι → Ω) : Prop := (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
  (∀ y ∈ L, y ∈ w → ∃ a ∈ K, w.valuation (y ^ p - a) < 1) ∧ ∃ b, ∀ a ∈ K, 1 ≤ w.valuation (t b - a)
end
def IsCompactSpanBoundCondition : Prop := ∀ (Ω : Type) [Field Ω] (S : Subring Ω) (w : ValuationSubring Ω) (P : Polynomial Ω) y, (∀ i, P.coeff i ∈ S ∧
  P.coeff i ∈ w) → (∃ i, w.valuation (P.coeff i) = 1) → P.eval y = 0 → y ∈ w → ∃ s ∈ Subring.closure (insert y (S : Set Ω)),
    w.valuation s = 1 ∧ ∀ O : ValuationSubring Ω, (∀ i, P.coeff i ∈ O) → s ∈ O ∧ s * y ∈ O
def DiffContDiffOnDifferentiableOnData : Prop := ∀ (Ω : Type) [Field Ω] (K L : Subfield Ω) N, TotalDegreeTopCondition K L N → ∀ (r : ℕ) (w : Fin r → ValuationSubring Ω)
  (f : Fin r → ℕ) (x : ∀ i, Fin (f i) → Ω), (∀ i j, ∀ a ∈ K, a ∈ w i → a ∈ w j) →
  (∀ i j, (∀ y ∈ L, y ∈ w i ↔ y ∈ w j) → i = j) → (∀ i, AlgebraicIndependentIntermediate K L (w i) (x i)) → ∑ i, f i ≤ N
def NatAbsCondition_2 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π N, TotalDegreeTopCondition K L N → LieSubtypeCondition K w π → ∀ θ : Ω →+ Ω,
  (∀ a ∈ L, ∀ b ∈ L, a ∈ w → b ∈ w → θ (a * b) - a * θ b - b * θ a ∈ w) → (∀ a ∈ K, a ∈ w → θ a ∈ w) →
    ∃ C : ℕ, ∀ y ∈ L, y ∈ w → π ^ C * θ y ∈ w
def SubmoduleFinrankCondition_2 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (K L : Subfield Ω) w π (p : ℕ), p.Prime → TotalDegreeTopCondition K L (p + 1) → LieSubtypeCondition K w π →
  w.valuation p < 1 → ∀ (r : ℕ) (D : Fin r → Derivation ℤ Ω Ω) (t : Fin r → Ω), (∀ i, D i π = 0 ∧ t i ∈ L ∧ t i ∈ w ∧
    ∀ a ∈ K, a ∈ w → D i a ∈ w) → w.valuation (p * (of fun i b => D i (t b)).det) ≤ 1 ∧
  (w.valuation (p * (of fun i b => D i (t b)).det) = 1 → ToMultisetCondition K L w p π t ∧ ∀ P : MvPolynomial (Fin r) ℤ,
    w.valuation (MvPolynomial.aeval t P) < 1 → ∀ μ, (p : ℤ) ∣ P.coeff μ)

variable {T : subgroupInProof} (m m' : T.AlgebraicNumbersMatrixIntermediate) (V : ValuationSubring ℂ)
abbrev toLexInProof := Fin (T.n + 1) → m.κ
abbrev matrixInProof_9 (T : subgroupInProof) (R : Type) := MvPowerSeries (Fin (T.n + 1)) R
def TwoFamGenSymData (p : ℕ) : Prop := p.Prime ∧ ∃ K π s, m.submoduleInProof_43 K ∧ m.ValuationCondition V K π s p
def prodMemF (c : m.κ →₀ ℕ) (I : toLexInProof m) : T.R := m.optionEquivLeftEqZero c * (m.z (I 0) * m.J I)
def inrInl (x : T.X) (I : toLexInProof m) (τ : T.R →ₐ[AlgebraicNumbersImpl] matrixInProof_9 T ℂ) : Prop :=
  (∀ f, constantCoeff (τ f) = T.ev x f) ∧ ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b
def subringInProof_21 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, coeff a F ∈ V
def subringInProof_5 {σ : Type} (F : MvPowerSeries σ ℂ) : Prop := ∀ a, V.valuation (coeff a F) < 1
def OverValuationCondition (x : T.X) (I : toLexInProof m) (τ : T.R →ₐ[AlgebraicNumbersImpl] matrixInProof_9 T ℂ) : Prop :=
  m.Pt V x ∧ (∃ c ∈ m.χ, V.valuation (T.ev x (prodMemF m c I)) = 1) ∧ inrInl m x I τ
def PbImpl (s : ℂˣ) (g : T.G) (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) : Prop := ∀ x f, T.ev x (Φ f) = T.ev (s • g • x) f
def bkImpl (Φ : T.R ≃ₐ[AlgebraicNumbersImpl] T.R) (w : ValuationSubring T.Ω) : ValuationSubring T.Ω := w.comap (T.ext Φ.toRingEquiv).toRingHom
def KInProof (T : subgroupInProof) (K : IntermediateField ℚ ℂ) (u : Set T.R) : Subfield T.Ω := .closure (T.ι '' ((T.coeffEqSupport ⊤ K : Set T.R) ∪ u))
abbrev distBound_5 (T : subgroupInProof) (a : AlgebraicNumbersImpl) : T.Ω := T.ι (algebraMap AlgebraicNumbersImpl T.R a)
def submoduleInProof_23 (P : IntermediateField ℚ ℂ → AlgebraicNumbersImpl → Prop) : Prop := ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧ ∀ K, K₀ ≤ K →
  FiniteDimensional ℚ K → ∀ π : AlgebraicNumbersImpl, π.1 ∈ K → π ≠ 0 → V.valuation π.1 < 1 → (∀ a ∈ K, V.valuation a < 1 → a / π.1 ∈ V) → P K π
def SubmoduleCharZeroCondition (P : ∀ (T : subgroupInProof) (_ : T.AlgebraicNumbersMatrixIntermediate), ValuationSubring ℂ → ℕ → Prop) : Prop := ∀ T m V p, TwoFamGenSymData m V p → P T m V p

def FinrankValuationConditionCondition : Prop := ∀ T : subgroupInProof, (∀ f, (∀ x, T.ev x f = 0) → f = 0) ∧ (∃ γ : T.R →ₐ[AlgebraicNumbersImpl] Polynomial T.R,
  ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f) ∧ ∀ (s : ℂˣ) (g : T.G), s.1 ∈ AlgebraicNumbersImpl → ∃ Φ, PbImpl s g Φ
def cardOnePoint : Prop := SubmoduleCharZeroCondition fun T m V p => (∃ w, m.valuationInProof V w) ∧ (∀ f : T.R, (∃ j : ℕ, IsIntegral (m.A V ⊤) (p ^ j * f)) ∧
    ((∀ w, m.valuationInProof V w → T.ι f ∈ w) → IsIntegral (m.A V ⊤) f) ∧ (IsIntegral (m.A V ⊤) f → ∃ N : ℕ,
      ∀ w, m.valuationInProof V w → w.valuation (T.ι f) < 1 → w.valuation (T.ι f) ^ N ≤ w.valuation p)) ∧
  ∀ w, m.valuationInProof V w → ∀ y, ∃ c : AlgebraicNumbersImpl, w.valuation y = w.valuation (distBound_5 T c)
def SubfieldSubringCondition : Prop := SubmoduleCharZeroCondition fun _ m V p => ∀ (L : Type) [Field L] (χ : m.A V ⊤ →+* L) (y : Fin (_ + 1) → m.A V ⊤) (I : toLexInProof m),
  (∀ b, (y b).1 = m.z (I b)) → (∀ a ∈ m.aevalIdentity_2 V ⊤, χ a = 0) → (∀ P : MvPolynomial _ ℤ, χ (MvPolynomial.aeval y P) = 0 →
    ∀ μ, (p : ℤ) ∣ P.coeff μ) → ∀ a, χ a = 0 → a ∈ m.aevalIdentity_2 V ⊤
def U0Impl : Prop := SubmoduleCharZeroCondition fun T m V _ => ∀ c ∈ m.χ, ∀ I (M : Type) [AddCommGroup M],
  (∀ [Module T.R M] (δ : T.R →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) → (∀ a, δ (algebraMap AlgebraicNumbersImpl T.R a) = 0) →
    (∀ b, δ (m.z (I b)) = 0) → ∀ f, ∃ N : ℕ, prodMemF m c I ^ N • δ f = 0) ∧
  ∀ [Module (m.A V ⊤) M] (δ : m.A V ⊤ →+ M), (∀ f g, δ (f * g) = f • δ g + g • δ f) →
    (∀ a, a.1 ∈ T.coeffEqSupport V ⊤ ∨ a.1 ∈ Set.range (m.z ∘ I) → δ a = 0) → ∀ f h : m.A V ⊤, h.1 = prodMemF m c I → ∃ N : ℕ, h ^ N • δ f = 0
structure intermediateFieldInProof (c : m.κ →₀ ℕ) (I : toLexInProof m) (Θ : T.Ω →+* matrixInProof_9 T T.Ω) : Prop where
  c0 : ∀ y, constantCoeff (Θ y) = y
  cs : ∀ a, Θ (distBound_5 T a) = C (distBound_5 T a)
  co : ∀ b, Θ (T.ι (m.z (I b))) = C (T.ι (m.z (I b))) + X b
  reg : ∀ f a, ∃ (N : ℕ) (g : T.R), T.ι (prodMemF m c I ^ N) * coeff a (Θ (T.ι f)) = T.ι g ∧ (f ∈ m.A V ⊤ → g ∈ m.A V ⊤)
  ev : ∀ x, T.ev x (prodMemF m c I) ≠ 0 → ∃ τ, inrInl m x I τ ∧ ∀ f a h g, T.ι h * coeff a (Θ (T.ι f)) = T.ι g →
    T.ev x h * coeff a (τ f) = T.ev x g
def CardConditionSpanBoundCondition : Prop := SubmoduleCharZeroCondition fun _ m V _ => ∀ c ∈ m.χ, ∀ I, prodMemF m c I ≠ 0 → ∃ Θ, intermediateFieldInProof m V c I Θ
def GeneralTypeIsAlgebraicCondition : Prop := SubmoduleCharZeroCondition fun T m _ _ => ∀ c ∈ m.χ, ∀ x I τ, T.ev x (prodMemF m c I) ≠ 0 → inrInl m x I τ → ∀ (r : ℕ)
  (σ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries (Fin r) ℂ), (∀ f, constantCoeff (σ f) = T.ev x f) →
    ∀ f, σ f = subst (fun b => σ (m.z (I b)) - C (T.ev x (m.z (I b)))) (τ f)
def ValuationSubringAevalCondition : Prop := SubmoduleCharZeroCondition fun _ m V _ => ∀ x, (m.Pt V x → ∃ I τ, OverValuationCondition m V x I τ) ∧ ∀ I τ, OverValuationCondition m V x I τ →
  ∀ a : m.A V ⊤, subringInProof_21 V (τ a.1) ∧ (subringInProof_5 V (τ a.1) ↔ a ∈ m.aevalIdentity_2 V ⊤)
def CharZeroMvPolynomialCondition_3 : Prop := ∀ (T : subgroupInProof) (m m' : T.AlgebraicNumbersMatrixIntermediate) s g Φ s' g' Φ' (a a' : AlgebraicNumbersImpl), T.EvalIsCompactCondition → PbImpl s g Φ → PbImpl s' g' Φ' → a.1 = s.1 → a'.1 = s'.1 →
  ∀ (I : toLexInProof m) (I' : toLexInProof m') (D : Fin (T.n + 1) → Derivation ℤ T.Ω T.Ω), (of fun i b => D i (T.ι (Φ (m.z (I b))))) = 1 →
    distBound_5 T a * T.ι (Φ' (m'.J I')) = distBound_5 T a' * T.ι (Φ (m.J I)) * (of fun i b => D i (T.ι (Φ' (m'.z (I' b))))).det ^ T.k
def SubringSubCondition : Prop := (∀ (T : subgroupInProof) V (p : ℕ) P, p.Prime → V.valuation p < 1 → submoduleInProof_23 V P → ∀ (r : ℕ) (u : Fin r → Set T.R) (y : Fin r → T.Ω),
    (∀ i, y i ∈ KInProof T ⊤ (u i)) → ∃ K π, P K π ∧ ∀ i, y i ∈ KInProof T K (u i)) ∧
  SubmoduleCharZeroCondition fun T m V _ => ∀ A ∈ T.Op, ∀ u ⊆ T.aevalEqU A, u.Finite → submoduleInProof_23 V fun K π =>
    TotalDegreeTopCondition (KInProof T K (.range m.z)) (KInProof T K (.range m.z ∪ u)) (A.relIndex m.Γ) ∧
      ∀ w, m.valuationInProof V w → LieSubtypeCondition (KInProof T K (.range m.z)) w (distBound_5 T π) ∧ ∀ y ∈ KInProof T K (.range m.z), y ∈ w →
        ∃ a b : m.A V ⊤, b ∉ m.aevalIdentity_2 V ⊤ ∧ y * T.ι b.1 = T.ι a.1

end PureShimura.IntegralExpansions

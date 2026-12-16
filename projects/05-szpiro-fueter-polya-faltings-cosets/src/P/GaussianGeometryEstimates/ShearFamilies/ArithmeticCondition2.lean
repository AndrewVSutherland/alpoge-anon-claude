import P.RationalPointApproximation.Ultralimits.SupportLeUniv

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition

def SubmoduleInjectiveCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    LocMeasureCondition Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y ρ →
    Nonempty (BaseRedAlgebraMapOnFunData Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))

def SubmoduleLocCondition_8 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, fderivEqAdd (castGtNeSec Z) (castGtNeSec (submoduleInProof_42 Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y ρ → Nonempty (BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π')

def SubmoduleDisjointCondition_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (α γ : σ) (I I' : Finset MixedAlphabetIndex) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → DependsOnMeasureCondition (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set MixedAlphabetIndex)) →
    eventProbability (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → fderivEqAdd (castGtNeSec Z) (castGtNeSec (submoduleInProof_42 Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)

def SubmoduleCondition_14 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') (s : ℤ × ℤ), F.SubringLamCondition s → F.E.subalgebraMvPolynomial (atTopElim s)

def SubmoduleSupportMonomialCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (s : ℤ × ℤ),
    A.IsFiniteStepGenerated y → F.SubringLamCondition s → A.IsFiniteStepGenerated (F.ringHomBound s) ∧ BinaryForms.IsIntegerStepWithin (F.ringHomBound s) (k * ρ) ∧ (F.ringHomBound s).firstMoment = k * y.firstMoment ∧
      d.D (F.ringHomBound s) ≤ F.supportLeUniv S + (k * ρ : ℝ) ^ 2 * ht s

def SubmoduleCondition_18 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.SubringLamCondition s → F.SubringLamCondition s' → radius (F.ringHomBound s).shiftByNegFirstMoment = radius (F.ringHomBound s').shiftByNegFirstMoment

def SubmoduleLocCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFiniteStepGenerated y → SubmoduleFinrankBoundCondition S Z a y e p m →
    SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.SubringLamCondition s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.hLamNonneg k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.supportLeUniv S / S.η + 2 * (k + 1) * T
    SubmoduleFinrankBoundCondition S (submoduleInProof_42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.ringHomBound s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', FamImpl S Z (p - π') m'' → m' + m'' < S.W.card →
        k * valuationLtOne S a 0 ^ 2 - μ - δ * valuationLtOne S a 0 ≤ radius (F.ringHomBound s).shiftByNegFirstMoment * valuationLtOne S a 0 ∧ radius (F.ringHomBound s).shiftByNegFirstMoment ≤ k * valuationLtOne S a 0 + δ

def NumberFieldFinrankCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (n : ℕ) (ζ : BotStepLinesCases W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → MixedSampleSpace → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    SubmoduleZModSmulOnePointData ζ κ κ₁ l → ArithmeticCondition_5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → IsUniformLocal (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (evalIdentity_7 (K := AlgebraicClosure (ZMod p)) p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointAlgebraicClosure ((s₁ : ZMod p) / s₂))) ≤ b →
    let EsImpl := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := radius (ζ E a)
    let δ := k * e₀ + b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ conePairing x (ζ EsImpl a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius x ≤ k * r + δ

def SubmodulePminCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (s : ℤ × ℤ) (T : ℝ),
    F.SubringLamCondition s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.EvalGtNcardCondition (4 * (k * ρ) * F.supportLeUniv S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFiltration P (F.ringHomBound s)) (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P (fun v => onePointAlgebraicClosure (N v : ZMod P))
        (fun v => A.reduceFiltration P (F.E.z v)) (onePointAlgebraicClosure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

def SubmodulePrimesCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n),
    A.IsFiniteStepGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.supportLeUniv S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.ringHomBound (0, 1))) ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.ringHomBound ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (radius (F.ringHomBound (0, 1)).shiftByNegFirstMoment / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)

def ArithmeticCondition_65 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → SubMembershipCondition a a' →
    0 ≤ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ≤ n * κ

def SubmoduleConditionCondition_36 : Prop := NumberFieldFinrankCondition_14 ∧ SubmodulePminCondition ∧ SubmoduleLocCondition_8 ∧ SubmoduleDisjointCondition_3 ∧ SubmoduleInjectiveCondition ∧ SubmoduleCondition_14 ∧ SubmoduleSupportMonomialCondition ∧ SubmoduleCondition_18 ∧ SubmoduleLocCondition_3 ∧ SubmodulePrimesCondition ∧ ArithmeticCondition_65

def SubmoduleContainsSpecialLinear : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : BaseRedAlgebraMapOnFunData Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PowBoundAddBoundLamSqLeData S b J t → ContainsSpecialLinearImpl n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFiniteStepGenerated y → SubmoduleFinrankBoundCondition S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → SubMembershipCondition (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.SubringLamCondition s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.supportLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.ringHomBound s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SubmoduleFinrankBoundCondition S (submoduleInProof_42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.ringHomBound s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)

def SubmoduleConditionCondition : Prop := NumberFieldFinrankCondition_14 ∧ SubmodulePminCondition ∧ SubmoduleInjectiveCondition ∧ SubmoduleCondition_14 ∧ SubmoduleSupportMonomialCondition ∧ SubmoduleCondition_18 ∧ SubmoduleLocCondition_3 ∧ SubmodulePrimesCondition ∧ ArithmeticCondition_65

def ArithmeticCondition_74 : Prop := SubmoduleContainsSpecialLinear

end Arithmetic.E.PminBigOperatorsTheory

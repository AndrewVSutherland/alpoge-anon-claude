import P.GaussianGeometryMethod.UltralimitSequences.SubgroupEquivBoxPminData

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition

def SubmoduleSubgroupEquivCondition_4 : Prop :=
  ∀ {Γ : Type} (E : MixedSampleSpace → Γ) (I K K' : Finset MixedAlphabetIndex) (g : subgroupEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) → ResidueGeometry.EquivPermCondition g K K' →
        Indep E (ResidueGeometry.submoduleSize I) →
    Indep (moveVar g E) E ∧ Indep (ResidueGeometry.pairVariables (moveVar g E) E) (ResidueGeometry.submoduleSize I)

def MetricSpaceMulActionCondition : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction subgroupEquiv X] [IsIsometricSMul subgroupEquiv X] {Γ : Type} (E : MixedSampleSpace → Γ)
      (w : X) (g g' : subgroupEquiv),
    (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) → Indep (moveVar g E) E → Indep (moveVar g' E) E → dist w (g • w) =
        dist w (g' • w)

def SubgroupEquivDisjointCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (y : A.M.F), A.IsFiniteStepGenerated y → ∀ N : Finset MixedAlphabetIndex, ∃ (g : subgroupEquiv) (N' : Finset MixedAlphabetIndex),
      Disjoint N N' ∧
    dist y (g • y) ^ 2 = 2 * radius y.shiftByNegFirstMoment ^ 2 ∧
    ∀ {Γ : Type} (E : MixedSampleSpace → Γ), DependsOn E (N : Set MixedAlphabetIndex) → DependsOn (moveVar g E) (N' : Set MixedAlphabetIndex)

def SubgroupEquivCardCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (I : Finset MixedAlphabetIndex) (y : A.M.F) (e m : ℝ),
    S.SubmoduleCondition y → SubmoduleFinrankBoundCondition_2 S I y e m → 0 ≤ e → m + 2 * S.lamBinEntropy_2 < S.W.card →
    ∃ g : subgroupEquiv, DisjointRenamingCondition I g ∧ radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment + (4 * e + S.algebraicIndependentEqZero) ∧
      SubmoduleFinrankBoundCondition_2 S I (y ⊞₂ g • y) (2 * e + S.algebraicIndependentEqZero) (m + S.lamBinEntropy_2)

def SubgroupEquivCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ) (a a' μ : ℝ),
    SubgroupEquivBoxPminData S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.lamBinEntropy_2 →
    ∀ (j : ℕ) (y : A.M.F) (ρ : ℕ) (D e m : ℝ), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y ρ → d.D y ≤ D →
        2 ^ j * ρ ≤ S.ratFuncSubmodule →
      2 ^ j * (D + 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ S.TrdegOverCondition → SubmoduleFinrankBoundCondition_2 S I y e m → 0 ≤ e →
          m + 2 * j * S.lamBinEntropy_2 < S.W.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * radius y.shiftByNegFirstMoment + 4 * j * (a + 2 * a') * (e + S.algebraicIndependentEqZero) + μ

def ArithmeticCondition_81 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (I : Finset MixedAlphabetIndex) (y : A.M.F) (e m e' m' : ℝ),
    SubmoduleFinrankBoundCondition_2 S I y e m → e ≤ e' → m ≤ m' → SubmoduleFinrankBoundCondition_2 S I y e' m'

def NeZeroSubmoduleCondition_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → submoduleInProof_16) (I I' : Finset MixedAlphabetIndex)
      (E₀ : σ → MixedSampleSpace → ZMod q)
    (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MixedAlphabetIndex)) → Disjoint I I' → ZModCondition q V E₀ p →
    ∃ E : σ → MixedSampleSpace → ZMod q, ZModCondition q V E p ∧ Indep (fun ω α => E α ω) (ResidueGeometry.submoduleSize I)

def SubmoduleSubgroupEquivCondition_7 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (I : Finset MixedAlphabetIndex) (F : σ → submoduleInProof_16)
    (g : subgroupEquiv) (y : A.M.F) (e p m m' : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m → LeadInlCarrier S I F g p m' →
        SubmoduleFinrankBoundCondition_2 S I (g⁻¹ • y) e (m + m')

def SubmodulePrimesCondition_5 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ]
    (F : σ → submoduleInProof_16) (Z : τ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n τ) (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ZModConditionDistCondition S Z w y e p m → SubAppCondition_2 S w →
    S.EvalGtNcardCondition m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    NatDegreeBoundedDegreeCondition_2 S F y e p (m + m')

def SubmoduleCondition_42 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → submoduleInProof_16) (y y' : A.M.F)
    (e e' p m m' : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m → NatDegreeBoundedDegreeCondition_2 S F y' e' p m' → S.SubmoduleCondition y → S.SubmoduleCondition y' →
    NatDegreeBoundedDegreeCondition_2 S F (y ⊞₂ y') (e + e' + S.algebraicIndependentEqZero) p (m + m' + S.lamBinEntropy_2)

def SubmoduleCondition_26 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → submoduleInProof_16) (y : A.M.F)
    (e p m : ℝ) (ξ : ℝ≥0), NatDegreeBoundedDegreeCondition_2 S F y e p m → NatDegreeBoundedDegreeCondition_2 S F (ξ • y) (ξ * e) p m

def SubmoduleDistCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → submoduleInProof_16) (y y' : A.M.F)
    (e e' p m : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m → dist y' y ≤ e' → NatDegreeBoundedDegreeCondition_2 S F y' (e + e') p m

def SubmoduleCondition_24 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → submoduleInProof_16) (y : A.M.F)
    (e p m e' p' m' : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m → e ≤ e' → p' ≤ p → m ≤ m' → NatDegreeBoundedDegreeCondition_2 S F y e' p' m'

def SubmoduleLipschitzWithCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (F : σ → submoduleInProof_16) (y : A.M.F)
    (e p m : ℝ) (φ : ℝ → ℝ) (hφ : ArithmeticProofFramework.L2Filtration.PrimesPminLogPminData φ), LipschitzWith 1 φ →
    NatDegreeBoundedDegreeCondition_2 S F y e p m → NatDegreeBoundedDegreeCondition_2 S F (ArithmeticProofFramework.L2Filtration.comp φ hφ y) e p m

def SubmoduleConditionCondition_2 : Prop :=
  SubmoduleSubgroupEquivCondition_4 ∧ MetricSpaceMulActionCondition ∧ SubgroupEquivDisjointCondition ∧ SubgroupEquivCardCondition ∧ SubgroupEquivCondition ∧ ArithmeticCondition_81 ∧
  NeZeroSubmoduleCondition_3 ∧ SubmoduleSubgroupEquivCondition_7 ∧ SubmodulePrimesCondition_5 ∧ SubmoduleCondition_42 ∧ SubmoduleCondition_26 ∧ SubmoduleDistCondition ∧ SubmoduleCondition_24 ∧
      SubmoduleLipschitzWithCondition

end Arithmetic.E.UnivFilterCondition

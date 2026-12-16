import P.GaussianGeometryMethod.UltralimitSequences.DepLaws
import P.GaussianGeometryMethod.UltralimitSequences.PrimesSubgroupEquivCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInclusion K τ l ∧ rangeInclusion K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInclusion K τ l ∧ rangeInclusion K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  inlInjEqEq : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → zModGtSub K dep β i = zModGtSub K dep β' i' → β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zModGtSub K dep β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, zModGtSub K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  hDepEqAdd : ∀ β i, i ≤ K.Q ^ 13 + 1 → logHeightLeFinrank_2 K dep (zModGtSub K dep β i) = K.realInProof_5 + i * K.L
  hDepIdentity_2 : ∀ β i j, i ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) → depInProof_5 K dep τ (zModGtSub K dep β i, j) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algebraMapIdentity K dep τ (β, false), j) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j
  lamBound_6 : ∀ (β : FamElimInrDepNilData dep) i, SubMembershipCondition (depInProof_3 (n := n) (G.FamElimInrDepNilData.matrixDep β) (i + 1)) (depInProof_3 (G.FamElimInrDepNilData.matrixDep β) i)
  injectiveInProof_2 : Function.Injective (algebraMapIdentity K dep τ)
  hDepIdentity : ∀ ω, (∀ α j, depInProof_19 K dep τ ω (algebraMapIdentity K dep τ α, j) = polynomialMvPolynomial K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (algebraMapIdentity K dep τ) → depInProof_19 K dep τ ω x = 0
  card : Fintype.card (toLexInProof K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧ Fintype.card (matrixInProof_2 dep) ≤ K.Q ^ 15
  size : ∀ x, logHeightLeFinrank_2 K dep x ∈ K.S.sizes ∧ K.realInProof_2 ≤ logHeightLeFinrank_2 K dep x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depInProof_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polynomialMvPolynomial K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure DepFinrankIdentityInlDepData : Prop where
  hDepEqFinrankIdentity : ∀ z v, depInProof_11 K dep τ z v ∘ algebraMapIdentity K dep τ = G.finrankIdentity dep z (v ∘ algebraMapIdentity K dep τ)
  hDepEqInl_2 : ∀ y v x, depInProof_21 K dep y v (.inl x) = v (.inl x)
  hDepIdentity_4 : ∀ u y v, depInProof_8 K dep τ u (depInProof_21 K dep y v) ∘ algebraMapIdentity K dep τ =
    G.finrankIdentity dep (fun l => y l * u ^ rangeInclusion K τ l) (depInProof_8 K dep τ u v ∘ algebraMapIdentity K dep τ)
  hDepIdentity_3 : ∀ u β, ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depInProof_8 K dep τ u v (algebraMapIdentity K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, false))
structure DepLamAllDepData : Prop where
  topIdentity : valuationLtOne K.S (aevalEqCoeff K dep τ) (depInProof_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * valuationLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hDepLeLam : ∀ ω, valuationLtOne K.S (polynomialMvPolynomial K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  realInProof_19 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    valuationLtOne K.S (polynomialMvPolynomial K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  depInProof_13 : ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    valuationLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def DepCondition_3 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → RangeInclusionDepDepData K dep τ
def DepCondition_4 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → DepFinrankIdentityInlDepData K dep τ
def DepCondition_5 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → DepLamAllDepData K dep τ
def DepCondition_8 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : toLexInProof K dep × Fin n → ℝ≥0,
    (∀ α j, a (algebraMapIdentity K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (algebraMapIdentity K dep τ) → a x = 0) ∧
    valuationLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affineHeightImpl (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) (G.wt dep s t) - 2 * K.erImpl 10 * K.lam * K.J) ≤
      ℓ * singleIdentityLeD K.S (fun x => (a x : ℝ)) fun x => (aevalEqCoeff K dep τ x : ℝ)
def DepStdCondition_4 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauCardDepData K dep τ → Nonempty (DepSubmoduleSubgroupEquivDepData K dep τ)
def DepStdCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (finrankBound_7 : List (ι → ℝ≥0)) (M : ℤ), finrankBound_7.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), ValuationCondition R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ finrankBound_7, R.ScalarColumnImageDepCondition q ω
def DepPrimesCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (q : Nat.Primes) (Z : toLexInProof K dep → submoduleInProof_16) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) → SubgroupEquivSubmoduleCondition Z pt
    (fun v => Function.update v (zModGtSub K dep β (i + 1)) (v (zModGtSub K dep β (i + 1)) + u * v (zModGtSub K dep β i))) p δ) →
  SubgroupEquivSubmoduleCondition Z pt (depInProof_8 K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def DepPrimesCondition_4 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → R.DepLamCondition q m ∧
  (∀ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ≤ m * (3 * K.erImpl 60)) ∧
  LogDistCondition K q (R.mvPolynomialEqAeval q m)
def DepPrimesCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) (g : subgroupEquiv),
  subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π / 4) → UnivFilterCondition.LeadInlCarrier K.S R.I R.F g⁻¹ (10 * K.π) 1
def DepPrimesCondition_5 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m →
  UnivFilterCondition.SubgroupEquivBoxPminData K.S R.I (fun y => -logInProof_2 d q (R.mvPolynomialEqAeval q m) y) ((K.Q : ℝ) ^ 8 * K.lam * K.J) (K.erImpl 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def DepPrimesCondition_3 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → LamMatrixCondition_2 K q (R.mvPolynomialEqAeval q m) R.F
def DepPrimesCondition_7 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → DepMatrixCondition_5 K q (R.mvPolynomialEqAeval q m) R.F (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ)
def DepPrimesCondition_9 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → SubgroupEquivLogCondition K q (fun l => m * rangeInclusion K τ l) (R.mvPolynomialEqAeval q m) R.F
def DepPrimesCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.ScalarColumnImageDepCondition q ω →
  MatrixDepCondition K q (R.mvPolynomialEqAeval q m) R.F ω (R.subInProof_19 q m ω)
def DepPrimesCondition_8 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : subgroupEquiv), (∀ l, ω l ≠ τ l → z l = 0) →
  subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.subInProof_19 q m ω) (R.subInProof_19 q m ω) ≤ K.erImpl 10 * K.J
def DepPrimesCondition_10 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → (∀ l, τ l * K.J ≤ (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → subgroupEquiv, mv 0 = 1 ∧
  ∀ z, ExpLogCondition K q (fun l => m * rangeInclusion K τ l) z →
    subalgebraMvPolynomial (submoduleInProof_21 (mv z) R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π ∧ subalgebraMvPolynomial (submoduleInProof_21 (mv z) R.F) (G.finrankIdentity dep z R.F) K.π
def DepStdCondition_3 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauCardDepData K dep τ → ∀ (finrankBound_7 : List (ι → ℝ≥0)) (M : ℤ), finrankBound_7.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : DepPrimesMatrixDepData K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ finrankBound_7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralIdentityLogCondition_2 ω

end Arithmetic.E.RuleSystemTransfer

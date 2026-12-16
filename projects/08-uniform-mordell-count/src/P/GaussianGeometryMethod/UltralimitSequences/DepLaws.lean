import P.GaussianGeometryMethod.UltralimitSequences.AffineHeight
import P.GaussianGeometryMethod.UltralimitSequences.DistLePow

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure DepTauCardDepData (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (FamElimInrDepNilData dep) ≤ K.Q

def depInProof_3 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section depInProof_150
variable (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev DepMatrixCarrier : Type := FamElimInrDepNilData dep × Fin (K.Q ^ 13 + 1)
abbrev toLexInProof : Type := DepMatrixCarrier K dep ⊕ matrixInProof_2 dep
def rangeInclusion (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def zModGtSub (β : FamElimInrDepNilData dep) : ℕ → toLexInProof K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def logHeightLeFinrank_2 : toLexInProof K dep → ℝ
  | .inl x => K.realInProof_5 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.realInProof_5
  | .inr (_, true) => K.realInProof_2
def rangeInclusionDep (x : DepMatrixCarrier K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1.1) then depInProof_3 (G.FamElimInrDepNilData.matrixDep x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def aevalEqCoeff : toLexInProof K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr _, _) => 0
def depInProof_5 : toLexInProof K dep × Fin n → ℝ≥0
  | (.inl x, j) => rangeInclusionDep K dep τ (x, j)
  | (.inr (β, false), j) => depInProof_3 (G.FamElimInrDepNilData.matrixDep β) 0 j
  | (.inr (_, true), _) => 0
def algebraMapIdentity : matrixInProof_2 dep → toLexInProof K dep
  | (β, false) => zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β))
  | (β, true) => .inr (β, true)
def polynomialMvPolynomial (ω : ι → ℝ≥0) : matrixInProof_2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β) then depInProof_3 (G.FamElimInrDepNilData.matrixDep β) (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j else 0
  | ((_, false), _) => 0
def depInProof_19 (ω : ι → ℝ≥0) : toLexInProof K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => polynomialMvPolynomial K dep τ ω (x, j)
def depInProof_8 (u : ℤ) (v : toLexInProof K dep → ℤ) : toLexInProof K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def depInProof_11 (z : ι → ℤ) : (toLexInProof K dep → ℤ) → toLexInProof K dep → ℤ :=
  topBot (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)
def depInProof_21 (y : ι → ℤ) : (toLexInProof K dep → ℤ) → toLexInProof K dep → ℤ :=
  topBot (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : toLexInProof K dep)) (fun β => .inr (β, true)) fun β => y (G.FamElimInrDepNilData.submatrixIdentity β)

structure DepSubmoduleSubgroupEquivDepData where
  I : Finset MixedAlphabetIndex
  I' : Finset MixedAlphabetIndex
  Z : toLexInProof K dep → submoduleInProof_16
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x, DependsOn (Z (.inl x)) (I : Set MixedAlphabetIndex)
  dependsOnInr : ∀ x, DependsOn (Z (.inr x)) (I' : Set MixedAlphabetIndex)
  hElimGt : LocMeasureCondition Z (logHeightLeFinrank_2 K dep) 0
  depFilter : LocMeasureCondition (Z ∘ algebraMapIdentity K dep τ) (logHeightLeFinrank_2 K dep ∘ algebraMapIdentity K dep τ) 0
  inlDep : K.subsemiringMvPolynomial (Z ∘ Sum.inl) (rangeInclusionDep K dep τ) y₀ (K.erImpl 60) 100 1
  depInProof_9 : K.subsemiringMvPolynomial Z (aevalEqCoeff K dep τ) y₀ (K.erImpl 60) 100 1
  toPDet : K.SubmoduleSubmoduleConditionCondition_2 yp ∧ K.subsemiringMvPolynomial Z (depInProof_5 K dep τ) yp (K.erImpl 60) 100 1
  depMatrix : ∀ ω, K.subsemiringMvPolynomial (Z ∘ algebraMapIdentity K dep τ) (polynomialMvPolynomial K dep τ ω) (Θ ω) (K.erImpl 60) 100 1
  depInProof_16 : ∀ ω, K.subsemiringMvPolynomial Z (depInProof_19 K dep τ ω) (Θ ω) (K.erImpl 60) 100 1
variable {K dep τ}
def DepSubmoduleSubgroupEquivDepData.F (R : DepSubmoduleSubgroupEquivDepData K dep τ) : matrixInProof_2 dep → submoduleInProof_16 := R.Z ∘ algebraMapIdentity K dep τ
def DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).isUnitIffEval ((m : ℝ≥0) • R.y₀)
def DepSubmoduleSubgroupEquivDepData.subInProof_19 (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).isUnitIffEval ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure ValuationCondition (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.realInProof_2
  step : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) → SubgroupEquivSubmoduleCondition (A := A) (q := q) R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (zModGtSub K dep β (i + 1)) (v (zModGtSub K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (zModGtSub K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59)
def DepSubmoduleSubgroupEquivDepData.ScalarColumnImageDepCondition (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.scalarColumnImage q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def DepSubmoduleSubgroupEquivDepData.DepLamCondition (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SubgroupEquivSubmoduleCondition R.Z (R.mvPolynomialEqAeval q m) (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end depInProof_150

section Laws
variable (K : RealDepData d n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCondition : ι → ℕ) (Λ : A.X q) (F : matrixInProof_2 dep → submoduleInProof_16)
def ExpLogCondition (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def ExpLogCondition_2 (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ PrimrecConstCondition l
def LogDistCondition : Prop := Real.log (q : ℕ) * dist Λ L2Point.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def LamMatrixCondition_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.SubmoduleSubmoduleConditionCondition y → 0 ≤ e → UnivFilterCondition.NatDegreeBoundedDegreeCondition_2 K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -logInProof_2 d q Λ y ≤ K.erImpl 10 * K.J * radius y.shiftByNegFirstMoment + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.erImpl 40 * K.J
def DepMatrixCondition_5 (wittVector_4 : matrixInProof_2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.subsemiringMvPolynomial F ((N : ℝ≥0) • G.wt dep s t) y (N * K.erImpl 50) 10 (K.Q ^ 10) →
  N * (K.affineHeightImpl wittVector_4 (G.wt dep s t) - K.erImpl 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def SubgroupEquivLogCondition : Prop := ∀ z, ExpLogCondition_2 K q PrimrecConstCondition z →
  ∃ h : subgroupEquiv, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.erImpl 10 * K.J ∧ subalgebraMvPolynomial (submoduleInProof_21 h F) (G.finrankIdentity dep z F) K.π
def MatrixDepCondition (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.subsemiringMvPolynomial F (G.wt dep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) x (K.erImpl 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.shiftByNegFirstMoment + K.erImpl 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment - K.erImpl 10 * K.J * radius v.shiftByNegFirstMoment ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure DepPrimesMatrixDepData (K : RealDepData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : matrixInProof_2 dep → submoduleInProof_16
  wittVector_4 : matrixInProof_2 dep → ℝ
  PrimrecConstCondition : ι → ℕ
  mv : (ι → ℤ) → subgroupEquiv
  mem : q ∈ K.S.W
  integralIdentity : (A.pl q).integralIdentity Λ = 0
  hElimGt : LocMeasureCondition F wittVector_4 0
  size : ∀ α, wittVector_4 α ∈ K.S.sizes ∧ K.realInProof_2 ≤ wittVector_4 α
  completionIdentity : ∀ β, wittVector_4 (β, true) + K.realInProof_2 ≤ wittVector_4 (β, false)
  valuationBound : ∀ l, τ l * K.J ≤ PrimrecConstCondition l * Real.log (q : ℕ) ∧ PrimrecConstCondition l * Real.log (q : ℕ) ≤ 2 * K.J
  existsFilter : mv 0 = 1
  submoduleMatrixDep : ∀ z, ExpLogCondition K q PrimrecConstCondition z → subalgebraMvPolynomial (submoduleInProof_21 (mv z) F) (G.finrankIdentity dep z F) K.π
  evalBoundInProof : LogDistCondition K q Λ
  top : LamMatrixCondition_2 K q Λ F
  mvPolynomialInProof_4 : DepMatrixCondition_5 K q Λ F wittVector_4
  small : SubgroupEquivLogCondition K q PrimrecConstCondition Λ F

def valuationEqAeval_2 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ) (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N) : matrixInProof_2 dep → MixedSampleSpace → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.FamElimInrDepNilData.submatrixIdentity β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity β) * E (β, true) ω
abbrev matrixDep_5 (A : ArithmeticGaussianGeometry) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def DepCondition_2 {dep : ι → ℕ} (s t : FamElimInrDepNilData dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace DepPrimesMatrixDepData
variable {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)
abbrev IntegralIdentityLogCondition (z : ι → ℤ) : Prop := ExpLogCondition K a.q a.PrimrecConstCondition z
def IntegralIdentityLogCondition_2 (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).integralIdentity p = 0 ∧ MatrixDepCondition K a.q a.Λ a.F ω p ∧
  ∀ z, a.IntegralIdentityLogCondition z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.erImpl 10 * K.J
def SubringLamCondition (x : G.DepTightData dep (ι → ℤ)) : Prop := a.IntegralIdentityLogCondition x.y ∧ DepCondition_2 x.s x.t
def matrixDep_2 (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := polynomialInProof_2 d a.q (a.mv z • a.Λ) T
def specialisesElim (z : ι → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (b : ℝ) : matrixDep_5 A n (matrixInProof_2 dep) :=
  fun P E => (K.S.ζ' P (valuationEqAeval_2 a.q a.PrimrecConstCondition z E) (G.wt dep s t)).step b
def submoduleInProof_47 (T : A.M.Sub Unit) (U : matrixDep_5 A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.IsStepGenerated T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.EvalGtNcardCondition (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, ZModCondition ((P : ℕ) ^ n) a.F E (90 * K.π) → RealValuedLattice.rankDistance (A.red P T) (U P E) ≤ ϱ
def SubgroupEquivLocCondition (U : matrixDep_5 A n (matrixInProof_2 dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, IsUniformLocal (fun ω α => E α ω) →
  ∀ h : subgroupEquiv, (∀ α, moveVar h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure DepSubMembershipFinDepData where
  x : (FamElimInrDepNilData dep → ℝ≥0) → (FamElimInrDepNilData dep → ℝ≥0) → A.M.F
  subMembership : (FamElimInrDepNilData dep → ℝ≥0) → (FamElimInrDepNilData dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.IsFiniteStepGenerated (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SubmoduleSubmoduleConditionCondition_2 (x s t) ∧ K.subsemiringMvPolynomial a.F (G.wt dep s t) (x s t) (K.erImpl 60) 100 1 ∧
    d.D (x s t) ≤ K.affineHeightImpl a.wittVector_4 (G.wt dep s t) + K.erImpl 60 * K.lam * K.J ∧ radius (x s t).shiftByNegFirstMoment ≤ K.Q * K.lam ∧
    logInProof_2 d a.q a.Λ (x s t) ≤ 2 * K.erImpl 9 * K.lam * K.J
  subInProof : ∀ s t b, b * K.sig ≤ subMembership s t b ∧ subMembership s t b ≤ b * K.sig + 2 * K.erImpl 4
  valuationPrimesMulVecLin : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.erImpl 4 * K.J) ≤ polynomialInProof_2 d a.q a.Λ ((x s t).step (subMembership s t b))
variable {a}
def DepSubMembershipFinDepData.val (V : a.DepSubMembershipFinDepData) (x : G.DepTightData dep (ι → ℤ)) : A.M.Sub Unit :=
  cardPos_2 A (a.mv x.y) ((V.x x.s x.t).step (V.subMembership x.s x.t x.β))
def DepSubMembershipFinDepData.valuationBound_2 (V : a.DepSubMembershipFinDepData) (x : G.DepTightData dep (ι → ℤ)) : matrixDep_5 A n (matrixInProof_2 dep) := a.specialisesElim x.y x.s x.t (V.subMembership x.s x.t x.β)
end DepPrimesMatrixDepData

end Arithmetic.E.RuleSystemTransfer

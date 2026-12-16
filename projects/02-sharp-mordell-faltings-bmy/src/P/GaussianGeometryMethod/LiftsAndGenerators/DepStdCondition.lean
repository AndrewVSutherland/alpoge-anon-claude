import P.GaussianGeometryMethod.LiftsAndGenerators.PrimesSubgroupEquivCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)
open Arithmetic.E.RuleSystemTransfer (depInProof_3 DepCondition_2)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

section
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure RangeInclusionDepDepData : Prop where
  ringHomMembership_2 : ∀ l, 1 ≤ rangeInclusion K τ l ∧ rangeInclusion K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rangeInclusion K τ l ∧ rangeInclusion K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  top_mem : ∀ l, rangeInclusion K τ l ≤ top K τ l ∧ K.r₀ ≤ top K τ l ∧ top K τ l ≤ K.Q ^ 13 + 1 ∧
    (3 * K.x ≤ rangeInclusion K τ l * K.L → top K τ l = rangeInclusion K τ l)
  inlInjEqEq : ∀ β β' i i', i ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) → i' ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β') → zModGtSub K dep τ β i = zModGtSub K dep τ β' i' →
    β = β' ∧ i = i'
  hDepNeInr : ∀ β β' i, zModGtSub K dep τ β i ≠ .inr (β', true)
  hDepEqInl : ∀ x : DepMatrixCarrier K dep, (x.2 : ℕ) < top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) → zModGtSub K dep τ x.1 (top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) - x.2) = .inl x
  hDepEqInl_3 : ∀ β i (x : DepMatrixCarrier K dep), i ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) → zModGtSub K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.FamElimInrDepNilData.submatrixIdentity β)
  hDepEqAdd : ∀ β i, i ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) → logHeightLeFinrank_2 K dep τ (zModGtSub K dep τ β i) = K.realInProof_5 + i * K.L
  hDepIdentity_2 : ∀ β i j, i ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) → depInProof_5 K dep τ (zModGtSub K dep τ β i, j) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) i j
  hDepEqTop : ∀ β j, aevalEqCoeff K dep τ (algebraMapIdentity K dep τ (β, false), j) = depInProof_3 (G.FamElimInrDepNilData.matrixDep β) (top K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j
  lamBound_6 : ∀ (β : FamElimInrDepNilData dep) i, SubMembershipCondition (depInProof_3 (n := n) (G.FamElimInrDepNilData.matrixDep β) (i + 1)) (depInProof_3 (G.FamElimInrDepNilData.matrixDep β) i)
  kind : (∀ β i, i < top K τ (G.FamElimInrDepNilData.submatrixIdentity β) → IntMetricSpaceMulActionDepClass.int (zModGtSub K dep τ β i) = true) ∧
    ∀ α, IntMetricSpaceMulActionDepClass.int (algebraMapIdentity K dep τ α) = IntMetricSpaceMulActionDepClass.int α
  injectiveInProof_2 : Function.Injective (algebraMapIdentity K dep τ)
  hDepIdentity : ∀ ω, (∀ α j, depInProof_19 K dep τ ω (algebraMapIdentity K dep τ α, j) = polynomialMvPolynomial K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (algebraMapIdentity K dep τ) → depInProof_19 K dep τ ω x = 0
  card : Fintype.card (toLexInProof K dep) ≤ K.Q ^ 15 ∧ Fintype.card (DepMatrixCarrier K dep) ≤ K.Q ^ 15 ∧ Fintype.card (matrixInProof_2 dep) ≤ K.Q ^ 15
  size : ∀ x, K.CardNatAbsCondition (IntMetricSpaceMulActionDepClass.int x) (logHeightLeFinrank_2 K dep τ x) ∧ K.realInProof_2 ≤ logHeightLeFinrank_2 K dep τ x
  sum : ∑ x, (rangeInclusionDep K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (depInProof_5 K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (polynomialMvPolynomial K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure DepFinrankIdentityInlDepData : Prop where
  hDepEqFinrankIdentity : ∀ z v, depInProof_11 K dep τ z v ∘ Prod.map (algebraMapIdentity K dep τ) id = matrixDep_3 K dep z (v ∘ Prod.map (algebraMapIdentity K dep τ) id)
  hDepEqInl_2 : ∀ y v x c, depInProof_21 K dep y v (.inl x, c) = v (.inl x, c)
  hDepIdentity_4 : ∀ u y v, (∀ l I, I ≠ ∅ → y l I = 0) → updateTopUpdate (depInProof_8 K dep τ u) (depInProof_21 K dep y v) ∘ Prod.map (algebraMapIdentity K dep τ) id =
    matrixDep_3 K dep (fun l I => y l I * u ^ top K τ l) (updateTopUpdate (depInProof_8 K dep τ u) v ∘ Prod.map (algebraMapIdentity K dep τ) id)
  hDepIdentity_3 : ∀ u β, ∃ f : (DepMatrixCarrier K dep → ℤ) → ℤ, ∀ v, depInProof_8 K dep τ u v (algebraMapIdentity K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) * v (.inr (β, false))
structure DepLamAllDepData : Prop where
  topIdentity : valuationLtOne K.S (aevalEqCoeff K dep τ) (depInProof_5 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * valuationLtOne K.S (aevalEqCoeff K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  hDepLeLam : ∀ ω, valuationLtOne K.S (polynomialMvPolynomial K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  realInProof_19 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    valuationLtOne K.S (polynomialMvPolynomial K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  depInProof_13 : ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    valuationLtOne K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def DepCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → RangeInclusionDepDepData K dep τ
def DepCondition_4 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → DepFinrankIdentityInlDepData K dep τ
def DepCondition_5 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → DepLamAllDepData K dep τ
def DepCondition_8 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : toLexInProof K dep × Fin n → ℝ≥0,
    (∀ α j, a (algebraMapIdentity K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (algebraMapIdentity K dep τ) → a x = 0) ∧
    valuationLtOne K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.affineHeightImpl (logHeightLeFinrank_2 K dep τ ∘ algebraMapIdentity K dep τ) (G.wt dep s t) - 2 * K.erImpl 10 * K.lam * K.J) ≤
      ℓ * singleIdentityLeD K.S (fun x => (a x : ℝ)) fun x => (aevalEqCoeff K dep τ x : ℝ)
def DepStdCondition_4 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauCardDepData K dep τ → Nonempty (DepSubmoduleSubgroupEquivDepData K dep τ)
def NormFinrankDepCondition {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n) (q : Nat.Primes) (M : A.idealMvPowerSeries) : Prop :=
  ∀ (u : A.idealMvPowerSeries) (G : ℕ), u ∣ M → normFinrank (u ^ G) = G * normFinrank u ∧ G * (normFinrank u - K.S.memOfValuationLeOne) ≤ normFinrankPadicValInt q (u ^ G)
def DepStdCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (finrankBound_7 : List (ι → ℝ≥0)) (M : A.idealMvPowerSeries), finrankBound_7.length ≤ K.Q → M ≠ 0 →
  normFinrank M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), ValuationCondition R q m ∧ NormFinrankDepCondition K q M ∧ ∀ ω ∈ finrankBound_7, R.ScalarColumnImageDepCondition q ω
def DepPrimesCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (q : Nat.Primes) (Z : toLexInProof K dep × K.C → submoduleInProof_16) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) →
    SubgroupEquivSubmoduleCondition Z pt (updateTopUpdate (updateTop (zModGtSub K dep τ β (i + 1)) (zModGtSub K dep τ β i) u)) p δ) →
  SubgroupEquivSubmoduleCondition Z pt (updateTopUpdate (depInProof_8 K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def DepPrimesCondition_4 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → R.DepLamCondition q m ∧
  (∀ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.mvPolynomialEqAeval q m) (R.mvPolynomialEqAeval q m) ≤ m * (3 * K.erImpl 60)) ∧
  LogDistCondition K q (R.mvPolynomialEqAeval q m)
def DepPrimesCondition_2 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ) (g : subgroupEquiv),
  subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (updateTopUpdate (depInProof_8 K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
  K.S.ZModConditionSubmoduleCondition R.I₀ R.I R.F g (10 * K.π) 1
def ExplicitInequalitiesCondition : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.natDegreeNeEval_2 q).b T (R.mvPolynomialEqAeval q m) ≤ K.erImpl 11 * K.J * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def DepPrimesCondition_5 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m →
  K.S.SubgroupEquivBoxPminData R.I (fun y => -A.logInProof_2 q (R.mvPolynomialEqAeval q m) y) (fun l : Fin K.j₀ => R.h l) (K.erImpl 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.erImpl 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def DepPrimesCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → LamMatrixCondition_2 K q (R.mvPolynomialEqAeval q m) R.F
def DepPrimesCondition_7 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → DepMatrixCondition_5 K q (R.mvPolynomialEqAeval q m) R.F (logHeightLeFinrank_2 K dep τ ∘ algebraMapIdentity K dep τ)
def DepPrimesCondition_9 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → SubgroupEquivLogCondition K q (fun l => m * rangeInclusion K τ l) (R.mvPolynomialEqAeval q m) R.F
def DepPrimesCondition_6 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.ScalarColumnImageDepCondition q ω →
  MatrixDepCondition K q (R.mvPolynomialEqAeval q m) R.F ω (R.subInProof_19 q m ω)
def DepPrimesCondition_8 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : subgroupEquiv),
  (∀ l, ω l ≠ τ l ∨ top K τ l ≠ rangeInclusion K τ l → z l = 0) →
  subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.subInProof_19 q m ω) (R.subInProof_19 q m ω) ≤ K.erImpl 10 * K.J
def DepPrimesCondition_10 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.LamLowDepData → DepTauCardDepData K dep τ → ∀ (R : DepSubmoduleSubgroupEquivDepData K dep τ) (q : Nat.Primes) (m : ℕ), ValuationCondition R q m → (∀ l, τ l * K.J ≤ (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → subgroupEquiv, mv 0 = 1 ∧
  ∀ z, ExpLogCondition K q (fun l => m * rangeInclusion K τ l) 2 z → (∀ l, top K τ l ≠ rangeInclusion K τ l → z l = 0) ∧
    subalgebraMvPolynomial (submoduleInProof_21 (mv z) R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π ∧ subalgebraMvPolynomial (submoduleInProof_21 (mv z) R.F) (eNNRealIdentity (matrixDep_3 K dep z) R.F) K.π
def DepStdCondition_3 : Prop := ∀ {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → DepTauCardDepData K dep τ → ∀ (finrankBound_7 : List (ι → ℝ≥0)) (M : A.idealMvPowerSeries), finrankBound_7.length ≤ K.Q → M ≠ 0 →
  normFinrank M ≤ K.Q * K.J →
  ∃ a : DepPrimesMatrixDepData K dep τ, NormFinrankDepCondition K a.q M ∧ ∀ ω ∈ finrankBound_7, (∀ l, ω l = τ l ∨ ω l = 0) → a.IntegralIdentityLogCondition_2 ω

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

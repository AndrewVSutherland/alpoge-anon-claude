import P.GaussianGeometryMethod.UltralimitSequences.ResPrimes

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

def SubmoduleFamCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ),
    LocMeasureCondition Z z π → FamImpl S Z (π + ∑ α, 2 * Real.exp (n * S.memOfValuationLeOne - z α)) 0

def SubmoduleFamCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    FamImpl S Z p m → α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T → FamImpl S (submoduleInProof_42 Z α γ β χ) p (m + 2 * T)

def SubmoduleMatrixCondition_8 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → submoduleInProof_16) (p m m' : ℝ) (M : Matrix τ σ ℤ),
    FamImpl S Z p m → S.EvalGtNcardCondition m' (fun P => Function.Surjective
            (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVec) →
    FamImpl S (fun β ω => ∑ α, M β α * Z α ω) p (m + m')

def HeightTransferImpl : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (y y' : A.M.F), S.SubmoduleCondition y → S.SubmoduleCondition y' →
    S.EvalGtNcardCondition S.lamBinEntropy_2 fun P => A.scalarColumnImage P y y' ≤ S.η ∧
      dist (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') ≤ S.algebraicIndependentEqZero ∧
      dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.algebraicIndependentEqZero ∧
      conePairing (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ conePairing y y' + S.algebraicIndependentEqZero ^ 2 / 2

def SubmodulePrimesCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      submoduleInProof_16) (P : Nat.Primes) (E E' : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (p p' : ℝ) (a : σ × Fin n → ℝ≥0),
    P ∈ S.W → ZModCondition ((P : ℕ) ^ n) Z E p → ZModCondition ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.ζ P E a) (S.ζ P E' a) ≤ (∑ x, (a x : ℝ)) * S.binEntropyBound (p + p')

def PrimesSubmoduleCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.W → IsUniformLocal (fun ω α => E α ω) →
    dist (S.ζ P E a) (S.ζ P E b) = valuationLtOne S a b ∧ radius (S.ζ P E a) = valuationLtOne S a 0 ∧
      conePairing (S.ζ P E a) (S.ζ P E b) = singleIdentityLeD S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

def ArithmeticInlConditionCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    valuationLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

def SubmoduleSizesCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π p : ℝ) (α : σ) (j : Fin n) (ξ : ℝ≥0),
    z α ∈ S.sizes → SizedImpl (Z α) (z α) π → S.realInProof_14 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (⌈(ξ : ℝ) * S.naturalInProof_4⌉₊ + 1) ∧
      d.D y ≤ ξ * ((1 + S.hL) * ((j : ℕ) + 1) * S.κ * z α + S.reprInProof) ∧
      ∀ P ∈ S.W, ∀ E, ZModCondition ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFiltration P y) (S.ζ P E (Pi.single (α, j) ξ)) ≤ ξ * (S.eL + S.binEntropyBound (S.realInProof_14 + π + p)) + 2

def SubmoduleSizesCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π p : ℝ) (a : σ × Fin n → ℝ≥0) (r : ℕ),
    (∀ α, z α ∈ S.sizes ∧ SizedImpl (Z α) (z α) π) → (∀ x, ⌈(a x : ℝ) * S.naturalInProof_4⌉₊ + 1 ≤ r) →
    Fintype.card (σ × Fin n) * r ≤ S.ratFuncSubmodule → S.realInProof_14 + π + p ≤ 1 / 2 →
    ∃ y, A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (Fintype.card (σ × Fin n) * r) ∧ d.D y ≤ htKImpl S z a ∧
      SubmoduleFinrankBoundCondition S Z a y ((∑ x, (a x : ℝ)) * (S.eL + S.binEntropyBound (S.realInProof_14 + π + p)) + Fintype.card (σ × Fin n) *
          (2 + S.algebraicIndependentEqZero)) p
        (2 * htKImpl S z a / S.η)

def ArithmeticInlConditionCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), SubAppCondition_2 S (fun P E => S.ζ P E a) ∧ SubAppCondition_2 S fun P E => S.ζ' P E a

def SubmoduleCondition_23 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ), ZModConditionDistCondition S Z w y e p m → e ≤
          e' → p' ≤ p → m ≤ m' → ZModConditionDistCondition S Z w y e' p' m'

def SubmoduleCondition_37 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ), ZModConditionDistCondition S Z w y e p m →
          ZModConditionDistCondition S Z (fun P E => (w P E).shiftByNegFirstMoment) y.shiftByNegFirstMoment e p m

def SubmoduleLocCondition_7 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ), ZModConditionDistCondition S Z w y e p m → SubAppCondition_2 S w →
          (∀ α, Loc (Z α)) →
    S.EvalGtNcardCondition m fun P => ∀ (g : subgroupEquiv) E, ZModCondition ((P : ℕ) ^ n) (submoduleInProof_21 g Z) E p →
        dist (A.reduceFiltration P (g • y)) (w P E) ≤ e

def SubmoduleSubgroupEquivCondition_6 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (g : subgroupEquiv), ZModConditionDistCondition S Z w y e p m →
          SubAppCondition_2 S w → (∀ α, Loc (Z α)) → ZModConditionDistCondition S (submoduleInProof_21 g Z) w (g • y) e p m

def SubmoduleCondition_33 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → submoduleInProof_16) (π : ℝ),
          ZModConditionDistCondition S Z w y e p m → subalgebraMvPolynomial Z Z' π → ZModConditionDistCondition S Z' w y e (p - π) m

def SubmoduleDistCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
          ZModConditionDistCondition S Z w y e p m → dist y' y ≤ e' → ZModConditionDistCondition S Z w y' (e + e') p m

def SubmoduleDistCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolynomialIsAlgebraicCondition A n σ) (e' : ℝ), ZModConditionDistCondition S Z w y e p m →
    (∀ P ∈ S.W, ∀ E, IsUniformLocal (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        ZModConditionDistCondition S Z w' y (e + e') p m

def SubmodulePrimesCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → submoduleInProof_16) (Y : τ → submoduleInProof_16) (v : MvPolynomialIsAlgebraicCondition A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    ZModConditionDistCondition S Y v y e p m →
    S.EvalGtNcardCondition m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    ZModConditionDistCondition S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

def SubmoduleCondition_34 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolynomialIsAlgebraicCondition A n σ) (y' : A.M.F) (e' m' : ℝ),
    ZModConditionDistCondition S Z w y e p m → ZModConditionDistCondition S Z w' y' e' p m' → S.SubmoduleCondition y → S.SubmoduleCondition y' →
    ZModConditionDistCondition S Z (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.algebraicIndependentEqZero) p (m + m' + S.lamBinEntropy_2)

def SubmoduleMCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ →
      submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (w' : MvPolynomialIsAlgebraicCondition A n σ) (y' : A.M.F) (e' m' m'' : ℝ),
    ZModConditionDistCondition S Z w y e p m → ZModConditionDistCondition S Z w' y' e' p m' → S.SubmoduleCondition y → S.SubmoduleCondition y' → FamImpl S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    ∃ P ∈ S.W, ∃ E, IsUniformLocal (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.algebraicIndependentEqZero

def SubmoduleCondition_44 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SubmoduleFinrankBoundCondition S Z a y e p m → SubmoduleFinrankBoundCondition S Z a y.shiftByNegFirstMoment e p m

def SubmoduleRangeCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (i : τ ↪ σ) (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0)
      (y : A.M.F) (e p m : ℝ),
    SubmoduleFinrankBoundCondition S (Z ∘ i) (fun x => a (i x.1, x.2)) y e p m → (∀ x, x.1 ∉ Set.range i → a x = 0) →
        SubmoduleFinrankBoundCondition S Z a y e p m

def SubmoduleExpCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (α γ : σ) (β χ : ℤ) (T : ℝ),
    α ≠ γ → β ≠ 0 → |(β : ℝ)| ≤ Real.exp T →
        (∀ l, subMembership (fun j => a (α, j)) l ≤ subMembership (fun j => a (γ, j)) l) →
    (SubmoduleFinrankBoundCondition S Z a y e p m → SubmoduleFinrankBoundCondition S (submoduleInProof_42 Z α γ β χ) a y e p (m + 2 * T)) ∧
      (SubmoduleFinrankBoundCondition S (submoduleInProof_42 Z α γ β χ) a y e p m → SubmoduleFinrankBoundCondition S Z a y e p (m + 2 * T))

def SubmoduleExpCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (β : σ → ℤ) (T : ℝ),
    SubmoduleFinrankBoundCondition S Z a y e p m → ∏ α, β α ≠ 0 → |((∏ α, β α : ℤ) : ℝ)| ≤ Real.exp T →
    SubmoduleFinrankBoundCondition S (fun α ω => β α * Z α ω) a y e p (m + 2 * T)

def SubmoduleCondition_45 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    SubmoduleFinrankBoundCondition S Z a y e p m → SubmoduleFinrankBoundCondition S Z b y' e' p m' → S.SubmoduleCondition y → S.SubmoduleCondition y' →
    SubmoduleFinrankBoundCondition S Z (a + b) (y ⊞₂ y') (e + e' + S.algebraicIndependentEqZero) p (m + m' + S.lamBinEntropy_2)

def SubmoduleCondition_31 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0),
    SubmoduleFinrankBoundCondition S Z a y e p m → SubmoduleFinrankBoundCondition S Z (ξ • a) (ξ • y) (ξ * e) p m

def SubmoduleMCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SubmoduleFinrankBoundCondition S Z a y e p m → SubmoduleFinrankBoundCondition S Z b y' e' p m' → S.SubmoduleCondition y → S.SubmoduleCondition y' → FamImpl S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |dist y y' - valuationLtOne S a b| ≤ e + e' + S.algebraicIndependentEqZero ∧
      |conePairing y y' - singleIdentityLeD S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
               e * valuationLtOne S b 0 + e' * radius y + S.algebraicIndependentEqZero ^ 2 / 2

def SubmodulePrimesCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (w : MvPolynomialIsAlgebraicCondition A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (mvPolynomialPowerSeries : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.W, LipschitzWith 1 (mvPolynomialPowerSeries P)) → (∀ P ∈ S.W, ∀ x, A.reduceFiltration P (f x) = mvPolynomialPowerSeries P (A.reduceFiltration P x)) →
    ZModConditionDistCondition S Z w y e p m → ZModConditionDistCondition S Z (fun P E => mvPolynomialPowerSeries P (w P E)) (f y) e p m

def SubmoduleMCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    SubmoduleFinrankBoundCondition S Z a y e p m → SubmoduleFinrankBoundCondition S Z b y' e' p m' → S.SubmoduleCondition y → S.SubmoduleCondition y' → FamImpl S Z p m'' →
    m + m' + m'' + S.lamBinEntropy_2 < S.W.card →
    |conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment - singleIdentityLeD S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
             e * valuationLtOne S b 0 + e' * radius y + S.algebraicIndependentEqZero ^ 2 / 2 + e * e'

def SubmoduleMCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    SubmoduleFinrankBoundCondition S Z a y e p m → FamImpl S Z p m'' → m + m'' < S.W.card →
    |radius y - valuationLtOne S a 0| ≤ e ∧ |radius y.shiftByNegFirstMoment - valuationLtOne S a 0| ≤ e ∧ |y.firstMoment| ≤ e

def SubmoduleCondition_43 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m : ℝ),
    SubmoduleFinrankBoundCondition S Z a y e p m → ZModConditionDistCondition S Z (fun P E => S.ζ' P E a) y (e + S.eXImpl * ∑ x, (a x : ℝ)) p m

def SubgroupEquivSupportMonomial : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (y : A.M.F) (R : ℕ) (g : subgroupEquiv), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R →
    A.IsFiniteStepGenerated (g • y) ∧ BinaryForms.IsIntegerStepWithin (g • y) R ∧ d.D (g • y) = d.D y

def SupportMonomialCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (y : A.M.F) (R k : ℕ), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R →
    A.IsFiniteStepGenerated ((k : ℝ≥0) • y) ∧ BinaryForms.IsIntegerStepWithin ((k : ℝ≥0) • y) (k * R) ∧ d.D ((k : ℝ≥0) • y) ≤ k * d.D y

def HeightTransferSubmoduleCondition : Prop :=
  SubmoduleFamCondition_4 ∧ SubmoduleFamCondition_3 ∧ SubmoduleMatrixCondition_8 ∧ HeightTransferImpl ∧ SubmodulePrimesCondition_2 ∧ PrimesSubmoduleCondition ∧ ArithmeticInlConditionCondition ∧ SubmoduleSizesCondition_2 ∧ SubmoduleSizesCondition ∧ ArithmeticInlConditionCondition_3 ∧
  SubmoduleCondition_23 ∧ SubmoduleCondition_37 ∧ SubmoduleLocCondition_7 ∧ SubmoduleSubgroupEquivCondition_6 ∧ SubmoduleCondition_33 ∧ SubmoduleDistCondition_2 ∧ SubmoduleDistCondition_3 ∧ SubmodulePrimesCondition_3 ∧ SubmoduleCondition_34 ∧
      SubmoduleMCondition_2 ∧
  SubmoduleCondition_44 ∧ SubmoduleRangeCondition ∧ SubmoduleExpCondition_2 ∧ SubmoduleExpCondition_4 ∧ SubmoduleCondition_45 ∧ SubmoduleCondition_31 ∧ SubmoduleMCondition_3 ∧ SubmoduleMCondition_4 ∧ SubmoduleCondition_43 ∧
      SubmodulePrimesCondition_4 ∧ SubmoduleMCondition ∧ SubgroupEquivSupportMonomial ∧ SupportMonomialCondition_4

def SubmoduleContainsSpecialLinear_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ),
    PowBoundAddBoundLamSqLeData S b J t → ContainsSpecialLinearImpl n b C S.c₀ J t → LocMeasureCondition Z z π → (∀ α, t ^ 2 ≤ z α) → (Fintype.card σ : ℝ) ≤ J →
    FamImpl S Z (π + J⁻¹) 0

def SubmoduleContainsSpecialLinear_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → submoduleInProof_16) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    PowBoundAddBoundLamSqLeData S b J t → ContainsSpecialLinearImpl n b C S.c₀ J t → (∀ α, z α ∈ S.sizes ∧ SizedImpl (Z α) (z α) π) → π ≤
            J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y ⌊t ^ (b + 16)⌋₊ ∧ S.SubmoduleCondition y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α +
          (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      SubmoduleFinrankBoundCondition S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

def ArithmeticInlConditionCondition_2 : Prop := SubmoduleContainsSpecialLinear_4 ∧ SubmoduleContainsSpecialLinear_3

end Arithmetic.E.InlCondition

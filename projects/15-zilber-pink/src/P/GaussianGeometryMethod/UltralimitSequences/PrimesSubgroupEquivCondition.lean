import P.GaussianGeometryMethod.UltralimitSequences.AffineHeight

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

def LamExpCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), submoduleInProof_22 S b C J t Q →
  4000 ≤ t ∧ t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) ∧
    Real.exp (-t) ≤ J⁻¹
def SubmoduleCondition_52 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), submoduleInProof_22 S b C J t Q → (insertRangeSubmodule S b J t Q).LamLowDepData
def SubmoduleCondition_58 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), submoduleInProof_22 S b C J t Q → (insertRangeSubmodule S b J t Q).StdSubmoduleCondition
def SubmoduleCondition_57 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), submoduleInProof_22 S b C J t Q → (insertRangeSubmodule S b J t Q).SubmoduleExpCondition_7
def SubmoduleCondition_59 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : PrimesPminLogPminData d n) (b C : ℕ) (J t : ℝ) (Q : ℕ), submoduleInProof_22 S b C J t Q → (insertRangeSubmodule S b J t Q).SubmoduleExpCondition_12

structure LowMidMonoBotData {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n) : Prop where
  low : ∀ c y, K.SubmoduleCondition_8 c y → c ≤ K.Q ^ 60 → K.S.SubmoduleCondition y
  mid : ∀ c y, K.SubmoduleCondition_8 c y → c ≤ K.Q ^ 10 → K.SubmoduleSubmoduleConditionCondition y
  submoduleCondition_6 : ∀ y, K.SubmoduleSubmoduleConditionCondition y → K.S.SubmoduleCondition y
  mono : ∀ c c' y, K.SubmoduleCondition_8 c y → c ≤ c' → K.SubmoduleCondition_8 c' y
  mv : ∀ (g : subgroupEquiv) y, A.IsFiniteStepGenerated y → d.D (g • y) = d.D y ∧ radius (g • y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment ∧ (∀ c, K.SubmoduleCondition_8 c y → K.SubmoduleCondition_8 c (g • y)) ∧
    (K.SubmoduleSubmoduleConditionCondition_2 y → K.SubmoduleSubmoduleConditionCondition_2 (g • y)) ∧ (K.SubmoduleSubmoduleConditionCondition y → K.SubmoduleSubmoduleConditionCondition (g • y))
  box : ∀ c c' y y', K.SubmoduleCondition_8 c y → K.SubmoduleCondition_8 c' y' → c + c' ≤ K.Q ^ 60 → K.SubmoduleCondition_8 (c + c' + 1) (y ⊞₂ y')
  smul : ∀ (N : ℕ) c y, K.SubmoduleCondition_8 c y → K.SubmoduleCondition_8 (N * c) ((N : ℝ≥0) • y)
  cardGt_2 : ∀ y, A.IsFiniteStepGenerated y → K.SubmoduleSubmoduleConditionCondition_2 y → K.SubmoduleCondition_8 1 ((K.k : ℝ≥0) • y)
  step : ∀ c y (l : ℤ), K.SubmoduleCondition_8 c y → A.IsStepGenerated (y.step l) ∧ -d.deg (y.step l) ≤ c * K.D₀
  ind : ∀ (N : ℕ) T x, A.IsStepGenerated T → -d.deg T ≤ (K.Q : ℝ) ^ 9 * K.D₀ → N ≤ K.ρ → K.SubmoduleCondition_8 1 x →
    K.SubmoduleSubmoduleConditionCondition ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) ∧ K.SubmoduleSubmoduleConditionCondition (x ⊞₂ (N : ℝ≥0) • L2Filtration.ofLatticeElement T)
  zero : K.SubmoduleCondition_8 0 0
def ArithmeticCondition_8 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n), K.LamLowDepData → LowMidMonoBotData K

structure MonoSubgroupEquivLocBotData {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n) (σ : Type) [Fintype σ] [DecidableEq σ] : Prop where
  mono : ∀ (Z : σ → submoduleInProof_16) a y e e' i i' c c', K.subsemiringMvPolynomial Z a y e i c → e ≤ e' → i' ≤ i → c ≤ c' → K.subsemiringMvPolynomial Z a y e' i' c'
  mv : ∀ (Z : σ → submoduleInProof_16) a y e i c (g : subgroupEquiv), (∀ α, Loc (Z α)) → K.subsemiringMvPolynomial Z a y e i c → K.subsemiringMvPolynomial (submoduleInProof_21 g Z) a (g • y) e i c
  off : ∀ (Z Z' : σ → submoduleInProof_16) a y e i c, subalgebraMvPolynomial Z Z' K.π → K.subsemiringMvPolynomial Z a y e (i + 1) c → K.subsemiringMvPolynomial Z' a y e i c
  box : ∀ (Z : σ → submoduleInProof_16) a b y y' e e' i c c', K.subsemiringMvPolynomial Z a y e i c → K.subsemiringMvPolynomial Z b y' e' i c' → c + c' ≤ K.Q ^ 60 →
    K.subsemiringMvPolynomial Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1)
  smul : ∀ (Z : σ → submoduleInProof_16) a y e i c (N : ℕ), K.subsemiringMvPolynomial Z a y e i c → K.subsemiringMvPolynomial Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c)
  cardGt_2 : ∀ (Z : σ → submoduleInProof_16) a y e i, K.SubmoduleSubmoduleConditionCondition_2 y → K.subsemiringMvPolynomial Z a y e i 1 → K.subsemiringMvPolynomial Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1
  zero : ∀ (Z : σ → submoduleInProof_16) i, K.subsemiringMvPolynomial Z 0 0 0 i 0
  ext : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → σ) (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) b y e i c,
    Function.Injective f → (∀ β j, a (f β, j) = b (β, j)) → (∀ x, x.1 ∉ Set.range f → a x = 0) →
    K.subsemiringMvPolynomial (Z ∘ f) b y e i c → K.subsemiringMvPolynomial Z a y e i c
  levelInProof : ∀ (Z : σ → submoduleInProof_16) a y e i c, K.subsemiringMvPolynomial Z a y e i c → UnivFilterCondition.NatDegreeBoundedDegreeCondition_2 K.S Z y e (i * K.π) (c * K.μ)
def ArithmeticCondition_7 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n), K.LamLowDepData → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], MonoSubgroupEquivLocBotData K σ

def SubgroupEquivCardCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z Z' : σ → submoduleInProof_16) (z : σ → ℝ) (g : subgroupEquiv),
  LocMeasureCondition Z z 0 → (∀ α, K.realInProof_2 ≤ z α) → Fintype.card σ ≤ K.Q ^ 15 →
  FamImpl K.S Z K.π 0 ∧ FamImpl K.S Z (10 * K.π) 0 ∧ (subalgebraMvPolynomial (submoduleInProof_21 g Z) Z' K.π → FamImpl K.S Z' (10 * K.π) 0)
def FamDistCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' : ℝ)
  (i i' c c' : ℕ), FamImpl K.S Z (10 * K.π) 0 → K.subsemiringMvPolynomial Z a y e i c → K.subsemiringMvPolynomial Z b y' e' i' c' → 10 ≤ i → 10 ≤ i' → c + c' ≤ K.Q ^ 59 →
  |dist y y' - valuationLtOne K.S a b| ≤ e + e' + 1 ∧
  |conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment - singleIdentityLeD K.S (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤ e * valuationLtOne K.S b 0 + e' * (valuationLtOne K.S a 0 + 2 * e) + 1 ∧
  |radius y.shiftByNegFirstMoment - valuationLtOne K.S a 0| ≤ e ∧ |y.firstMoment| ≤ e ∧ valuationLtOne K.S a a = 0

def TopBotCondition_5 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n), K.LamLowDepData → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ) (c : B → ℤ)
  (Z : σ → submoduleInProof_16) (z : σ → ℝ), SubmoduleLiftCondition top bot → Fintype.card B ≤ K.Q → LocMeasureCondition Z z 0 →
  (∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.realInProof_2) ≤ Real.exp (z (top β))) →
  ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (topBot top bot c) Z) (K.π / 4)
def TopBotCondition_6 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B] (top bot : B → σ)
  (c : B → ℤ) (Z : σ → submoduleInProof_16) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), SubmoduleLiftCondition top bot →
  (∀ β, c β = 0 ∨ ∀ l, subMembership (fun j => a (top β, j)) l ≤ subMembership (fun j => a (bot β, j)) l) →
  (K.subsemiringMvPolynomial (eNNRealIdentity (topBot top bot c) Z) a y e i m ↔ K.subsemiringMvPolynomial Z a y e i m)
def DepCondition_10 : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (F : matrixInProof_2 dep → submoduleInProof_16)
  (z : ι → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F) (e : ℝ) (i m : ℕ), (∀ β, s β ≤ t β ∨ z (G.FamElimInrDepNilData.submatrixIdentity β) = 0) →
  (K.subsemiringMvPolynomial (G.finrankIdentity dep z F) (ξ • G.wt dep s t) y e i m ↔ K.subsemiringMvPolynomial F (ξ • G.wt dep s t) y e i m)
def PrimesLocCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_16) (pt : A.X q), (∀ α, Loc (Z α)) →
  SubgroupEquivSubmoduleCondition Z pt id 0 0 ∧ (∀ φ p δ p' δ', SubgroupEquivSubmoduleCondition Z pt φ p δ → p ≤ p' → δ ≤ δ' → SubgroupEquivSubmoduleCondition Z pt φ p' δ') ∧
  (∀ φ φ' p δ p' δ', SubgroupEquivSubmoduleCondition Z pt φ p δ → SubgroupEquivSubmoduleCondition Z pt φ' p' δ' → SubgroupEquivSubmoduleCondition Z pt (φ' ∘ φ) (p + p') (δ + δ')) ∧
  ∀ φ p δ (pt' : A.X q), SubgroupEquivSubmoduleCondition Z pt φ p δ → SubgroupEquivSubmoduleCondition Z pt' φ p (δ + 2 * dist pt pt')
def StdLogCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (K : RealDepData d n), K.Std → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → submoduleInProof_16) (z : σ → ℝ) (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F),
  K.SubmoduleFactorialBoundCardSizesData Z z α γ a y → K.S.EvalGtNcardCondition K.μ fun q => ∀ m : ℕ, m * Real.log (q : ℕ) + z γ + K.realInProof_2 ≤ z α →
    m * Real.log (q : ℕ) ≤ K.J → SubgroupEquivSubmoduleCondition (A := A) (q := q) Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • y))
      (fun v => Function.update v α (v α + ((q : ℕ) : ℤ) ^ m * v γ)) (K.π / (K.Q : ℝ) ^ 20) (m * K.erImpl 59)

def PrimesSubCondition_2 : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (C J δ X Y : ℝ) (q : Nat.Primes) (Λ p : A.X q) (x : A.M.F)
  (T : A.M.Sub Unit) (R k : ℕ), d.LogPrimesLogCondition C → 1 ≤ R → k ≤ R → A.IsFiniteStepGenerated x → BinaryForms.IsIntegerStepWithin x R → A.IsStepGenerated T → (A.pl q).integralIdentity Λ = 0 →
  (A.pl q).integralIdentity p = 0 → 0 ≤ J → 0 ≤ δ → Real.log (q : ℕ) * dist p Λ ≤ J * (radius x.shiftByNegFirstMoment + δ) →
  Real.log (q : ℕ) * (A.pl q).b x Λ + J * conePairing x.shiftByNegFirstMoment x.shiftByNegFirstMoment - δ * J * radius x.shiftByNegFirstMoment ≤ Real.log (q : ℕ) * (A.pl q).b x p →
  -logInProof_2 d q Λ (x ⊞₂ (k : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ X → logInProof_2 d q Λ x ≤ Y →
  k * polynomialInProof_2 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.shiftByNegFirstMoment + k))
def PrimesSubgroupEquivCondition : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (J c toFunFinsupp eL eg : ℝ) (q : Nat.Primes) (Λ p : A.X q) (g : subgroupEquiv)
  (x x' : A.M.F) (S K : A.M.Sub Unit), A.IsStepGenerated S → A.IsStepGenerated K → (A.pl q).integralIdentity p = 0 → 0 ≤ J →
  (S ⊔ K) ⊓ x.step c ≤ K → S ≤ x'.step 0 →
  (∀ T, T = S ⊔ K ∨ T = S ⊓ K → polynomialInProof_2 d q p T ≤ J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment + toFunFinsupp) →
  (∀ T, polynomialInProof_2 d q Λ T + J * conePairing (L2Filtration.ofLatticeElement T).shiftByNegFirstMoment x.shiftByNegFirstMoment - eL ≤ polynomialInProof_2 d q p T) → Real.log (q : ℕ) * dist (g • p) p ≤ eg →
  boundConditionPrimesLog A q S K ≤ J * c * RealValuedLattice.rel S K - polynomialInProof_2 d q (g • Λ) S - polynomialInProof_2 d q Λ K + 4 + 2 * toFunFinsupp + 2 * eL + eg +
    J * (dist (g • x) x + 2 * dist x x')

end Arithmetic.E.RuleSystemTransfer

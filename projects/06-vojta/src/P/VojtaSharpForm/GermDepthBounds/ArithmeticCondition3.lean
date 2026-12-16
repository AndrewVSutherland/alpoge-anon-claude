import P.AbcPolynomialMethod.AbcStatements.NumberFieldIdealSheafDataCondition
import P.BombieriLangHeights.ExplicitTowerBounds.Depth

noncomputable section
namespace Arithmetic.ErrSizeTheory
open AbcStatement AlgebraicGeometry NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.V.SharpForm Arithmetic.CompleteVarieties
open Arithmetic.CompleteVarieties.IdealSheafHeights Arithmetic.TowerFactorials Variety Real

def existsLogCard (g : ℕ) : ℕ := 10 ^ 10 * (g + 2) ^ 2
def sizeDim_2 (g : ℕ) : ℕ := size (existsLogCard g + dimInProof (g + 1) 2)
def sizeDimLog (g n : ℕ) : ℕ := sizeDim_2 g + (Nat.log 2 (n + 1) + 1)
def uNeFinrank (g : ℕ) : ℕ := 2 ^ (sizeDim_2 g + 1)
def logSize_2 (g : ℕ) : ℕ+ := logInProof 1 (size (g + 1 + dimInProof (g + 1) 5))
def logLogSize (g : ℕ) : ℕ+ := logInProof (logSize_2 g) (size (uNeFinrank g + dimInProof (uNeFinrank g) 4)) *
  (logSize_2 g ^ (g + 1) * logInProof (logSize_2 g) (size (uNeFinrank g + dimInProof (uNeFinrank g) 5))) *
    logInProof (logSize_2 g) (size (g + 1 + dimInProof (g + 1) 5))
def towerFactorial_2 (g n : ℕ) : ℕ := tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] g (sizeDimLog g n) + 1) ^ 5)

def ValuationSubringDenCondition {K : Type} [Field K] [CharZero K] {n s r : ℕ} (D : Fin n → Derivation ℚ K K) (Φ : Set K)
    (t : Fin s → K) (φ κ : K) (c : ℚ≥0) (h j : Fin r → K) : Prop :=
  (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 → ∀ O : ValuationSubring K, ArithmeticCondition_2 O t → ∃ (u : Fin n → K) (i : Fin r),
    let b := (κ / (φ * j l)) ^ c.den * h i ^ c.num * matrixDet_2 D u ^ c.den
    (∀ a, u a ∈ Φ) ∧ matrixDet_2 D u ∈ Φ ∧ b ∈ Φ ∧ 1 ≤ O.valuation b

def NumberFieldBasisCondition_17 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s)
  (aevalEqPolynomial : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.Divisor) (φ κ : V.K) (i : Fin (q + 1))
  (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin g → V.K), 𝒜.CardNatAbsCondition g → (∃ x, x ∈ (𝒜.U i).1) →
  (∀ a b, aevalEqPolynomial b (𝒜.τ a) = if a = b then 1 else 0) → K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ) → AlgOfSize g 𝒜.τ φ →
  𝒜.GroundMvPolynomialMonicDownData g K i κ → ValuationSubringIsDivisorial_2 Y c W → c.num + c.den ≤ g → RegAtCondition_2 Y (𝒜.U i) h →
  RegAtCondition_2 W (𝒜.U i) j → (∀ l, AlgOfSize g 𝒜.τ (h l) ∧ AlgOfSize g 𝒜.τ (j l)) →
    ValuationSubringDenCondition aevalEqPolynomial {f | AlgOfSize (size (existsLogCard g)) 𝒜.τ f} (𝒜.t i) φ κ c h j

def NumberFieldGermCondition_11 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (a L s r : ℕ) (Φ : Set 𝒢.K)
  (t : Fin s → 𝒢.K) (φ κ : 𝒢.K) (c : ℚ≥0) (h j : Fin r → 𝒢.K) (w : Place F) (N : ℕ+), 𝒢.IntermediateFieldValMaskMaskData a 2 L 0 → Φ.Finite →
  s + Φ.ncard ≤ a → (∀ u ∈ Φ, 𝒢.CoeffEvalCondition 2 L u) → (∀ i, t i ∈ Φ) → φ ∈ Φ → κ ∈ Φ → (∀ i, h i ∈ Φ ∧ j i ∈ Φ) →
  ValuationSubringDenCondition 𝒢.D Φ t φ κ c h j → (∀ i, w.norm (𝒢.z.val (t i)) ≤ w.bound N) →
    𝒢.LogNormCondition Φ (logInProof N (size (L + dimInProof a 4))) w (-log (w.norm (𝒢.z.val κ / 𝒢.z.val φ)) +
      (-(c : ℝ) * log (⨆ i, w.norm (𝒢.z.val (h i))) + log (⨆ i, w.norm (𝒢.z.val (j i))) - w.logNorm))

def ErrSizeCondition : Prop := ∀ e err, NumberFieldGermCondition_3 e err →
  ErrSizeTheory.NumberFieldDimCondition_2 (fun g n d => e g (sizeDimLog g n) d + size (uNeFinrank g + dimInProof (uNeFinrank g) 3))
    fun g n d L => err g (sizeDimLog g n) d L + d * (1 + 2 * log (logLogSize g : ℕ))

def SizeDimCondition_2 : Prop := ∀ g n d, let c := size (uNeFinrank g + dimInProof (uNeFinrank g) 3) + 2 * Nat.log 2 (logLogSize g) + 4
  towerFactorial_2 g n + c ≤ towerInProof_7 g n ∧ towerInProof (g + d) (sizeDimLog g n) + (d + 1) * c ≤ towerInProof_7 (g + d) n ∧
    towerInProof_7 (g + d) g ≤ towerInProof_4 (g + d)

def DepthCondition_4 : Prop := NumberFieldAffineOpensCondition_4 → DivisorialModels.PairFilterLogUpdateCommData → LamSizeCondition →
  (∀ g, PairValuationSubringCondition (g + 1) (rankLePow (g + 1))^[99 ^ 2 * (2 * (g + 1) + 1)]) → NumberFieldBasisCondition_17
def DepthCondition_3 : Prop := NumberFieldPlaceCondition → CharZeroGermCondition → SharpForm.NumberFieldGermCondition → NumberFieldGermCondition_11
def TowerSizeCondition_2 : Prop := NumberFieldPlaceCondition → NumberFieldDimCondition → CharZeroGermCondition → NumberFieldPointCondition_3 → NumberFieldBasisCondition_10 → CharZeroGermCondition_5 →
  TowerFactorials.CharZeroAlgebraicIndependent → NumberFieldGermCondition_7 → SharpForm.NumberFieldGermCondition_4 → SharpForm.NumberFieldGermCondition_2 → NumberFieldBasisCondition_17 → NumberFieldGermCondition_11 →
  ErrSizeCondition
def TowerSizeCondition : Prop := GrowthSteps.MonotoneConditionCondition → SizeDimCondition_2
def TowerSizeCondition_3 : Prop := SizeDimCondition_2 →
  ((ErrSizeTheory.NumberFieldDimCondition_2 (fun g n d => towerInProof (g + d) (sizeDimLog g n) + size (uNeFinrank g + dimInProof (uNeFinrank g) 3))
      fun g n d L => L + towerInProof (g + d) (sizeDimLog g n) + d * (1 + 2 * log (logLogSize g : ℕ))) →
    ErrSizeTheory.ArithmeticCondition_32 ∧ ArithmeticCondition_60 towerInProof_4) ∧
  ((ErrSizeTheory.NumberFieldDimCondition_2 (fun g n _ => towerFactorial_2 g n + size (uNeFinrank g + dimInProof (uNeFinrank g) 3)) fun g n d L =>
      towerFactorial_2 g n * (d * (1 + log d) ^ towerFactorial_2 g n + L) + d + d * (1 + 2 * log (logLogSize g : ℕ))) →
    TowerLogCondition_2)
def RulesConditionUniformCondition : Prop := NumberFieldPlaceCondition → CompleteVarieties.NumberFieldEqnConditionCondition → NumberFieldCondition_9 → NumberFieldDimCondition → RankDimCondition →
  NumberFieldCharZeroCondition → NumberFieldAdjoinCondition → CompleteVarieties.NumberFieldAffineOpensCondition → ClosedsSupportIdentityCondition → IdealSheafDataSupportCondition →
  IdealSheafHeights.NumberFieldAffineOpensCondition → ∀ G₀, NumberFieldPointCondition G₀ → TowerLogCondition_2 → NumberFieldIdealSheafDataCondition_8
def ArithmeticCondition_366 : Prop := GrowthSteps.MonotoneConditionCondition → ∀ g j, expFactorialFactorial g j ≤ threeFold g j

end Arithmetic.ErrSizeTheory

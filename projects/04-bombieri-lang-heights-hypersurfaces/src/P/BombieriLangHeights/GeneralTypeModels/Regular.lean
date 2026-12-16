import P.BombieriLangHeights.GeneralTypeModels.Place

noncomputable section

open Polynomial Finset Function Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace Arithmetic.MinimalPeriodExistsTheory

def ForAllDataInProof (P : ∀ (L : Type) [Field L] (e n : ℕ) [NeZero n], LocGeneralPositionCondition L e n → AbsoluteValue L ℝ → Prop) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e n : ℕ) [NeZero n] (Z : LocGeneralPositionCondition L e n) (v : AbsoluteValue L ℝ),
    lamInProof v → (∃ t : L, 1 < v t) → P L e n Z v

def MeasurableSetAnalyticAtCondition : Prop := ∀ (g : ℂ[X]) (h : ℂ → ℝ≥0∞) (W : Set ℂ), 1 ≤ g.natDegree → Measurable h → MeasurableSet W →
  ∫⁻ w in W, ((g - C w).roots.map fun z => h z / ‖(derivative g).eval z‖ₑ ^ 2).sum ≤
    ∫⁻ z in (fun z => g.eval z) ⁻¹' W, h z

def NatDegreeEvalCondition_2 (k : Type) [Field k] : Prop := ∀ (g : k[X]) (T supportLeLog : Finset k) (s r R : k → k), 2 ≤ g.natDegree →
  (∀ b ∈ T, g.eval b = b) → (∀ b ∈ T, r b ≠ 0 → (derivative g).eval b = 1) →
  (∀ z, R z = ∑ b ∈ T, (s b / (z - b) + r b / (z - b) ^ 2)) →
  (∀ w ∉ supportLeLog, ((g - C w).roots.map fun z => R z / (derivative g).eval z ^ 2).sum = R w) → ∀ b ∈ T, s b = 0 ∧ r b = 0
def IsAlgClosedCharZeroCondition_25 : Prop := NatDegreeEvalCondition_2 ℂ
def CoeffFrameCondition : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], NatDegreeEvalCondition_2 k

def valuationInProof : Prop := ForAllDataInProof fun L _ _ _ _ Z v => ∀ (z : L) (s : ℝ), 0 < s →
  (∀ y y', v (y - z) ≤ s → v (y' - z) ≤ s → v (Z.f.eval y - Z.f.eval y') ≤ v (y - y') * Z.powerSeries_16 v z s) ∧
  (∀ w, v (w - Z.f.eval z) ≤ Z.rangeConditionImage v z s →
    ((Z.f - C w).roots.filter fun y => v (y - z) ≤ s).card = Z.boundLeadingCoeff v z s + 1) ∧
  (∀ k, v ((taylor z Z.f).coeff (k + 1)) * s ^ k ≤ Z.powerSeries_16 v z s) ∧
  v ((taylor z Z.f).coeff (Z.boundLeadingCoeff v z s + 1)) * s ^ Z.boundLeadingCoeff v z s = Z.powerSeries_16 v z s ∧
  v ((derivative Z.f).eval z) = Z.powerSeries_16 v z 0

def BoundCondition : Prop := ForAllDataInProof fun _ _ _ _ _ Z v => (∀ i, 1 ≤ Z.powerSeries_16 v (Z.x i) (v (Z.x i - Z.x (i + 1)))) ∧
  (∀ i, Z.powerSeries_16 v (Z.x i) (v (Z.x i - Z.x (i + 1))) = 1 → ∀ a, v (Z.x a - Z.x i) ≤ v (Z.x i - Z.x (i + 1))) ∧
  1 ≤ ∏ t, Z.powerSeries_16 v (Z.x t) (Z.nonnegativeInProof v t) ∧
  ∀ a, v (Z.x a - Z.x 0) ≤ v (Z.x 0 - Z.x 1) * ∏ i, Z.powerSeries_16 v (Z.x i) (v (Z.x i - Z.x (i + 1)))

def FrameValuationCondition_2 : Prop := ForAllDataInProof fun _ _ _ n _ Z v => (1 < v Z.finInf ∨ ∃ idealMembership, Z.MvPolynomialReflMoveIntegerCases v idealMembership) ∧
  ∀ (b : ℕ → ZMod n) (s : ℕ → ℝ), (∀ k, 0 < s k ∧ Z.rangeConditionImage v (Z.x (b (k + 1))) (s (k + 1)) = s k ∧
    v (Z.x (b (k + 1) + 1) - Z.x (b k)) ≤ s k) → (1 < v Z.finInf → ∃ k, s k < Z.nonnegativeInProof v (b k)) ∧
    ∀ idealMembership, Z.MvPolynomialReflMoveIntegerCases v idealMembership → idealMembership (b 0) ≤ s 0 → ∀ ε > 0, ∃ k, |s k - idealMembership (b k)| < ε

def WittVectorData : Prop := ForAllDataInProof fun _ _ _ n _ Z v => ∀ idealMembership, Z.MvPolynomialReflMoveIntegerCases v idealMembership →
  (∀ a b, v (Z.x a - Z.x b) ≤ idealMembership a → idealMembership b = idealMembership a ∧ v (Z.x (a - 1) - Z.x (b - 1)) ≤ idealMembership (a - 1)) ∧
  ∀ a₀ b₀, a₀ ≠ b₀ → v (Z.x a₀ - Z.x b₀) < idealMembership a₀ → (∀ a j, idealMembership a ≤ v (Z.x a - Z.c j)) ∧ ∃ m : ℕ, m ∣ n ∧ m < n ∧
    (∀ a b, v (Z.x a - Z.x b) < idealMembership a ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧
    (∀ a b, a ≠ b → v (Z.x a - Z.x b) < idealMembership a → v (Z.x a - Z.x b) = Z.nonnegativeInProof v a) ∧
    ∀ a, v (Z.finInf - 1) ≤ (Z.nonnegativeInProof v a / idealMembership a) ^ (n / m)

def Dual : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [Fintype ι] [Nonempty ι] (v : AbsoluteValue L ℝ)
  (B r : ι → L) (κ : ℝ), lamInProof v → Injective B → ∑ p, r p = 0 → 0 ≤ κ →
    (MatrixDerivationCondition v B r κ ↔ ∀ β, PointsCondition_7 v B β → v (∑ p, r p * β p) ≤ κ)

def ForAllDataZModCondition_4 : Prop := ForAllDataInProof fun L _ _ n _ Z v => ∀ r : ZMod n → L, ∑ a, r a = 0 → r ≠ 0 →
  ∃ M, 0 < M ∧ MatrixDerivationCondition v Z.x r M ∧ ∃ a s, Z.Top v r M a s

def MvPolynomialWittVectorDegJacData : Prop := ForAllDataInProof fun L _ _ n _ Z v => ∀ (r : ZMod n → L) (M : ℝ) (a : ZMod n), 0 < M → MatrixDerivationCondition v Z.x r M →
  (∀ s < Z.nonnegativeInProof v a, ¬ Z.Top v r M a s) ∧
  (∀ t : L, t ≠ 0 → ¬ Z.Top v r M a (v t) → ∀ᶠ s in 𝓝 (v t), ¬ Z.Top v r M a s) ∧
  ∀ s (T : Finset L), Z.Top v r M a s → ∃ z, v (z - Z.x a) = s ∧ localizationAwayMap v Z.x z = s ∧
    v (valuationEqOne_2 Z.x r z) * s ^ 2 = M ∧ ∀ y ∈ T, s ≤ v (z - y)

def HeightOneSpectrumValuationIdentity : Prop := ForAllDataInProof fun L _ e n _ Z _ => ∀ r : ZMod n → L, ∑ p, Z.push r p = 0 ∧
  (∀ w, (∀ p, w ≠ Z.B p) → valuationEqOne_2 Z.B (Z.push r) w =
    ((Z.f - C w).roots.map fun z => valuationEqOne_2 Z.x r z / (derivative Z.f).eval z ^ 2).sum) ∧
  ∀ g β, Z.TangentImpl g β → g.degree < e → ∑ p, Z.zMod_187 r p * Z.ext g β p = 0

def Lift : Prop := ForAllDataInProof fun _ _ _ _ _ Z v => ∀ z, (∀ p, Z.f.eval z ≠ Z.B p) →
  localizationAwayMap v Z.B (Z.f.eval z) ≤ v ((derivative Z.f).eval z) * localizationAwayMap v Z.x z ∧
  (localizationAwayMap v Z.B (Z.f.eval z) = v ((derivative Z.f).eval z) * localizationAwayMap v Z.x z →
    Z.rangeConditionImage v z (localizationAwayMap v Z.x z) = localizationAwayMap v Z.B (Z.f.eval z))

def NumberFieldSubalgebraCondition_9 : Prop := ForAllDataInProof fun _ _ _ _ _ Z v => ∀ r M a s', Z.CondSuccCondition v r M → Z.Top v r M a s' →
  ∃ b s, Z.Top v r M b s ∧ Z.rangeConditionImage v (Z.x b) s = s' ∧ v (Z.x (b + 1) - Z.x a) ≤ s'
def ForAllDataIdealMembershipCondition : Prop := ForAllDataInProof fun _ _ _ _ _ Z v => ∀ r M idealMembership, Z.CondSuccCondition v r M → Z.MvPolynomialReflMoveIntegerCases v idealMembership → ∀ a, ¬ Z.Top v r M a (idealMembership a)
def BelowInProof : Prop := ForAllDataInProof fun _ _ _ _ _ Z v => ∀ r M idealMembership, Z.CondSuccCondition v r M → Z.MvPolynomialReflMoveIntegerCases v idealMembership →
  (∀ a, ¬ Z.Top v r M a (idealMembership a)) → ∀ a s, s < idealMembership a → ¬ Z.Top v r M a s
def ForAllDataCondition_6 : Prop := ForAllDataInProof fun _ _ _ _ _ Z v => ∀ r κ, ∑ a, r a = 0 → 0 ≤ κ → MatrixDerivationCondition v Z.B (Z.zMod_187 r) κ →
  MatrixDerivationCondition v Z.x r κ

def AbsoluteValueMatrixCondition_10 : Prop := ∀ (L μ ν : Type) [Field L] [Fintype μ] [Fintype ν] (v : AbsoluteValue L ℝ)
  (A : Matrix μ μ L) (A' : Matrix μ ν L) (Y : Matrix μ ν L) (Y' : Matrix ν ν L), IsNonarchimedean v →
  (∀ (y : μ → L) (κ : ℝ), 0 ≤ κ → (∀ j, v (Matrix.vecMul y A j) ≤ κ) → (∀ j, v (Matrix.vecMul y A' j) ≤ κ) →
    ∀ i, v (y i) ≤ κ) → A * Y + A' * Y' = 0 → (∀ i j, v (Y i j) ≤ 1) → (∀ i j, v (Y' i j) ≤ 1) →
  ∀ (P : Matrix ν μ L) (P' : Matrix ν ν L), v (P * Y + P' * Y').det ≤ v (Matrix.fromBlocks A A' P P').det

def ForAllDataZModCondition : Prop := ForAllDataInProof fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.TangentImpl (g i) (β i) ∧ (g i).degree < e ∧ PointsCondition_7 v Z.B (Z.ext (g i) (β i))) →
  v (Matrix.of fun i j => (g i).eval (Z.c j)).det * v Z.finInf ≤ v (Z.finInf - 1) * ∏ j, Z.isOpenMemTarget v j

def ForAllDataZModCondition_3 : Prop := ForAllDataInProof fun L _ e n _ Z v => ∀ (g : Fin e → L[X]) (β : Fin e → ZMod n → L),
  (∀ i, Z.TangentImpl (g i) (β i) ∧ v ((g i).coeff (e + 1)) ≤ v Z.f.leadingCoeff ∧ PointsCondition_7 v Z.B (Z.ext (g i) (β i))) →
  v (matrixCons_5 Z.f g) ≤ v (Z.finInf - 1) * Z.bound v

def SmoothImpl : Prop := ∀ (L : Type) [Field L] [CharZero L] (e n : ℕ) [NeZero n] (Z : FinSubfieldOverData L e n) (v : AbsoluteValue L ℝ)
  (g : Fin e → L[X]) (β : Fin e → ZMod n → L), lamInProof v → Z.OrderDualCondition v →
  (∀ i, Z.TangentImpl (g i) (β i) ∧ (∀ k, v ((g i).coeff k) ≤ 1) ∧ ∀ a, v (β i a) ≤ 1) → v (matrixCons_5 Z.f g) ≤ v (Z.finInf - 1)

def CountImpl : Prop := ∀ u w : Multiset ℝ, u.card = w.card → (∀ y ∈ u, 0 < y) → (∀ y ∈ w, 0 < y) →
  (∀ τ, (w.filter (· ≤ τ)).card ≤ (u.filter (· ≤ τ)).card) → u.prod ≤ w.prod ∧ (u.prod = w.prod → u = w)

def ForAllDataZModCondition_2 : Prop := ForAllDataInProof fun _ _ e n _ Z v => ∀ p ∈ zMod_104 e n,
  Z.bound v * v (Z.homogeneousComponentMemV p.2) * Z.mvPolynomialInProof_4 v p ≤ 1 ∧ (Z.bound v * v (Z.homogeneousComponentMemV p.2) * Z.mvPolynomialInProof_4 v p = 1 → Z.valuationPrimes v p.2)

def ForAllDataPlaceCondition : Prop := ForAllDataInProof fun _ _ e n _ Z v => ∀ q W, Z.PlaceImpl v q W → ∀ p ∈ zMod_104 e n,
  Z.size v W p ≤ q ∨ ∃ m : ℕ, Z.FinInfCondition v q m ∧ ∀ a ∈ p.2, a + m ∉ p.2

def AddSubmonoidIsFormCondition : Prop := ForAllDataInProof fun _ _ e n _ Z v => ∀ q W S, Z.PlaceImpl v q W → GenusBoxCondition e n S →
  W ^ n * v (Z.aevalIdentity_4 S) ≤ q ^ n ∧ (∀ m, Z.FinInfCondition v q m → W ^ n * v (Z.aevalIdentity_4 S) ≤ q ^ (n + 1)) ∧
  ∀ k, W ^ n * v (Z.aevalIdentity_4 S) * v (Z.x k) ≤ 1

def VariantsImpl : Prop := ForAllDataInProof fun _ _ e n _ Z v => ∀ q W k, Z.PlaceImpl v q W → 1 < v (Z.x k) →
  ∃ p ∈ zMod_104 e n, Z.size v W p ≤ q ^ 2

def RegularImpl : Prop := ForAllDataInProof fun _ _ e n _ Z v => ∀ q W S k, Z.PlaceImpl v q W → GenusBoxCondition e n S →
  (W ^ expBound e n * v (Z.existsMatrixTrace S)) ^ (expBound e n + 1) * max 1 (v (Z.x k)) ≤ q ^ (expBound e n * (expBound e n + 1))

def NeZeroCondition : Prop := ∀ (e n : ℕ) [NeZero n], 2 ≤ e → e + 3 ≤ n → ∃ S, GenusBoxCondition e n S

end Arithmetic.MinimalPeriodExistsTheory

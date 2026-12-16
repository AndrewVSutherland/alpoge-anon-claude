import P.ArithmeticMiyaokaYau.SlopeInequalities.FormInfFinDimData

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module FunctionFieldCurves NumberField DynamicalSetting
open scoped Classical

section

variable {F E K : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field K]
  [Algebra AlgebraicClosureCarrier K] {n N : ℕ} (C : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K) (m : ℕ) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E)

structure InfDetFinDimData : Prop where
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : AlgebraicClosureCarrier →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    FramePolynomialCondition C X σ m (∑ j, up (γ v i j) • f j)
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue AlgebraicClosureCarrier ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    AlgebraMapIntermediateFieldCondition V v' → ArithmeticCondition_73 X V m (∑ j, up (γ' v i j) • f j)
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

def integralIdentity : ℝ :=
  ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det)

variable (g n₀ n₁ N₀ : ℕ) {s r : ℕ} (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F)

def GenusTailGtCondition (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (y : ℝ) : Prop := (2 * g - 2) * valuationEqOne_2 v b u r ≤ y ∨
  v (N₀.factorial : AlgebraicClosureCarrier) = 1 ∧ ∃ (ν : Fin g) (θ : ℝ), 0 ≤ θ ∧ MonicCondition v X b n₀ n₁ (valuationStrictBound e (c ν)) (up q) ν u 0 θ ∧
    (2 * g - 2) * (θ + valuationEqOne_2 v b u r - valuationEqOne_2 v b u 1) + 3 * ν * rankLeMinpoly v (up q) ≤ y

def ElimExpCondition (h : ℝ) : Prop := q ≠ 0 ∧ ht (fun _ : Fin g => up q) ≤ h ∧
  ∀ k, ∀ w ∈ toNNRealIdentity n₀ n₁, (c k w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c k w i j)) ≤ h

end

def FrameDimCondition : Prop := NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (g n₀ n₁ N₀ s : ℕ) (X : Frame AlgebraicClosureCarrier K) (b : Fin s → AlgebraicClosureCarrier)
  (e : ∀ w, Fin (dim g w) → K) (A₀ : ℝ), MatrixDerivationCondition C g n₀ n₁ N₀ X b e A₀ → BranchPointsPointsDimData C X b N₀ ∧
    valuationPrimes F X b (toNNRealIdentity n₀ n₁) e N₀ (finrank ℚ F * (finrank ℚ F * (A₀ * (C.H + 1))))
def ArithmeticCondition_217 : Prop := NumberFieldPlaceCondition → FrameDimCondition

def FrameConditionAbsoluteValueCondition : Prop := FrameCondition_8 fun K _ _ X _ b => ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (m r : ℕ) (f : Fin r → K)
  (γ : Matrix (Fin r) (Fin r) AlgebraicClosureCarrier) (A : ℝ), 0 < m → 0 ≤ A → (∀ j, f j ∈ X.R m 0) →
  (∀ i (Q : PlaceImpl AlgebraicClosureCarrier K), Q.oneLeFinrank 0 X.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ v (Q.val X.x - b j)) →
    v (Q.val (∑ j, γ i j • f j)) * ρ ^ m ≤ A) → ∀ Q : Fin r → PlaceImpl AlgebraicClosureCarrier K, (∀ j, (Q j).oneLeFinrank 0 X.x) →
    v γ.det * natDegreeEqDet v X b m f Q ≤ r.factorial * A ^ r ∧ (IsNonarchimedean v → v γ.det * natDegreeEqDet v X b m f Q ≤ A ^ r)
def ArithmeticCondition_301 : Prop := CardInjectiveSupportMonomialPrimes → FrameConditionPlaceCondition → FrameConditionAbsoluteValueCondition

def ExtFrameCondition : Prop := ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, NumberFieldCondition_6 fun _ K _ _ _ _ _ _ C => NumberFieldCondition_2 fun E _ _ _ =>
  NumberFieldCondition_2 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  subalgebraInProof E ≤ subalgebraInProof E' → BranchPointsPointsDimData C Y b N₀ → (∀ j, f j ∈ X.R m 0) → InfDetFinDimData C X m f γ γ' → ∃ l : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → PlaceImpl AlgebraicClosureCarrier K, (∀ j, (Q j).oneLeFinrank 0 Y.x) →
      Real.exp (l v) * natDegreeEqDet v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (integralIdentity γ γ' / finrank ℚ E - A) ≤ T.disjointUnionImpl l
def ArithmeticCondition_135 : Prop := NumberFieldPlaceCondition → FormInfFinDimData → FrameConditionAbsoluteValueCondition → ExtFrameCondition

def FinrankFrameCondition_3 : Prop := ∀ d N₀ : ℕ, ∃ A : ℝ, 0 ≤ A ∧ NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : FinitePlacePrimePrimeData F)
  (X : Frame AlgebraicClosureCarrier K) (s r g n₀ n₁ : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℕ), BranchPointsPointsDimData C X b N₀ → ZModInfFinAbsoluteValueData F b u η → genusImpl AlgebraicClosureCarrier K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)) →
  valuationPrimes F X b (toNNRealIdentity n₀ n₁) e N₀ B → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, DimSubmoduleCondition C X g l ν ∧ 3 * ν ≤ R l) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    ElimExpCondition g n₀ n₁ c q (A * (B + ht b + valuationLtOne_5 F + 1)) ∧ ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) → GenusTailGtCondition X g n₀ n₁ N₀ b u e c q v
        (t * (R l * dNotMemAdjoin l + (2 * g - 2) * (P.hasDerivAtEqEta l - Real.log (l N₀.factorial))))
def ArithmeticCondition_282 : Prop := NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData → FinrankFrameCondition → FinrankFrameCondition_3

def ExtBelowCondition_2 : Prop := NumberFieldCondition_2 fun F _ _ _ => NumberFieldCondition_2 fun E _ _ _ => ∀ (P : FinitePlacePrimePrimeData F) (T : Ext E) (D : BelowInProof F T)
  (R : FinitePlace F →₀ ℕ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * dNotMemAdjoin (D.fin v) + χ * (P.hasDerivAtEqEta (D.fin v) - Real.log (D.fin v n)))) ∧
    T.disjointUnionImpl y ≤ finrank ℚ E * ((R.sum (fun l k => k * dNotMemAdjoin l) + χ * valuationLtOne_5 F) / finrank ℚ F + χ * Real.log n + a)
def ArithmeticCondition_299 : Prop := NumberFieldPlaceCondition → ExtBelowCondition_2

def Core : Prop := ∀ g d N₀ : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, NumberFieldCondition_6 fun F K _ _ _ _ _ _ C =>
  NumberFieldCondition_2 fun E _ _ _ => ∀ (X Y : Frame AlgebraicClosureCarrier K) (n₀ n₁ s r : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℕ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), subalgebraInProof F ≤ subalgebraInProof E → finrank ℚ F ≤ d →
  genusImpl AlgebraicClosureCarrier K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → C.RationalPointInProof F X.x → MatrixDerivationCondition C g n₀ n₁ N₀ Y b e A₀ →
  ZModInfFinAbsoluteValueData F b u η → NumberFieldGenusCondition_3 g n₀ n₁ N₀ m Y b e u ε B →
  (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, DimSubmoduleCondition C X g l ν ∧ 3 * ν ≤ R l) → Submodule.span AlgebraicClosureCarrier (.range f) = X.R m 0 →
  InfDetFinDimData C X m f γ γ' → integralIdentity γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * dNotMemAdjoin l) + (2 * g - 2) * valuationLtOne_5 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + valuationLtOne_5 F + 1))
def PositivityCountCondition : Prop := NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData → FormInfFinDimData → FrameDimCondition → ExtFrameCondition → FinrankFrameCondition_3 → ExtBelowCondition_2 → Core

end Arithmetic.Parshin.PluricanonicalDegree

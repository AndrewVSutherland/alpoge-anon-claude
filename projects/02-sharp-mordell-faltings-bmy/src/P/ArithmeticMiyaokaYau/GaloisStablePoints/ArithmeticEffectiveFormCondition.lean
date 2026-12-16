import P.ArithmeticMiyaokaYau.GaloisStablePoints.Choose
import P.ArithmeticMiyaokaYau.NodalCharts.ComputableNumberFieldCondition
import P.ArithmeticMiyaokaYau.SlopeInequalities.SubmoduleValuationSubring
import P.ArithmeticMiyaokaYau.PlaceIntegrality.DomIntegralIdentityFinFaceData
import P.ArithmeticMiyaokaYau.PlaceIntegrality.DegreeBoundCondition
import P.ArithmeticMiyaokaYau.BranchFrames.Coord2
import P.ArithmeticMiyaokaYau.SlopeInequalities.FrameDimCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.FrameFinitePlaceCondition

noncomputable section

set_option linter.unusedVariables false

namespace Arithmetic.Parshin

open EffectiveFormImpl

section
open Module NumberField MvPolynomial

def LamMvPolynomialCondition_3 : Prop := ∃ c : ℕ × ℕ × ℕ × AbsInvData → ℕ, lamInProof c ∧
  ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, primrecInProof_2 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, primrecInProof_2 p ≤ c (Fintype.card ι, d, a, inlEqOne ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end

section
open Module NumberField SmoothCurve

def LamNumberFieldCondition_2 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → ℝ), lamInProof c ∧ lamInProof c' ∧ ∀ g d : ℕ, 2 ≤ g → ∃ (n : ℕ) (A : ℝ),
  n = c (g, d) ∧ A = c' (g, d) ∧ ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) S, finrank ℚ F ≤ d →
    C.genus = g → C.PrimeIsDedekindDomainCondition S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
      CoeffConditionCondition n z G ∧ supportLogHeight G ≤ bound S A A A

end

namespace PluricanonicalDegree
section
open Module NumberField DynamicalSetting MvPolynomial
open scoped Classical

def LamNumberFieldCondition_5 : Prop := ∃ c : ℕ → ℝ, lamInProof c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (valuationLtOne_5 F + 1))

def LamNumberFieldCondition_7 : Prop := ∃ c : ℕ → ℝ, lamInProof c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (valuationLtOne_5 F + 1))

def LamFinrankCondition : Prop := ∃ c : ℕ → ℝ, lamInProof c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ 0 ≤ C ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + dNotMemAdjoin l) + valuationLtOne_5 F + 1)

def LamFinrankCondition_2 : Prop := ∃ c : ℕ × ℕ → ℕ, lamInProof c ∧
  ∀ d s : ℕ, ∃ D : ℕ, D = c (d, s) ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E AlgebraicClosureCarrier), finrank ℚ E ≤ D ∧ subalgebraInProof F ≤ subalgebraInProof E ∧
    (∀ i, subalgebraInProof E (b i)) ∧ ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)

def LamMvPolynomialCondition_5 : Prop := ∃ c : ℕ → ℕ, lamInProof c ∧
  ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  (∀ q' ∈ Y, primrecInProof_2 q' ≤ c (primrecInProof_2 q)) ∧
  ∀ b : Fin n → AlgebraicClosureCarrier, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalLeUniv b q' ≠ 0

def LamFinrankCondition_3 : Prop := ∃ c : ℕ × ℕ → ℝ, lamInProof c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier,
  PointsImpl F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, dNotMemAdjoin l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, HermiteCondition v l → ArithmeticCondition_199 v b

def LamFinrankCondition_5 : Prop := ∃ c : ℕ × ℕ → ℝ, lamInProof c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → AlgebraicClosureCarrier) (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η : ℝ), 0 ≤ η → PointsImpl F b → ZModInfFinAbsoluteValueData F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + valuationLtOne_5 F + 1)

def LamMvPolynomialCondition_6 : Prop := ∃ c : ℕ × ℕ × ℕ × AbsInvData → ℕ, lamInProof c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, primrecInProof_2 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, primrecInProof_2 p ≤ c (d, s, a, inlEqOne ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), SubringOrderExponentTestData b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, CharZeroCondition v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → DepTauCardDepData w b u p

def LamMvPolynomialCondition_7 : Prop := ∃ c : ℕ × ℕ × ℕ × AbsInvData → ℕ, lamInProof c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, primrecInProof_2 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, primrecInProof_2 p ≤ c (d, s, a, inlEqOne ε)) ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b → ∃ (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier), SubringOrderExponentTestData b u A Z ∧
      ZModInfFinAbsoluteValueData F b u (ε * (ht b + 1))

def LamMvPolynomialCondition_4 : Prop := ∃ c : ℕ × ℕ × AbsInvData → ℕ, lamInProof c ∧
  ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  (∀ p ∈ P, ∀ j, primrecInProof_2 (p.2 j) ≤ c (d, s, inlEqOne ε)) ∧
  NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → AlgebraicClosureCarrier, PointsImpl F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier), IndexMatrixCondition p.2 b u ∧ ZModInfFinAbsoluteValueData F b u (ε * (ht b + 1))

end

section
open Module FunctionFieldCurves NumberField DynamicalSetting Polynomial Val
open scoped NNReal Classical

def LamNatDegreeCondition : Prop := ∃ c' : ℕ × ℝ → AbsInvData, lamInProof c' ∧
  ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), A = (c' (N, α)).val ∧ ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)

def LamFrameCondition_5 : Prop := ∃ c : ℕ × ℕ → ℝ, lamInProof c ∧
  ∀ N m : ℕ, 0 < m → ∃ A : ℝ, A = c (N, m) ∧ 0 ≤ A ∧ NumberFieldCondition_6 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame AlgebraicClosureCarrier K)
  (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (σ : AlgebraicClosureCarrier →+* ℂ), BranchPointsPointsDimData C Y b N → ∀ φ ∈ X.R m 0, FramePolynomialCondition C X σ m φ →
    ∀ Q : PlaceImpl AlgebraicClosureCarrier K, Q.oneLeFinrank 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A

def LamExtCondition : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, lamInProof c ∧
  ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, A = c (N₀, m, N) ∧ NumberFieldCondition_6 fun _ K _ _ _ _ _ _ C => NumberFieldCondition_2 fun E _ _ _ =>
  NumberFieldCondition_2 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  subalgebraInProof E ≤ subalgebraInProof E' → BranchPointsPointsDimData C Y b N₀ → (∀ j, f j ∈ X.R m 0) → InfDetFinDimData C X m f γ γ' → ∃ l : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → PlaceImpl AlgebraicClosureCarrier K, (∀ j, (Q j).oneLeFinrank 0 Y.x) →
      Real.exp (l v) * natDegreeEqDet v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (integralIdentity γ γ' / finrank ℚ E - A) ≤ T.disjointUnionImpl l

def LamFinrankCondition_6 : Prop := ∃ c' : ℕ × ℕ → ℝ, lamInProof c' ∧
  ∀ d J : ℕ, ∃ A : ℝ, A = c' (d, J) ∧ 0 ≤ A ∧ NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlacePrimePrimeData F) (X : Frame AlgebraicClosureCarrier K) (s r N g n₀ n₁ : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → IntMetricSpaceMulActionDepClass g J), BranchPointsPointsDimData C X b N →
  ZModInfFinAbsoluteValueData F b u η → genusImpl AlgebraicClosureCarrier K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)) →
  valuationPrimes F X b (toNNRealIdentity n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ OddAbsoluteValueCondition C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    ElimExpCondition g n₀ n₁ c q (A * (B + ∑ l ∈ S, dNotMemAdjoin l + valuationLtOne_5 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, HermiteCondition v l → ∀ k,
      MonicCondition v X b n₀ n₁ (valuationStrictBound e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        SecNilIsNilpotentSecData v X n₀ n₁ (valuationStrictBound e (c k)) (up q) (κ l).ν (κ l).m 0

def LamFinrankCondition_4 : Prop := ∃ c' : ℕ × ℕ × ℕ → ℝ, lamInProof c' ∧
  ∀ d N₀ J : ℕ, ∃ A : ℝ, A = c' (d, N₀, J) ∧ 0 ≤ A ∧ NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : FinitePlacePrimePrimeData F) (X : Frame AlgebraicClosureCarrier K) (s r g n₀ n₁ : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), BranchPointsPointsDimData C X b N₀ → ZModInfFinAbsoluteValueData F b u η → genusImpl AlgebraicClosureCarrier K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ toNNRealIdentity n₀ n₁, ∀ j, C.RationalPointInProof F (e w j)) →
  valuationPrimes F X b (toNNRealIdentity n₀ n₁) e N₀ B → (∀ l, IntegralCondition C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    ElimExpCondition g n₀ n₁ c q (A * (B + ht b + valuationLtOne_5 F + 1)) ∧ ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * valuationEqOne_2 v b u r ≤ t * (R l * dNotMemAdjoin l + (2 * g - 2) * (P.hasDerivAtEqEta l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : AlgebraicClosureCarrier) = 1 ∧ ∃ k, MonicConditionMaxCondition v X b n₀ n₁ (valuationStrictBound e (c k)) (up q) J u
          (t * (R l * dNotMemAdjoin l + (2 * g - 2) * (P.hasDerivAtEqEta l - Real.log (l N₀.factorial))))

def LamFrameCondition_6 : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ), lamInProof c ∧ lamInProof c' ∧
  ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, A = c (g, d, N₀, J) ∧ 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, A' = c' (g, d, N₀, J, m) ∧
   NumberFieldCondition_6 fun F K _ _ _ _ _ _ C =>
  NumberFieldCondition_2 fun E _ _ _ => ∀ (Y : Frame AlgebraicClosureCarrier K) (n₀ n₁ s r : ℕ) (b : Fin s → AlgebraicClosureCarrier) (u : Fin r → Fin s → AlgebraicClosureCarrier)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), subalgebraInProof F ≤ subalgebraInProof E → finrank ℚ F ≤ d →
  genusImpl AlgebraicClosureCarrier K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → MatrixDerivationCondition C g n₀ n₁ N₀ Y b e A₀ →
  ZModInfFinAbsoluteValueData F b u η → DimSubmoduleCondition_2 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, IntegralCondition C Y g l J (R l)) →
  Submodule.span AlgebraicClosureCarrier (.range f) = Y.R m 0 → InfDetFinDimData C Y m f γ γ' → integralIdentity γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * dNotMemAdjoin l) + (2 * g - 2) * valuationLtOne_5 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + valuationLtOne_5 F + 1))

end
end PluricanonicalDegree

section
open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree IsDedekindDomain
open scoped Classical

def LamOddCondition : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × AbsInvData → ℝ), lamInProof c ∧ lamInProof c₀ ∧ lamInProof c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n), genusImpl AlgebraicClosureCarrier K = g →
    ∃ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      MatrixDerivationCondition C g n₀ n₁ N₀ X b e A₀ ∧ ConeFintypeDecEqLabelData X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' a : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (u : Fin r → Fin s → AlgebraicClosureCarrier), (∀ j, primrecInProof_2 (p j) ≤ a) →
        IndexMatrixCondition p b u → ∀ ε > 0,
        DimSubmoduleCondition_2 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + c' (g, n, J, m, a, inlEqOne ε))

def LamNumberFieldCondition_6 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × AbsInvData → ℝ), lamInProof c ∧ lamInProof c₀ ∧ lamInProof c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → 
  ∃ A : ℝ, A = c' (g, n, J, d, m, inlEqOne ε) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
    (C : ComputableIrreducibleCondition F K n), finrank ℚ F ≤ d → genusImpl AlgebraicClosureCarrier K = g → ∃ (Y : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V : ℝ),
      BranchPointsPointsDimData C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ ConeFintypeDecEqLabelData Y b g ((N₀ + 1) ^ 2) V ∧ NumberFieldCondition_2 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          subalgebraInProof F ≤ subalgebraInProof E → (∀ l, IntegralCondition C Y g l J (R l)) →
          LinearIndependent AlgebraicClosureCarrier f → Submodule.span AlgebraicClosureCarrier (.range f) = Y.R m 0 → InfDetFinDimData C Y m f γ γ' →
            integralIdentity γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * dNotMemAdjoin l) + (2 * g - 2 + ε) * valuationLtOne_5 F) / finrank ℚ F + ε * C.H) + A)

def LamNumberFieldCondition_4 : Prop := ∃ c : ℕ × ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧
  ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, A = c (g, d, m, inlEqOne ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, SchemeIsIntegralCondition C (l.valuation F).valuationSubring s ∧ addBound_20 g s ≤ r l) →
    transcendentalEqFinrank C m - transcendentalEqFinrank C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

def LamNumberFieldCondition_9 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], SmoothCurve F → ℝ → ℝ → Prop) : Prop :=
  ∃ c : ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧ ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, A = c (g, d, inlEqOne ε) ∧
    ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.genus = g → C.PrimeIsDedekindDomainCondition S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def ArithmeticEffectiveFormCondition_11 : Prop := LamNumberFieldCondition_9 fun g _ _ _ C _ e =>
  NumberFieldSmoothCurveCondition_21 C ((2 * g + 1) / (g - 1) * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e) ∧
    4 * (g - 1) * transcendentalEqFinrank C 1 ≤ g * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e

def LamDataCondition_2 : Prop := ∃ c : ℕ → ℕ, lamInProof c ∧ ∀ g, DataImpl.SubringOrderExponentTestData.GenusDimCondition g 7 17 (c g)

end

namespace ConeFintypeDecEqLabelData
open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

def LamAbsoluteValueCondition : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, lamInProof c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ FrameConditionCondition_3 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue AlgebraicClosureCarrier ℝ), ∀ φ ∈ X.R w 0,
  Pt v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → LstSubgroupCondition v b (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → LstSubgroupCondition v b (algebraicIndependentEqZero X ((φ * endInProof_2 X b ^ w) ^ i)) (w * i) 1 A)

def LamAlgebraMapCondition_2 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, lamInProof c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ FrameConditionCondition_3 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  Pt (fun a => ‖χ (algebraMap AlgebraicClosureCarrier K a)‖) X b N w φ → OrderDualCondition (fun a => ‖χ (algebraMap AlgebraicClosureCarrier K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap AlgebraicClosureCarrier K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def LamENNRealCondition : Prop := ∃ c' : AbsInvData → ℝ, lamInProof c' ∧
  ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c' (inlEqOne δ) ∧ ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def LamCondition_21 : Prop := ∃ c : ℕ × ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧
  ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c (N₀, N, w, inlEqOne δ) ∧ FrameConditionCondition_3 N₀ N w fun K _ _ X _ b => ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, Pt (fun a => ‖σ a‖) X b N w φ → OrderDualCondition (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → embeddingInProof σ w ((q : AlgebraicClosureCarrier) • φ) X.x ≤ 1

def LamInjectiveCondition : Prop := ∃ c : ℕ → ℝ, lamInProof c ∧
  ∀ N₀ : ℕ, ∃ A : ℝ, A = c N₀ ∧ NumberFieldCondition_2 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ OrderDualCondition v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def LamFrameCondition : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧
  ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ, A = c (N₀, N, w, r, inlEqOne ε) ∧
  NumberFieldCondition_6 fun F K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (f : Fin r → K),
  BranchPointsPointsDimData C X b N₀ → LinearIndependent AlgebraicClosureCarrier f → Submodule.span AlgebraicClosureCarrier (.range f) = X.R w 0 → ∃ Z : Finset AlgebraicClosureCarrier,
    NumberFieldCondition_2 fun E _ _ _ => subalgebraInProof F ≤ subalgebraInProof E → (∀ a ∈ Z, subalgebraInProof E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), InfinitePlaceMatrixFinitePlaceData {y | C.RationalPointInProof E y} X w f γ γ' ∧
        T.disjointUnionImpl (fun v => -Real.log (placeInProof_2 v X b N w f)) ≤ integralIdentity γ γ' + finrank ℚ E * (ε * ht b + A)

def LamFrameCondition_3 : Prop := ∃ c : ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧
  ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c (N₀, g, inlEqOne ε) ∧ NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n)
  (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V : ℝ), (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → BranchPointsPointsDimData P X b N₀ →
    Parshin.ConeFintypeDecEqLabelData X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ normLeEval C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end ConeFintypeDecEqLabelData

namespace SlopeInequality
open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree

def LamNumberFieldCondition : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × AbsInvData → ℝ), lamInProof c ∧ lamInProof c₀ ∧ lamInProof c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c' (g, n, inlEqOne ε) ∧
   ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n), genusImpl AlgebraicClosureCarrier K = g →
  ∃ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V₁ V₂ : ℝ) (Z : Finset AlgebraicClosureCarrier), BranchPointsPointsDimData C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ TendstoFinsetSumCondition X b (33 * N₀ ^ 2) 1 V₁ ∧ TendstoFinsetSumCondition X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ NumberFieldCondition_2 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, subalgebraInProof E a) → (∀ v ∈ S, ValFrameCondition g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def LamFrameCondition_2 : Prop := ∃ c : ℕ × ℕ → ℕ, lamInProof c ∧
  ∀ g N₀ : ℕ, ∃ M : ℕ, M = c (g, N₀) ∧ M ≠ 0 ∧ NumberFieldCondition_6 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s : ℕ)
  (b : Fin s → AlgebraicClosureCarrier) (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (y : ℝ), BranchPointsPointsDimData C X b N₀ → IsNonarchimedean v → DimValuationSubringCondition g v X y →
    ValFrameCondition g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def LamFrameCondition_4 : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × AbsInvData → ℝ, lamInProof c ∧
  ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ, A = c (N₀, N, w, g, inlEqOne ε) ∧
  ConeFintypeDecEqLabelData.NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier)
    (V : ℝ), genusImpl AlgebraicClosureCarrier K = g → (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → BranchPointsPointsDimData P X b N₀ → TendstoFinsetSumCondition X b N w V →
      finrank ℚ F * (V + A) ∈ normLeEval C w ∧ ∀ h ∈ normLeEval C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end SlopeInequality

namespace DataImpl
open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

def LamGenusCondition : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ × ℕ × ℕ → ℝ), lamInProof c ∧ lamInProof c₀ ∧
  ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), N = c (g, n, n₀, n₁) ∧ A = c₀ (g, n, n₀, n₁) ∧ 0 ≤ A ∧
  NumberFieldCondition_6 n fun F K _ _ _ _ _ C => genusImpl AlgebraicClosureCarrier K = g → ∃ (L : ℕ) (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier)
    (e : ∀ w, Fin (dim g w) → K), DistCondition g n₀ n₁ N L C.z X b e ∧ MatrixDerivationCondition C g n₀ n₁ N X b e A

namespace SubringOrderExponentTestData

def LamMvPolynomialCondition : Prop := ∃ c : ℕ × ℝ × AbsInvData → ℝ, lamInProof c ∧
  ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  GenusDimCondition g n₀ n₁ A → 2 ≤ m → 0 < ε → ∀ a : ℕ, (∀ j, primrecInProof_2 (p j) ≤ a) →
  ∃ A₂ : ℝ, A₂ = c (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, inlEqOne ε) ∧ NumberFieldCondition_6 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame AlgebraicClosureCarrier K)
    (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → AlgebraicClosureCarrier) (f₁ : Fin g → K) Z V,
      DistCondition g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → ExtSubalgebraCondition_4 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → IndexMatrixCondition p b u →
        DimSubmoduleCondition_2 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end SubringOrderExponentTestData
end DataImpl

end Arithmetic.Parshin

namespace Arithmetic.EffectiveFormImpl
open Parshin PluricanonicalDegree FunctionFieldCurves

def ComputableCondition_44 : Prop := NumberFieldPlaceCondition → LamFinrankCondition
def ComputableCondition_62 : Prop := NumberFieldPlaceCondition → LamFinrankCondition_2
def ComputableCondition_56 : Prop := LamMvPolynomialCondition_5
def ComputableCondition_78 : Prop := NumberFieldPlaceCondition → LamFinrankCondition_2 → LamFinrankCondition_3
def ComputableValCondition : Prop := NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData → LamFinrankCondition_3 → LamFinrankCondition_5
def ComputableValCondition_2 : Prop := ∀ G : ℕ → ℕ, Computable G → SectionsConesFramesSeparatesData.submoduleValuationSubring_2 G → LamMvPolynomialCondition_3
def ValCondition_20 : Prop := LamMvPolynomialCondition_3 → LamMvPolynomialCondition_6
def ValCondition_25 : Prop := NumberFieldPlaceCondition → LamFinrankCondition_2 → LamMvPolynomialCondition_6 → LamMvPolynomialCondition_7
def ValCondition_12 : Prop := LamMvPolynomialCondition_7 → LamMvPolynomialCondition_5 → PluricanonicalDegree.ArithmeticRelativeFormCarrier → LamMvPolynomialCondition_4
def ValCondition_8 : Prop := Val.ModelCondition → PluricanonicalDegree.SpaceContinuousOnCondition → FrameConditionPlaceCondition → LamFrameCondition_5
def ValCondition_17 : Prop := NumberFieldPlaceCondition → FormInfFinDimData → FrameConditionAbsoluteValueCondition → LamFrameCondition_5 → LamExtCondition
def ValCondition_27 : Prop := NumberFieldPlaceCondition → Val.ModelCondition → PluricanonicalDegree.SpaceContinuousOnCondition → FrameDimCondition_2 → FrameFinitePlaceCondition_4 → FrameFinitePlaceCondition_3 → LamFinrankCondition → LamFinrankCondition_6
def LamConditionProCondition : Prop := NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData → LamFinrankCondition_3 → LamFinrankCondition_6 → LamFinrankCondition_4
def LamConditionCondition_5 : Prop := NumberFieldPlaceCondition → CoordsPoleUnitAbsoluteValueData → PluricanonicalDegree.SpaceContinuousOnCondition → FrameDimCondition → ExtBelowCondition → LamFinrankCondition_5 → LamExtCondition →
  LamFinrankCondition_4 → LamFrameCondition_6
def LamConditionCondition_10 : Prop := NumberFieldPlaceCondition → PluricanonicalDegree.SpaceContinuousOnCondition → LamMvPolynomialCondition_4 → LamFrameCondition_6 → LamOddCondition → LamNumberFieldCondition_6
def LamConditionCondition_4 : Prop := ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData → ConeFintypeDecEqLabelData.LamCondition_21
def LamConditionCondition_11 : Prop := ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData → ConeFintypeDecEqLabelData.LamCondition_21 → ConeFintypeDecEqLabelData.LamFrameCondition
def LocConditionSubmoduleCondition : Prop := ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData → ConeFintypeDecEqLabelData.LamFrameCondition → ConeFintypeDecEqLabelData.LamFrameCondition_3
def LocConditionSubmoduleCondition_2 : Prop := ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData → ConeFintypeDecEqLabelData.FrameFinitePlaceCondition → NumberFieldSmoothCurveCondition_4 → ConeFintypeDecEqLabelData.LamFrameCondition_3 → LamNumberFieldCondition_2 →
  LamNumberFieldCondition_6 → LamNumberFieldCondition_4
def LocCondition_2 : Prop := ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData → SlopeInequality.LamFrameCondition_2
def LocDataCondition : Prop := ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData → UnivFilterCondition.ModelCondition → LamFrameCondition_5 → ConeFintypeDecEqLabelData.LamFrameCondition → SlopeInequality.LamFrameCondition_4
def LocDataCondition_2 : Prop := ConeFintypeDecEqLabelData.DomIntegralIdentityFinFaceData → NumberFieldSmoothCurveCondition_4 → SlopeInequality.FrameFinitePlaceCondition_2 → LamNumberFieldCondition_2 → SlopeInequality.LamNumberFieldCondition → SlopeInequality.LamFrameCondition_2 → SlopeInequality.LamFrameCondition_4 →
  ArithmeticEffectiveFormCondition_11
def LocDataCondition_3 : Prop := Loc.BallEtaleSizedIteratesData → LamDataCondition_2
def DataCondition_2 : Prop := LamDataCondition_2 → DataImpl.GenElimCondition → DataImpl.LamGenusCondition → DataImpl.SubringOrderExponentTestData.LamMvPolynomialCondition → LamOddCondition
def ArithmeticEffectiveFormCondition_12 : Prop := NumberFieldSmoothCurveCondition_3 → NumberFieldSmoothCurveCondition_13 → LamNumberFieldCondition_4 → ArithmeticEffectiveFormCondition_11 → ComputableNumberFieldCondition ∧ ComputableNumberFieldCondition_5 ∧ ComputableNumberFieldCondition_4

end Arithmetic.EffectiveFormImpl

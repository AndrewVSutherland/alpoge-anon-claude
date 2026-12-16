import P.AbcRelativeForms.TowerExponentBounds.ArithmeticRelativeFormCondition
import P.AbcRelativeForms.PlaceDeformations.LinearOrderArchPlaceData

noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial NumberField Module Arithmetic.One Arithmetic.AllDegreesForm
open AbcStatement (ht logarithmicRadical)

def BGtIsAdmissibleSubData {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B) (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def matrixValuationIdentity {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (valuationIdentity_5 x₀ (v b))).det

open Classical in
def factorialLog {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ) (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def FinitePlaceLmulCharpolyCondition (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ) (x₀ : F)
    (logInProof : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), AlgebraMapDefsCondition P w →
    (∀ t : k, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (t • u) γ) → w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
      w (valuationIdentity_9 (lmulCharpoly k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)) ≤ 1) →
    P (valuationIdentity_5 x₀ u) ≤ Real.exp (logInProof P) * min (P x₀) (P (1 - x₀))

def FinrankLinearIndependentCondition_2 (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f ∧
      ∀ b, V b l / x l = valuationIdentity_9 (lmulCharpoly k d x₀) (v b) f

def NumberFieldFinitePlaceCondition_11 : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, BGtIsAdmissibleSubData ι W w) ∧ (∀ W w w', BGtIsAdmissibleSubData ι W w → BGtIsAdmissibleSubData ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def FInProof_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def NumberFieldFinitePlaceCondition_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ, q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def NumberFieldInfinitePlaceCondition_32 : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def NumberFieldBelowCondition_2 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W = finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def NumberFieldFinitePlaceCondition_40 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ), finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → AlgebraMapDefsCondition P w → order w π = 1 → (∀ t : k, ∃ γ, PowerSeriesCoeffCondition (lmulCharpoly k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ), MvPolynomial.aeval (lmulCharpoly k d x₀) f ≠ 0 →
    w (valuationIdentity_9 (lmulCharpoly k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (lmulCharpoly k d x₀) f)) ≤ 1) →
  P (valuationIdentity_5 x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (valuationIdentity_5 x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (valuationIdentity_5 x₀ u) * P (algebraMap k F π) < 1)

def FinitePlaceOrderCondition (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), AlgebraMapDefsCondition P w ∧ order w π = 1 ∧ order P (algebraMap k F π) = e P

def NumberFieldFinitePlaceCondition_13 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), FinitePlaceOrderCondition k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), factorialLog d x₀ e P ≤ finrank ℚ F * (10 * (d + 1) ^ 3)

def NumberFieldFinitePlaceCondition_39 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 → FinitePlaceOrderCondition k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), factorialLog d x₀ e P ≤ finrank ℚ F * (logarithmicRadical x₀ + cfInProof F)

def NumberFieldFinitePlaceCondition_45 : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → FinitePlaceOrderCondition k e →
    (Function.support (factorialLog d x₀ e)).Finite

def ArithmeticRelativeFormCondition_18 : Prop := NumberFieldFinitePlaceCondition_11 → FInProof_3 → NumberFieldFinitePlaceCondition_14 → NumberFieldFinitePlaceCondition_40 → NumberFieldFinitePlaceCondition_13 → NumberFieldFinitePlaceCondition_39 → NumberFieldFinitePlaceCondition_45 →
  NumberFieldFinrankCondition_116

def AbsoluteValueMatrixCondition_8 : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ) (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def NumberFieldMatrixCondition_46 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (logInProof : FinitePlace F → ℝ) (W : FinitePlace L) (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k), FinrankLinearIndependentCondition_2 k d s e x₀ v x V →
  FinitePlaceLmulCharpolyCondition k d x₀ logInProof → BGtIsAdmissibleSubData (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, IdealAbsNormCondition w x ((C * V) a)) →
    W (matrixValuationIdentity x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (logInProof (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def NumberFieldMatrixCondition_50 : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L) (C : Matrix (Fin s) (Fin s) k),
  FinrankLinearIndependentCondition_2 k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (matrixValuationIdentity x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def NumberFieldMatrixCondition_44 : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), BGtIsAdmissibleSubData (algebraMap k L) W w → (∀ a, IdealAbsNormCondition w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → FinitePlaceInfinitePlaceCondition x V G

def NumberFieldLogCondition_29 : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (logInProof : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F) (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, logInProof P = 0) → ∑ P ∈ S, logInProof P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (logInProof (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def LogFactorialCondition_3 : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤ factorialInProof_3 d

def ArithmeticVariantsCondition_7 : Prop := NumberFieldMatrixCondition_8 → NumberFieldBelowCondition → NumberFieldFinrankCondition_116 → NumberFieldMatrixCondition_46 → NumberFieldMatrixCondition_50 → NumberFieldMatrixCondition_44 →
  NumberFieldLogCondition_29 → LogFactorialCondition_3 → NumberFieldMatrixCondition_9

def ArithmeticVariantsCondition_19 : Prop := NumberFieldAbsoluteValueCondition → FInProof_3 → NumberFieldFinitePlaceCondition_40
def ArithmeticVariantsCondition_18 : Prop := NumberFieldFinitePlaceCondition_5 → NumberFieldFinitePlaceCondition_39
def ArithmeticVariantsCondition_27 : Prop := NumberFieldFinitePlaceCondition_5 → NumberFieldFinitePlaceCondition_45
def ArithmeticVariantsCondition_21 : Prop := AbsoluteValueMatrixCondition_8 → NumberFieldFinitePlaceCondition_11 → NumberFieldMatrixCondition_46
def ArithmeticVariantsCondition_20 : Prop := NumberFieldAbsoluteValueCondition → Arithmetic.Variants.Toolkit.SymbolBound.MatrixDetCondition_10 → NumberFieldMatrixCondition_50
def ArithmeticRelativeFormCondition_17 : Prop := NumberFieldBelowCondition → NumberFieldInfinitePlaceCondition_32 → NumberFieldBelowCondition_2 → NumberFieldMatrixCondition_44
def ArithmeticRelativeFormCondition_19 : Prop := NumberFieldBelowCondition → NumberFieldBelowCondition_2 → NumberFieldInfinitePlaceCondition_8 → NumberFieldLogCondition_29

end Arithmetic.RelativeForm

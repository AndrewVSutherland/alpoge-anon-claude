import Mathlib

set_option autoImplicit false
noncomputable section
namespace ErgodicHeights.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : Type} [MeasurableSpace Y]
abbrev matrixSymplecticGroup (ι : Type) := Matrix ι ι ℝ
instance : MeasurableSpace (matrixSymplecticGroup ι) := borel _
instance : BorelSpace (matrixSymplecticGroup ι) := ⟨rfl⟩
def matrixInProof_16 (w : ι → ℝ) (A : matrixSymplecticGroup ι) : Prop := IsUnit A ∧ ∀ i j, A i j ≠ 0 → w i = w j
def idealMvPolynomial_2 (w : ι → ℝ) (X : matrixSymplecticGroup ι) : Prop := ∀ i j, X i j ≠ 0 → w j < w i
def linearEquivDilatransvection (w : ι → ℝ) (t : ℝ) : matrixSymplecticGroup ι := Matrix.diagonal fun i => Real.exp (t * w i)
def castGtDistinct (T : Y → Y) (A : Y → matrixSymplecticGroup ι) : ℕ → Y → matrixSymplecticGroup ι
  | 0, _ => 1
  | n + 1, y => A (T^[n] y) * castGtDistinct T A n y
def CharZeroCondition (P : Measure Y) (T : Y → Y) (w : ι → ℝ) (A : Y → matrixSymplecticGroup ι) : Prop :=
  Measurable A ∧ (∀ᵐ y ∂P, matrixInProof_16 w (A y)) ∧ ∀ ε > (0 : ℝ), ∃ C : Y → ℝ, Measurable C ∧ ∀ᵐ y ∂P, ∀ n : ℕ,
    ‖linearEquivDilatransvection w (-n) * castGtDistinct T A n y‖ + ‖(castGtDistinct T A n y)⁻¹ * linearEquivDilatransvection w n‖ ≤ C y * C (T^[n] y) * Real.exp (ε * n)
def IntegrableLogCondition_2 (P : Measure Y) (A : Y → matrixSymplecticGroup ι) : Prop := Integrable (fun y => Real.log (1 + ‖A y‖ + ‖(A y)⁻¹‖)) P
def MeasurableInfDistCondition {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Y → Submodule ℝ F) : Prop := ∀ c, Measurable fun y => infDist c (v y : Set F)

def IdealValuationSubringCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → matrixSymplecticGroup ι) (v : Y → Submodule ℝ (ι → ℝ)), MeasurePreserving T P P → CharZeroCondition P T w A → MeasurableInfDistCondition v →
    (∀ᵐ y ∂P, v (T y) ≤ (v y).map (A y).mulVecLin) → ∀ᵐ y ∂P, (v y).map (A y).mulVecLin = v (T y) ∧ ∀ t, (v y).map (linearEquivDilatransvection w t).mulVecLin = v y
def MeasurableSpaceStandardBorelSpace : Prop := ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Y) [IsFiniteMeasure P] (F : Y → ℕ → ℝ) (G : Set Y),
  Measurable F → (∀ᵐ y ∂P, y ∈ G) → ∀ η > (0 : ENNReal), ∃ K ⊆ G, MeasurableSet K ∧ P Kᶜ ≤ η ∧ IsCompact (F '' K)
def FinrankSubringCondition : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (Y : Type) [MeasurableSpace Y]
  (f : ℕ → Y → F →ₗ[ℝ] ℝ), (∀ i c, Measurable fun y => f i y c) → MeasurableInfDistCondition fun y => ⨅ i, LinearMap.ker (f i y)
def MvPolynomialTopCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y)
  (w : ι → ℝ) (A : Y → matrixSymplecticGroup ι), Ergodic T P → CharZeroCondition P T w A →
    (Integrable (fun y => Real.log (1 + ‖A y‖)) P ∨ Integrable (fun y => Real.log (1 + ‖(A y)⁻¹‖)) P) → IntegrableLogCondition_2 P A

def adjoinEqA (T : Y ≃ᵐ Y) (A : Y → matrixSymplecticGroup ι) : ℤ → Y → matrixSymplecticGroup ι
  | .ofNat n, y => castGtDistinct T A n y
  | .negSucc n, y => (castGtDistinct T A (n + 1) (T.symm^[n + 1] y))⁻¹
def existsEqNegOfNatSmul (T : Y ≃ᵐ Y) : ℤ → Y → Y
  | .ofNat n => T^[n]
  | .negSucc n => T.symm^[n + 1]
def submoduleCompletion (T : Y ≃ᵐ Y) (A : Y → matrixSymplecticGroup ι) (χ : ℝ) (y : Y) (v : ι → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, ‖(adjoinEqA T A n y).mulVec v‖ ≤ C * Real.exp (χ * n + ε * |(n : ℝ)|)
def ErgodicMeasurableCondition (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → matrixSymplecticGroup ι) : Prop := Ergodic T P ∧ Measurable A ∧ (∀ y, IsUnit (A y)) ∧ IntegrableLogCondition_2 P A
def InjInjectivePadicValNatData (P : Measure Y) (T : Y ≃ᵐ Y) (A : Y → matrixSymplecticGroup ι) (w : ι → ℝ) (Z : Y → matrixSymplecticGroup ι) : Prop :=
  Measurable Z ∧ ∀ᵐ y ∂P, IsUnit (Z y) ∧ matrixInProof_16 w ((Z (T y))⁻¹ * A y * Z y) ∧ ∀ i, submoduleCompletion T A (w i) y fun j => Z y j i
def Sub (P : Measure Y) (T : Y → Y) (a : ℕ → Y → ℝ) (χ : ℝ) : Prop := (∀ n, Measurable (a n) ∧ Integrable (a n) P) ∧ (∀ y, a 0 y = 0) ∧
  (∀ k n y, a (k + n) y ≤ a k y + a n (T^[k] y)) ∧ Tendsto (fun n : ℕ => (∫ y, a n y ∂P) / n) atTop (𝓝 χ)
def MeasurableSpaceMeasureCondition_18 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → matrixSymplecticGroup ι), ErgodicMeasurableCondition P T A → ∃ w Z, InjInjectivePadicValNatData P T A w Z
def ExpBasisCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (T : Y ≃ᵐ Y) (A : Y → matrixSymplecticGroup ι), (∀ y, IsUnit (A y)) →
  (∀ k n y, existsEqNegOfNatSmul T (k + n) y = existsEqNegOfNatSmul T n (existsEqNegOfNatSmul T k y) ∧ adjoinEqA T A (k + n) y = adjoinEqA T A n (existsEqNegOfNatSmul T k y) * adjoinEqA T A k y ∧ IsUnit (adjoinEqA T A n y)) ∧
  (Measurable A → ∀ n, Measurable (adjoinEqA T A n) ∧ Measurable fun y => (A y)⁻¹)
def MeasurableSpaceMeasureCondition_17 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable f P → ∀ᵐ y ∂P, Tendsto (fun n : ℕ => birkhoffSum T f n y / n) atTop (𝓝 (∫ y, f y ∂P))
def MeasurableSpaceMeasureCondition_10 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (f : Y → ℝ), Ergodic T P → Measurable f →
  Integrable (fun y => f (T y) - f y) P → ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℤ, |f (existsEqNegOfNatSmul T n y)| ≤ C + ε * |(n : ℝ)|
def MeasurableSpaceMeasureCondition_14 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, Ergodic T P → Sub P T a χ →
  ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, a n y ≤ C + (χ + ε) * n
def MeasurableSpaceMeasureCondition_2 : Prop := ∀ (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y → Y) a χ, MeasurePreserving T P P → Sub P T a χ →
  0 < χ → P {y | ∃ᶠ n in atTop, ∀ k ≤ n, a (n - k) (T^[k] y) ≤ a n y} ≠ 0
def SubmoduleTransposeCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ p : Submodule ℝ (ι → ℝ) → matrixSymplecticGroup ι,
  (∀ v, (p v).transpose = p v ∧ p v * p v = p v ∧ LinearMap.range (p v).mulVecLin = v ∧ (p v).trace = Module.finrank ℝ v) ∧
  (∀ (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (ι → ℝ)), MeasurableInfDistCondition v ↔ Measurable fun y => p (v y)) ∧
  ∃ c : ℝ, ∀ (g : matrixSymplecticGroup ι) v v', IsUnit g → ‖p (v.map g.mulVecLin) - p (v'.map g.mulVecLin)‖ ≤ c * ‖g‖ * ‖g⁻¹‖ * ‖p v - p v'‖
def MeasurableSpaceSubmoduleCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (B : ℕ → Y → matrixSymplecticGroup ι) (v : Y → Submodule ℝ (ι → ℝ)),
  (∀ k, Measurable (B k)) → (∀ y u, u ∈ v y ↔ Summable fun k => ‖(B k y).mulVec u‖ ^ 2) → MeasurableInfDistCondition v
def MeasurableSpaceMeasureCondition_13 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
  (T : Y ≃ᵐ Y) (A : Y → matrixSymplecticGroup ι), ErgodicMeasurableCondition P T A → ∃ (χ : ℝ) (k : ℕ) (v : Y → Submodule ℝ (ι → ℝ)), 0 < k ∧ MeasurableInfDistCondition v ∧ ∀ᵐ y ∂P, Module.finrank ℝ (v y) = k ∧
    (v y).map (A y).mulVecLin = v (T y) ∧ (∀ u ∈ v y, submoduleCompletion T A χ y u) ∧ ∀ ε > (0 : ℝ), ∃ C, ∀ n : ℕ, ‖(adjoinEqA T A (-n) y)⁻¹‖ ≤ C * Real.exp ((χ + ε) * n)
def SequenceOfBlowupsSubmoduleCondition : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (v : Y → Submodule ℝ (Fin k ⊕ Fin l → ℝ)), MeasurableInfDistCondition v →
  ∃ (M : Y → matrixSymplecticGroup (Fin k ⊕ Fin l)) (c : ℝ), Measurable M ∧ ∀ y, IsUnit (M y) ∧ ‖M y‖ + ‖(M y)⁻¹‖ ≤ c ∧
    (Module.finrank ℝ (v y) = k → ∀ u, (M y).mulVec u ∈ v y ↔ ∀ i, u (.inr i) = 0)
def MeasurableSpaceMeasureCondition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → matrixSymplecticGroup ι) (χ : ℝ), ErgodicMeasurableCondition P T A → (∀ᵐ y ∂P, ∀ u, submoduleCompletion T A χ y u) →
    ∀ᵐ y ∂P, ∀ ε > (0 : ℝ), ∃ C, ∀ k n : ℤ, ‖adjoinEqA T A n (existsEqNegOfNatSmul T k y)‖ ≤ C * Real.exp (χ * n + ε * (|(n : ℝ)| + |(k : ℝ)|))
def MeasurableSpaceMeasureCondition_3 : Prop := ∀ (k l : ℕ) (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y) (A : Y → matrixSymplecticGroup (Fin k ⊕ Fin l))
  (χ : ℝ) w Z, ErgodicMeasurableCondition P T A → (∀ y, (A y).toBlocks₂₁ = 0) → ErgodicMeasurableCondition P T (fun y => (A y).toBlocks₁₁) → ErgodicMeasurableCondition P T (fun y => (A y).toBlocks₂₂) →
    (∀ᵐ y ∂P, ∀ u, submoduleCompletion T (fun y => (A y).toBlocks₁₁) χ y u) → InjInjectivePadicValNatData P T (fun y => (A y).toBlocks₂₂) w Z → (∀ i, w i ≤ χ) →
    ∃ Z', InjInjectivePadicValNatData P T A (Sum.elim (fun _ => χ) w) Z'
def MeasurableSpaceMeasureCondition_8 : Prop := ExpBasisCondition → MeasurableSpaceMeasureCondition_13 → SequenceOfBlowupsSubmoduleCondition → MeasurableSpaceMeasureCondition_3 → MeasurableSpaceMeasureCondition_18
def MeasurableSpaceMeasureCondition_9 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Y : Type) [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P] (T : Y ≃ᵐ Y)
  (A : Y → matrixSymplecticGroup ι) w Z, MeasurePreserving T P P → Measurable A → (∀ y, IsUnit (A y)) → InjInjectivePadicValNatData P T A w Z →
    CharZeroCondition P T w (fun y => (Z (T y))⁻¹ * A y * Z y) ∧ ∀ᵐ y ∂P, ∀ χ u, submoduleCompletion T A χ y ((Z y).mulVec u) ↔ ∀ i, u i ≠ 0 → w i = χ

end ErgodicHeights.G

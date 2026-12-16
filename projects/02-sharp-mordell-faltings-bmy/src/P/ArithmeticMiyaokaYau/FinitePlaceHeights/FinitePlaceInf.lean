import P.ArithmeticMiyaokaYau.NodalCharts.Ext

noncomputable section

namespace Arithmetic.Parshin.PluricanonicalDegree

open Module NumberField DynamicalSetting
open scoped Classical

def NumberFieldCondition_2 (p : ∀ (F : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier], Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier], p F

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

def dNotMemAdjoin (l : FinitePlace F) : ℝ := Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)

variable (F) in
def valuationLtOne_5 : ℝ := Real.log |(discr F : ℝ)|

variable (F) in
structure FinitePlacePrimePrimeData where
  p : FinitePlace F → ℕ
  π : FinitePlace F → F
  prime : ∀ l, (p l).Prime
  lt : ∀ l : FinitePlace F, l (p l) < 1
  le : ∀ l, Real.log (p l) ≤ dNotMemAdjoin l
  size : ∀ l : FinitePlace F, l (π l) = Real.exp (-dNotMemAdjoin l)
  top : ∀ (l : FinitePlace F) (a : F), l a < 1 → l a ≤ l (π l)

def FinitePlacePrimePrimeData.hasDerivAtEqEta (P : FinitePlacePrimePrimeData F) (l : FinitePlace F) : ℝ := Real.log (l (P.π l / P.p l))

variable [Algebra F AlgebraicClosureCarrier] [Algebra E AlgebraicClosureCarrier]

def HermiteCondition (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (l : FinitePlace F) : Prop :=
  IsNonarchimedean v ∧ ∃ t : ℝ, 0 < t ∧ ∀ a : F, v (up a) = l a ^ t

structure Std (T : Ext E) : Prop where
  inf : ∀ v, ∃ σ : AlgebraicClosureCarrier →+* ℂ, ∀ a, T.inf v a = ‖σ a‖
  fin : ∀ v, IsNonarchimedean (T.fin v)

variable (F) in
structure BelowInProof (T : Ext E) where
  inf : InfinitePlace E → InfinitePlace F
  fin : FinitePlace E → FinitePlace F
  t : FinitePlace E → ℝ
  pos : ∀ v, 1 ≤ t v
  inf_eq : ∀ v (a : F), T.inf v (up a) = inf v a
  evalEqZero_10 : ∀ v (a : F), T.fin v (up a) = fin v a ^ t v
  fibre : ∀ l, {v | fin v = l}.Finite
  infinitePlaceInProof_7 : ∀ φ : InfinitePlace F → ℝ,
    finrank ℚ F * ∑ v, v.mult * φ (inf v) = finrank ℚ E * ∑ l, l.mult * φ l
  sumEqFinrank : ∀ φ : FinitePlace F → ℝ, (Function.support φ).Finite →
    finrank ℚ F * ∑ᶠ v, t v * φ (fin v) = finrank ℚ E * ∑ᶠ l, φ l

end

def ExtStdCondition : Prop := NumberFieldCondition_2 fun E _ _ _ => ∃ T : Ext E, Std T
def ArithmeticCondition_88 : Prop := ExtStdCondition

def SubringMatrixCondition_2 : Prop := NumberFieldCondition_2 fun F _ _ _ => ∀ v : AbsoluteValue AlgebraicClosureCarrier ℝ, IsNonarchimedean v →
  (∃ n : ℕ, n ≠ 0 ∧ v n < 1) → ∃ l : FinitePlace F, HermiteCondition v l
def ArithmeticCondition_58 : Prop := SubringMatrixCondition_2

def SubmonoidMatrixSubmoduleIdealData : Prop := NumberFieldCondition_2 fun F _ _ _ => ∀ v (l : FinitePlace F), HermiteCondition v l →
  ∃ v' : AbsoluteValue AlgebraicClosureCarrier ℝ, (∀ a : F, v' (up a) = l a) ∧ ∀ a, v' a ≤ 1 ↔ v a ≤ 1
def PolynomialAevalCondition : Prop := SubmonoidMatrixSubmoduleIdealData

def MvPolynomialLenData : Prop := NumberFieldCondition_2 fun E _ _ _ =>
  (∀ (T : Ext E) (φ : InfinitePlace E → ℝ) (ψ : FinitePlace E → ℝ), ∃ y : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ,
    (∀ v, y (T.inf v) = φ v) ∧ ∀ v, y (T.fin v) = ψ v) ∧
  (∀ Z : Finset AlgebraicClosureCarrier, ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (_ : Algebra E' AlgebraicClosureCarrier),
    subalgebraInProof E ≤ subalgebraInProof E' ∧ ∀ a ∈ Z, subalgebraInProof E' a) ∧
  (∀ a : AlgebraicClosureCarrier, (∀ γ : AlgebraicClosureCarrier ≃ₐ[E] AlgebraicClosureCarrier, γ a = a) → subalgebraInProof E a) ∧ 0 ≤ valuationLtOne_5 E ∧
  ∀ n : ℕ, n ≠ 0 → (Function.support fun v : FinitePlace E => Real.log (v n)).Finite ∧
    ∑ᶠ v : FinitePlace E, Real.log (v n) = -(finrank ℚ E * Real.log n)
def ArithmeticCondition_43 : Prop := MvPolynomialLenData

def NumberFieldInfinitePlaceCondition_36 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (φ : InfinitePlace F → ℝ),
    ∑ v : InfinitePlace E, v.mult * φ (v.comap (algebraMap F E)) = finrank F E * ∑ l, l.mult * φ l
def ArithmeticCondition_288 : Prop := NumberFieldInfinitePlaceCondition_36

def NumberFieldFinitePlaceCondition_46 : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
  ∃ (f : FinitePlace E → FinitePlace F) (t : FinitePlace E → ℕ), (∀ v, 0 < t v) ∧
    (∀ v (a : F), v (algebraMap F E a) = f v a ^ t v) ∧
    ∀ l, ∃ S : Finset (FinitePlace E), (∀ v, v ∈ S ↔ f v = l) ∧ ∑ v ∈ S, t v = finrank F E
def ArithmeticCondition_208 : Prop := NumberFieldFinitePlaceCondition_46

def ExtSubalgebraCondition_6 : Prop := NumberFieldCondition_2 fun F _ _ _ => NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, subalgebraInProof F ≤ subalgebraInProof E →
  Nonempty (BelowInProof F T)
def ArithmeticCondition_309 : Prop := NumberFieldInfinitePlaceCondition_36 → NumberFieldFinitePlaceCondition_46 → ExtSubalgebraCondition_6

def HeightLogHeightCondition_6 : Prop := NumberFieldCondition_2 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E),
  Height.logHeight a = finrank ℚ E * heightImpl fun i => up (a i)
def ArithmeticCondition_232 : Prop := NumberFieldInfinitePlaceCondition_36 → NumberFieldFinitePlaceCondition_46 → HeightLogHeightCondition_6

def MvPolynomialBoundedDegreeCondition_6 : Prop := NumberFieldCondition_2 fun E _ _ _ => ∀ (T : Ext E) (ι : Type) [Finite ι] (a : ι → AlgebraicClosureCarrier),
  (∀ i, subalgebraInProof E (a i)) → (a ≠ 0 → (Function.support fun v => Real.log (⨆ i, T.fin v (a i))).Finite ∧
    T.disjointUnionImpl (fun v => Real.log (⨆ i, v (a i))) = finrank ℚ E * heightImpl a) ∧
  (Function.support fun v => Real.log (max 1 (⨆ i, T.fin v (a i)))).Finite ∧
    T.disjointUnionImpl (fun v => Real.log (max 1 (⨆ i, v (a i)))) = finrank ℚ E * ht a
def ArithmeticCondition_236 : Prop := HeightLogHeightCondition_6 → MvPolynomialBoundedDegreeCondition_6

def HeightLogHeightCondition_4 : Prop := (∀ (ι κ : Type) [Finite ι] [Finite κ] (a : ι → AlgebraicClosureCarrier) (a' : κ → AlgebraicClosureCarrier),
  (∀ j, a' j = 0 ∨ a' j = 1 ∨ ∃ i, a' j = a i) → 0 ≤ ht a' ∧ ht a' ≤ ht a) ∧
  NumberFieldCondition_2 fun E _ _ _ => ∀ (ι : Type) [Finite ι] (a : ι → E) (i : ι),
    Height.logHeight₁ (a i) ≤ finrank ℚ E * ht fun i => up (a i)
def ArithmeticCondition_300 : Prop := MvPolynomialLenData → HeightLogHeightCondition_6 → HeightLogHeightCondition_4

def NumberFieldCondition_58 : Prop := ∀ (F : Type) [Field F] [NumberField F], Nonempty (FinitePlacePrimePrimeData F)
def ArithmeticCondition_254 : Prop := NumberFieldCondition_58

def NumberFieldSupportCondition_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlacePrimePrimeData F),
  (Function.support P.hasDerivAtEqEta).Finite ∧ ∑ᶠ l, P.hasDerivAtEqEta l ≤ valuationLtOne_5 F
def ArithmeticCondition_336 : Prop := NumberFieldSupportCondition_3

def NumberFieldFinrankCondition_293 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (valuationLtOne_5 F + 1))
def ArithmeticCondition_213 : Prop := NumberFieldFinrankCondition_293

def IsHomogeneousSubalgebraCondition : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (valuationLtOne_5 F + 1))
def ArithmeticCondition_100 : Prop := NumberFieldFinrankCondition_293 → IsHomogeneousSubalgebraCondition

def GenData : Prop := ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ NumberFieldCondition_2 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + dNotMemAdjoin l) + valuationLtOne_5 F + 1)
def GenDataGermConditionCondition : Prop := MvPolynomialLenData → HeightLogHeightCondition_6 → NumberFieldCondition_58 → IsHomogeneousSubalgebraCondition → GenData

def Flat : Prop := NumberFieldCondition_2 fun F _ _ _ => ∀ v (l : FinitePlace F), HermiteCondition v l → ∀ (ι : Type) [Finite ι]
  (x : ι → AlgebraicClosureCarrier), (∀ i, v (x i) ≤ 1) → ∃ (n : ℕ) (β : Fin n → AlgebraicClosureCarrier) (z : Fin n → ι → F), LinearIndependent F β ∧
    (∀ j, v (β j) ≤ 1 ∧ ∀ i, l (z j i) ≤ 1) ∧ ∀ i, x i = ∑ j, β j * up (z j i)
def FlatCondition_3 : Prop := Flat

structure NumberFieldPlaceCondition : Prop where
  ext : ExtStdCondition
  restrict : SubringMatrixCondition_2
  root : SubmonoidMatrixSubmoduleIdealData
  plain : MvPolynomialLenData
  below : ExtSubalgebraCondition_6
  rel : HeightLogHeightCondition_6
  sum : MvPolynomialBoundedDegreeCondition_6
  part : HeightLogHeightCondition_4
  idealNeZero : NumberFieldCondition_58
  mvPolynomialNorm : NumberFieldSupportCondition_3
  patch : GenData
  flat : Flat

end Arithmetic.Parshin.PluricanonicalDegree

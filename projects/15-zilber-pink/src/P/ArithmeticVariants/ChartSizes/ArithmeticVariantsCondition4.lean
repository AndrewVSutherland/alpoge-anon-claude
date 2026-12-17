import P.ArithmeticVariants.ChartSizes.ArithmeticVariantsCondition2
import P.AbcRelativeForms.EtaleCharts.Height

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)
open Arithmetic.Variants.Toolkit.ChartSizes

def MatrixRelativeInequalityAtCondition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSize (arithmeticVariants_2 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSize (arithmeticVariants_2 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def MatrixVecMulCondition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def ArithmeticVariantsCondition : Prop := MvPolynomialBoundedDegreeCondition → MatrixMvPolynomialCondition_2 → MatrixRelativeInequalityAtCondition

structure MatrixClassesData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) : Prop where
  size : 𝓛.CardNatAbsCondition g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : EtalePointTangentFrames 𝓛 c₀ x V A
  normal : ∀ b, DerivationPderivCondition 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = arithmeticRelativeForm 𝒩.ε x V A ν
  named : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else derivationInProof_2 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm 𝒩.ε x V A ν).A (.inl i))
    ((arithmeticRelativeForm 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  chartShiftCondition : ∀ f, (𝒩.chartImpl f).ShiftCondition W
  matrixGt : ∀ f, (∃ p, q (nm p) = (𝒩.chartImpl f).algebraMapIdentity (arithmeticRelativeForm 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chartImpl f).mvPolynomialInProof_31 (arithmeticRelativeForm 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ → μ.1 ∈ Set.range nm
  addSubgroupInProof_4 : ∀ f, IdealSpanCondition q (𝒩.chartImpl f).real (some (𝒩.classes.β f))
      ((𝒩.chartImpl f).mvPolynomialInProof_4 (arithmeticRelativeForm 𝒩.ε x V A ν) D W l') ∧
    ∀ i, IdealSpanCondition q (𝒩.chartImpl f).real (𝒩.classes.z f i) ((𝒩.chartImpl f).evalIdentity_2 (arithmeticRelativeForm 𝒩.ε x V A ν) i)

def MatrixCondition_10 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S) (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, derivationInProof_2 c z.x (𝓛.ρ i) = 0 ∧ (subst c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ) ∧
    IsUnit (eval z.x (matrixDependent fun i => subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, derivationInProof_2 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else derivationInProof_2 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def MatrixCondition_11 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l, derivationInProof_2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧ (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, derivationInProof_2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def MatrixCondition_12 : Prop := MvPolynomialBoundedDegreeCondition → EtaleCoordinatesEvalIdentity → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) → (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chartImpl f).RegularImpl z W ∧ IdealSpanCondition v (𝒩.chartImpl f).real (some (𝒩.classes.β f)) ((𝒩.chartImpl f).mvPolynomialInProof_4 z D W l') ∧
    ∀ i, IdealSpanCondition v (𝒩.chartImpl f).real (𝒩.classes.z f i) ((𝒩.chartImpl f).evalIdentity_2 z i)

def aevalMatrixDependent {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F) (ε : Fin s ≃ σ) (W D l' : ℕ)
    (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set F :=
  let z := arithmeticRelativeForm ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = evalEqUniv z k) ∨ y = aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else derivationInProof_2 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularImpl z W ∧ (y = κ.algebraMapIdentity z ∨ (∃ i, y = κ.mvPolynomialInProof_31 z i) ∨
      y = (κ.mvPolynomialInProof_4 z D W l').1 / (κ.mvPolynomialInProof_4 z D W l').2.1 ∨ ∃ i, y = (κ.evalIdentity_2 z i).1 / (κ.evalIdentity_2 z i).2.1))}

def MatrixSpanCondition : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ'] (s r r' g D W l' : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := aevalMatrixDependent 𝓛 c₀ ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ arithmeticVariants_5 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim c₀ c') x) y

def RelativeInequalityAtBoundedDegree : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (c' : γ' → F)
  (x : σ ⊕ Fin r → F) V A, 𝓛.CardNatAbsCondition g → EtalePointTangentFrames 𝓛 c₀ x V A → (∀ i, Bounded g (mvPolynomialInProof_104 𝓛 γ' i)) ∧
    AevalPderivCondition (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => subst (Sum.elim c₀ c') (mvPolynomialInProof_104 𝓛 γ' i)) x

def ModelIdealCondition_7 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (𝓜 : ModelInProof γ 𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → F) (matrixMvPolynomial : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), AevalConditionIsUnitCondition 𝓜 I → q ∘ co = x →
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ derivationInProof_2 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    derivationInProof_2 (Sum.elim c₀ c') x (den f) * q (sym f) = derivationInProof_2 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), AevalCondition_2 I c → IsPointInProof 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) (den f)) ∧
      v (sym f) * derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) (den f) = derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) (num f)) →
    (∀ h, Bounded (2 * (arithmeticVariants (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      derivationInProof_2 (Sum.elim c₀ c') x h = 0 → derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) h = 0) →
    𝒩.MatrixPosCardBitsData 𝓛 δ D W l' (c ∘ matrixMvPolynomial ∘ Sum.inl) T v

def MatrixConditionCondition_3 : Prop := MatrixRelativeInequalityAtCondition → MvPolynomialQuotOfSizeCondition → EtaleCoordinatesEvalIdentity → EtaleCoordinatesCardCondition_2 → EtaleCoordinatesShiftCondition →
  MatrixSpanCondition

def MatrixConditionCondition_4 : Prop := MvPolynomialBoundedDegreeCondition → NumDenCondition → MatrixCondition_10 → MatrixCondition_11 → MatrixCondition_12 → EtaleCoordinatesEvalIdentity →
  ModelIdealCondition_7

def ArithmeticVariantsCondition_2 : Prop := RelativeInequalityAtBoundedDegree → MatrixSpanCondition → MatrixVecMulCondition → EtaleCoordinatesShiftCondition → ModelIdealCondition_7 → ArithmeticVariantsCondition_3 →
  ArithmeticRelativeFormCondition

end Arithmetic.RelativeForm.ModelInProof

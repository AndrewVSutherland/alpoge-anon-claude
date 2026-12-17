import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage
open Fintype (card)

structure MatrixClassesData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
    (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.CardNatAbsCondition g
  degree : ∀ i, (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst 𝓛.c (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : 𝓛.EtalePointTangentFrames x V A
  normal : ∀ b, 𝓛.DerivationPderivCondition x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = arithmeticRelativeForm 𝒩.ε x V A ν
  named : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDependent fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst 𝓛.c (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
    if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0) else mvPolynomialInProof_13 𝓛.c (x ∘ .inl)
    (pderiv (.inr j) (𝓛.R i))).det
  span : ∃ p, q (nm p) = (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm 𝒩.ε x V A ν).A (.inl i))
    ((arithmeticRelativeForm 𝒩.ε x V A ν).ν (.inl i)) (𝒩.span j)).det
  chartShiftCondition : ∀ f, (𝒩.chartImpl f).ShiftCondition W
  matrixGt : ∀ f, (∃ p, q (nm p) = (𝒩.chartImpl f).algebraMapIdentity (arithmeticRelativeForm 𝒩.ε x V A ν)) ∧
    ∀ i, ∃ p, q (nm p) = (𝒩.chartImpl f).mvPolynomialInProof_31 (arithmeticRelativeForm 𝒩.ε x V A ν) i
  classes : ∀ f, (𝒩.classes.β f).1 ∈ Set.range nm ∧ ∀ i μ, 𝒩.classes.z f i = some μ →
      μ.1 ∈ Set.range nm
  addSubgroupInProof_4 : ∀ f, IdealSpanCondition q (𝒩.chartImpl f).real (some (𝒩.classes.β f))
      ((𝒩.chartImpl f).mvPolynomialInProof_4 (arithmeticRelativeForm 𝒩.ε x V A ν) D W l') ∧
    ∀ i, IdealSpanCondition q (𝒩.chartImpl f).real (𝒩.classes.z f i)
        ((𝒩.chartImpl f).evalIdentity_2 (arithmeticRelativeForm 𝒩.ε x V A ν) i)

def MatrixCondition_10 : Prop := MvPolynomialBoundedDegreeCondition →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  (∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  (∀ l, IsUnit (z.x l)) ∧ (∀ i, z.x (.inl (𝓛.e i)) = T i) ∧
    (∀ i, mvPolynomialInProof_13 c z.x (𝓛.ρ i) = 0 ∧ (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (𝓛.ρ i)).totalDegree ≤
        2 ^ δ) ∧
    IsUnit (eval z.x (matrixDependent fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (𝓛.ρ i))) ∧
    (∀ i ∉ Finset.univ.map 𝓛.e, mvPolynomialInProof_13 c (z.x ∘ .inl) (𝓛.R i) = 0) ∧
    IsUnit (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mvPolynomialInProof_13 c (z.x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det

def MatrixCondition_11 : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      mvPolynomialInProof_13 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
    (∀ a, tangent (z.V · a)) ∧ (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧
      (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l,
          mvPolynomialInProof_13 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a)
              = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def MatrixCondition_12 : Prop := MvPolynomialBoundedDegreeCondition → EtaleCoordinatesEvalIdentity →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chartImpl f).RegularImpl z W ∧ IdealSpanCondition v (𝒩.chartImpl f).real (some (𝒩.classes.β f))
    ((𝒩.chartImpl f).mvPolynomialInProof_4 z D W l') ∧ ∀ i, IdealSpanCondition v (𝒩.chartImpl f).real (𝒩.classes.z f i)
        ((𝒩.chartImpl f).evalIdentity_2 z i)

end ExplicitBounds.NumberFieldAbc.ChartSizes

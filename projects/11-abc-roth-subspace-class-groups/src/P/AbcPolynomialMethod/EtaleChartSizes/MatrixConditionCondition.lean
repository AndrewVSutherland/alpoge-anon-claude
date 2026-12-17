import P.AbcPolynomialMethod.EtaleChartSizes.MatrixCondition

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open Arithmetic MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm NumberFieldAbc.GrowthSteps NumberFieldAbc.FinalStage
open Fintype (card)

def arithmeticVariants_5 (N s' W : ℕ) : ℕ := 8 * (N + 1) ^ 2 * (arithmeticVariants_3 N s' W + 1)

def arithmeticVariants_4 (N g W D l' : ℕ) : ℕ :=
  100 * (arithmeticAbelianHeights_6 N W D l' + arithmeticVariants_2 N g + 3) * (N + 1) ^ 2 * (arithmeticVariants_2 N g + g + 2)

def aevalMatrixDependent {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (ε : Fin s ≃ σ)
    (W D l' : ℕ)
    (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ)
    (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (span : σ → Fin 𝓛.s ⊕ Fin r') : Set ℚ :=
  let z := arithmeticRelativeForm ε x V A ν
  {y | y ≠ 0 ∧ ((∃ k, y = evalEqUniv z k) ∨ y = aeval x (matrixDependent
      fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst 𝓛.c (𝓛.ρ i)) ∨
    y = (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
      else mvPolynomialInProof_13 𝓛.c (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det ∨
    y = (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (span j)).det ∨
    ∃ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularImpl z W ∧ (y = κ.algebraMapIdentity z ∨ (∃ i, y = κ.mvPolynomialInProof_31 z i) ∨
      y = (κ.mvPolynomialInProof_4 z D W l').1 / (κ.mvPolynomialInProof_4 z D W l').2.1 ∨ ∃ i, y =
          (κ.evalIdentity_2 z i).1 / (κ.evalIdentity_2 z i).2.1))}

def mvPolynomialInProof_104 {σ : Type} {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (γ' : Type) :
    σ ⊕ Fin r → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ
  | .inl l => rename (Sum.map Sum.inl Sum.inl) (𝓛.R l)
  | .inr i => rename (Sum.map Sum.inl id) (𝓛.ρ i)

def MatrixSpanCondition : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (ε : Fin s ≃ σ) (c' : γ' → ℚ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ)
  (span : σ → Fin 𝓛.s ⊕ Fin r'), 𝓛.CardNatAbsCondition g → 𝓛.EtalePointTangentFrames x V A → r' ≤ card σ →
  (∀ b l, QuotOfSize g (Sum.elim c' x) (ν b l)) →
  let P := aevalMatrixDependent 𝓛 ε W D l' x V A ν span
  P.Finite ∧ P.ncard ≤ arithmeticVariants_5 (card σ + r) 𝓛.s W ∧
    ∀ y ∈ P, QuotOfSize (arithmeticVariants_4 (card σ + r) g W D l') (Sum.elim (Sum.elim 𝓛.c c') x) y

def RelativeInequalityAtBoundedDegree : Prop := ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
    (c' : γ' → ℚ)
  (x : σ ⊕ Fin r → ℚ) V A, 𝓛.CardNatAbsCondition g → 𝓛.EtalePointTangentFrames x V A → (∀ i, Bounded g (mvPolynomialInProof_104 𝓛 γ' i)) ∧
    AevalPderivCondition (Finset.univ.map (𝓛.e.trans (Function.Embedding.inl)))
      (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst (Sum.elim 𝓛.c c') (mvPolynomialInProof_104 𝓛 γ' i)) x

def ModelIdealCondition_7 : Prop := ∀ (σ γ' γ Φ ψ Ψ : Type) [Fintype σ] [DecidableEq σ] [Fintype Ψ]
  (s r r' δ g e W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ
      𝓛.s Φ Unit)
  (I : Ideal (MvPolynomial γ ℤ)) (c' : γ' → ℚ) (matrixMvPolynomial : 𝓛.γ ⊕ γ' → γ) (x : σ ⊕ Fin r → ℚ) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ) (q : Φ → ℚ)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), AevalConditionIsUnitCondition_3 𝓜 I → q ∘ co = x →
  MatrixClassesData 𝓛 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x (den f) ≠ 0 ∧
    mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x (den f) * q (sym f) = mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x (num
        f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), AevalCondition_3 I
      c →
    WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c T Θ v → (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (mvPolynomialInProof_13 (c ∘ matrixMvPolynomial) (v ∘ co) (den f)) ∧
      v (sym f) * mvPolynomialInProof_13 (c ∘ matrixMvPolynomial) (v ∘ co) (den f) = mvPolynomialInProof_13 (c ∘ matrixMvPolynomial) (v ∘ co) (num
          f)) →
    (∀ h, Bounded (2 * (arithmeticVariants (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      mvPolynomialInProof_13 (Sum.elim 𝓛.c c') x h = 0 → mvPolynomialInProof_13 (c ∘ matrixMvPolynomial) (v ∘ co) h = 0) →
    𝒩.MatrixPosCardBitsData 𝓛 δ D W l' (c ∘ matrixMvPolynomial ∘ Sum.inl) T v

def MatrixConditionCondition_3 : Prop := MatrixRelativeInequalityAtCondition → MvPolynomialQuotOfSizeCondition → EtaleCoordinatesEvalIdentity → EtaleCoordinatesCardCondition_2 →
  EtaleCoordinatesShiftCondition → MatrixSpanCondition
def MatrixConditionCondition_4 : Prop := MvPolynomialBoundedDegreeCondition → NumDenCondition → MatrixCondition_10 → MatrixCondition_11 → MatrixCondition_12 →
  EtaleCoordinatesEvalIdentity → ModelIdealCondition_7

end ExplicitBounds.NumberFieldAbc.ChartSizes

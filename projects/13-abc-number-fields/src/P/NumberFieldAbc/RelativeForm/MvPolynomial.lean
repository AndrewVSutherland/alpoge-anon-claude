import P.NumberFieldAbc.RelativeForm.ArithmeticVariantsCondition
import P.NumberFieldAbc.RelativeForm.Height

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One Arithmetic.V.WittTaylorExpansion
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)
open Arithmetic.Variants.Toolkit.ChartSizes

def MatrixRelativeInequalityAtCondition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F}
  (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.CardNatAbsCondition g →
      EtalePointTangentFrames 𝓛 c₀ x V A →
  ∀ l, (∀ i, QuotOfSize (arithmeticVariants_2 (card σ + r) g) (Sum.elim c₀ x) (V i l)) ∧
    ∀ k, QuotOfSize (arithmeticVariants_2 (card σ + r) g) (Sum.elim c₀ x) (A k l)

def MatrixVecMulCondition : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (s' r' : ℕ) {F : Type} [Field F]
  (A : Matrix (Fin s') σ F)
  (ν : Matrix (Fin r') σ F), (∀ z : σ → F, ∃ y y', z = Matrix.vecMul y A + Matrix.vecMul y' ν) →
  ∃ span : σ → Fin s' ⊕ Fin r', (Matrix.of fun i j =>
      Sum.elim (fun a => A a i) (fun b => ν b i) (span j)).det ≠ 0

def ArithmeticVariantsCondition : Prop := MvPolynomialBoundedDegreeCondition → MatrixMvPolynomialCondition_2 → MatrixRelativeInequalityAtCondition

structure MatrixClassesData {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] (c₀ : 𝓛.γ → F)
    (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (δ g W D l' : ℕ) (x : σ ⊕ Fin r → F) (V : Matrix σ (σ ⊕ Fin r) F)
    (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F) (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
    (nm : Ξ → Φ) : Prop where
  size : 𝓛.CardNatAbsCondition g
  degree : ∀ i, (subst c₀ (𝓛.ρ i)).totalDegree ≤ 2 ^ δ
  point : EtalePointTangentFrames 𝓛 c₀ x V A
  normal : ∀ b, DerivationPderivCondition 𝓛 c₀ x (ν b)
  names : 𝒩.name.map (fun o => o.elim 0 q) = arithmeticRelativeForm 𝒩.ε x V A ν
  named : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm
  jacobian : ∃ p, q (nm p) = aeval x (matrixDependent fun i => subst c₀ (𝓛.ρ i))
  etale : ∃ p, q (nm p) = (Matrix.of fun i j =>
      if i ∈ Finset.univ.map 𝓛.e then (if i = j then 1 else 0)
    else derivationInProof_2 c₀ (x ∘ .inl) (pderiv (.inr j) (𝓛.R i))).det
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
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (T : Fin 𝓛.s → S)
  (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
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
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  let tangent := fun y : σ ⊕ Fin r → S => ∀ i, ∑ l,
      derivationInProof_2 c z.x (pderiv (.inr l) (𝓛.ρ i)) * (z.x l * y l) = 0
  (∀ a b, z.x (.inl (𝒩.ε b)) * z.V (.inl (𝒩.ε b)) a = if a = b then 1 else 0) ∧
      (∀ a, tangent (z.V · a)) ∧
    (∀ a, tangent (z.A · a)) ∧ (∀ a, tangent (z.ν · a)) ∧ (∀ a, ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, derivationInProof_2 c (z.x ∘ .inl) (pderiv (.inr l) (𝓛.R i)) * (z.x (.inl l) * z.A (.inl l) a) = 0) ∧
    IsUnit (Matrix.of fun i j => Sum.elim (z.A (.inl i)) (z.ν (.inl i)) (𝒩.span j)).det

def MatrixCondition_12 : Prop := MvPolynomialBoundedDegreeCondition → EtaleCoordinatesEvalIdentity →
    ∀ (σ Φ ψ Ξ S : Type) [Fintype σ] [DecidableEq σ] [CommRing S]
  (s r r' δ g W D l' : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F) (nm : Ξ → Φ) (c : 𝓛.γ → S) (v : Φ → S),
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm →
  MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)) →
      (∀ φ, IsUnit (v φ)) →
  let z := 𝒩.name.map fun o => o.elim 0 v
  ∀ f, (𝒩.chartImpl f).RegularImpl z W ∧ IdealSpanCondition v (𝒩.chartImpl f).real (some (𝒩.classes.β f))
      ((𝒩.chartImpl f).mvPolynomialInProof_4 z D W l') ∧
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
      y = (κ.mvPolynomialInProof_4 z D W l').1 / (κ.mvPolynomialInProof_4 z D W l').2.1 ∨ ∃ i, y =
          (κ.evalIdentity_2 z i).1 / (κ.evalIdentity_2 z i).2.1))}

def MatrixSpanCondition : Prop := MvPolynomialBoundedDegreeCondition → ∀ (σ γ' : Type) [Fintype σ] [DecidableEq σ] [Fintype γ']
    (s r r' g D W l' : ℕ)
  (𝓛 : IsAlgClosedCharZeroCondition_2 σ r)
  {F : Type} [Field F] {c₀ : 𝓛.γ → F} (ε : Fin s ≃ σ) (c' : γ' → F) (x : σ ⊕ Fin r → F) V A
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F)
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
  (ν : Matrix (Fin r') (σ ⊕ Fin r) F) (q : Φ → F)
  (num den : Ψ → MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ)
  (co : σ ⊕ Fin r → Φ) (sym : Ψ → Φ), AevalConditionIsUnitCondition 𝓜 I → q ∘ co = x →
  MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym) →
  (∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ derivationInProof_2 (Sum.elim c₀ c') x (den f) ≠ 0 ∧
    derivationInProof_2 (Sum.elim c₀ c') x (den f) * q (sym f) = derivationInProof_2 (Sum.elim c₀ c') x (num f)) →
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin 𝓛.s → S) (Θ : S) (v : Φ → S), AevalCondition_2 I c →
      IsPointInProof 𝓜 c T Θ v →
    (∀ i, v (co (.inl (𝓛.e i))) = T i) →
    (∀ f, IsUnit (derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) (den f)) ∧
      v (sym f) * derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) (den f) = derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) (num f)) →
    (∀ h, Bounded (2 * (arithmeticVariants (card σ + r) g W D l' + 1) * (card Ψ * e + 1)) h →
      derivationInProof_2 (Sum.elim c₀ c') x h = 0 → derivationInProof_2 (c ∘ matrixMvPolynomial) (v ∘ co) h = 0) →
    𝒩.MatrixPosCardBitsData 𝓛 δ D W l' (c ∘ matrixMvPolynomial ∘ Sum.inl) T v

def MatrixConditionCondition_3 : Prop := MatrixRelativeInequalityAtCondition → MvPolynomialQuotOfSizeCondition → EtaleCoordinatesEvalIdentity → EtaleCoordinatesCardCondition_2 →
    EtaleCoordinatesShiftCondition →
  MatrixSpanCondition

def MatrixConditionCondition_4 : Prop := MvPolynomialBoundedDegreeCondition → NumDenCondition → MatrixCondition_10 → MatrixCondition_11 → MatrixCondition_12 →
    EtaleCoordinatesEvalIdentity →
  ModelIdealCondition_7

def ArithmeticVariantsCondition_2 : Prop := RelativeInequalityAtBoundedDegree → MatrixSpanCondition → MatrixVecMulCondition → EtaleCoordinatesShiftCondition →
    ModelIdealCondition_7 → ArithmeticVariantsCondition_3 →
  ArithmeticRelativeFormCondition

end Arithmetic.RelativeForm.ModelInProof

end

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

namespace MatrixVecMulCondition

def mvPolynomialIffEval {σ : Type} {s' r' : ℕ} (A : Matrix (Fin s') σ F) (ν : Matrix (Fin r') σ F) :
    Fin s' ⊕ Fin r' → σ → F :=
  Sum.elim (fun a => A a) (fun b => ν b)

theorem submoduleEqTop_7 {σ : Type} [Fintype σ] {s' r' : ℕ} (A : Matrix (Fin s') σ F)
    (ν : Matrix (Fin r') σ F) (h : ∀ z : σ → F, ∃ y y', z =
        Matrix.vecMul y A + Matrix.vecMul y' ν) :
    Submodule.span F (Set.range (mvPolynomialIffEval A ν)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨y, y', rfl⟩ := h z
  refine Submodule.add_mem _ ?_ ?_
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl a, rfl⟩)
  · rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun b _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b, rfl⟩)

end MatrixVecMulCondition

open MatrixVecMulCondition in
theorem hspanExistsLinearIndependent : MatrixVecMulCondition := by
  intro σ _ _ s' r' F _ A ν h
  obtain ⟨κ, a, -, hspanImpl, hli⟩ := exists_linearIndependent' F (mvPolynomialIffEval A ν)
  have htop : ⊤ ≤ Submodule.span F (Set.range (mvPolynomialIffEval A ν ∘ a)) := by
    rw [hspanImpl, submoduleEqTop_7 A ν h]
  let e : σ ≃ κ := (Pi.basisFun F σ).indexEquiv (Module.Basis.mk hli htop)
  refine ⟨a ∘ e, ?_⟩
  have hcol : LinearIndependent F
      (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col := by
    have : (Matrix.of fun i j => Sum.elim (fun a => A a i) (fun b => ν b i) ((a ∘ e) j)).col =
        (mvPolynomialIffEval A ν ∘ a) ∘ e := by
      funext j i
      simp only [Matrix.col_apply, Matrix.of_apply, Function.comp_apply, mvPolynomialIffEval]
      cases a (e j) <;> rfl
    rw [this]
    exact hli.comp e e.injective
  exact (Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcol) |>.ne_zero

end Arithmetic.RelativeForm.ModelInProof

end

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.One
open Fintype (card)
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

namespace MatrixCondition_12

private theorem boundedDegree (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ}
    (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (i : τ) :
    Bounded 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem boundedDegreeMvPolynomial_2 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) :
    Bounded g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem boundedDegreeMvPolynomial_3 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) :
    Bounded g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem matrixConditionEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCondition ι s s' r' S)
    (k : ArithmeticHyperbolicCarrier ι s s' r') : evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem aevalInProof_14 {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : PrimeSubfieldCondition ι s s' r' S) :
    (mvPolynomialInProof_83 ι s s' r').map (aeval (R := ℤ) (evalEqUniv z)).toRingHom = z := by
  cases z
  simp [PrimeSubfieldCondition.map, mvPolynomialInProof_83, evalEqUniv]

private theorem aevalIdentity_143 (hN : EtaleCoordinatesEvalIdentity) {σ : Type} [Fintype σ] [DecidableEq σ]
    {s s' r r' : ℕ}
    (κ : EtaleCoordinates σ s s' r) {R : Type} [CommRing R] (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.mvPolynomialInProof_31 z i = aeval (evalEqUniv z) (κ.mvPolynomialInProof_31 (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.algebraMapIdentity z = aeval (evalEqUniv z) (κ.algebraMapIdentity (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.evalIdentity_2 z i = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.evalIdentity_2 (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') i)) ∧
      κ.mvPolynomialInProof_4 z D W l' = Prod.map (aeval (evalEqUniv z)) (Prod.map (aeval (evalEqUniv z)) id)
        (κ.mvPolynomialInProof_4 (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (evalEqUniv z)).toRingHom
      (mvPolynomialInProof_83 (σ ⊕ Fin r) s s' r')
  rw [aevalInProof_14] at h
  exact h

open scoped Classical in
def mvPolynomialInProof_338 {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : PrimeSubfieldCondition ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : ArithmeticHyperbolicCarrier ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, evalEqUniv name k = some (nm p) then X (.inr h.choose) else 0

private theorem boundedDegreeMvPolynomial_29 (hB : MvPolynomialBoundedDegreeCondition) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : PrimeSubfieldCondition ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : ArithmeticHyperbolicCarrier ι s s' r') :
    Bounded 1 (mvPolynomialInProof_338 (γ := γ) name nm k) := by
  unfold mvPolynomialInProof_338
  split_ifs
  exacts [boundedDegreeMvPolynomial hB _, boundedDegreeMvPolynomial_3 hB 1]

private theorem aevalEqName {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ}
    (name : PrimeSubfieldCondition ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hRangeMembership_2 : ∀ k φ, evalEqUniv name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : ArithmeticHyperbolicCarrier ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (mvPolynomialInProof_338 name nm k) = evalEqUniv (name.map fun o => o.elim 0 u) k := by
  rw [matrixConditionEq]
  unfold mvPolynomialInProof_338
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : evalEqUniv name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hRangeMembership_2 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {submoduleInProof_25 γ Ξ S : Type} [CommRing S]

private theorem aevalIdentity_15 {R : Type} [CommRing R] (θ : submoduleInProof_25 → MvPolynomial (γ ⊕ Ξ) ℤ)
    (y : γ ⊕ Ξ → R)
    (e : submoduleInProof_25 → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial submoduleInProof_25 ℤ) : aeval y (aeval θ P) =
        aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : MvPolynomialBoundedDegreeCondition) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : submoduleInProof_25 → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (cardInProof_136 : MvPolynomialBoundedDegreeCondition_3 G y w)
    {eyImpl : submoduleInProof_25 → F}
    {vAddRingChar : submoduleInProof_25 → S} (hy : ∀ k, aeval y (θ k) = eyImpl k) (hw : ∀ k, aeval w (θ k) = vAddRingChar k)
    {P Q : MvPolynomial submoduleInProof_25 ℤ}
    (hP : Bounded b P) (hQ : Bounded b Q) (o : Option Ξ)
    (h : aeval eyImpl Q * o.elim 1 (y ∘ .inr) = aeval eyImpl P) :
    aeval vAddRingChar Q * o.elim 1 (w ∘ .inr) = aeval vAddRingChar P := by
  have hP' := (hB submoduleInProof_25 (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB submoduleInProof_25 (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [boundedDegreeMvPolynomial_2 hB 1, boundedDegreeMvPolynomial hB _]
  have hE : Bounded G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q)
        (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (boundedDegree hB (Nat.le_succ _) hn)
    exact boundedDegree hB (by omega) hs
  have logHeightLeFinrank : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : submoduleInProof_25 → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) =
          aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aevalIdentity_15 θ u e he, aevalIdentity_15 θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := cardInProof_136 _ hE (by rw [logHeightLeFinrank y eyImpl hy, h, sub_self])
  rwa [logHeightLeFinrank w vAddRingChar hw, sub_eq_zero] at h0

private theorem aevalInProof_11 (hB : MvPolynomialBoundedDegreeCondition) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : submoduleInProof_25 → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (cardInProof_136 : MvPolynomialBoundedDegreeCondition_3 G y w) {eyImpl : submoduleInProof_25 → F} {vAddRingChar : submoduleInProof_25 → S} (hy : ∀ k, aeval y (θ k) = eyImpl k)
    (hw : ∀ k, aeval w (θ k) = vAddRingChar k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hvImpl : ∀ p, w (.inr p) = v (nm p)) (optionEquivLeftInProof_2 : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial submoduleInProof_25 ℤ × MvPolynomial submoduleInProof_25 ℤ × ℤ × ℤ) (h₁ : Bounded b Y.1) (h₂ : Bounded b Y.2.1)
    (h : IdealSpanCondition q optionEquivLeftInProof_2 μ (Prod.map (aeval eyImpl) (Prod.map (aeval eyImpl) id) Y)) :
    IdealSpanCondition v optionEquivLeftInProof_2 μ (Prod.map (aeval vAddRingChar) (Prod.map (aeval vAddRingChar) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval eyImpl Y.1 = 0 := h
    have := transfer hB hG hθ cardInProof_136 hy hw h₁ (boundedDegreeMvPolynomial_3 hB b) none
        (by rw [map_zero, zero_mul, h'])
    show aeval vAddRingChar Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ cardInProof_136 hy hw h₁ h₂ (some p)
      (by show aeval eyImpl Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval vAddRingChar Y.2.1 * w (.inr p) = aeval vAddRingChar Y.1 at this
    rwa [hvImpl, hp] at this

end MatrixCondition_12

open MatrixCondition_12 in
theorem hunitCard : MatrixCondition_12 := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v elimSym_2 cardInProof_136 hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := elimSym_2.chartShiftCondition f
  obtain ⟨sumApply, hbase, hNormLeX, hSphereMembership⟩ := cardCardCongr hB σ s 𝓛.s r r' D W l' (𝒩.chartImpl f) hs hl
  have hG : 2 * arithmeticAbelianHeights_6 (card σ + r) W D l' + 2 ≤ arithmeticVariants (card σ + r) g W D l' := by
    unfold arithmeticVariants
    omega
  have hθ := boundedDegreeMvPolynomial_29 (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aevalEqName 𝒩.name nm elimSym_2.named c₀ q
  rw [elimSym_2.names] at hy
  have hw := aevalEqName 𝒩.name nm elimSym_2.named c v
  obtain ⟨hAevalIdentityChart_5, hAevalIdentityChart_8, hAevalIdentityChart_7, hAevalIdentityChart_3⟩ := aevalIdentity_143 hN (𝒩.chartImpl f) (arithmeticRelativeForm 𝒩.ε x V A ν) D W l'
  obtain ⟨hAevalIdentityChart, hAevalIdentityChart_6, hAevalIdentityChart_4, hAevalIdentityChart_2⟩ := aevalIdentity_143 hN (𝒩.chartImpl f) z D W l'
  have unit : ∀ P, Bounded (arithmeticAbelianHeights_6 (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (evalEqUniv (arithmeticRelativeForm 𝒩.ε x V A ν)) P → IsUnit (aeval (evalEqUniv z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ cardInProof_136 hy hw hP (boundedDegreeMvPolynomial_2 hB _) (some p)
        (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).1
    rw [hAevalIdentityChart_6]
    exact unit _ hbase p (hp.trans hAevalIdentityChart_8)
  · obtain ⟨p, hp⟩ := (elimSym_2.matrixGt f).2 i
    rw [hAevalIdentityChart]
    exact unit _ (sumApply i) p (hp.trans (hAevalIdentityChart_5 i))
  · have h := (elimSym_2.addSubgroupInProof_4 f).1
    rw [hAevalIdentityChart_3] at h
    rw [hAevalIdentityChart_2]
    exact aevalInProof_11 hB hG hθ cardInProof_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (elimSym_2.classes f).1) _ hSphereMembership.1 hSphereMembership.2 h
  · have h := (elimSym_2.addSubgroupInProof_4 f).2 i
    rw [hAevalIdentityChart_7] at h
    rw [hAevalIdentityChart_4]
    exact aevalInProof_11 hB hG hθ cardInProof_136 hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl)
        (fun _ => rfl) _ _
      ((elimSym_2.classes f).2 i) _ (hNormLeX i).1 (hNormLeX i).2 h

end Arithmetic.RelativeForm.ModelInProof

end

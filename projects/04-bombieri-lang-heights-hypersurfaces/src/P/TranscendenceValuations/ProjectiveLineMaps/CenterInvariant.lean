import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomial2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Height Module Finset
open Polynomial.Bivariate (swap)
open scoped Classical

def matrixInProof_59 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L),
  ∃ τ A, S.CardFilterCondition τ A

def S2Impl : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L) (τ : NumberFieldFinitePlaceSetupData K L)
  (A : Finset K), S.CardFilterCondition τ A → ∃ intermediateFieldInProof, S.EvalCondition intermediateFieldInProof

def NumberFieldIndepConditionCondition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L) (τ : NumberFieldFinitePlaceSetupData K L)
  (A : Finset K), S.CardFilterCondition τ A → S.FinitePlaceDistIdentityCondition τ

def mvPolynomialInProof_18 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L) (τ : NumberFieldFinitePlaceSetupData K L)
  (submoduleInProof : L[X][X]), IrreducibleSubmoduleCondition S.P.m submoduleInProof → 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 < (S.on submoduleInProof).card →
  ∃ matrixInProof_7 : Finset (L × L), matrixInProof_7.card ≤ 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ∧ ∀ z, ev submoduleInProof z = 0 → z ∉ matrixInProof_7 →
    S.P.s₁ * S.A.hh z.1 ≤ S.U → S.P.s₁ * S.A'.hh z.2 ≤ S.U → S.P.T * S.equivPerm_2 τ z ≤ S.Λ.wt

def CardFilterCondition_3 : Prop := ∀ (r : ℕ) (T : Finset ℂ), 2 ≤ r → 65 * r ≤ T.card → ∃ a ∈ T, ∃ a' ∈ T, a ≠ a' ∧
  r ≤ (T.filter fun x => ‖x - a‖ ≤ ‖a' - a‖).card ∧ r ≤ (T.filter fun x => 2 * ‖a' - a‖ ≤ ‖x - a‖).card

def NumberFieldFinrankCondition_7 : Prop := ∀ (K : Type) [Field K] [NumberField K] (U : ℝ) (n : ℕ) (T : Finset K), (finrank ℚ K : ℝ) ≤ U →
  120 * U ≤ n → TruncCarrier U n (T : Set K) → T.card < 65 * n ^ 2

def E1Impl : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L)
  (intermediateFieldInProof submoduleInProof : L[X][X]), S.EvalCondition intermediateFieldInProof → S.SubmoduleIntermediateFieldCondition intermediateFieldInProof submoduleInProof → ∃ ρ, S.IdealInrBoundCondition_2 submoduleInProof ρ

def AlgebraicNumbersCondition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L)
  (intermediateFieldInProof O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : NumberFieldFinitePlaceSetupData K L), S.SubmoduleTopMatrixConditionFixData intermediateFieldInProof O₁ O₂ ρ₁ ρ₂ →
  ∃ notInPrime : Finset L, notInPrime.card ≤ 3 * S.P.m * S.P.oneLeMulOfOneLeOfOneLe ∧ ∀ x, x ∉ notInPrime → ∀ n, DisjointSubgroupEquivCondition intermediateFieldInProof (n + 2) x →
    FullImpl O₁ O₂ x ∧ (∃ x', MatrixTranslateIsSymmPhaseCases O₁ O₂ x x' ∧ x' ≠ x) ∧ ∀ y ∈ pts O₁ x, S.EquivPermCondition_10 τ₁ τ₂ ρ₁ (x, y) ∧
      ∀ x' ∈ pts (swap O₂) y, S.EquivPermCondition_10 τ₁ τ₂ ρ₂ (x', y) ∧ DisjointSubgroupEquivCondition intermediateFieldInProof n x'

def E3 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L)
  (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : NumberFieldFinitePlaceSetupData K L) (x y x' : L) (i : ℕ), 1 ≤ S.P.m * ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ S.P.m → i ≤ S.P.m →
  S.EquivPermCondition_10 τ₁ τ₂ ρ₁ (x, y) → S.EquivPermCondition_10 τ₁ τ₂ ρ₂ (x', y) →
  S.P.E * S.A.hh x ≤ (i + 1) * (12 * S.P.m * S.P.ValuationMvPolynomialCondition) * S.U →
    S.P.E * S.A.hh x' ≤ (i + 2) * (12 * S.P.m * S.P.ValuationMvPolynomialCondition) * S.U ∧ S.P.s₀ * S.A.hh x' ≤ S.U ∧
      S.P.T * S.distIdentity_63 τ₁ x x' ≤ 2 * S.Λ.wt ∧ S.P.T * S.distIdentity_63 τ₂ x x' ≤ 2 * S.Λ.wt

def SubPairwiseCondition : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L)
  (intermediateFieldInProof O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ) (τ₁ τ₂ : NumberFieldFinitePlaceSetupData K L), S.SubmoduleTopMatrixConditionFixData intermediateFieldInProof O₁ O₂ ρ₁ ρ₂ → S.FinitePlaceDistIdentityCondition τ₁ →
  ∃ F : Finset K, F.card ≤ S.P.fail ∧ ∀ x ∈ S.X, x ∉ F → ∃ submoduleResidueField, S.inlInProof_9 O₁ O₂ τ₂ (S.s x) submoduleResidueField

def FullCondition : Prop := ∀ (L : Type) [Field L] (m : ℕ) (O₁ O₂ : L[X][X]) (submoduleResidueField : Finset L), IrreducibleSubmoduleCondition m O₁ → IrreducibleSubmoduleCondition m O₂ →
  mvPolynomialLeOne O₁ * natDegreeInProof_2 O₂ ≤ natDegreeInProof_2 O₁ * mvPolynomialLeOne O₂ → (∀ v ∈ submoduleResidueField, FullImpl O₁ O₂ v ∧ ∀ v', MatrixTranslateIsSymmPhaseCases O₁ O₂ v v' → v' ∈ submoduleResidueField) →
    ∑ v ∈ submoduleResidueField, primrecGtUnpair_2 O₁ O₂ v = 0

def NumberFieldFullCondition : Prop := ∀ (L : Type) [Field L] [NumberField L] (O₁ O₂ : L[X][X]) (submoduleResidueField : Finset L), submoduleResidueField.Nonempty →
  (∀ v ∈ submoduleResidueField, FullImpl O₁ O₂ v ∧ (∃ v', MatrixTranslateIsSymmPhaseCases O₁ O₂ v v' ∧ v' ≠ v) ∧ ∀ v', MatrixTranslateIsSymmPhaseCases O₁ O₂ v v' → v' ∈ submoduleResidueField) →
    ∃ v ∈ submoduleResidueField, primrecGtUnpair_2 O₁ O₂ v ≠ 0

def NumberFieldFinitePlaceCondition_38 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : FinitePlace L) (G : L[X]) (T : Finset L) (f : L → L),
  G.natDegree < T.card → (∀ x ∈ T, G.eval x ≠ 0) → (∀ x ∈ T, ∀ a ∈ T, x ≠ a → w (f x - x) < w (x - a)) →
    ∃ x ∈ T, w (G.eval (f x) - G.eval x) < w (G.eval x)

def RelCardCondition : Prop := ∀ (α : Type) (Y : Finset α) (rel : α → α → Prop) (n c : ℕ), 1 ≤ c → 8 * c ≤ n → n ≤ 2 * Y.card →
  (∀ T ⊆ Y, T.card = c + 1 → ∃ x ∈ T, ∃ a ∈ T, x ≠ a ∧ rel x a) →
    n ^ 2 ≤ 64 * c * ((Y ×ˢ Y).filter fun z => z.1 ≠ z.2 ∧ rel z.1 z.2).card

def NumberFieldFinitePlaceCondition_37 : Prop := ∀ (L ι : Type) [Field L] [NumberField L] (w : FinitePlace L) (p D M ν : ℕ) (I : Finset ι) (t : ι → L),
  p.Prime → w (p : L) < 1 → 1 ≤ M → (∀ i ∈ I, t i ≠ 0) → (∀ i ∈ I, ∀ j ∈ I, (minpoly ℚ (t i / t j)).natDegree ≤ D) →
  (∀ i ∈ I, (I.filter fun j => w (t j) = w (t i)).card ≤ ν) →
    I.card * -Real.log (w (p : L)) ≤ (2 * M + 1) * ν * -Real.log (w (p : L)) + D / M * ∑ i ∈ I, |Real.log (w (t i))|

def NumberFieldFinitePlaceCondition_30 : Prop := ∀ (L : Type) [Field L] [NumberField L] (S : Finset (FinitePlace L)) (t : L),
  ∑ w ∈ S, |Real.log (w t)| ≤ 2 * logHeight₁ t

def NumberFieldFinitePlaceCondition_28 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (s : K →+* L) (w : FinitePlace L)
  (p D M c : ℕ) (Y : Finset K) (P Q : L[X]) (f : K → L), p.Prime → w (p : L) < 1 → 1 ≤ M → finrank ℚ K ≤ D → 1 ≤ c →
  8 * c ≤ Y.card → P.natDegree ≤ c → Q.natDegree ≤ c →
  (∀ x ∈ Y, P.eval (s x) ≠ 0 ∧ Q.eval (s x) ≠ 0 ∧
    w (P.eval (s x) / Q.eval (s x)) ≤ w (P.eval (f x) / Q.eval (f x) - P.eval (s x) / Q.eval (s x))) →
  ∃ a e : K, e ≠ 0 ∧ (Y.card : ℝ) ^ 2 * -Real.log (w (p : L)) ≤ 64 * c * (Y.card * (2 * M + 1) *
    (Y.filter fun x => ¬ subMemSubmodule w ![(s x - s a) / s e, 1] ![(f x - s a) / s e, 1] < 1).card * -Real.log (w (p : L)) +
      D / M * ∑ x ∈ Y, ∑ x' ∈ Y, |Real.log (w (s x - s x'))|)

def NumberFieldIndepConditionCondition_3 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L)
  (intermediateFieldInProof O₁ O₂ : L[X][X]) (ρ₁ ρ₂ : ℝ), ¬ S.SubmoduleTopMatrixConditionFixData intermediateFieldInProof O₁ O₂ ρ₁ ρ₂

def CardCondition_21 {K L : Type} [Field K] [Field L] (s s' : K →+* L) (X : Finset K) (B : ℕ) : Prop :=
  ∃ a b c e : L, ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∧ ∃ X' ⊆ X, X.card ≤ X'.card + B ∧
    ∀ x ∈ X', a * s x * s' x + b * s x + c * s' x + e = 0

def NumberFieldIndepConditionCondition_4 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (S : IndepCondition K L) (intermediateFieldInProof : L[X][X]),
  S.MatrixIndepConditionFilterPrimesData intermediateFieldInProof → CardCondition_21 S.s S.s' S.X (2 * S.P.m * S.P.N)

def AlgebraicNumbersRangeCondition : Prop := ∀ (G : AlgebraicNumbersImpl[X][X]) (V : Finset AlgebraicNumbersImpl) (n : ℕ), ∃ Y : Finset AlgebraicNumbersImpl,
  ∀ (L : Type) [Field L] (j : L →+* AlgebraicNumbersImpl), (∀ y ∈ Y, y ∈ j.range) →
    ∃ H : L[X][X], H.map (mapRingHom j) = G ∧ ∀ v, j v ∈ V → DisjointSubgroupEquivCondition H n v

def CenterInvariant : Prop := ∀ (K : Type) [Field K] [NumberField K] (σ σ' : K →+* AlgebraicNumbersImpl) (P : IdealIndRenameBindData) (U : ℝ) (X : Finset K) (t : K → K),
  finrank ℚ K ^ 2 ≤ P.D → 1 ≤ U → SecNilIsNilpotentSecData σ σ' P.p₀ (U / P.Q) →
  (∀ (L : Type) [Field L] [NumberField L] (s : K →+* L), ∃ A : NumberFieldCloseLogHeightSetupData L P (U * finrank ℚ L), A.SignIdentityWittVectorCondition s X t) →
    CardCondition_21 σ σ' X (2 * P.m * P.N)

structure BinaryPolynomialSubIffPrimrecGtData : Prop where
  p1 : colIdentityMemValuationSubring
  p2 : colIdentityMemValuationSubring → BinaryPolynomialImpl
  p3Impl : subIff
  subIff_21 : subIff → distIdentityEqFilter
  finitePlace_12 : NumberFieldCondition_12
  subIff_37 : colIdentityMemValuationSubring → subIff → NumberFieldIndepConditionCondition_2
  primrecGt : ModelSpecCondition_2
  baseInProof : colIdentityMemValuationSubring → logLeFinrank_2
  powBoundInProof_23 : ModelSpecCondition_2 → logLeFinrank_2 → NumberFieldAlgebraicNumbersCondition_3
  x1 : injectiveNeSubmatrix
  x2Impl : injectiveNeSubmatrix → logLeSubmodule
  powBoundInProof_2 : finitePlaceLeHeight
  powBoundInProof_8 : logLeSubmodule → aLeCard
  valuePos_6 : BinaryPolynomialImpl → subIff → finitePlaceLeHeight → aLeCard → BoxSwapCondition → SubmoduleSpanCondition_25 → NumberFieldValuationCondition_3
  finitePlace_4 : BoxSwapCondition
  hMap_66 : BoxSwapCondition → SubmodulePtsCondition
  hMap_129 : BoxSwapCondition → CardBoxCondition_2
  hMap_132 : BoxSwapCondition → SubmoduleSpanCondition_25
  c1 : BoxSwapCondition → MvPolynomialAlgebraicNumbers
  c2 : BoxSwapCondition → SubmodulePtsCondition → MvPolynomialAlgebraicNumbers → C2Impl
  c3Impl : BoxSwapCondition → C2Impl → fEqFinrank
  ofNatCond : logHeightDistinct
  ofNatCond_2 : BoxSwapCondition → MvPolynomialAlgebraicNumbers → C2Impl → logHeightDistinct → matrixLeSubmodule
  dvdRflAlg : BoxSwapCondition → evalNeEvalEval
  dvdRflMk : BoxSwapCondition → xMemCard
  htFinrankBound : BoxSwapCondition → SubmodulePtsCondition → C2Impl → derivativeEqSubmodule
  valuePosOneNeZero : BoxSwapCondition → SubmodulePtsCondition → evalDistinct_5
  s1 : subIff → matrixInProof_59
  s2 : subIff → distIdentityEqFilter → NumberFieldIndepConditionCondition_2 → NumberFieldValuationCondition_3 → BoxSwapCondition → CardBoxCondition_2 → S2Impl
  s3Impl : subIff → distIdentityEqFilter → NumberFieldValuationCondition_3 → BoxSwapCondition → CardBoxCondition_2 → NumberFieldIndepConditionCondition
  s4Impl : distIdentityEqFilter → NumberFieldIndepConditionCondition_2 → NumberFieldValuationCondition_3 → BoxSwapCondition → C2Impl → fEqFinrank → mvPolynomialInProof_18
  filterSignIdentity : CardFilterCondition_3
  cardGt : finitePlaceLeHeight → aLeCard → CardFilterCondition_3 → NumberFieldFinrankCondition_7
  e1 : BoxSwapCondition → SubmodulePtsCondition → C2Impl → matrixLeSubmodule → evalNeEvalEval → xMemCard → E1Impl
  e2 : BoxSwapCondition → SubmodulePtsCondition → C2Impl → xMemCard → derivativeEqSubmodule → mvPolynomialInProof_18 → AlgebraicNumbersCondition
  e3Impl : distIdentityEqFilter → E3
  e4 : distIdentityEqFilter → AlgebraicNumbersCondition → E3 → SubPairwiseCondition
  e5 : BoxSwapCondition → SubmodulePtsCondition → FullCondition
  e6 : NumberFieldFullCondition
  existsMaxImageEval : NumberFieldFinitePlaceCondition_38
  relFilter : RelCardCondition
  finitePlacePosIffMap : colIdentityMemValuationSubring → NumberFieldFinitePlaceCondition_37
  posLogLogHeight : NumberFieldFinitePlaceCondition_30
  subIff_29 : subIff → NumberFieldFinitePlaceCondition_38 → RelCardCondition → NumberFieldFinitePlaceCondition_37 → NumberFieldFinitePlaceCondition_28
  e8 : colIdentityMemValuationSubring → distIdentityEqFilter → evalDistinct_5 → matrixInProof_59 → NumberFieldIndepConditionCondition → SubPairwiseCondition → FullCondition → NumberFieldFullCondition → NumberFieldFinitePlaceCondition_30 → NumberFieldFinitePlaceCondition_28 → NumberFieldIndepConditionCondition_3
  intermediateFieldIndepConditionMap : NumberFieldCondition_12 → BoxSwapCondition → xMemCard → E1Impl → NumberFieldIndepConditionCondition_3 → NumberFieldIndepConditionCondition_4
  algebraicNumbersRange_2 : AlgebraicNumbersRangeCondition
  key : BoxSwapCondition → matrixInProof_59 → S2Impl → NumberFieldIndepConditionCondition_4 → AlgebraicNumbersRangeCondition → CenterInvariant

theorem BinaryPolynomialSubIffPrimrecGtData.centerInvariant_2 (h : BinaryPolynomialSubIffPrimrecGtData) : NumberFieldAlgebraicNumbersCondition_3 ∧ NumberFieldFinrankCondition_7 ∧ CenterInvariant := by
  have p2 := h.p2 h.p1
  have subIff_21 := h.subIff_21 h.p3Impl
  have subIff_37 := h.subIff_37 h.p1 h.p3Impl
  have powBoundInProof_8 := h.powBoundInProof_8 (h.x2Impl h.x1)
  have b := h.hMap_66 h.finitePlace_4
  have c := h.hMap_129 h.finitePlace_4
  have valuePos_6 := h.valuePos_6 p2 h.p3Impl h.powBoundInProof_2 powBoundInProof_8 h.finitePlace_4 (h.hMap_132 h.finitePlace_4)
  have c1 := h.c1 h.finitePlace_4
  have c2 := h.c2 h.finitePlace_4 b c1
  have dvdRflMk := h.dvdRflMk h.finitePlace_4
  have s1 := h.s1 h.p3Impl
  have s4Impl := h.s4Impl subIff_21 subIff_37 valuePos_6 h.finitePlace_4 c2 (h.c3Impl h.finitePlace_4 c2)
  have e4 := h.e4 subIff_21 (h.e2 h.finitePlace_4 b c2 dvdRflMk (h.htFinrankBound h.finitePlace_4 b c2) s4Impl) (h.e3Impl subIff_21)
  have e8 := h.e8 h.p1 subIff_21 (h.valuePosOneNeZero h.finitePlace_4 b) s1 (h.s3Impl h.p3Impl subIff_21 valuePos_6 h.finitePlace_4 c) e4 (h.e5 h.finitePlace_4 b) h.e6 h.posLogLogHeight
    (h.subIff_29 h.p3Impl h.existsMaxImageEval h.relFilter (h.finitePlacePosIffMap h.p1))
  have e1 := h.e1 h.finitePlace_4 b c2 (h.ofNatCond_2 h.finitePlace_4 c1 c2 h.ofNatCond) (h.dvdRflAlg h.finitePlace_4) dvdRflMk
  exact ⟨h.powBoundInProof_23 h.primrecGt (h.baseInProof h.p1), h.cardGt h.powBoundInProof_2 powBoundInProof_8 h.filterSignIdentity,
    h.key h.finitePlace_4 s1 (h.s2 h.p3Impl subIff_21 subIff_37 valuePos_6 h.finitePlace_4 c) (h.intermediateFieldIndepConditionMap h.finitePlace_12 h.finitePlace_4 dvdRflMk e1 e8) h.algebraicNumbersRange_2⟩

end ProjectiveLineDynamics.mvPolynomialInProof_2

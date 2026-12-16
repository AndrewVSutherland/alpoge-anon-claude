import P.AbcPolynomialMethod.TangentProximityBounds.PairArithmeticCondition
import P.AbcPolynomialMethod.Specialization.RootCondition
import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT
import P.EffectiveVojtaInequality.SizeCalculusRules.Count
import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
import P.AbcPolynomialMethod.ExplicitFieldCounting.ComputableIterate

noncomputable section

namespace ExplicitBounds.EffectiveFormSteps

open _root_.AbcStatement _root_.NumberField Height MvPolynomial Module

def CardArithmeticCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      Arithmetic.NumberFieldFinrankCondition_11 d ι κ n s k (G k) (G k)

def CardArithmeticCondition (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Arithmetic.V.EffectiveForm.Bounded g 𝓜.dl ∧
    Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition g 𝓜.W ∧ (∀ f, Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition g (𝓜.el f)) ∧
      ∀ β, Arithmetic.V.EffectiveForm.Bounded g (𝓜.P β)

def _root_.Arithmetic.V.EffectiveForm.ModelIdealCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → AevalConditionIsUnitCondition_3 𝓜 I →
    AevalConditionIsUnitCondition_4 𝓜 I → CardArithmeticCondition g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → AevalCondition_3 I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → mvPolynomialInProof_13 c t 𝓜.dl ≠ 0 →
          evalMvPolynomial c t ϑ 𝓜.W = 0 → (∀ f, mvPolynomialInProof_13 c t 𝓜.dl * v f =
              evalMvPolynomial c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              Arithmetic.V.infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            ExplicitBounds.MvPolynomialTotalDegreeCondition_4 e (r * J) t

structure FintypeMvPolynomialFintypeData (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] FintypeMvPolynomialFintypeData.fintype

def FintypeMvPolynomialFintypeData.CardEqnCondition {σ : Type} (S : FintypeMvPolynomialFintypeData σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Arithmetic.V.EffectiveForm.Bounded g (S.H j)) ∧ ∀ i, Arithmetic.V.EffectiveForm.Bounded g (S.R i)

def FintypeMvPolynomialFintypeData.ArithmeticEffectiveFormCondition_9 {σ F : Type} [Fintype σ] [Field F] (S : FintypeMvPolynomialFintypeData σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  Arithmetic.V.EffectiveForm.AevalPderivCondition S.U S.H c ∧
    Arithmetic.V.EffectiveForm.AevalPderivCondition S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def FintypeMvPolynomialFintypeData.elimInProof_86 {σ F : Type} (S : FintypeMvPolynomialFintypeData σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def InfinitePlaceFinitePlaceCondition_6 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, Arithmetic.V.EffectiveForm.matrixDet_3 x v (a w) ≠ 0) ∧ (∀ w, Arithmetic.V.EffectiveForm.matrixDet_3 x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        Arithmetic.V.infinitePlaceMult (Arithmetic.V.EffectiveForm.matrixDet_3 x v) (fun I s => x (I s)) a b

def PrimeSubmoduleCondition_4 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FintypeMvPolynomialFintypeData σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Arithmetic.V.EffectiveForm.Bounded g (ρ i)) → S.CardEqnCondition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), Arithmetic.V.EffectiveForm.TangentImpl ρ x v →
        S.ArithmeticEffectiveFormCondition_9 c (x ∘ .inl) → InfinitePlaceFinitePlaceCondition_6 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Arithmetic.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
          Arithmetic.V.EffectiveForm.Exceptional (G g) (S.elimInProof_86 c (x ∘ .inl)) ∨
          ExplicitBounds.MvPolynomialTotalDegreeCondition_4 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.Arithmetic.V.EffectiveForm.NumberFieldCardCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : FintypeMvPolynomialFintypeData σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.CardEqnCondition g → S.ArithmeticEffectiveFormCondition_9 c t →
    (Arithmetic.V.EffectiveForm.Exceptional g (S.elimInProof_86 c t) → ∃ (S' : FintypeMvPolynomialFintypeData σ) (c' : S'.γ → F),
      S'.CardEqnCondition (G g) ∧ S'.ArithmeticEffectiveFormCondition_9 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (ExplicitBounds.MvPolynomialTotalDegreeCondition_4 g r fun i : S.T => t i) → ∃ (S' : FintypeMvPolynomialFintypeData σ) (c' : S'.γ → F),
      S'.CardEqnCondition (G g) ∧ S'.ArithmeticEffectiveFormCondition_9 c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def MvPolynomialCardCondition_49 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic.V.EffectiveForm.Bounded g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      Arithmetic.V.EffectiveForm.TangentImpl ρ x v → InfinitePlaceFinitePlaceCondition_6 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      Arithmetic.V.EffectiveForm.Exceptional (G g) (x ∘ .inl)

def _root_.Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    Arithmetic.V.EffectiveForm.QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def MvPolynomialCardCondition_58 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic.V.EffectiveForm.Bounded g (ρ i)) → Arithmetic.V.EffectiveForm.TangentImpl ρ x v →
    (∀ v', Arithmetic.V.EffectiveForm.TangentImpl ρ x v' → v' = v) ∧ (∀ s l, Arithmetic.V.EffectiveForm.QuotOfSize (G g) x (v s l)) ∧
      ∀ I, Arithmetic.V.EffectiveForm.QuotOfSize (G g) x (Arithmetic.V.EffectiveForm.matrixDet_3 x v I)

def _root_.Arithmetic.V.EffectiveForm.atSum (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.Arithmetic.V.EffectiveForm.ArithmeticAllDegreesFormCondition_8 (G : ℕ → ℕ) : Prop :=
  MvPolynomialCardCondition_39 G (Arithmetic.V.EffectiveForm.atSum G) ∧ IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 G (Arithmetic.V.EffectiveForm.atSum G) ∧
    NumberFieldExceptionalCondition_2 G (Arithmetic.V.EffectiveForm.atSum G) ∧
    UnivGcdCondition_14 G G ∧ MvPolynomialIsHomogeneousCondition_61 G (Arithmetic.V.EffectiveForm.atSum G) ∧
      PairArithmeticCondition G (Arithmetic.V.EffectiveForm.atSum G)

def rangeBlockSize (B blockSizeImpl : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSizeImpl j) + 1) * (blockSizeImpl j + 1)

def arithmeticEffectiveForm_48 (B blockSizeImpl : ℕ → ℕ) : ℕ → ℕ := Arithmetic.V.EffectiveForm.jump^[7] (rangeBlockSize B blockSizeImpl)

def BlockSizeArithmeticCondition : Prop :=
  ∀ B blockSizeImpl : ℕ → ℕ, Arithmetic.CardCondition_5 B → Arithmetic.BlockSizeCardCondition blockSizeImpl →
    Arithmetic.V.EffectiveForm.ValuationCondition (rangeBlockSize B blockSizeImpl) ∧ CardArithmeticCondition_2 (rangeBlockSize B blockSizeImpl)

def ArithmeticEffectiveFormCondition_50 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.Lift G G' → Arithmetic.V.EffectiveForm.NumberFieldCardCondition_2 G'

def ArithmeticEffectiveFormCondition_43 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 3 G G' → Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition G'

def ArithmeticEffectiveFormCondition_38 : Prop := ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 3 G G' → CardArithmeticCondition_2 G →
    Arithmetic.V.EffectiveForm.ModelIdealCondition_2 G'

def ArithmeticEffectiveFormCondition_48 : Prop :=
  ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' → Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition →
    Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.ModelIdealCondition_2 → PrimeSubmoduleCondition_4 G'

def ArithmeticEffectiveFormCondition_20 : Prop :=
  ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 2 G G' → Arithmetic.V.EffectiveForm.NumberFieldCardCondition_2 G → PrimeSubmoduleCondition_4 G → MvPolynomialCardCondition_49 G'

def ArithmeticEffectiveFormCondition_33 : Prop :=
  ∀ G G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G G' → Arithmetic.V.EffectiveForm.ChainLiftValidData G Arithmetic.V.EffectiveForm.SizeCalculus.ModelCondition →
    Arithmetic.V.EffectiveForm.ChainLiftValidData G MvPolynomialCardCondition_49 → Arithmetic.V.EffectiveForm.ArithmeticAllDegreesFormCondition_8 G'

def ArithmeticEffectiveFormCondition_25 : Prop :=
  Arithmetic.V.EffectiveForm.ComputableJumpCondition → ∀ B blockSizeImpl : ℕ → ℕ, Computable B → Computable blockSizeImpl →
    Arithmetic.V.EffectiveForm.ArithmeticAllDegreesFormCondition_8 (arithmeticEffectiveForm_48 B blockSizeImpl) →
      Computable (arithmeticEffectiveForm_48 B blockSizeImpl) ∧ IsWeightedHomogeneousLogHeightTheory.ComputableCondition

section CoeffCondition

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem MonotoneCondition_2.at {i : ℕ} (h : Arithmetic.V.EffectiveForm.ChainLiftValidData G^[99 ^ i] P) (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.factorialBound_2 hij)

theorem MonotoneCondition_2.next {i : ℕ} (h : Arithmetic.V.EffectiveForm.ChainLiftValidData G^[99 ^ i] P) (hG : Arithmetic.V.EffectiveForm.ValuationCondition G)
    (hi : i ≤ 99 := by norm_num) : Arithmetic.V.EffectiveForm.ChainLiftValidData (Arithmetic.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.powLeJump hi b).trans (h' b)

theorem liftArithmetic_3.liftInProof_3 (hG : Arithmetic.V.EffectiveForm.ValuationCondition G) (i : ℕ)
    (h : ∀ G', Arithmetic.V.EffectiveForm.Lift G^[99 ^ i] G' → P G') : Arithmetic.V.EffectiveForm.ChainLiftValidData G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.liftInProof_6 i h')

theorem liftArithmetic_3.effectiveFormJump (hG : Arithmetic.V.EffectiveForm.ValuationCondition G)
    (h : ∀ G', Arithmetic.V.EffectiveForm.ClosedConditionDimCondition 1 G^[99 ^ 0] G' → P G') :
    Arithmetic.V.EffectiveForm.ChainLiftValidData (Arithmetic.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end CoeffCondition

end ExplicitBounds.EffectiveFormSteps

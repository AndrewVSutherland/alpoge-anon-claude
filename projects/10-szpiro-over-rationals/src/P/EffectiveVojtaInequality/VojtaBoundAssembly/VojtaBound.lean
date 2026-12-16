module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count
public import P.ArithmeticVariants.ParameterDependence.ArgCondition
public import P.AbcPolynomialMethod.BinaryFormValueBounds.ComputableHT

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.WittVectorMethod.Core (ModelInProof)

def CardCondition_16 (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → NumberFieldFinrankCondition_11 d ι κ n s k (G k) (G k)

def CardBoundedDegreeCondition (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : ModelInProof γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded g 𝓜.dl ∧ NatDegreeBoundedDegreeCondition g 𝓜.W ∧
    (∀ f, NatDegreeBoundedDegreeCondition g (𝓜.el f)) ∧ ∀ β, Bounded g (𝓜.P β)

def ModelIdealCondition_2 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → AevalConditionIsUnitCondition 𝓜 I → AevalConditionIsUnitCondition_2 𝓜 I → CardBoundedDegreeCondition g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          AevalCondition_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          derivationInProof_2 c t 𝓜.dl ≠ 0 → evalDerivation c t ϑ 𝓜.W = 0 → (∀ f, derivationInProof_2 c t 𝓜.dl * v f = evalDerivation c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ infinitePlaceMult (fun β => (v (𝓜.primrecGtUnpair_2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            MvPolynomialAevalCondition_2 e (r * J) t

structure MvPolynomialSmallAevalIsLeftData (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] MvPolynomialSmallAevalIsLeftData.fintype

def MvPolynomialSmallAevalIsLeftData.CardNatAbsCondition {σ : Type} (S : MvPolynomialSmallAevalIsLeftData σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded g (S.H j)) ∧ ∀ i, Bounded g (S.R i)

def MvPolynomialSmallAevalIsLeftData.RelativeInequalityAt {σ F : Type} [Fintype σ] [Field F] (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F) (t : σ → F) : Prop :=
  AevalPderivCondition S.U S.H c ∧ AevalPderivCondition S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def MvPolynomialSmallAevalIsLeftData.vEqAlgebraicIndependent {σ F : Type} (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def LogDiscrCondition (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, matrixDet_3 x v (a w) ≠ 0) ∧ (∀ w, matrixDet_3 x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b

def MvPolynomialCardCondition_22 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPolynomialSmallAevalIsLeftData σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.CardNatAbsCondition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), TangentImpl ρ x v → S.RelativeInequalityAt c (x ∘ .inl) → LogDiscrCondition g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ Exceptional (G g) (S.vEqAlgebraicIndependent c (x ∘ .inl)) ∨
          MvPolynomialAevalCondition_2 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def NumberFieldCardCondition_2 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPolynomialSmallAevalIsLeftData σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.CardNatAbsCondition g → S.RelativeInequalityAt c t →
  (Exceptional g (S.vEqAlgebraicIndependent c t) → ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (MvPolynomialAevalCondition_2 g r fun i : S.T => t i) → ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def MvPolynomialCardCondition_25 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), TangentImpl ρ x v → LogDiscrCondition g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → Exceptional (G g) (x ∘ .inl)

def NumberFieldQuotOfSizeCondition (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def MvPolynomialCardCondition_9 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, Bounded g (ρ i)) → TangentImpl ρ x v → (∀ v', TangentImpl ρ x v' → v' = v) ∧ (∀ s l, QuotOfSize (G g) x (v s l)) ∧
      ∀ I, QuotOfSize (G g) x (matrixDet_3 x v I)

def atSum (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def ArithmeticAllDegreesFormCondition_8 (G : ℕ → ℕ) : Prop := MvPolynomialCardCondition_4 G (atSum G) ∧ IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 G (atSum G) ∧ NumberFieldExceptionalCondition G (atSum G) ∧
  UnivGcdCondition_2 G G ∧ MvPolynomialIsHomogeneousCondition_11 G (atSum G) ∧ AbcStatementPairCondition G (atSum G)

def baseBound (B blockSizeImpl : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSizeImpl j) + 1) * (blockSizeImpl j + 1)

def vojtaBound (B blockSizeImpl : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBound B blockSizeImpl)

def ValuationConditionBaseBoundCondition : Prop := ∀ B blockSizeImpl : ℕ → ℕ, CardCondition_5 B → BlockSizeCardCondition blockSizeImpl →
  ValuationCondition (baseBound B blockSizeImpl) ∧ CardCondition_16 (baseBound B blockSizeImpl)
def LiftCardConditionCondition_2 : Prop := ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G'
def LiftCardConditionCondition_3 : Prop := ∀ G G', Lift G G' → MvPolynomialCardCondition_9 G'
def LiftCardConditionCondition : Prop := ∀ G G', Lift G G' → NumberFieldCardCondition_2 G'
def CardConditionCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 3 G G' → SizeCalculus.ModelCondition G'
def CardConditionCondition_3 : Prop := ∀ G G', ClosedConditionDimCondition 3 G G' → CardCondition_16 G → ModelIdealCondition_2 G'
def ModelConditionCondition_6 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → ChainLiftValidData G SizeCalculus.ModelCondition → ChainLiftValidData G ModelIdealCondition_2 → MvPolynomialCardCondition_22 G'
def ModelConditionCondition_8 : Prop := ∀ G G', ClosedConditionDimCondition 2 G G' → NumberFieldCardCondition_2 G → MvPolynomialCardCondition_22 G → MvPolynomialCardCondition_25 G'
def ModelConditionCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → ChainLiftValidData G SizeCalculus.ModelCondition → ChainLiftValidData G MvPolynomialCardCondition_25 → ArithmeticAllDegreesFormCondition_8 G'

theorem vojtaBoundBlockSize (bGt : ValuationConditionJumpCondition) (base : ValuationConditionBaseBoundCondition) (next : LiftCardConditionCondition) (size : CardConditionCondition_4) (gate : CardConditionCondition_3)
    (step : ModelConditionCondition_6) (algebraicIndependentGtIdeal : ModelConditionCondition_8) (szpiroCount : ModelConditionCondition_4) {B blockSizeImpl : ℕ → ℕ}
    (maxInProof_9 : CardCondition_5 B) (pass : BlockSizeCardCondition blockSizeImpl) : ArithmeticAllDegreesFormCondition_8 (vojtaBound B blockSizeImpl) := by
  obtain ⟨h₀, hc⟩ := base B blockSizeImpl maxInProof_9 pass
  unfold vojtaBound
  generalize baseBound B blockSizeImpl = G at h₀ hc
  have up : ∀ i j, ClosedConditionDimCondition i G (jump^[i + j] G) := (bGt _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, ValuationCondition (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (bGt _ ih).2.2.1
  have mid : ∀ i j, ClosedConditionDimCondition j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : MvPolynomialCardCondition_22 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : NumberFieldCardCondition_2 (jump^[4] G) := next _ _ ((bGt _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact szpiroCount _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => algebraicIndependentGtIdeal _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def BlockSizeComputableCondition_3 : Prop := ComputableJumpCondition → ∀ B blockSizeImpl : ℕ → ℕ, Computable B → Computable blockSizeImpl →
  ArithmeticAllDegreesFormCondition_8 (vojtaBound B blockSizeImpl) → Computable (vojtaBound B blockSizeImpl) ∧ IsWeightedHomogeneousLogHeightTheory.ComputableCondition

def PairConditionCondition_6 : Prop := ∀ e C, AbcStatementPairCondition e C → PairCondition_4
def ArithmeticEffectiveFormCondition_24 : Prop := ∀ e K, UnivGcdCondition_2 e K → MvPolynomialIsHomogeneousCondition_15

end Arithmetic.V.EffectiveForm

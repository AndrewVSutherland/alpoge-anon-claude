import P.AbcPolynomialMethod.TangentProximityBounds.EtaleCoordinates

section

noncomputable section
namespace ExplicitBounds.JacobianCriterionHeights.TopologicalSpaceENNRealCondition
open Arithmetic Arithmetic.V _root_.AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)
variable (G G' : ℕ → ℕ)

def subst {π ι F : Type} [CommRing F] (p : π → F) (f : MvPolynomial (π ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun k => C (p k)) X) f

def CharZeroPointCondition : Prop := ∀ (K F π ι : Type) [Field K] [CharZero K] [Field F] [CharZero F]
    [Fintype ι] (z : Arithmetic.V.PointImpl K F)
  (p : π → K) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F), (∀ k, p k ∈ z.A) →
  Subfield.closure (z.A : Set K) = ⊤ → AevalPderivCondition T (fun i => subst (z.val ∘ p) (ρ i)) x →
    ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (x' : ι → K') (z' : Arithmetic.V.PointImpl K' F),
      SubmonoidEtaleCoordinatesIsOpenData z' ∧
      (∀ f ∈ z.A, algebraMap K K' f ∈ z'.A ∧ z'.val (algebraMap K K' f) = z.val f) ∧
      (∀ i, x' i ∈ z'.A ∧ z'.val (x' i) = x i) ∧
      (∀ i ∉ T, aeval (Sum.elim (algebraMap K K' ∘ p) x') (ρ i) = 0) ∧
      (AlgebraicIndependent K fun t : T => x' t) ∧ IntermediateField.adjoin K (Set.range x') = ⊤

def CharZeroMvPolynomialCondition_8 : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [CharZero F] [Algebra R F]
  (T T₀ : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), AevalPderivCondition T ρ x →
  (∃ x' : T → F, (∀ t : T, (t : ι) ∈ T₀ → x' t = x t) ∧ aeval x' μ ≠ 0) →
    aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), (j : ι) ∉ T₀ ∧ ℓ.length ≤
      μ.totalDegree ∧ AevalPderivCondition (T.erase j)
          (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

def HermiteCondition (X : EtaleCoordinates) {τ : Type} [Fintype τ] (ω : τ → ℚ) (S : EffectiveFormSteps.FintypeMvPolynomialFintypeData (Fin X.s ⊕
    τ))
    (c : S.γ → ℚ) : Prop :=
  S.ArithmeticEffectiveFormCondition_9 c (Sum.elim (X.z.val ∘ X.T) ω) ∧ (∀ i, .inl i ∈ S.T) ∧
    ∃ a : Fin X.m ↪ S.γ, ∀ k, a k ∈ S.U ∧ c (a k) = X.z.val (X.c (X.j k))

def EtaleCoordinatesCardCondition_3 : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : EffectiveFormSteps.FintypeMvPolynomialFintypeData (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.CardNatAbsCondition g → card τ ≤ g → S.CardEqnCondition g → HermiteCondition X ω S c →
    ∃ (X' : EtaleCoordinates) (ε : EtaleCoordinates.EtaleCoordinatesCoordConstPrimesData X X'), ε.DerivationCondition_7 ω ∧ X'.CardNatAbsCondition (G g) ∧
      (∀ k', (∃ k, X'.z.val (X'.c k') = X.z.val (X.c k)) ∨ ∃ k, X'.z.val (X'.c k') = c k) ∧
      (∀ (h : ℕ) (J : ℝ), X.EtaleCoordinatesCondition_2 h J → (∀ t, ht (ω t) ≤ h * J) → X'.EtaleCoordinatesCondition_2 h J) ∧
      ∀ e r, X'.SystemLeadCondition_3 e r → Exceptional e (S.elimInProof_86 c (Sum.elim (X.z.val ∘ X.T) ω)) ∨
        MvPolynomialTotalDegreeCondition_4 e r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i

def EtaleCoordinatesCardCondition_4 : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
    (S : EffectiveFormSteps.FintypeMvPolynomialFintypeData (Fin X.s ⊕ τ))
  (c : S.γ → ℚ), X.s + card τ ≤ g → S.CardEqnCondition g → HermiteCondition X ω S c →
    (Exceptional g (S.elimInProof_86 c (Sum.elim (X.z.val ∘ X.T) ω)) → X.SystemLeadCondition_3 g (G g * (1 + ∑ k, ht (c
        k))) ∨
      ∃ (S' : EffectiveFormSteps.FintypeMvPolynomialFintypeData (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardEqnCondition (G g) ∧
          HermiteCondition X ω S' c' ∧
        (∀ k', ∃ k, c' k' = c k) ∧ (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (MvPolynomialTotalDegreeCondition_4 g r fun i : S.T => Sum.elim (X.z.val ∘ X.T) ω i) → X.SystemLeadCondition_3 g r ∨
      ∃ (S' : EffectiveFormSteps.FintypeMvPolynomialFintypeData (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardEqnCondition (G g) ∧
          HermiteCondition X ω S' c' ∧
        (∀ k', (∃ k, c' k' = c k) ∨ ht (c' k') ≤ r) ∧ S'.T.card < S.T.card

def EtaleCoordinatesCardCondition_5 : Prop := ∀ (X : EtaleCoordinates) (g g' : ℕ) (J : ℝ) (τ : Type) [Fintype τ] (ω : τ → ℚ)
  (S : EffectiveFormSteps.FintypeMvPolynomialFintypeData (Fin X.s ⊕ τ)) (c : S.γ → ℚ), X.CardNatAbsCondition g → X.EtaleCoordinatesCondition_2 g J → card τ ≤ g
      →
      (∀ t, ht (ω t) ≤ g * J) → S.CardEqnCondition g →
  HermiteCondition X ω S c → g ≤ g' → X.CharZeroCondition (G' g') J → (∀ k, G' g' * ht (c k) ≤ J) →
    X.SystemLeadCondition_3 (G' g) (J / (g' + 1)) ∨ X.EtaleCoordinatesDerivationCondition_3 G ω g (G' g) J ∨
      ∃ (S' : EffectiveFormSteps.FintypeMvPolynomialFintypeData (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardEqnCondition (G' g) ∧
          HermiteCondition X ω S' c' ∧
        (∀ k, (g' + 1) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card

def _root_.Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.NumberFieldMvPolynomialCondition_40 : Prop :=
  ∀ (g : ℕ) (F π μ ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded g (A m l)) →
    (∃ a : ι → F, a ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * a l = 0) →
    ∃ a : ι → F, a ≠ 0 ∧ (∀ l, ht (a l) ≤ G g * (1 + ∑ k, ht (p k))) ∧
      ∀ m, ∑ l, aeval p (A m l) * a l = 0

def _root_.Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.NumberFieldMvPolynomialCondition_41 : Prop :=
  ∀ (g : ℕ) (F π ι : Type) [Field F] [NumberField F] [Fintype π] [Fintype ι] (p : π → F)
    (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (x : ι → F),
    card ι ≤ g → (∀ i, Bounded g (ρ i)) → AevalPderivCondition T (fun i => subst p (ρ i)) x →
    ∀ l, MvPolynomialTotalDegreeCondition_4 (G g) (G g * (1 + ∑ k, ht (p k)))
      fun o : Option T => o.elim (x l) fun t => x t

def _root_.Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.EtaleCoordinatesAlgebraicCondition : Prop :=
  ∀ (X : EtaleCoordinates) (g b : ℕ) (t : Fin b → X.K) (r J : ℝ), X.IntermediateFieldValMaskMaskData g (G g) J →
    AlgebraicIndependent X.κ t → (∀ k, AlgOfSize g X.y (t k)) →
    MvPolynomialTotalDegreeCondition_4 g r (X.z.val ∘ t) →
    MvPolynomialTotalDegreeCondition_4 (G g) (G g * (1 + r + ∑ k, ht (X.z.val (X.c k)))) (X.z.val ∘ X.T)

def EtaleCoordinatesCondition_7 : Prop := ∃ X : EtaleCoordinates, ∀ (G : ℕ → ℕ) (g : ℕ) (J : ℝ), G g ≤ J → X.DisjointSubgroupEquivCondition G g J

def DualConditionLiftCondition_3 : Prop := CharZeroIntermediateFieldCondition_51 → CharZeroPointCondition → EffectiveFormSteps.Field.MvPolynomialSpecialisesCondition
    → ∀ G G', Lift G G' →
  SizeCalculus.ModelCondition G → EtaleCoordinatesCardCondition_3 G'
def LiftCondition_82 : Prop := CharZeroMvPolynomialCondition_8 → ∀ G G', Lift G G' → Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G →
    EtaleCoordinatesCardCondition_4 G'
def LiftCondition_58 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → EtaleCoordinatesCardCondition_3 G → EtaleCoordinatesCardCondition_4 G → EtaleCoordinatesCardCondition_5 G G'
def LiftCondition_9 : Prop := ∀ G H G', ClosedConditionDimCondition 1 H G' → EtaleCoordinatesCardCondition_5 G H → Arithmetic.V.EffectiveLogDerivatives.EtaleCoordinatesCardCondition G G'
def LiftCondition_12 : Prop := ∀ G G', Lift G G' → Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G →
  Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.NumberFieldMvPolynomialCondition_40 G'
def LiftCondition_6 : Prop := ∀ G G', Lift G G' → Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.NumberFieldMvPolynomialCondition_40 G →
  Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.NumberFieldMvPolynomialCondition_41 G'
def LiftCondition_64 : Prop := Arithmetic.V.DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → PadicNormAbsoluteValueTheory.ContinuousDifferentiableAtCondition.CharZeroIntermediateFieldCondition_6 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.NumberFieldMvPolynomialCondition_41 G →
    Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition.EtaleCoordinatesAlgebraicCondition G'

end ExplicitBounds.JacobianCriterionHeights.TopologicalSpaceENNRealCondition

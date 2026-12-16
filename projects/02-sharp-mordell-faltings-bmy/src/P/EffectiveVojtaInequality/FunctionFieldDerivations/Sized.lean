module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

structure SizedImpl (g : ℕ) (X : FieldCharZeroCharZeroContractionData) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)

def FormsNcardCondition (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, AlgOfSize g y x

variable (G : ℕ → ℕ)

def CharZeroMvPolynomialCondition_5 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), AevalPderivCondition T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def MvPolynomialSpecialisesCondition : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) → AevalPderivCondition T ρ x → AevalPderivCondition T ρ w

def CharZeroMvPolynomialCondition_17 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPolynomialSmallAevalIsLeftData σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.CardNatAbsCondition g → TangentImpl ρ x v → S.RelativeInequalityAt c (x ∘ .inl) →
    ∃ (X : FieldCharZeroCharZeroContractionData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      SizedImpl (G g) X (S.vEqAlgebraicIndependent c' (x' ∘ .inl)) c' x' ∧ Specialises (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def ArithmeticRelativeFormCondition_2 : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ aevalEqPolynomial : Basis σ K (Derivation ℚ K K), TangentImpl ρ x fun s l => aevalEqPolynomial s (x l)

def FamGenCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.FamImpl g w →
  gen w = ⊤ → FormsNcardCondition g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, Bounded (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), Specialises w w' → aeval w' h ≠ 0 →
      ∃ z : PointImpl E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def FamGenCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.FamImpl g w → FormsNcardCondition g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, FormsNcardCondition (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def DerivationSizedCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), SizedImpl g X y c w → (∀ j, AlgOfSize g y (D (c j))) →
  (∀ i, AlgOfSize g y (D (X.T i))) → ∀ x, AlgOfSize g y x → AlgOfSize (G g) y (D x)

def SizedPolynomialCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), SizedImpl g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), AlgOfSize (G g) y ϑ ∧ NatDegreeBoundedDegreeCondition (G g) W ∧ W.Monic ∧
      evalDerivation c X.T ϑ W = 0 ∧ evalDerivation c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ DegreeEvalDerivationCondition c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, AlgOfSize g' y x → ∃ q a, Bounded (G g') q ∧ NatDegreeBoundedDegreeCondition (G g') a ∧ derivationInProof_2 c X.T q ≠ 0 ∧
        derivationInProof_2 c X.T q * x = evalDerivation c X.T ϑ a

def SizedAlgOfSizeCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), SizedImpl g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, AlgOfSize g y (η i) ∧ AlgOfSize g y (η' i)) → matrixDet_2 X.D η ≠ 0 → matrixDet_2 X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Bounded (G g) P ∧
      derivationInProof_2 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      matrixDet_2 X.D η' * η' i₀ * derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(matrixDet_2 X.D η * η i₀ * derivationInProof_2 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def MatrixDetRootCondition : Prop := ∀ (X : FieldCharZeroCharZeroContractionData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ matrixDet_2 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, matrixDet_2 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def SizedCardCondition_2 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), SizedImpl g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : ModelInProof γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      CardBoundedDegreeCondition (G g) 𝓜 ∧ AlgOfSize (G g) y ϑ ∧ (∀ f, AlgOfSize (G g) y (v f)) ∧
      AevalConditionIsUnitCondition 𝓜 (evalEqZero_4 c) ∧ AevalConditionIsUnitCondition_2 𝓜 (evalEqZero_4 c) ∧
      derivationInProof_2 c X.T 𝓜.dl ≠ 0 ∧ evalDerivation c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, derivationInProof_2 c X.T 𝓜.dl * v f = evalDerivation c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.primrecGtUnpair_2 β') * matrixDet_2 X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def SizedCardCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), SizedImpl g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : PointImpl X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          MvPolynomialAevalCondition_2 (G g₁) (r * J) fun i => z.val (X.T i)

def GenCharZeroCondition : Prop := ∀ (X : FieldCharZeroCharZeroContractionData) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, DerivationCharZeroTheory.ArithmeticCondition_47 X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (DerivationCharZeroTheory.matrixDet aevalEqPolynomial u)

def FamAlgOfSizeCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.FamImpl g c → E.FamImpl g y → AlgOfSize g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, FormsNcardCondition (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : PointImpl E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def SizedCharZeroCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), SizedImpl g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, matrixDet_2 aevalEqPolynomial (u a) ≠ 0 ∧ AlgOfSize g y (ι (matrixDet_2 aevalEqPolynomial (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), FormsNcardCondition (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : PointImpl X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (matrixDet_2 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (matrixDet_2 aevalEqPolynomial (u a)))) ≤ G g * m * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (matrixDet_2 aevalEqPolynomial (u a)))) ≤ m * w (z.val (matrixDet_2 X.D (ι ∘ u a ∘ e))))

def SizedCharZeroCondition_2 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), SizedImpl g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, matrixDet_2 aevalEqPolynomial (u a) ≠ 0 ∧ AlgOfSize g y (ι (matrixDet_2 aevalEqPolynomial (u a)))) →
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : PointImpl X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          infinitePlaceMult (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β)))) (fun β i => z.val (ι (u β i))) a b →
          MvPolynomialAevalCondition_2 (G g) (r * J) fun i => z.val (X.T i)

def DualConditionLiftCondition_5 : Prop := DualCondition_2 → CharZeroMvPolynomialCondition_5 → MvPolynomialSpecialisesCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  CharZeroMvPolynomialCondition_17 G'
def DualConditionLiftCondition_4 : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ArithmeticRelativeFormCondition_2
def LiftCondition_33 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamGenCondition G'
def LiftCondition_52 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → NumberFieldQuotOfSizeCondition G → FamGenCondition_2 G'
def LiftCondition_77 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationSizedCondition G'
def LiftCondition_29 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SizedPolynomialCondition G'
def LiftCondition_89 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SizedAlgOfSizeCondition G'
def LiftCondition_74 : Prop := MatrixDetCondition_12 → MatrixDetRootCondition
def LiftCondition_61 : Prop := CharZeroIntermediateFieldCondition_8 → MvPolynomialPolynomialCondition → ModelAevalConditionCondition → MatrixDetRootCondition →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationSizedCondition G → SizedPolynomialCondition G → SizedAlgOfSizeCondition G → SizedCardCondition_2 G'
def LiftEffectiveFormCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → SizedCardCondition_2 G → ModelIdealCondition_2 G → SizedCardCondition G'
def LiftCondition_59 : Prop := DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → GenCharZeroCondition
def LiftCondition_92 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamAlgOfSizeCondition G'
def LiftCondition_56 : Prop := GenCharZeroCondition → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_22 → DerivationCharZeroTheory.CharZeroDerivationCondition_11 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationSizedCondition G → FamAlgOfSizeCondition G → SizedCharZeroCondition G'
def LiftEffectiveFormCondition_2 : Prop := CharZeroCondition.NumberFieldAbsoluteValueCondition_2 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamGenCondition_2 G →
  SizedCharZeroCondition G → SizedCardCondition G → SizedCharZeroCondition_2 G'
def EffectiveFormLiftCondition_4 : Prop := ArithmeticRelativeFormCondition_2 → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → MvPolynomialCardCondition_9 G → CharZeroMvPolynomialCondition_17 G →
  FamGenCondition G → SizedCharZeroCondition_2 G → MvPolynomialCardCondition_22 G'

end Arithmetic.V.EffectiveForm.Field

import P.AbcPolynomialMethod.NumberFieldPlaces.CharZeroDerivationCondition
import P.AbcPolynomialMethod.TangentProximityBounds.FintypeComputable
import P.AbcPolynomialMethod.TangentProximityBounds.MatrixDetCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent

noncomputable section

namespace ExplicitBounds.EffectiveFormSteps.Field

open _root_.AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)
open ExplicitBounds.MvPolynomialPolynomialRootClsData (DegreeEvalDerivationCondition evalEqZero_4)

structure IndepAlgebraicIndependentBaseRoot (g : ℕ) (X : FieldCharZeroCharZeroErrData) {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = Arithmetic.V.EffectiveForm.gen c
  top : Arithmetic.V.EffectiveForm.gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, Arithmetic.V.EffectiveForm.AlgOfSize g y (c j)) ∧ (∀ l, Arithmetic.V.EffectiveForm.AlgOfSize g y (w l)) ∧
    ∀ i, Arithmetic.V.EffectiveForm.AlgOfSize g y (X.T i)

def _root_.Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop :=
  S.card ≤ g ∧ ∀ x ∈ S, Arithmetic.V.EffectiveForm.AlgOfSize g y x

variable (G : ℕ → ℕ)

def CharZeroMvPolynomialCondition_5 : Prop :=
  ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (x : ι → F), Arithmetic.V.EffectiveForm.AevalPderivCondition T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K),
      Arithmetic.V.EffectiveForm.gen w = ⊤ ∧ Arithmetic.V.EffectiveForm.Specialises w x ∧ (∀ i ∉ T, aeval w (ρ i) = 0) ∧
        AlgebraicIndependent ℚ fun t : T => w t

def MvPolynomialSpecialisesCondition : Prop :=
  ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
    (w : ι → K) (x : ι → F), Arithmetic.V.EffectiveForm.Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) →
      Arithmetic.V.EffectiveForm.AevalPderivCondition T ρ x → Arithmetic.V.EffectiveForm.AevalPderivCondition T ρ w

def _root_.Arithmetic.V.EffectiveForm.Field.CharZeroMvPolynomialCondition_17 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    [CharZero F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : FintypeMvPolynomialFintypeData σ) (x : σ ⊕ ν → F)
    (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, Arithmetic.V.EffectiveForm.Bounded g (ρ i)) → S.CardEqnCondition g →
        Arithmetic.V.EffectiveForm.TangentImpl ρ x v →
        S.ArithmeticEffectiveFormCondition_9 c (x ∘ .inl) →
      ∃ (X : FieldCharZeroCharZeroErrData) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T),
        (∀ i, X.T i = x' (.inl (T i))) ∧
          IndepAlgebraicIndependentBaseRoot (G g) X (S.elimInProof_86 c' (x' ∘ .inl)) c' x' ∧
          Arithmetic.V.EffectiveForm.Specialises (Sum.elim c' x') (Sum.elim c x) ∧ ∀ i, aeval x' (ρ i) = 0

def ArithmeticRelativeFormCondition_2 : Prop :=
  ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K] [CharZero K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), Arithmetic.V.EffectiveForm.gen x = ⊤ →
      (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
        AlgebraicIndependent ℚ (x ∘ .inl) →
          ∃ aevalEqPolynomial : Basis σ K (Derivation ℚ K K), Arithmetic.V.EffectiveForm.TangentImpl ρ x fun s l => aevalEqPolynomial s (x l)

def _root_.Arithmetic.V.EffectiveForm.Field.FamGenCondition : Prop :=
  ∀ (E : Arithmetic.V.EffectiveForm.FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K),
    E.FamImpl g w → Arithmetic.V.EffectiveForm.gen w = ⊤ → Arithmetic.V.EffectiveForm.Field.FormsNcardCondition g E.y 𝒢 →
      ∃ h : MvPolynomial ι ℤ, Arithmetic.V.EffectiveForm.Bounded (G g) h ∧ aeval w h ≠ 0 ∧
      ∀ (F : Type) [Field F] (w' : ι → F), Arithmetic.V.EffectiveForm.Specialises w w' → aeval w' h ≠ 0 →
        ∃ z : Arithmetic.V.PointImpl E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def FamGenCondition_2 : Prop :=
  ∀ (E : Arithmetic.V.EffectiveForm.FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
    E.FamImpl g w → Arithmetic.V.EffectiveForm.Field.FormsNcardCondition g E.y S → (∀ f ∈ S, f ∈ Arithmetic.V.EffectiveForm.gen w) → ∃ 𝒢 : Finset E.K,
        Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (G g) E.y 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic.V.PointImpl E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def DerivationSizedCondition : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroCharZeroErrData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K),
      IndepAlgebraicIndependentBaseRoot g X y c w →
      (∀ j, Arithmetic.V.EffectiveForm.AlgOfSize g y (D (c j))) → (∀ i, Arithmetic.V.EffectiveForm.AlgOfSize g y (D (X.T i))) →
        ∀ x, Arithmetic.V.EffectiveForm.AlgOfSize g y x → Arithmetic.V.EffectiveForm.AlgOfSize (G g) y (D x)

def SizedPolynomialCondition : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroCharZeroErrData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBaseRoot g X y c w →
      ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), Arithmetic.V.EffectiveForm.AlgOfSize (G g) y ϑ ∧
        Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition (G g) W ∧ W.Monic ∧ evalMvPolynomial c X.T ϑ W = 0 ∧
        evalMvPolynomial c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧
        DegreeEvalDerivationCondition c X.T ϑ W ∧
        ∀ g' ≥ g, ∀ x : X.K, Arithmetic.V.EffectiveForm.AlgOfSize g' y x → ∃ q a,
          Arithmetic.V.EffectiveForm.Bounded (G g') q ∧ Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition (G g') a ∧
          mvPolynomialInProof_13 c X.T q ≠ 0 ∧ mvPolynomialInProof_13 c X.T q * x = evalMvPolynomial c X.T ϑ a

def SizedAlgOfSizeCondition : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroCharZeroErrData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBaseRoot g X y c w →
      ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
        (∀ i, Arithmetic.V.EffectiveForm.AlgOfSize g y (η i) ∧ Arithmetic.V.EffectiveForm.AlgOfSize g y (η' i)) →
        matrixDet X.D η ≠ 0 → matrixDet X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) →
          ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, Arithmetic.V.EffectiveForm.Bounded (G g) P ∧
            mvPolynomialInProof_13 c (fun o => o.elim (η' i₀) η) P = 0 ∧
            mvPolynomialInProof_13 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
            mvPolynomialInProof_13 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
            matrixDet X.D η' * η' i₀ * mvPolynomialInProof_13 c
                (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
              -(matrixDet X.D η * η i₀ *
                mvPolynomialInProof_13 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def MatrixDetRootCondition : Prop :=
  ∀ (X : FieldCharZeroCharZeroErrData), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, matrixDet X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K)
      (root : B') (par : B' → B') (rk : B' → ℕ) (pos : B' → Fin X.s),
      card B' ≤ 1 + (X.s + 1) * card B ∧ (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧
        η root = X.T ∧ matrixDet X.D X.T * ∏ i, X.T i = 1 ∧
        (∀ β, matrixDet X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
        (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def SizedCardCondition_2 : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroCharZeroErrData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBaseRoot g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, Arithmetic.V.EffectiveForm.AlgOfSize g y (ξ β i)) → (∀ β, matrixDet X.D (ξ β) ≠ 0) →
        ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ X.s Φ B')
          (ϑ : X.K) (v : Φ → X.K), CardArithmeticCondition (G g) 𝓜 ∧ Arithmetic.V.EffectiveForm.AlgOfSize (G g) y ϑ ∧
          (∀ f, Arithmetic.V.EffectiveForm.AlgOfSize (G g) y (v f)) ∧ AevalConditionIsUnitCondition_3 𝓜 (evalEqZero_4 c) ∧
          AevalConditionIsUnitCondition_4 𝓜 (evalEqZero_4 c) ∧ mvPolynomialInProof_13 c X.T 𝓜.dl ≠ 0 ∧
          evalMvPolynomial c X.T ϑ 𝓜.W = 0 ∧
          (∀ f, mvPolynomialInProof_13 c X.T 𝓜.dl * v f = evalMvPolynomial c X.T ϑ (𝓜.el f)) ∧
          (∀ β', v (𝓜.primrecGtUnpair_2 β') * matrixDet X.D (v ∘ 𝓜.fr β') = 1) ∧
          ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def SizedCardCondition : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroCharZeroErrData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), IndepAlgebraicIndependentBaseRoot g X y c w → 0 < X.s →
    ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K), card B ≤ g →
      (∀ β i, Arithmetic.V.EffectiveForm.AlgOfSize g y (ξ β i)) → (∀ β, matrixDet X.D (ξ β) ≠ 0) →
        ∃ 𝒢 : Finset X.K, Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (G g) y 𝒢 ∧
          ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ →
          C ≤ g₁ → ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ),
            g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r → ∀ (z : Arithmetic.V.PointImpl X.K F) (J : ℝ),
              (∀ f ∈ 𝒢, f ∈ z.A) →
              G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g₂ * ht (z.val (c j)) ≤ J) →
              (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
                δ * finrank ℚ F * J ≤
                  Arithmetic.V.infinitePlaceMult
                      (fun β => z.val (matrixDet X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
                  ExplicitBounds.MvPolynomialTotalDegreeCondition_4 (G g₁) (r * J) fun i => z.val (X.T i)

def GenCharZeroCondition : Prop :=
  ∀ (X : FieldCharZeroCharZeroErrData) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = Arithmetic.V.EffectiveForm.gen c →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n)
        (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
        IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧
        (∀ a, DerivationCharZeroTheory.ArithmeticCondition_47 X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
          ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
        ∀ u : Fin n → K₀,
          DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (DerivationCharZeroTheory.matrixDet aevalEqPolynomial u)

def FamAlgOfSizeCondition : Prop :=
  ∀ (E : Arithmetic.V.EffectiveForm.FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
    (ρ : E.K), E.FamImpl g c → E.FamImpl g y → Arithmetic.V.EffectiveForm.AlgOfSize g E.y ρ →
      IsIntegral (Algebra.adjoin (Arithmetic.V.EffectiveForm.gen c) (Set.range y)) ρ →
        ∃ S : Finset E.K, Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (G g) E.y S ∧ (∀ a ∈ S, a ∈ Arithmetic.V.EffectiveForm.gen c) ∧
          ∀ (F : Type) [Field F] (z : Arithmetic.V.PointImpl E.K F), (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) →
            ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ a ∈ S, w (z.val a) ≤ μ) →
              (∀ i, w (z.val (y i)) ≤ 1) →
                w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def SizedCharZeroCondition : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroCharZeroErrData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), IndepAlgebraicIndependentBaseRoot g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, Arithmetic.V.EffectiveForm.AlgOfSize g y (ι (u a i))) →
        (∀ a, matrixDet aevalEqPolynomial (u a) ≠ 0 ∧ Arithmetic.V.EffectiveForm.AlgOfSize g y (ι (matrixDet aevalEqPolynomial (u a)))) →
          ∃ (ψ : X.K) (S 𝒢 : Finset X.K), Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (G g) y 𝒢 ∧
            (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
            ∀ (F : Type) [Field F] (z : Arithmetic.V.PointImpl X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
              ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) →
                ∀ a, ∃ e : Fin X.s → Fin n, z.val (matrixDet X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
                  w (z.val ψ * z.val (ι (matrixDet aevalEqPolynomial (u a)))) ≤
                    G g * m * w (z.val (matrixDet X.D (ι ∘ u a ∘ e))) ∧
                  (IsNonarchimedean w →
                    w (z.val ψ * z.val (ι (matrixDet aevalEqPolynomial (u a)))) ≤
                      m * w (z.val (matrixDet X.D (ι ∘ u a ∘ e))))

def SizedCharZeroCondition_2 : Prop :=
  ∀ (g : ℕ) (X : FieldCharZeroCharZeroErrData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
    (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), IndepAlgebraicIndependentBaseRoot g X y c w →
    ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG →
    ∀ (ι : K₀ →+* X.K) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀),
      X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
        (∀ a i, Arithmetic.V.EffectiveForm.AlgOfSize g y (ι (u a i))) →
        (∀ a, matrixDet aevalEqPolynomial (u a) ≠ 0 ∧ Arithmetic.V.EffectiveForm.AlgOfSize g y (ι (matrixDet aevalEqPolynomial (u a)))) →
          ∃ 𝒢 : Finset X.K, Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (G g) y 𝒢 ∧
            ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
              1 ≤ g' * r → ∀ (z : Arithmetic.V.PointImpl X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
                G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
                (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b,
                  finrank ℚ F * J ≤ (g + 1) * Arithmetic.V.infinitePlaceMult
                      (fun β => z.val (ι (matrixDet aevalEqPolynomial (u β))))
                    (fun β i => z.val (ι (u β i))) a b →
                    ExplicitBounds.MvPolynomialTotalDegreeCondition_4 (G g) (r * J) fun i => z.val (X.T i)

end ExplicitBounds.EffectiveFormSteps.Field

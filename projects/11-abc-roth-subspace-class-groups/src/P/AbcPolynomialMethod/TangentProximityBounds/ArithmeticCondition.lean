import P.AbcPolynomialMethod.GrowthSteps.IsAdmissible
import P.AbcPolynomialMethod.TangentProximityBounds.PairAlgebraicIndependentCondition
import P.AbcPolynomialMethod.TangentProximityBounds.Subst

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic Arithmetic.V MvPolynomial NumberField _root_.AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def MvPolynomialCardCondition_10 : Prop := ∀ (g : ℕ) (κ π μ ι : Type) [Field κ] [Fintype ι] (p : π → κ)
  (A : μ → ι → MvPolynomial π ℤ), card ι ≤ g → (∀ m l, Bounded g (A m l)) →
    (∃ y : ι → κ, y ≠ 0 ∧ ∀ m, ∑ l, aeval p (A m l) * y l = 0) → ∃ y : ι → MvPolynomial π ℤ,
      (∀ l, Bounded (G g) (y l)) ∧ (∃ l, aeval p (y l) ≠ 0) ∧ ∀ m, ∑ l,
          aeval p (A m l) * aeval p (y l) = 0

def CharZeroMvPolynomialCondition_4 : Prop := ∀ (g : ℕ) (κ K π ι : Type) [Field κ] [Field K] [CharZero K]
    [Algebra κ K] [Fintype ι]
  (p : π → κ) (T : Finset ι) (ρ : ι → MvPolynomial (π ⊕ ι) ℤ) (h : MvPolynomial (π ⊕ ι) ℤ)
  (x : ι → K),
  card ι ≤ 2 * a → (∀ i, Bounded g (ρ i)) → Bounded g h → AevalPderivCondition T
      (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p (ρ i)) x →
    ∃ P : MvPolynomial (π ⊕ Option T) ℤ, Bounded (G g) P ∧ JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p P ≠ 0 ∧
      aeval (fun o : Option T => o.elim (aeval x (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p h)) fun t => x t)
          (JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst p P) = 0

def NumberFieldMvPolynomialCondition_21 : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  (P W : MvPolynomial ι F) (h : ℝ), card ι ≤ 2 * a + 1 → P ≠ 0 → P.totalDegree ≤ g →
    (∀ α, ht (P.coeff α) ≤ h) → W ∣ P → (∃ α, W.coeff α = 1) → ∀ α, ht (W.coeff α) ≤ G g * (1 + h)

def CardCondition_44 {γ γ' F : Type} [Fintype γ'] [Field F] [NumberField F] (c : γ → F) (c' : γ' → F)
    (j : γ → γ') (e : ℕ)
    (h : ℝ) : Prop := c' ∘ j = c ∧ card γ' ≤ e ∧ ∀ k, ht (c' k) ≤ h

def IsHomogeneousGenCondition_2 : Prop := ∀ (g s : ℕ) (F K γ ι : Type) [Field F] [NumberField F] [Field K]
    [Algebra F K] [Fintype γ]
  [Fintype ι] (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K), card ι ≤ a →
      card γ ≤ g →
  (∀ i, Bounded g (ρ i)) → AevalPderivCondition (Finset.univ.map e)
      (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i)) x →
    AlgebraicIndependent F (x ∘ e) → ∃ (γ' : Type) (_ : Fintype γ') (c' : γ' → F) (j : γ → γ')
        (θ : MvPolynomial (γ' ⊕ ι) ℤ)
      (W B : Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ))
      (A : ι → Polynomial (MvPolynomial (γ' ⊕ Fin s) ℤ)),
      CardCondition_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧ Bounded (G g) θ ∧ NatDegreeBoundedDegreeCondition (G g) W ∧
          NatDegreeBoundedDegreeCondition (G g) B ∧
      (∀ l, NatDegreeBoundedDegreeCondition (G g) (A l)) ∧ W.Monic ∧
      let c'' := algebraMap F K ∘ c'
      let ϑ := mvPolynomialInProof_13 c'' x θ
      evalMvPolynomial c'' (x ∘ e) ϑ W = 0 ∧ ExplicitBounds.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c'' (x ∘ e) ϑ W ∧
          evalMvPolynomial c'' (x ∘ e) ϑ B ≠ 0 ∧
        ∀ l, evalMvPolynomial c'' (x ∘ e) ϑ B * x l = evalMvPolynomial c'' (x ∘ e) ϑ (A l)

def PolynomialMvPolynomialCondition_3 : Prop := ∀ (g : ℕ) (K γ ι : Type) [Field K] (c : γ → K) (t : ι → K) (ϑ : K)
  (W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic → NatDegreeBoundedDegreeCondition g W → NatDegreeBoundedDegreeCondition g b →
      evalMvPolynomial c t ϑ W = 0 →
  ExplicitBounds.MvPolynomialPolynomialRootClsData.DegreeEvalDerivationCondition c t ϑ W → evalMvPolynomial c t ϑ b ≠ 0 →
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (b' : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), Bounded (G g) q ∧
        NatDegreeBoundedDegreeCondition (G g) b' ∧ mvPolynomialInProof_13 c t q ≠ 0 ∧ mvPolynomialInProof_13 c t q =
            evalMvPolynomial c t ϑ b' * evalMvPolynomial c t ϑ b

def NumberFieldMvPolynomialCondition_7 : Prop := ∀ (g s : ℕ) (F γ ι Ψ : Type) [Field F] [NumberField F] [Fintype γ]
    [Fintype ι] [Fintype Ψ]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ)
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  0 < s → card ι ≤ a → card γ + card Ψ ≤ g → (∀ i, Bounded g (ρ i)) →
  AevalPderivCondition (Finset.univ.map e) (fun i => JacobianCriterionHeights.TopologicalSpaceENNRealCondition.subst c (ρ i)) x → (∀ l, x l ≠ 0) →
  (∀ f, Bounded g (num f) ∧ Bounded g (den f) ∧ mvPolynomialInProof_13 c x (num f) ≠ 0 ∧ mvPolynomialInProof_13 c x
      (den f) ≠ 0) →
    MvPolynomialTotalDegreeCondition_4 (G g) (G g * (1 + ∑ k, ht (c k))) (x ∘ e) ∨
    ∃ (γ' Φ : Type) (_ : Fintype γ') (_ : Fintype Φ) (𝓜 : SharpInequalityReduction.MvPolynomialPolynomialRootClsData γ' s Φ Unit) (c' : γ'
        → F)
        (j : γ → γ') (ϑ : F)
      (v : Φ → F) (co : ι → Φ) (sym : Ψ → Φ), CardCondition_44 c c' j (G g) (G g * (1 + ∑ k, ht (c k))) ∧
      IsAdmissibleImpl (G g) 𝓜 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c') ∧ WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c' (x ∘ e) ϑ v
          ∧ v ∘ co = x ∧
      (∀ f, ht (v f) ≤ G g * (1 + ∑ k, ht (c k) + ∑ l, ht (x l))) ∧
      ∀ (S : Type) [CommRing S] (c'' : γ' → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
        AevalCondition_3 (ExplicitBounds.MvPolynomialPolynomialRootClsData.evalEqZero_4 c') c'' → WittVectorMonotoneTheory.IsUnitMvPolynomialCondition_2 𝓜 c''
            T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (mvPolynomialInProof_13 (c'' ∘ j) (v' ∘ co) (den f)) ∧
            v' (sym f) * mvPolynomialInProof_13 (c'' ∘ j) (v' ∘ co) (den f) = mvPolynomialInProof_13 (c'' ∘ j) (v' ∘
                co) (num f)) ∧
          ∀ h, Bounded g h → mvPolynomialInProof_13 c x h = 0 → mvPolynomialInProof_13 (c'' ∘ j) (v' ∘ co) h = 0

def LangCondition_4 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → MvPolynomialCardCondition_10 G → CharZeroMvPolynomialCondition_4 a G'
def LangCondition_5 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → Arithmetic.V.EffectiveForm.LangImpl.NumberFieldPolynomialCondition G →
    Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G →
    NumberFieldMvPolynomialCondition_21 a G'
def ArithmeticCondition_10 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G →
    CharZeroMvPolynomialCondition_4 a G →
    NumberFieldMvPolynomialCondition_21 a G → IsHomogeneousGenCondition_2 a G'
def ArithmeticCondition_21 : Prop := JacobianCriterionHeights.TopologicalSpaceENNRealCondition.CharZeroPointCondition → ExplicitBounds.MvPolynomialPolynomialRootClsData.CharZeroIntermediateFieldCondition_8 →
    ExplicitBounds.MvPolynomialPolynomialRootClsData.MvPolynomialPolynomialCondition → ∀ a G G',
  MatrixTranslateIsSymmPhaseCases a G G' → Arithmetic.V.EffectiveForm.NumberFieldQuotOfSizeCondition G → CharZeroMvPolynomialCondition_4 a G → IsHomogeneousGenCondition_2 a G →
      PolynomialMvPolynomialCondition_3 G →
      NumberFieldMvPolynomialCondition_7 a G'

end ExplicitBounds.NumberFieldAbc.GrowthSteps

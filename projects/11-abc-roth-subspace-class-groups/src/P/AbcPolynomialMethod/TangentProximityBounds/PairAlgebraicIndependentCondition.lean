import P.AbcPolynomialMethod.TangentProximityBounds.FintypeComputable
import P.AbcPolynomialMethod.TangentProximityBounds.SizedCharZeroCondition
import P.AbcPolynomialMethod.TangentProximityBounds.System
import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent

noncomputable section

namespace ExplicitBounds.EffectiveFormSteps

open _root_.AbcStatement NumberField Height MvPolynomial Module
open Fintype (card)

variable (G : ℕ → ℕ)

def _root_.Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialCardCondition_26 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) + card κ ≤ g → (∀ i, Arithmetic.V.EffectiveForm.Bounded g (ρ i)) →
    (∀ k, Arithmetic.V.EffectiveForm.Bounded g (p k) ∧ Arithmetic.V.EffectiveForm.Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F)
      (v' : σ → κ → F), Arithmetic.V.EffectiveForm.TangentImpl ρ x v →
      (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k =
        ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Arithmetic.V.EffectiveForm.Exceptional (G g) (x ∘ .inl) ∨
      ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, Arithmetic.V.EffectiveForm.matrixDet_3 u v' (a w) ≠ 0) → (∀ w, Arithmetic.V.EffectiveForm.matrixDet_3 u v' (b w) ≠ 0) →
        Arithmetic.V.infinitePlaceMult (Arithmetic.V.EffectiveForm.matrixDet_3 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.Arithmetic.V.EffectiveForm.HeightBounds.SystemLeadCondition_4 : Prop :=
  ∀ (S : valuationInProof.System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead →
    ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
      S.UnivDerivationCondition x v → S.InlLeadCondition_3 lead x →
      ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.matrixLead_2 lead x v (a w) ≠ 0) ∧
        (∀ w, S.matrixLead_2 lead x v (b w) ≠ 0) ∧
        logHeight (S.inlInProof_3 v) ≤
          Arithmetic.V.infinitePlaceMult (S.matrixLead_2 lead x v) (S.inlElim_2 lead x) a b +
          ∑ s, IsWeightedHomogeneousLogHeightTheory.logHeightInProof S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def _root_.Arithmetic.V.EffectiveForm.HeightBounds.SystemLeadCondition : Prop :=
  ∀ (S : valuationInProof.System) (lead : S.B → S.σ) (g : ℕ), S.InlLeadCondition_2 lead → card S.σ ≤ g →
    ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.InlLeadCondition_3 lead x →
      (Arithmetic.V.EffectiveForm.Exceptional g fun t : S.LeadInlCarrier lead => x (.inl t)) → S.ExceptionalImpl (G g) x

def ValuationSystemCondition : Prop :=
  ∀ (S : valuationInProof.System) (lead : S.B → S.σ) (n : ℕ), S.InlLeadCondition_2 lead → card (S.σ ⊕ S.ν) ≤ n →
    (∀ i, IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition S.β n (S.ρ i)) → S.NumberFieldOrderReductionCondition_2 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def _root_.Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialCardCondition_12 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Arithmetic.V.EffectiveForm.Bounded g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
        ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ Arithmetic.V.EffectiveForm.Bounded (G g) (a i k)) ∧
          ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def _root_.Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialCardCondition_20 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Arithmetic.V.EffectiveForm.Bounded g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
        m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def _root_.Arithmetic.V.EffectiveForm.HeightBounds.ArithmeticEffectiveFormCondition (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  ∀ i j, P.aevalEqPolynomial j (P.x (T i)) = if i = j then 1 else 0

def _root_.Arithmetic.V.EffectiveForm.HeightBounds.PairCardCondition : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
    (u : B → Fin P.n → P.K), Arithmetic.V.EffectiveForm.AlgebraicIndependentAlgOfSize g P T → Arithmetic.V.EffectiveForm.HeightBounds.ArithmeticEffectiveFormCondition P T →
    card B ≤ g → (∀ β i, Arithmetic.V.EffectiveForm.QuotOfSize g P.x (u β i)) → (∀ β, P.matrixDet (u β) ≠ 0) →
    ∃ 𝒢 : Finset P.K, Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (G g) (P.x ∘ T) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic.V.PointImpl P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        (Arithmetic.V.EffectiveForm.Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
          Arithmetic.V.infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
            (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) +
              G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PairArithmeticCondition_3 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : Arithmetic.V.PairForm.UniformlyEncardCondition P m k f), f ≠ 0 → Arithmetic.V.EffectiveForm.AlgebraicIndependentAlgOfSize g P T →
    Arithmetic.V.EffectiveForm.HeightBounds.ArithmeticEffectiveFormCondition P T → Arithmetic.V.EffectiveForm.DenBoundedDegreeCondition g 𝒞 →
    ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧
      Arithmetic.V.EffectiveForm.Field.FormsNcardCondition (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧ 0 < R ∧
      (∀ a i, Arithmetic.V.EffectiveForm.QuotOfSize g P.x (u a i)) ∧
      (∀ a, P.matrixDet (u a) ≠ 0) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : Arithmetic.V.PointImpl P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
        (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧
        (∀ a i, z.val (u a i) ≠ 0) ∧ (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
        ∃ (valuationSubringInProof_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
          Arithmetic.V.PairForm.NumberFieldFinitePlaceValuationData k R (fun i => z.val (f i)) (fun b => z.val (P.x b))
            (fun a => z.val (P.matrixDet (u a))) (fun a i => z.val (u a i))
            (Arithmetic.V.PairForm.AevalDegCondition P fun b => z.val (P.x b)) valuationSubringInProof_10 finitePlace_19

def PairArithmeticCondition_2 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : Arithmetic.V.PairForm.UniformlyEncardCondition P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    Arithmetic.V.EffectiveForm.HeightBounds.ArithmeticEffectiveFormCondition P T → Arithmetic.V.EffectiveForm.AlgebraicIndependentAlgOfSize g P T → Arithmetic.V.EffectiveForm.DenBoundedDegreeCondition g 𝒞 →
    (∀ i, Arithmetic.V.EffectiveForm.Bounded g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic.V.EffectiveForm.Specialises P.x y →
      Arithmetic.V.EffectiveForm.Exceptional (G g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.Arithmetic.V.EffectiveForm.LangImpl.NumberFieldPolynomialCondition : Prop :=
  ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
    (R : Polynomial (MvPolynomial τ ℤ)), Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition g R →
    (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def _root_.Arithmetic.V.EffectiveForm.LangImpl.PairAlgebraicIndependentCondition_2 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
    Arithmetic.V.EffectiveForm.AlgebraicIndependentAlgOfSize g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Arithmetic.V.EffectiveForm.QuotOfSize g P.x (f i / f 0)) →
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, Arithmetic.V.EffectiveForm.Bounded (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic.V.EffectiveForm.Specialises P.x y →
        Arithmetic.V.EffectiveForm.Exceptional (G g) (y ∘ T) ∨
          logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def _root_.Arithmetic.V.EffectiveForm.LangImpl.PairAlgebraicIndependentCondition_4 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : Arithmetic.V.PairForm.UniformlyEncardCondition P m 0 f), Arithmetic.V.EffectiveForm.AlgebraicIndependentAlgOfSize g P T → Arithmetic.V.EffectiveForm.DenBoundedDegreeCondition g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Arithmetic.V.EffectiveForm.QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic.V.EffectiveForm.Specialises P.x y →
      Arithmetic.V.EffectiveForm.Exceptional (e g) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤
          e g * P.heightOneSpectrumValuation y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.Arithmetic.V.EffectiveForm.LangImpl.PairAlgebraicIndependentCondition_5 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : Arithmetic.V.PairForm.UniformlyEncardCondition P m 0 f), Arithmetic.V.EffectiveForm.AlgebraicIndependentAlgOfSize g P T → Arithmetic.V.EffectiveForm.DenBoundedDegreeCondition g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, Arithmetic.V.EffectiveForm.QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Arithmetic.V.EffectiveForm.Specialises P.x y →
      Arithmetic.V.EffectiveForm.Exceptional (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.heightOneSpectrumValuation y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

end ExplicitBounds.EffectiveFormSteps

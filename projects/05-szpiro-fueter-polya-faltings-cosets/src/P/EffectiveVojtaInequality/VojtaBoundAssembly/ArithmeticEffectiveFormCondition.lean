module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.GateEtale
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.LangImpl
open AbcStatement NumberField Height MvPolynomial Module

def PairAlgebraicIndependentCondition_4 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m 0 f),
    AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (e g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ e g * P.heightOneSpectrumValuation y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PairAlgebraicIndependentCondition_5 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m 0 f),
    AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, QuotOfSize g P.x (f i / f 0)) → ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
      Specialises P.x y → Exceptional (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.heightOneSpectrumValuation y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

variable (G : ℕ → ℕ)

def NumberFieldPolynomialCondition : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), NatDegreeBoundedDegreeCondition g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def PairAlgebraicIndependentCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
  AlgebraicIndependentAlgOfSize g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  (∀ i, QuotOfSize g P.x (f i / f 0)) → ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    (∀ i, Bounded (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def LangCondition : Prop := ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → NumberFieldPolynomialCondition G'
def LangCondition_6 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → Field.FamGenCondition G → NumberFieldPolynomialCondition G →
  PairAlgebraicIndependentCondition_2 G'
def LangCondition_11 : Prop := ∀ G G', Lift G G' → PairAlgebraicIndependentCondition_2 G → AbcStatementPairCondition G (atSum G) → PairAlgebraicIndependentCondition_4 G' (atSum G')
def LiftCondition_236 : Prop := ∀ G G', Lift G G' → PairAlgebraicIndependentCondition_2 G → EffectiveLogDerivatives.PairMvPolynomialCondition G G → PairAlgebraicIndependentCondition_5 G' G'
def ArithmeticEffectiveFormCondition_16 : Prop := ∀ e C, PairAlgebraicIndependentCondition_4 e C → IsCMConditionCurvesCondition

theorem jumpInProof_24 (size : CardConditionCondition_4) (height : LiftCardConditionCondition_2) (point : Field.LiftCondition_33) (root : LangCondition)
    (sections : LangCondition_6) {G : ℕ → ℕ} (h : ValuationCondition G) : ChainLiftValidData (jump (jump^[3] G)) PairAlgebraicIndependentCondition_2 := by
  have la : ChainLiftValidData (jump^[3] G) SizeCalculus.ModelCondition := fun _ h' => size _ _ ⟨h, h'⟩
  have h₃ := h.valuationConditionEffectiveForm 3
  generalize jump^[3] G = H at la h₃
  replace la : ChainLiftValidData H^[99 ^ 0] SizeCalculus.ModelCondition := la
  have he := h₃.liftInProof_3 0 fun _ h' => height _ _ h'
  have evalIdentity_4 := h₃.liftInProof_3 0 fun _ h' => point _ _ h' (la.at h₃ 0)
  have toPArithmeticAction := h₃.liftInProof_3 1 fun _ h' => root _ _ h' (he.at h₃ 1)
  exact (h₃.liftInProof_3 2 fun _ h' => sections _ _ h' (la.at h₃ 2) (evalIdentity_4.at h₃ 2) (toPArithmeticAction.at h₃ 2)).next h₃

end Arithmetic.V.EffectiveForm.LangImpl

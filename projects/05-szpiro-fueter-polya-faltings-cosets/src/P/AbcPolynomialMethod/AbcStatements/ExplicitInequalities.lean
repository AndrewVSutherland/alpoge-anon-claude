module
public import P.AbcPolynomialMethod.AbcStatements.VarietyAtlas
public import P.AbcPolynomialMethod.AbcStatements.ProjVariety

@[expose] public section

namespace Arithmetic.CompleteVarieties.IdealSheafHeights
def finrankBound_6 : ℕ → ℕ := V.EffectiveForm.jump^[3] V.EffectiveLogDerivatives.jumpAck
def ackInProof : ℕ → ℕ := V.EffectiveForm.jump^[3] V.EffectiveLogDerivatives.ackInProof
end Arithmetic.CompleteVarieties.IdealSheafHeights

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AlgebraicGeometry NumberField Module IsLocalRing TopologicalSpace Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Variety

section Defs
variable {k : Type} [Field k] {V : Variety k} (Y : V.X.IdealSheafData)

def affineOpensIdeal (x : V.X) : Set V.K :=
  {f | ∃ (U : V.X.affineOpens) (hx : x ∈ U.1), ∃ a ∈ Y.ideal U, algebraMap _ V.K (V.X.presheaf.germ U.1 x hx a) = f}

def RegAtCondition_2 (U : V.X.affineOpens) {n : ℕ} (h : Fin n → V.K) : Prop :=
  ∀ x ∈ U.1, ∀ f, f ∈ affineOpensIdeal Y x ↔ ∃ c : Fin n → V.K, (∀ i, RegAt x (c i)) ∧ f = ∑ i, c i * h i

def AffineOpensEqnConditionCondition (l : V.LocalHeight) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧
    RegAtCondition_2 Y U h ∧ IdealMvPolynomialAevalEqZeroLinear U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.Point F) (w : Place F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value (t j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ i, w.norm (P.value (h i)))| ≤ Real.log (w.bound N')

def ValuationSubringIsDivisorial_2 (c : ℚ≥0) (W : V.X.IdealSheafData) : Prop := Y ≠ ⊥ ∧ W ≠ ⊥ ∧
  ∀ (x : V.X) (O : ValuationSubring V.K), IsDivisorial k V.dim O → (∀ f, RegAt x f → f ∈ O) →
  (∀ a ∈ maximalIdeal (V.X.presheaf.stalk x), O.valuation (algebraMap _ V.K a) < 1) →
  ∀ η, PresheafStalkCondition_2 x η → ∀ j ∈ affineOpensIdeal W x, ∃ (u : Fin V.dim → V.K) (g : V.K), ∃ h ∈ affineOpensIdeal Y x, h ≠ 0 ∧
    η = (g / ∏ i, u i) • dimInProof_4 u ∧ (j * g) ^ c.den / h ^ c.num ∈ O

def DefsCondition (c : ℚ≥0) : Prop := ValuationSubringIsDivisorial_2 Y c ⊤
end Defs

def NumberFieldIdealSheafDataCondition_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsHomogeneousEvalCondition → A.AtTopDimCondition → (∀ i, ValuationSubringIsDivisorial_2 (Y i) (c i) (W i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (naturalInProof_2 liftInProof : Fin p → V.LocalHeight), K.IsWeilFunction hXIdentity_3 →
    A.IsWeilFunction submoduleSubfield_3 → (∀ i, AffineOpensEqnConditionCondition (Y i) (naturalInProof_2 i)) → (∀ i, AffineOpensEqnConditionCondition (W i) (liftInProof i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      hXIdentity_3.height P + (∑ w : T, ((c (j w) : ℝ) * naturalInProof_2 (j w) F P w - liftInProof (j w) F P w - w.1.logNorm)) / finrank k F ≤
        logDiscr_9 k F + ε * submoduleSubfield_3.height P + C

def NumberFieldIdealSheafDataCondition_9 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsHomogeneousEvalCondition → A.AtTopDimCondition → (∀ i, ValuationSubringIsDivisorial_2 (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (naturalInProof_2 liftInProof : Fin p → V.LocalHeight), K.IsWeilFunction hXIdentity_3 →
    A.IsWeilFunction submoduleSubfield_3 → (∀ i, AffineOpensEqnConditionCondition (Y i) (naturalInProof_2 i)) → (∀ i, AffineOpensEqnConditionCondition (W i) (liftInProof i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      hXIdentity_3.height P + (∑ w : T, ((c (j w) : ℝ) * naturalInProof_2 (j w) F P w - liftInProof (j w) F P w - w.1.logNorm)) / finrank k F ≤
        ε * submoduleSubfield_3.height P + C * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldIdealSheafDataCondition_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (Y : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsHomogeneousEvalCondition → A.AtTopDimCondition → (∀ i, DefsCondition (Y i) (c i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (naturalInProof_2 : Fin p → V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → A.IsWeilFunction submoduleSubfield_3 → (∀ i, AffineOpensEqnConditionCondition (Y i) (naturalInProof_2 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      hXIdentity_3.height P + (∑ w : T, ((c (j w) : ℝ) * naturalInProof_2 (j w) F P w - w.1.logNorm)) / finrank k F ≤
        logDiscr_9 k F + ε * submoduleSubfield_3.height P + C

def NumberFieldDimCondition_4 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K A : V.Divisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardNatAbsCondition g →
    K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g K i (κ i)) →
    A.AlgebraicIndependentDimCondition m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g (finrank ℚ F)) (P.value ∘ 𝒜.τ) ∨
    ∀ (b : Place F → Fin (q + 1)) (T : Finset (Place F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.IsMaxOrderIndexSet P w (b w)) → (∀ w, ValuationSubringIsDivisorial_2 (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ RegAtCondition_2 (Y w) (𝒜.U (b w)) (h w) ∧ RegAtCondition_2 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, AlgOfSize g 𝒜.τ (h w i) ∧ AlgOfSize g 𝒜.τ (j w i)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value (j w i))) - w.1.logNorm) ≤
        1 / (g + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value (a (b w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def ArithmeticCondition_60 : Prop := NumberFieldDimCondition_4 (atSum G) fun g d L => L + G (g + d)
def ArithmeticCondition_186 : Prop := NumberFieldDimCondition_4 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def ExplicitInequalitiesImpl : Prop := (Computable finrankBound_6 ∧ ArithmeticCondition_60 finrankBound_6) ∧
  Computable ackInProof ∧ ArithmeticCondition_186 ackInProof

end Arithmetic.CompleteVarieties.IdealSheafHeights

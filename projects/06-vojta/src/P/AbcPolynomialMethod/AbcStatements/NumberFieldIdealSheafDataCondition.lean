module
public import P.AbcPolynomialMethod.AbcStatements.ExplicitInequalities
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.ErrSizeTheory
open AbcStatement AlgebraicGeometry NumberField Module TopologicalSpace Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.IdealSheafHeights Variety

def towerInProof_7 (a j : ℕ) : ℕ := tower 3 ((j + 2) ^ tower 2 (10 ^ 11 * (a + 1) ^ 2))

def towerInProof_4 (g : ℕ) : ℕ := tower 6 (10 ^ 12 * (g + 1) ^ 2)

def NumberFieldDimCondition_2 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g n : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K A : V.Divisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardNatAbsCondition g →
    K.RegAtEqnCondition (φ • dimInProof_4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g K i (κ i)) →
    A.AlgebraicIndependentDimCondition m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g n (finrank ℚ F)) (P.value ∘ 𝒜.τ) ∨
    ∀ (b : Place F → Fin (q + 1)) (T : Finset (Place F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.IsMaxOrderIndexSet P w (b w)) → (∀ w, ValuationSubringIsDivisorial_2 (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ RegAtCondition_2 (Y w) (𝒜.U (b w)) (h w) ∧ RegAtCondition_2 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, AlgOfSize g 𝒜.τ (h w i) ∧ AlgOfSize g 𝒜.τ (j w i)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value (j w i))) - w.1.logNorm) ≤
        1 / (n + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value (a (b w))))) +
          err g n (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def ArithmeticCondition_32 : Prop := NumberFieldDimCondition_2 (fun g n d => towerInProof_7 (g + d) n) fun g n d L => L + towerInProof_7 (g + d) n

def TowerLogCondition_2 : Prop := NumberFieldDimCondition_2 (fun g n _ => towerInProof_7 g n) fun g n d L =>
  towerInProof_7 g n * (d * (1 + Real.log d) ^ towerInProof_7 g n + L)

def NumberFieldIdealSheafDataCondition_8 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.IsHomogeneousEvalCondition → A.AtTopDimCondition → (∀ i, ValuationSubringIsDivisorial_2 (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (naturalInProof_2 liftInProof : Fin p → V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → A.IsWeilFunction submoduleSubfield_3 → (∀ i, AffineOpensEqnConditionCondition (Y i) (naturalInProof_2 i)) →
    (∀ i, AffineOpensEqnConditionCondition (W i) (liftInProof i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      hXIdentity_3.height P + (∑ w : T, ((c (j w) : ℝ) * naturalInProof_2 (j w) F P w - liftInProof (j w) F P w - w.1.logNorm)) / finrank k F ≤
        ε * submoduleSubfield_3.height P + C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

end Arithmetic.ErrSizeTheory

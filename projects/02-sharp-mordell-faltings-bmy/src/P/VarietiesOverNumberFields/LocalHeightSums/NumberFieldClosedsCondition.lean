import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module TopologicalSpace Arithmetic.CompleteVarieties
open AbcStatement (tower)

def factorialInProof_31 (G : ℕ → ℕ) (n β : ℕ) : ℕ := n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β))

def expFactorialFactorial (g j : ℕ) : ℕ := tower 3 (10 ^ 15 * (factorialInProof_31 (GrowthSteps.arithmeticInProof 0)^[9] g (dimLog g j) + 1) ^ 5) +
  (tower 3 (dimInProof g 3) + tower 4 (dimInProof g 4) + 1)

def LogCondition_25 : Prop := NumberFieldDimCondition_2 (fun g j _ => expFactorialFactorial g j) fun g j d L =>
  expFactorialFactorial g j * (d * (1 + Real.log d) ^ expFactorialFactorial g j + L)

def NumberFieldClosedsCondition_6 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (D : Fin p → V.Divisor),
    K.IsHomogeneousEvalCondition → A.AtTopDimCondition → (∀ i, (D i).IsClosedPresheafCondition) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (logDiscr : Fin p → V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → A.IsWeilFunction submoduleSubfield_3 → (∀ i, (D i).IsWeilFunction (logDiscr i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      hXIdentity_3.height P + (∑ w : T, (logDiscr (j w) F P w - w.1.logNorm)) / finrank k F ≤ ε * submoduleSubfield_3.height P +
        C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

def NumberFieldClosedsCondition_7 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogeneousEvalCondition → D.IsClosedPresheafCondition → A.AtTopDimCondition → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (S : Finset (Place k)) (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), P.pt ∉ Z →
    hXIdentity_3.height P + logDiscr.height P ≤ logDiscr.heightOneSpectrumLog P S + ε * submoduleSubfield_3.height P +
      C * Real.log (2 * finrank ℚ F) ^ B * (1 + Real.log |(discr F : ℝ)| / finrank ℚ F)

end Arithmetic.V.SharpForm

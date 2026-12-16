module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Variety

@[expose] public section

namespace Arithmetic.CompleteVarieties
open NumberField Module TopologicalSpace

def NumberFieldClosedsCondition : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (D : Fin p → V.Divisor),
    K.IsHomogeneousEvalCondition → A.AtTopDimCondition → (∀ i, (D i).IsClosedPresheafCondition) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (logDiscr : Fin p → V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → A.IsWeilFunction submoduleSubfield_3 → (∀ i, (D i).IsWeilFunction (logDiscr i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      hXIdentity_3.height P + (∑ w : T, (logDiscr (j w) F P w - w.1.logNorm)) / finrank k F ≤ logDiscr_9 k F + ε * submoduleSubfield_3.height P + C

def NumberFieldClosedsCondition_4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K A : V.Divisor) (p : ℕ) (D : Fin p → V.Divisor),
    K.IsHomogeneousEvalCondition → A.AtTopDimCondition → (∀ i, (D i).IsClosedPresheafCondition) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (hXIdentity_3 submoduleSubfield_3 : V.LocalHeight) (logDiscr : Fin p → V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → A.IsWeilFunction submoduleSubfield_3 → (∀ i, (D i).IsWeilFunction (logDiscr i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
    ∀ (T : Finset (Place F)) (j : T → Fin p),
      hXIdentity_3.height P + (∑ w : T, (logDiscr (j w) F P w - w.1.logNorm)) / finrank k F ≤
        ε * submoduleSubfield_3.height P + C * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldClosedsCondition_3 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogeneousEvalCondition → D.IsClosedPresheafCondition → A.AtTopDimCondition → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (Place k)) (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
    hXIdentity_3.height P + logDiscr.placeFinrank P S ≤ logDiscr_9 k F + ε * submoduleSubfield_3.height P + C

def NumberFieldClosedsCondition_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogeneousEvalCondition → D.IsClosedPresheafCondition → A.AtTopDimCondition → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (S : Finset (Place k)) (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight),
    K.IsWeilFunction hXIdentity_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.Point F, P.pt ∉ Z →
    hXIdentity_3.height P + logDiscr.height P ≤ logDiscr.heightOneSpectrumLog P S + logDiscr_9 k F + ε * submoduleSubfield_3.height P + C

def NumberFieldClosedsCondition_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (K D A : V.Divisor),
    K.IsHomogeneousEvalCondition → D.IsClosedPresheafCondition → A.AtTopDimCondition → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (S : Finset (Place F))
    (hXIdentity_3 logDiscr submoduleSubfield_3 : V.LocalHeight), K.IsWeilFunction hXIdentity_3 → D.IsWeilFunction logDiscr → A.IsWeilFunction submoduleSubfield_3 →
  ∃ C : ℝ, ∀ P : V.Point F, P.pt ∉ Z →
    hXIdentity_3.height P + (∑ w ∈ S, logDiscr F P w) / finrank k F ≤ ε * submoduleSubfield_3.height P + C

end Arithmetic.CompleteVarieties

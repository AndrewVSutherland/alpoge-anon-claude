import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.GeneralPosition.GeneralPosition

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix MvPolynomial PureShimura.mvPolynomialInProof_2
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity ModelInProof)
open PureShimura.AutomorphicForms (Bd)

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def CutOutInWeightImpl (δ : ℕ) (V : Set A) : Prop :=
  ∃ T : Set (MvPolynomial κ ℂ), (∀ P ∈ T, P.IsHomogeneous δ) ∧ V = {x ∈ X | ∀ P ∈ T, eval (θ x) P = 0}
def FormsNcardCondition (c : ℕ) (V : Set A) : Prop :=
  ∀ S : Finset A, ↑S ⊆ V → (∀ p ∈ S, ∀ q ∈ S, IdealIndRenameBindData (θ p) (θ q) → p = q) → S.card ≤ c
end
def IdealMvPolynomialCondition_3 : Prop := ∀ (A A' B κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (Y : Set B) (j : A → A' → B)
  (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) (η : B → κ × κ' → ℂ) 𝒯 finiteSet, ModelInProof X θ 𝒯 → ModelInProof X' θ' finiteSet →
  (∀ z, ∃ x y, z = j x y) → (∀ x y, (j x y ∈ Y ↔ x ∈ X ∧ y ∈ X') ∧ ∀ p, η (j x y) p = θ x p.1 * θ' y p.2) →
  ∀ Z W, SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) Z → SiegelModularVarieties.F.Subvariety Y (isHomogeneousIdentity η) W → (∀ x y, j x y ∈ W → x ∈ Z) →
    ∃ (m c : ℕ) (W' : Set B), SiegelModularVarieties.F.ClosedImpl Y (isHomogeneousIdentity η) W' ∧ ¬ W ⊆ W' ∧ SiegelModularVarieties.F.dim Y (isHomogeneousIdentity η) W ≤ SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) Z + m ∧
      (∀ x y, j x y ∈ W \ W' → ∃ F, SiegelModularVarieties.F.Subvariety X' (isHomogeneousIdentity θ') F ∧ y ∈ F ∧ (∀ t ∈ F, j x t ∈ W) ∧
        m ≤ SiegelModularVarieties.F.dim X' (isHomogeneousIdentity θ') F) ∧ (m = 0 → ∀ x, FormsNcardCondition θ' c {y | j x y ∈ W \ W'})
def MvPolynomialEvalCondition_25 : Prop := SiegelModularVarieties.F.submoduleMatrix_9 → SiegelModularVarieties.F.ModelClosedConditionCondition_2 → SiegelModularVarieties.F.ModelClosedConditionCondition → IdealMvPolynomialCondition_3
def SubsemiringDepAlgebraMapCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ, ModelInProof X θ 𝒯 →
  SiegelModularVarieties.F.Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ → (∀ δ, ∃ c, ∀ V, CutOutInWeightImpl X θ δ V → FormsNcardCondition θ c {p ∈ V | ¬ SiegelModularVarieties.F.ClosedConditionDimCondition X θ sp V p}) →
    ∀ δ, ∃ c : ℕ, ∀ V, CutOutInWeightImpl X θ δ V → {W | SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W}.encard ≤ c
def SubmoduleMatrixSubgroupCondition_3 : Prop := SiegelModularVarieties.F.SubfieldCountableCondition → SiegelModularVarieties.F.SubfieldCountableCondition_2 → SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.subgroupInProof_7 → SiegelModularVarieties.F.BinaryPolynomialImpl → SiegelModularVarieties.F.subIff → SiegelModularVarieties.F.AlgebraicNumbersSubgroupCondition → SubsemiringDepAlgebraMapCondition
def SubringCharZeroCondition : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (subMembershipSubalgebra setInProof_3 : Set A → Prop), SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.UniformlyEncardCondition a Λ X 𝓕 𝓕' → SiegelModularVarieties.F.EmptyClosedUnionDimData X 𝓕 → (∀ S, subMembershipSubalgebra S → ∀ γ, subMembershipSubalgebra (a γ '' S)) →
  (∀ S', setInProof_3 S' ↔ ∃ S, subMembershipSubalgebra S ∧ S' = SiegelModularVarieties.F.inrBound a ⊤ S) → SiegelModularVarieties.F.ClosedConditionIsLeastCondition X 𝓕 subMembershipSubalgebra →
    (∀ V, SiegelModularVarieties.F.ClosedImpl X 𝓕' V → {W | SiegelModularVarieties.F.Optimal X 𝓕' setInProof_3 V W}.encard ≤ {W | SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V W}.encard) ∧
    ∀ c : ℕ, ∃ c' : ℕ, ∀ 𝒦 : Set (Set A), (∀ V ∈ 𝒦, SiegelModularVarieties.F.ClosedImpl X 𝓕 V ∧ (∀ γ, a γ '' V ∈ 𝒦) ∧ (∀ V' ∈ 𝒦, V ∩ V' ∈ 𝒦) ∧
      {W | SiegelModularVarieties.F.Optimal X 𝓕' setInProof_3 (SiegelModularVarieties.F.inrBound a ⊤ V) W}.encard ≤ c) → ∀ V ∈ 𝒦, {W | SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V W}.encard ≤ c'
def SubmoduleMatrixBaseCondition_2 : Prop := SiegelModularVarieties.F.submoduleMatrix → SubringCharZeroCondition
def PtsTailGtCondition : Prop := BaseCondition fun D M κ _ θ => ∀ Λ w, AddSubgroupEncardCondition D M Λ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι] (u : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ),
  (∀ i, u i ∈ D.castGtDet ∧ matrixInProof_18 D Λ w (u i)) → ∃ P : MvPolynomial ι (MvPolynomial κ ℂ), (∀ m, (P.coeff m).IsHomogeneous N) ∧
    ∀ a, ∀ y ∈ D.X, eval a (map (eval (θ y)) P) = 0 ↔ ∃ γ ∈ D.subMembership M, ∑ i, a i * u i (arithmeticAction γ y) = 0
def CompleteSpaceCondition : Prop := F.CanonicalHeightsImpl → CastGtContinuousOnCondition → PrimrecPrimrecRelCondition_2 → PtsTailGtCondition
def SubMembershipIsFormCondition : Prop := ∀ D : Dt, ∃ B : MatrixMvPolynomialCondition D.n ℝ → FrameMatrix D.L D.y₀, (∀ y ∈ D.X, IsFrame D.L D.y₀ y (B y)) ∧
  (∀ y F, IsFrame D.L D.y₀ y F → ∃ s : ℂ, s ≠ 0 ∧ ∀ Γ k f, IsForm D.L D.y₀ Γ k f → f F = s ^ k * f (B y)) ∧
  ∀ Γ ≤ D.subMembership 1, ∀ k, (∀ f, IsForm D.L D.y₀ Γ k f → D.OpensDifferentiableAtToMulData (f ∘ B) ∧ matrixInProof_18 D Γ k (f ∘ B) ∧ Bd D k (f ∘ B)) ∧
    ∀ u, D.OpensDifferentiableAtToMulData u → matrixInProof_18 D Γ k u → Bd D k u → ∃ f, IsForm D.L D.y₀ Γ k f ∧ ∀ y ∈ D.X, f (B y) = u y
def LamCondition_15 : Prop := F.CanonicalHeightsImpl → SubringAddSubgroupCondition → CastGtContinuousOnCondition → SubMembershipIsFormCondition
structure DerivationIsTranscendenceBasisDual (D : Dt) (Γ : Subgroup (memPts D.n)) (k : ℕ) {ι : Type} (u : MatrixMvPolynomialCondition D.n ℝ → ι → ℂ) : Prop where
  minpolyIdentity : ∀ i, (fun y => u y i) ∈ D.castGtDet ∧ matrixInProof_18 D Γ k fun y => u y i
  ne : ∀ y ∈ D.X, u y ≠ 0
  sep : ∀ x ∈ D.X, ∀ y ∈ D.X, IdealIndRenameBindData (u x) (u y) → y ∈ fixedFieldMemIcc Γ {x}
def AddSubgroupMatrixCondition_2 : Prop := AdelicGaloisAction.UniformBoundsCondition fun D D' E e => ∃ c : ℕ, ∀ (G : CoeffConstantZeroCondition E.n) (X : ℕ), AdelicGaloisAction.SubmoduleSpanCondition G X →
  (∀ b, AdelicGaloisAction.degreeOfEqMinpoly e 0 b ∈ G → AdelicGaloisAction.lamNeZero_2 D' b b = 0 → b = 0) → ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ c ∧ ∀ (a : MatrixMvPolynomialCondition D.n ℤ) (b : MatrixMvPolynomialCondition D'.n ℚ),
    AdelicGaloisAction.degreeOfEqMinpoly e (zeroLocusGt a) b ∈ G → (∀ z, AdelicGaloisAction.degreeOfEqMinpoly e 0 z ∈ G → AdelicGaloisAction.lamNeZero_2 D' b z = 0) → ∃ t, (N : ℚ) • b = zeroLocusGt t

end PureShimura.ProjectiveEmbedding

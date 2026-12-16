import P.MixedShimuraVarieties.CutOutByForms.ConstantFamily
import P.MixedShimuraVarieties.MixedSiegelBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero)
open MixedSiegelBounds (MvPolynomialUnivCondition)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open SiegelModularVarieties.F (isHomogeneousIdentity)

section
variable {g r j : ℕ} {B : SubmoduleFinAttributeCandData g} {B' : SubmoduleFinAttributeCandData (g * j)} (e : Fin j × Fin B.D.n ≃ Fin B'.D.n) (M : ℕ)
def fromBlocksIdentity (p : Fin j → B.P r) : B'.P (r * j) := (OptimalSubvarieties.matrixInProof_45.fromBlocksIdentity j fun i => (p i).1, PureShimuraBounds.U.fromBlocksIdentity e fun i => (p i).2)
def totalDegreeIffEval (W : Set (B'.P (r * j))) : Set (Fin j → B.P r) := {q | ∃ p, (∀ i, p i ∈ B.X r ∧ q i ∈ fixedFieldMemIcc M {p i}) ∧ fromBlocksIdentity e p ∈ W}
def SubmoduleSubmoduleRangeCondition (Z : Set (Fin j → B.P r)) : Prop := ∃ l p, IntegralIdentityLogCondition l (fromBlocksIdentity e p) ∧ submoduleSubmodule l (fromBlocksIdentity e p) ⊆ Set.range (fromBlocksIdentity e) ∧ Z = totalDegreeIffEval e M (submoduleSubmodule l (fromBlocksIdentity e p))
def castRingHomIdentity_6 (p : Fin j → B.P r) : Set (Fin j → B.P r) := totalDegreeIffEval e M (submoduleSubmodule (lieInProof_2 ⊥ (fromBlocksIdentity e p)) (fromBlocksIdentity e p))
end
def UniformBoundsCondition_2 (Q : ∀ (g r j : ℕ) (B : SubmoduleFinAttributeCandData g) (B' : SubmoduleFinAttributeCandData (g * j)), (Fin j × Fin B.D.n ≃ Fin B'.D.n) → Prop) : Prop :=
  ∀ g r j B B' e, PureShimuraBounds.U.submoduleInProof_12 e → Q g r j B B' e
structure matrixInProof_25 {g : ℕ} (B : SubmoduleFinAttributeCandData g) (r M : ℕ) {κ : Type} [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) : Prop where
  subMembership : 0 < M ∧ 3 ∣ M ∧ (∃ c 𝒯, OptimalSubvarieties.ValuationCondition g M c 𝒯) ∧ ∃ 𝒯, B.D.Base M θ 𝒯
  mod : ∃ 𝒯, SiegelModularVarieties.F.ModelInProof (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) 𝒯
  sep : ∀ x ∈ B.X r, ∀ z ∈ B.X r, SiegelModularVarieties.IdealIndRenameBindData (intermediateFieldIdentity (OptimalSubvarieties.co M) θ x) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) ↔ z ∈ fixedFieldMemIcc M {x}
  alg : ∀ (l : B.L r) x, SubSubmoduleCondition l x → SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧
    SiegelModularVarieties.F.dim (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (fixedFieldMemIcc M (submoduleSubmodule l x)) = minpolyIdentity l x
def BaseMatrixCondition : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => 3 ∣ M → ∀ r (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → matrixInProof_25 B r M θ
def SubringBaseCondition_2 : Prop := ∀ g M, MixedSiegelBounds.subringInProof 7 g M → ∀ r (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → matrixInProof_25 B r M θ
def IdealInjectiveCondition : Prop := UniformBoundsCondition_2 fun g r j B B' e => Function.Injective (fromBlocksIdentity (r := r) e) ∧ (∀ p, fromBlocksIdentity e p ∈ B'.X (r * j) ↔ ∀ i, p i ∈ B.X r) ∧
  (∃ k, ∀ z, IntegralIdentityLogCondition k z ↔ z ∈ B'.X (r * j) ∧ z ∈ Set.range (fromBlocksIdentity (r := r) e)) ∧
  (∀ l (p : Fin j → B.P r) i, SubSubmoduleCondition l (fromBlocksIdentity e p) → ∃ k, SubSubmoduleCondition k (p i) ∧ submoduleSubmodule k (p i) = {z | fromBlocksIdentity e (Function.update p i z) ∈ submoduleSubmodule l (fromBlocksIdentity e p)}) ∧
  ∀ (l : B.L r) x (p : Fin j → B.P r), SubSubmoduleCondition l x → (∀ i, p i ∈ submoduleSubmodule l x) →
    minpolyIdentity (lieInProof_2 ⊥ (fromBlocksIdentity e p)) (fromBlocksIdentity e p) ≤ (g + r) ^ 2 + B.E.n + ∑ i, minpolyIdentity (l ⊓ lieInProof_2 ⊥ (p i)) (p i)
def MatrixUnivCondition : Prop := UniformBoundsCondition_2 fun _ r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  matrixInProof_25 B r M θ → matrixInProof_25 B' (r * j) M' θ' → let X := Set.univ.pi fun _ : Fin j => B.X r
  let Θ := fun (p : Fin j → B.P r) (c : Fin j → _) => ∏ i, intermediateFieldIdentity (OptimalSubvarieties.co M) θ (p i) (c i)
  (∀ Z, SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) Z → SiegelModularVarieties.F.ClosedImpl (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M') θ')) (fixedFieldMemIcc M' (fromBlocksIdentity e '' Z))) ∧
  ∀ W ⊆ fixedFieldMemIcc M' (fromBlocksIdentity e '' X), SiegelModularVarieties.F.Subvariety (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M') θ')) W → SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity Θ) (totalDegreeIffEval e M W) ∧
    SiegelModularVarieties.F.dim X (isHomogeneousIdentity Θ) (totalDegreeIffEval e M W) = SiegelModularVarieties.F.dim (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M') θ')) W
def MatrixSubmoduleCondition_12 : Prop := UniformBoundsCondition_2 fun g r j B B' e => ∀ M M' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : _ → κ → ℂ) (θ' : _ → κ' → ℂ), M ∣ M' →
  matrixInProof_25 B r M θ → matrixInProof_25 B' (r * j) M' θ' → submoduleInProof_12 (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) (subMembershipSubalgebra M ⊥) (submoduleInProof_61 M ⊥) j ((g + r) ^ 2 + B.E.n) (SubmoduleSubmoduleRangeCondition e M) (castRingHomIdentity_6 e M) ∧
  ∀ Z W, SiegelModularVarieties.F.ClosedImpl (Set.univ.pi fun _ => B.X r) (isHomogeneousIdentity fun p (c : Fin j → _) => ∏ i, intermediateFieldIdentity (OptimalSubvarieties.co M) θ (p i) (c i)) Z →
    SiegelModularVarieties.F.Optimal (Set.univ.pi fun _ => B.X r) (isHomogeneousIdentity fun p (c : Fin j → _) => ∏ i, intermediateFieldIdentity (OptimalSubvarieties.co M) θ (p i) (c i)) (SubmoduleSubmoduleRangeCondition e M) Z W →
      ∃ W', SiegelModularVarieties.F.Optimal (B'.X _) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M') θ')) (subMembershipSubalgebra M' ⊥) (fixedFieldMemIcc M' (fromBlocksIdentity e '' Z)) W' ∧ W = totalDegreeIffEval e M W'
def MatrixMonotoneCondition_2 : Prop := BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → IdealInjectiveCondition → MatrixUnivCondition → MatrixSubmoduleCondition_12
def MatrixMonotoneCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ g r M (B : SubmoduleFinAttributeCandData g), matrixInProof_25 B r M ((S.C B.D).θ M) →
  ∃ c, Monotone c ∧ UnivSubmoduleCondition (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (subMembershipSubalgebra M ⊥) c
def HImageDisjointCondition_3 : Prop := BaseMatrixCondition → MatrixSubmoduleCondition_12 → hImageDisjoint → SubringContainsSpecialLinear_4 → ∀ S, BallCondition S → MatrixMonotoneCondition S

def ValuationSubringCondition_4 (Q : ∀ (n : ℕ) (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (g r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r) (_ : RankMatrixCondition D μ₀ r B 𝔲) (_M : ℕ) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (memPts n) → Prop) : Prop :=
  MvPolynomialSubringCondition_3 fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) Γ, matrixInProof_25 B r M θ → e.SubgroupSubMembershipCondition M Γ → Q n D μ₀ g r B 𝔲 e M _ (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) Γ
def ContainsSpecialLinearCardCondition_52 : Prop := ValuationSubringCondition_4 fun _ D μ₀ _ r B _ e M κ _ Θ Γ => ∀ b (c c' : ℕ → ℕ), ContainsSpecialLinearImpl b → Fintype.card κ ≤ b → Monotone c → Monotone c' →
  (∀ x, x ≤ c x) → ConstantFamilyImpl e Θ M Γ c → UnivSubmoduleCondition (B.X r) Θ (subMembershipSubalgebra M ⊥) c' → OptimalBound D μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def MonotoneConstantFamilyCondition : Prop := ValuationSubringCondition_4 fun _ _ _ _ _ _ _ e M _ _ Θ Γ => ∃ c, Monotone c ∧ ConstantFamilyImpl e Θ M Γ c
def LieSubmoduleCondition_4 : Prop := SubringBaseCondition → MinpolyIdentityFinrankCondition → AddSubgroupMatrixCondition → BaseMatrixCondition → ContainsSpecialLinearCardCondition_52 → OneCardCondition → MonotoneConstantFamilyCondition → ∀ S, MatrixMonotoneCondition S → SubgroupPtsCondition_2
def MatrixSubmoduleCompletionCondition_2 : Prop := SubringBaseCondition_2 → ContainsSpecialLinearCardCondition_52 → OneCardCondition → OptimalSubvarieties.matrixInProof_45.SubringAevalIdentityCondition → ∀ F, submoduleCompletion F → (∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 10 R) → ContainsSpecialLinearSubCondition_7 F → FactorialCardCarrierCondition F → SubringConstantFamilyCondition_2 F → SubgroupPtsCondition_3
end MixedShimuraBounds

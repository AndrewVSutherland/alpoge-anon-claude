import P.MixedShimuraVarieties.MixedSiegelBounds.SubMembershipSubgroupCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing
import P.MixedShimuraVarieties.MixedShimuraData.ConjOfAssociativeAlgebra

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (ContainsSpecialLinearImpl E MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def fromBlocksIdentity : (j : ℕ) → (Fin j → Pt (g + r)) → Pt (g * j + r * j)
  | 0, _ => 0
  | j + 1, p => boundedDegreeMembership (fromBlocksIdentity j (Fin.init p)) (p (Fin.last j))
def sd (T : Pt (g + r)) : ℕ := minpolyIdentity (subDep T) T
def FinModelModelPData (M : ℕ) (S : Set (Pt (g + r))) : Prop := ∃ 𝔥 T, IntegralIdentityLogCondition 𝔥 T ∧ detNeAlgebraMap g ⊥ ≤ 𝔥 ∧ S = fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)
abbrev submoduleInProof_32 (M : ℕ) (W : Set (Pt (g + r))) : Prop := F.Subvariety (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W
abbrev zilberPinkConjectureEqToL (M : ℕ) (W : Set (Pt (g + r))) : ℕ := F.dim (detEqUniv g r) (F.isHomogeneousIdentity (co M)) W
abbrev differentiableOnGtEval (M : ℕ) (W : Set (Pt (g + r))) : ℤ := F.defect (detEqUniv g r) (F.isHomogeneousIdentity (co M)) (FinModelModelPData M) W
abbrev NcardUnivCondition (M : ℕ) (V W : Set (Pt (g + r))) : Prop := F.Optimal (detEqUniv g r) (F.isHomogeneousIdentity (co M)) (FinModelModelPData M) V W
abbrev prodIdentity_3 (M : ℕ) (K : Subfield ℂ) (p : Pt (g + r)) : Set (Pt (g + r)) := F.detLog (detEqUniv g r) (co M) K p
structure matrixInProof_25 (g M : ℕ) : Prop where
  good : ValuationCondition g M (1 / N.polynomialIdentity g) (univFilter_2 g M)
  mvPolynomialEqAeval_2 : ∀ r (𝔥 : Lie (g + r)) T, IntegralIdentityLogCondition 𝔥 T → submoduleInProof_32 M (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) ∧ zilberPinkConjectureEqToL M (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T)) = minpolyIdentity 𝔥 T ∧
    F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 (co M) F.AlgebraicNumbersImpl) (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔥 T))
  gen : ∀ r (K : Subfield ℂ), IsAlgClosed K → ∀ p ∈ detEqUniv g r, submoduleInProof_32 M (prodIdentity_3 M K p) ∧ zilberPinkConjectureEqToL M (prodIdentity_3 M K p) = finrankLeMinpoly K (co M p) ∧
    ∀ W, p ∈ W → W ⊆ prodIdentity_3 M K p → differentiableOnGtEval M W = sd p - zilberPinkConjectureEqToL M W
def TwoNegCondition (g M : ℕ) : Prop := ∀ r (𝔨 : Lie (g + r)) T, SubSubmoduleCondition 𝔨 T → F.ClosedImpl (detEqUniv g r) (F.isHomogeneousIdentity (co M)) (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔨 T))
def SubmoduleValuationConditionCondition : Prop := SubringSubCondition_2 → InfinitePlaceSpecCondition 6 → InfinitePlaceLieCondition_2 7 → ∀ g M, subringInProof 7 g M → matrixInProof_25 g M ∧ TwoNegCondition g M
def CharZeroGeneralTypeCondition : Prop := ∀ g r j M, (∃ π : Fin j → elimAddCases (g * j) (r * j) M → elimAddCases g r M, ∀ p : Fin j → Pt (g + r), (∀ i, p i ∈ detEqUniv g r) →
    fromBlocksIdentity j p ∈ detEqUniv (g * j) (r * j) ∧ ∀ k, co M (fromBlocksIdentity j p) k = ∏ i, co M (p i) (π i k)) ∧
  ∀ M', 0 < M' → M ∣ M' → ∃ ι : elimAddCases g r M → elimAddCases g r M', ∀ T k, co M T k = co M' T (ι k)
def AddSubgroupCondition_8 : Prop := ∀ g₁ r₁ g r, ∀ s ∈ detEqUniv g₁ r₁, ∀ T ∈ detEqUniv g r, ∃ 𝔨, SubSubmoduleCondition 𝔨 T ∧
  submoduleSubmodule 𝔨 T = {T' | IntegralIdentityLogCondition (subDep (boundedDegreeMembership s T)) (boundedDegreeMembership s T')} ∧ sd (boundedDegreeMembership s T) = sd s + minpolyIdentity 𝔨 T
def LieFinrankCondition : Prop := ∀ g r j (𝔩 : Lie (g + r)) τ₀ (p : Fin j → Pt (g + r)), SubSubmoduleCondition 𝔩 τ₀ → (∀ i, p i ∈ submoduleSubmodule 𝔩 τ₀) →
  sd (fromBlocksIdentity j p) ≤ (g + r) ^ 2 + ∑ i, minpolyIdentity (𝔩 ⊓ subDep (p i)) (p i)
def MatrixAlgebraicNumbersCondition : Prop := (∀ g r M M', matrixInProof_25 g M → matrixInProof_25 g M' → M ∣ M' → ∀ T ∈ detEqUniv g r, IsAlgebraicDetIdentityCondition F.AlgebraicNumbersImpl (co M T) (co M' T)) ∧
  ∀ g₁ r₁ g r M (K : Subfield ℂ), matrixInProof_25 g₁ M → matrixInProof_25 g M → ∀ s ∈ detEqUniv g₁ r₁, ∀ T ∈ detEqUniv g r,
    finrankLeMinpoly K (co M s) + finrankLeMinpoly (detIdentity_2 K (co M s)) (co M T) ≤ finrankLeMinpoly K (co M (boundedDegreeMembership s T))
def SubringSubCondition_3 : Prop := ∀ g r j M M' (V : Set (Pt (g + r))) (K : Subfield ℂ) (c₀ : elimAddCases g r M) (I : Fin (zilberPinkConjectureEqToL M V) → elimAddCases g r M) k
  (p : Fin j → Pt (g + r)), matrixInProof_25 g M → TwoNegCondition g M → matrixInProof_25 g M' → (∀ i ≤ j, matrixInProof_25 (g * i) M') → M ∣ M' → submoduleInProof_32 M V → Countable K →
  IsAlgClosed K → F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 (co M) K) V →
  (∀ 𝔩 τ, SubSubmoduleCondition 𝔩 τ → V ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔩 τ) → k ≤ minpolyIdentity 𝔩 τ) → (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) →
  AlgebraicIndependent K (fun x : Fin j × Fin (zilberPinkConjectureEqToL M V) => F.totalDegreeEqAeval (co M) c₀ (p x.1) (I x.2)) → j * k ≤ sd (fromBlocksIdentity j p)

def submoduleInProof_39 {σ : Type} (Z : ℕ) (f : MvPolynomial σ ℤ) : Prop := f.totalDegree ≤ Z ∧ ∀ m, |f.coeff m| ≤ 2 ^ Z
def subringDepGt (g r M w Z : ℕ) : Set (Pt (g + r)) := {T ∈ detEqUniv g r | ∀ c : Fin (w + 2) → elimAddCases g r M,
  ∃ f : MvPolynomial (Fin (w + 2)) ℤ, f ≠ 0 ∧ submoduleInProof_39 Z f ∧ (∃ k, f.IsHomogeneous k) ∧ aeval (co M T ∘ c) f = 0}
def NcardUnivCondition_2 (M ω : ℕ) (V : Set (Pt (g + r))) : Prop :=
  {W | NcardUnivCondition M V W}.Finite ∧ {W | NcardUnivCondition M V W}.ncard ≤ ω ∧ ∀ W, NcardUnivCondition M V W → MvPolynomialUnivCondition (co M) (zilberPinkConjectureEqToL M W) ω W
def IdealMvPolynomialCondition : Prop := SubringConditionCondition → ∀ g M, subringInProof 9 g M → matrixInProof_25 g M → ∀ r w R, repEqTop g r M R → w ≤ R →
  F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 (co M) F.AlgebraicNumbersImpl) (subringDepGt g r M w R) ∧ NcardUnivCondition_2 M (E (700 * ((g + r) ^ 2 + 3)) R) (subringDepGt g r M w R)
def InlInrCondition_4 (g r M R : ℕ) : Prop := ∀ c₀ : elimAddCases g r M, ∃ 𝓔 : Finset (MvPolynomial (Option (elimAddCases g r M)) ℤ),
  (∀ f ∈ 𝓔, IntegralClosureBounds.submoduleInProof_10 f R (2 ^ R) ∧ ∀ T ∈ detEqUniv g r, co M T c₀ ≠ 0 →
    aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (F.totalDegreeEqAeval (co M) c₀ T)) f = 0) ∧
  ∀ x : elimAddCases g r M → ℂ, (∀ f ∈ 𝓔, aeval (fun o : Option (elimAddCases g r M) => o.elim (ThetaGaloisOrbits.mvPolynomialInProof_7 M) x) f = 0) → subalgebraMvPolynomial (univFilter_2 g M) x →
    ∃ T ∈ detEqUniv g r, co M T c₀ ≠ 0 ∧ F.totalDegreeEqAeval (co M) c₀ T = x
def MvPolynomialUnivCondition_2 (M D : ℕ) (V : Set (Pt (g + r))) : Prop := ∃ Θ : MvPolynomial (elimAddCases g r M) ℂ, SubfieldWittVectorCondition Set.univ D Θ ∧
  (∃ T ∈ V, eval (co M T) Θ ≠ 0) ∧ ∀ W, submoduleInProof_32 M W → W ⊆ V → differentiableOnGtEval M W < differentiableOnGtEval M V → ∀ T ∈ W, eval (co M T) Θ = 0
def evalGtIdentity (n e : ℕ) : ℕ := n * (e + 1) ^ (n + 1)
def hImageDisjoint : Prop := ∀ g r j M M' e R ω (V : Set (Pt (g + r))), matrixInProof_25 g M → TwoNegCondition g M → matrixInProof_25 g M' → (∀ i ≤ j, matrixInProof_25 (g * i) M') → M ∣ M' →
  ContainsSpecialLinearImpl R → evalGtIdentity (Fintype.card (elimAddCases g r M)) e + (g + r) ^ 2 < j → j ≤ R → e ≤ R → M' ≤ R → Fintype.card (elimAddCases g r M) ≤ R →
  Fintype.card (elimAddCases g r M') ≤ R → Fintype.card (elimAddCases (g * j) (r * j) M') ≤ R → InlInrCondition_4 g r M' R → R ≤ ω → submoduleInProof_32 M V →
  MvPolynomialUnivCondition (co M) (zilberPinkConjectureEqToL M V) e V → (∀ w ≤ E 1 R, F.ClosedImpl (detEqUniv (g * j) (r * j)) (F.mvPolynomialIsHomogeneous_3 (co M') F.AlgebraicNumbersImpl)
    (subringDepGt (g * j) (r * j) M' w (E 3 R)) ∧ NcardUnivCondition_2 M' ω (subringDepGt (g * j) (r * j) M' w (E 3 R))) → MvPolynomialUnivCondition_2 M (E 6 ω) V
def SubringContainsSpecialLinear_4 : Prop := ∀ g r M b (f : ℕ → ℕ), matrixInProof_25 g M → ContainsSpecialLinearImpl b → Fintype.card (elimAddCases g r M) ≤ b →
  MvPolynomialUnivCondition (co M) (zilberPinkConjectureEqToL M (detEqUniv g r)) b (detEqUniv g r) → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (Pt (g + r))), submoduleInProof_32 M V → MvPolynomialUnivCondition (co M) (zilberPinkConjectureEqToL M V) e V → MvPolynomialUnivCondition_2 M (f e) V) →
  ∀ δ V, MvPolynomialEvalCondition_5 (detEqUniv g r) (co M) Set.univ δ V → NcardUnivCondition_2 M ((fun e => E 1 (f (E 1 e)))^[b + 2] (δ + E 1 b)) V
def SubringAevalIdentityCondition : Prop := ∀ g M, subringInProof 9 g M → ∀ r δ V, MvPolynomialEvalCondition_5 (detEqUniv g r) (co M) Set.univ δ V →
  ∃ ω, ω * ω ≤ ack 8 (δ + M + r) ∧ NcardUnivCondition_2 M ω V
def SubringMatrixCondition_12 : Prop := (∀ g M, subringInProof 7 g M → matrixInProof_25 g M ∧ TwoNegCondition g M) → SubringMvPolynomialCondition_2 → SubringConditionNcardCondition → SubringConditionCondition → IdealMvPolynomialCondition → hImageDisjoint → SubringContainsSpecialLinear_4 → SubringAevalIdentityCondition
def PolynomialMonotoneCondition : Prop := ValuationConditionDifferentiableOn → SubringSubCondition_2 → InfinitePlaceSpecCondition 6 → InfinitePlaceSubCondition 6 → SubringAevalIdentityCondition → SubMembershipSubgroupCondition_3 ∧ SubMembershipSubgroupCondition_5
end OptimalSubvarieties.matrixInProof_45

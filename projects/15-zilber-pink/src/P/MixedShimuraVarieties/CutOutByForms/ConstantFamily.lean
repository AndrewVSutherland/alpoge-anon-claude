import P.MixedShimuraVarieties.CutOutByForms.CutOutInWeight
import P.MixedShimuraVarieties.JacobiForms.SubLieCondition
import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjoint
import P.MixedShimuraVarieties.MixedSiegelBounds.SubringConditionCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData MvPolynomial
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion SubmoduleCompletionPairIdentityData casesZero mvPolynomialPolynomial IsAlgebraicSubringCondition MvPolynomialMatrixCondition ElimCardValuationSubringCondition mvPowerSeries_3 subalgebraInProof_3 SubfieldExplicitInequalities mvPowerSeries)
open MixedSiegelBounds (NumberFieldFinrankCondition_4 MatrixAttributeFromColsData ZModTailDistSigData MvPolynomialUnivCondition MvPolynomialIsAlgebraicCondition MvPolynomialNcardCondition)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity ClosedConditionDimCondition ClosedConditionDimCondition_2)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition)

section
variable (S : FinModelModelPData)
def addSubgroupLam (b : ℕ) : Prop := Fintype.card S.κ ≤ b ∧ IsAlgebraicSubringCondition b S.ζ ∧ (∀ T ∈ S.𝒯, T.card ≤ b) ∧ ElimCardValuationSubringCondition b fun x : S.κ → ℂ => ∃ p ∈ S.X, IdealIndRenameBindData (S.θ p) x
def recInl {S S' : FinModelModelPData} (R : S.ValuationSubmonoidCondition S') (b : ℕ) : Prop :=
  ElimCardValuationSubringCondition b fun z : (S.κ → ℂ) × (S'.κ → ℂ) => ∃ p p', R.R p p' ∧ IdealIndRenameBindData (S.θ p) z.1 ∧ IdealIndRenameBindData (S'.θ p') z.2
def UniformBoundsCondition (R : ℕ) (Q : ∀ μ, (Fin μ → ℂ) → ℕ → ℝ → S.A → Prop) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ), MatrixAttributeFromColsData R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ ZModTailDistSigData S.X S.θ 𝒢 a, NumberFieldFinrankCondition_4 a d H → NumberFieldFinrankCondition_4 (Sum.elim a (rtImpl (S.θ p))) d t → ¬ ClosedConditionDimCondition S.X S.θ S.sp (ZModTailDistSigData S.X S.θ 𝒢 a) p → Q μ a d H p
def ElimCondition_7 (R c : ℕ) : Prop := UniformBoundsCondition S R fun _ a d H p => NumberFieldFinrankCondition_4 (Sum.elim a (rtImpl (S.θ p))) d ((d + H + 2) ^ c)
def SubringCharZeroCondition_4 (R c : ℕ) : Prop := UniformBoundsCondition S R fun _ a d H p => NumberFieldFinrankCondition_4 (Sum.elim a (rtImpl (S.θ p))) d ((d + H + 2) ^ c) ∨
  ∃ (σ : ℂ ≃+* ℂ) (p' : S.A), (∀ i, σ (a i) = a i) ∧ ClosedConditionDimCondition_2 S.X S.θ σ p p' ∧ S.Id c p'
def SubringConditionAevalIdentity_2 (c : ℕ) : Prop := ∀ p ∈ S.X, ∀ d (t : ℝ), NumberFieldFinrankCondition_4 (rtImpl (S.θ p)) d t → ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ c ∧ S.EncArrTopEncData (S.sp p) N
def NumberFieldSubmoduleCondition (R c : ℕ) : Prop := ∀ e V, 0 < e → e ≤ R → MvPolynomialEvalCondition_5 S.X S.θ Set.univ R V → ∀ (k N : ℕ) (T : Finset S.A), 1 ≤ N →
  (∀ p ∈ T, p ∈ V ∧ S.sd p = k ∧ ∃ N' ≤ N, S.EncArrTopEncData (S.sp p) N') → (∀ p ∈ T, ∀ q ∈ T, IdealIndRenameBindData (S.θ p) (S.θ q) → p = q) →
  c * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ClosedConditionDimCondition S.X S.θ S.sp V p
def BinaryPolynomialIsAlgClosedCondition (c : ℕ) : Prop := S.EncArrTopEncData S.X c ∧ ∀ N, {Z | S.subMembershipSubalgebra Z ∧ S.EncArrTopEncData Z N}.ncard ≤ (N + 2) ^ c ∧
  ∀ Z, S.subMembershipSubalgebra Z → S.EncArrTopEncData Z N → MvPolynomialUnivCondition S.θ (S.zilberPinkConjectureEqToL Z) ((N + 2) ^ c) Z
def SubalgebraRecInlCondition (F : ℕ → ℕ) (R : ℕ) : Prop := ∃ (J : Type) (S' : J → FinModelModelPData) (subalgebraInProof_9 : ∀ j, S.ValuationSubmonoidCondition (S' j)) (G : ∀ j, S.A → (S' j).A → Prop) (n z : J → ℕ),
  (∀ p ∈ S.X, ∃ j p', z j ≤ R ∧ G j p p') ∧ ∀ j, n j ≤ R ∧ addSubgroupLam (S' j) (z j) ∧ recInl (subalgebraInProof_9 j) (z j) ∧ (∀ R' ≥ z j, SubringCharZeroCondition_4 (S' j) R' (F R')) ∧
    (∀ p p', G j p p' → (subalgebraInProof_9 j).R p p' ∧ (S' j).sd p' + (subalgebraInProof_9 j).lam ≤ S.sd p) ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraicSubringCondition (z j) x → σ x = x) → ∀ p p' p₁ p₁', G j p p' → ClosedConditionDimCondition_2 S.X S.θ σ p p₁ → ClosedConditionDimCondition_2 (S' j).X (S' j).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c ≥ z j, ∀ p p', G j p p' → (S' j).Id c p' → ∃ j' p'', n j < n j' ∧ z j' ≤ F c ∧ G j' p p''
end
def SubmoduleCondition_6 : Prop := ∀ F S R, submoduleCompletion F → ContainsSpecialLinearImpl R → addSubgroupLam S R → SubalgebraRecInlCondition S F R → ElimCondition_7 S R (mvPolynomialPolynomial (casesZero F) R)
def SubringConditionAevalIdentity : Prop := ∀ F S R c, submoduleCompletion F → ContainsSpecialLinearImpl R → R ≤ c → addSubgroupLam S R → ElimCondition_7 S R c → SubringConditionAevalIdentity_2 S c → (∀ R' ≥ R, NumberFieldSubmoduleCondition S R' (F R')) →
  MvPolynomialIsAlgebraicCondition S.X S.θ S.sp S.EncArrTopEncData R (casesZero F c)

section
variable {P κ : Type} [Fintype κ] (X : Set P) (θ : P → κ → ℂ) (subMembershipSubalgebra : Set P → Prop)
def NcardUnivCondition_2 (ω : ℕ) (V : Set P) : Prop := {W | SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W}.Finite ∧ {W | SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W}.ncard ≤ ω ∧
  ∀ W, SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W → MvPolynomialUnivCondition θ (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) W) ω W
def ClosedConditionDimCondition_3 (f : ℕ → ℕ) : Prop := ∀ d V, SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) V → MvPolynomialUnivCondition θ (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) V) d V → ∃ Θ : MvPolynomial κ ℂ,
  SubfieldWittVectorCondition Set.univ (f d) Θ ∧ (∃ p ∈ V, eval (θ p) Θ ≠ 0) ∧ ∀ W, SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) W → W ⊆ V →
    SiegelModularVarieties.F.defect X (isHomogeneousIdentity θ) subMembershipSubalgebra W < SiegelModularVarieties.F.defect X (isHomogeneousIdentity θ) subMembershipSubalgebra V → ∀ p ∈ W, eval (θ p) Θ = 0
def UnivSubmoduleCondition (c : ℕ → ℕ) : Prop := ∀ δ V, MvPolynomialEvalCondition_5 X θ Set.univ δ V → NcardUnivCondition_2 X θ subMembershipSubalgebra (c δ) V
structure submoduleInProof_12 (submoduleInProof_61 : Set P → Prop) (j s : ℕ) (setInProof_3 : Set (Fin j → P) → Prop) (hEqInProof_40 : (Fin j → P) → Set (Fin j → P)) : Prop where
  sub : ∀ Z, setInProof_3 Z → SiegelModularVarieties.F.Subvariety (Set.univ.pi fun _ => X) (isHomogeneousIdentity fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) Z
  logLeFinrank : {Z | setInProof_3 Z}.Countable ∧ ∀ p ∈ Set.univ.pi fun _ => X, IsLeast {Z | setInProof_3 Z ∧ p ∈ Z} (hEqInProof_40 p)
  up : ∀ Y (Z : Fin j → Set P) (p : Fin j → P), submoduleInProof_61 Y → (∀ i, subMembershipSubalgebra (Z i) ∧ p i ∈ Y ∩ Z i) → ∀ T, IsLeast {T | subMembershipSubalgebra T ∧ Y ⊆ T} T →
    (∀ i, Z i ⊆ T) → ∃ p' : Fin j → P, (∀ i, p' i ∈ X ∧ IdealIndRenameBindData (θ (p i)) (θ (p' i))) ∧ (SiegelModularVarieties.F.dim (Set.univ.pi fun _ => X)
      (isHomogeneousIdentity fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (hEqInProof_40 p') : ℤ) ≤ s + ∑ i, ((SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) (Z i) : ℤ) +
        SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) Y - SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) T)
  low : ∀ V Y (p : Fin j → P), SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) V → IsLeast {Y | submoduleInProof_61 Y ∧ V ⊆ Y} Y → (∀ i, p i ∈ V) →
    (Set.univ.pi fun _ => V) ⊆ hEqInProof_40 p → j * SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) Y ≤ SiegelModularVarieties.F.dim (Set.univ.pi fun _ => X)
      (isHomogeneousIdentity fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (hEqInProof_40 p)
end
def SubringContainsSpecialLinear_4 : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 subMembershipSubalgebra b f, SiegelModularVarieties.F.ModelInProof X θ 𝒯 → SiegelModularVarieties.F.ClosedConditionIsLeastCondition X (isHomogeneousIdentity θ) subMembershipSubalgebra → ContainsSpecialLinearImpl b →
  Fintype.card κ ≤ b → MvPolynomialUnivCondition θ (SiegelModularVarieties.F.dim X (isHomogeneousIdentity θ) X) b X → Monotone f → (∀ x, A 1 x ≤ f x) → ClosedConditionDimCondition_3 X θ subMembershipSubalgebra f →
    UnivSubmoduleCondition X θ subMembershipSubalgebra fun δ => f^[3 * b + 9] (δ + b)
def hImageDisjoint : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 subMembershipSubalgebra submoduleInProof_61 b (c : ℕ → ℕ), SiegelModularVarieties.F.ModelInProof X θ 𝒯 → SiegelModularVarieties.F.ClosedConditionIsLeastCondition X (isHomogeneousIdentity θ) subMembershipSubalgebra →
  SiegelModularVarieties.F.ClosedConditionIsLeastCondition X (isHomogeneousIdentity θ) submoduleInProof_61 → (∀ Z, subMembershipSubalgebra Z → submoduleInProof_61 Z) → ContainsSpecialLinearImpl b → Fintype.card κ ≤ b → Monotone c → (∀ R j, j ≤ R → ∃ setInProof_3 hEqInProof_40, submoduleInProof_12 X θ subMembershipSubalgebra submoduleInProof_61 j b setInProof_3 hEqInProof_40 ∧
    ∀ 𝒢 : Set (MvPolynomial (Fin 0 ⊕ (Fin j → κ)) ℤ), MatrixAttributeFromColsData R 𝒢 → NcardUnivCondition_2 (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) setInProof_3 (c R)
      (ZModTailDistSigData (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) 𝒢 0)) → ClosedConditionDimCondition_3 X θ subMembershipSubalgebra fun d => A 3 (c (A 3 (d + b)) + d + b)

variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def genSubgroupEquiv {g : ℕ} (B : SubmoduleFinAttributeCandData g) (R : ℕ) : Prop := mvPowerSeries_3 B.D R ∧ mvPowerSeries_3 B.DsImpl R ∧ mvPowerSeries_3 B.E R ∧ ∀ i, subalgebraInProof_3 R (B.ρ (Pi.single i 1))
def repEqTop {g M : ℕ} (a : toLexInProof g M) (R : ℕ) : Prop := MixedSiegelBounds.MatrixPosCardBitsData a.𝒟 R ∧ genSubgroupEquiv a.B R
def subringInProof_3 (k : ℕ) (Q : ∀ g M (a : toLexInProof g M), AddSubgroupDiffDifferentiableData S a → ℕ → Prop) : Prop := ∀ g M, MixedSiegelBounds.subringInProof k g M → ∀ a f R, repEqTop a R → Q g M a f R
def ForAllDataIdealCondition : Prop := ∀ g M, MixedSiegelBounds.subringInProof 9 g M → ∀ a : toLexInProof g M, ∃ f : AddSubgroupDiffDifferentiableData S a, ∀ R, repEqTop a R → addSubgroupLam f.aevalIdentity_2 (F R)
def SubringMvPolynomialCondition_6 : Prop := ∀ g (D : Dt) R, g ≤ R → mvPowerSeries_3 D R → ∃ B : SubmoduleFinAttributeCandData g, B.D = D ∧ genSubgroupEquiv B (F R)
def BinaryPolynomialTopCondition_2 : Prop := subringInProof_3 S 6 fun g M a _ R => ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → a.B.L a.r)
  (f : β → MvPolynomial (OptimalSubvarieties.elimAddCases g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, SubfieldWittVectorCondition Set.univ R (f k)) →
  (∀ p ∈ T, MixedSiegelBounds.MorGtSubringCondition p.1 ∧ mvPowerSeries a.B.D R p.2 ∧ IntegralIdentityLogCondition (l p) p ∧ TotalDegreeCondition (l p) N ∧ ∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ β' : ℂ → a.B.P a.r, MetricBallCondition β' ∧ β' 0 = p ∧ p ∈ submoduleSubmodule (l p') p' ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) (β' t)) (f k) = 0) ∧
    ∀ k, SubSubmoduleCondition k p → (∀ t ∈ Metric.ball (0 : ℂ) 1, β' t ∈ submoduleSubmodule k p) → SiegelModularVarieties.MvPolynomialMetricCondition (1 + minpolyIdentity (k ⊓ l p') p) fun t => contDiffAtEqFderiv (β' t)
def SubringConditionUnivCondition : Prop := subringInProof_3 S 7 fun _ _ a f R => NumberFieldSubmoduleCondition f.aevalIdentity_2 R (F R) ∧ ∀ e V, 0 < e → e ≤ R → MvPolynomialEvalCondition_5 f.aevalIdentity_2.X f.aevalIdentity_2.θ Set.univ R V → ∀ s ∈ a.B.X a.r,
  ∀ (k : ℕ) (N : ℝ) (T : Finset (a.B.P a.r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ f.aevalIdentity_2.sd p = k ∧ OptimalSubvarieties.ThetaGaloisOrbits.LieTCondition a.𝔲 N s.1 p.1 ∧ mulIdentity a.B.E N (a.B.filterInProof_4 p) (a.B.filterInProof_4 s)) →
    (∀ p ∈ T, ∀ q ∈ T, IdealIndRenameBindData (a.θ S p) (a.θ S q) → p = q) → F R * N ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ClosedConditionDimCondition f.aevalIdentity_2.X f.aevalIdentity_2.θ f.aevalIdentity_2.sp V p
def BinaryPolynomialIsAlgClosedCondition_2 : Prop := subringInProof_3 S 7 fun _ _ _ f R => BinaryPolynomialIsAlgClosedCondition f.aevalIdentity_2 (F R)
def SubringSubmoduleSubmoduleCondition : Prop := subringInProof_3 S 8 fun g M a _ R => ∀ (l : a.B.L a.r) x, IntegralIdentityLogCondition l x → TotalDegreeCondition l R →
  ElimCardValuationSubringCondition (F R) fun z : OptimalSubvarieties.elimAddCases g a.r M × Fin ((S.C a.B.D).r M) → ℂ => ∃ p ∈ fixedFieldMemIcc M (submoduleSubmodule l x), IdealIndRenameBindData (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C a.B.D).θ M) p) z
def SubsemiringDepSubmoduleCondition : Prop := subringInProof_3 S 8 fun _ _ a f R => ElimCardValuationSubringCondition (F R) fun z : (f.aevalIdentity_2.κ → ℂ) × (Fin ((S.C a.B.E).r 3) → ℂ) => ∃ p ∈ a.B.X a.r, IdealIndRenameBindData (a.θ S p) z.1 ∧
  IdealIndRenameBindData ((S.C a.B.E).θ 3 (a.B.filterInProof_4 p)) z.2
def SubringSubCondition_5 : Prop := ∀ D R, mvPowerSeries_3 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : snocLast) [NumberField k] ξ, SubalgebraNumberFieldCondition_2 (S.C D) y k ξ → (S.C D).subalgebraInProof k y' →
  H.MatrixDerivationCondition D y (A ^ F R) ∨ submoduleInProof_3 k (fun O => H.notInPrime (S.C D) y O ∨
    (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y')) O ∧ y' ∉ PureShimura.fixedFieldMemIcc (D.subMembership 3) {y})) (ht ξ / A + A ^ F R)
def SubmoduleCompletionExplicitCondition : Prop := ∀ D R, mvPowerSeries_3 D R → ∀ y (k : snocLast) [NumberField k] ξ (t : ℝ), SubalgebraNumberFieldCondition_2 (S.C D) y k ξ →
  submoduleInProof_3 k (H.notInPrime (S.C D) y) t → ht ξ ≤ F R * (logDiscr_2 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def NumberFieldSubalgebraCondition_8 : Prop := ∀ D R, mvPowerSeries_3 D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : snocLast) [NumberField k₀] [NumberField k],
  (S.C D).subalgebraInProof k₀ y → k₀ ≤ k → (S.C D).subalgebraInProof k y' → mulIdentity D (A ^ F R) y y' ∨
    submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y'))) (logDiscr_2 k₀ / A + (A + Module.finrank ℚ k) ^ F R)
def SubIffHscalarCondition : Prop := ∀ F S, SubmoduleCompletionPairIdentityData F → PureShimuraBounds.ExplicitInequalitiesImpl F S → SubringSubCondition_5 F S → SubmoduleCompletionExplicitCondition F S → PureShimuraBounds.AffineHeightInlIdentityCondition (casesZero F) S
def SubringConditionMvPolynomial : Prop := subringInProof_3 S 8 fun _ _ _ f R => SubringCharZeroCondition_4 f.aevalIdentity_2 R (F R)
def ContainsSpecialLinearCondition_3 : Prop := subringInProof_3 S 8 fun _ _ _ f R => SubringConditionAevalIdentity_2 f.aevalIdentity_2 (F R)
def SubringAevalIdentityCondition_2 : Prop := subringInProof_3 S 9 fun _ _ _ f R => SubalgebraRecInlCondition f.aevalIdentity_2 F (F R)
def SubringConditionCondition : Prop := subringInProof_3 S 9 fun _ _ _ f R => MvPolynomialNcardCondition f.aevalIdentity_2.X f.aevalIdentity_2.θ f.aevalIdentity_2.subMembershipSubalgebra f.aevalIdentity_2.EncArrTopEncData R (F R)
def SubringAevalIdentityCondition : Prop := subringInProof_3 S 9 fun _ _ a f R => a.𝔲 = ⊥ → UnivSubmoduleCondition f.aevalIdentity_2.X f.aevalIdentity_2.θ f.aevalIdentity_2.subMembershipSubalgebra fun δ => F (δ + R)
def MonotoneCondition_9 : Prop := SubringModelCondition S fun _ r M 𝔲 B _ _ θ => 𝔲 = ⊥ → ∃ c, Monotone c ∧ UnivSubmoduleCondition (B.X r) θ (subMembershipSubalgebra M 𝔲) c

section
variable {n g r : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
def AevalIffMatrixCondition (R : ℕ) : Prop := MatrixDerivationCondition D R ∧ g + r ≤ R ∧ genSubgroupEquiv B R ∧ subalgebraInProof_3 R e.α ∧ (∀ i, subalgebraInProof_3 R (e.ρ (Pi.single i 1))) ∧ OptimalSubvarieties.SubmoduleSpanCondition 𝔲 R
def ConstantFamilyImpl {κ : Type} (θ : B.P r → κ → ℂ) (M : ℕ) (Γ : Subgroup (memPts n)) (c : ℕ → ℕ) : Prop := ∀ δ,
  (∀ V, CutOutInWeight D.numberFieldEqOne μ₀ Γ δ V → MvPolynomialEvalCondition_5 (B.X r) θ Set.univ (c δ) (fixedFieldMemIcc M (e.σ '' V))) ∧
  ∀ Z, MvPolynomialEvalCondition_5 (B.X r) θ Set.univ δ Z → CutOutInWeight D.numberFieldEqOne μ₀ Γ (c δ) {μ ∈ hermitianDomain D μ₀ | e.σ μ ∈ Z}
end
def SubmoduleCardCondition_8 : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ R, ContainsSpecialLinearImpl R → MatrixDerivationCondition D R → ∃ (g r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r) (e : RankMatrixCondition D μ₀ r B 𝔲), AevalIffMatrixCondition e (F R)
def FactorialCardCarrierCondition : Prop := MvPolynomialSubringCondition_3 fun _ D μ₀ _ _ _ _ e => ∀ R, AevalIffMatrixCondition e R → ∀ M, 0 < M → (F R).factorial ∣ M → ∃ Γ, e.SubgroupSubMembershipCondition M Γ ∧ Index D μ₀ Γ (F (R + M))
def SubringConstantFamilyCondition : Prop := MvPolynomialSubringCondition_3 fun _ _ _ g _ B _ e => ∀ R M Γ, AevalIffMatrixCondition e R → MixedSiegelBounds.subringInProof 9 g M → M ≤ R → e.SubgroupSubMembershipCondition M Γ →
  ConstantFamilyImpl e (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)) M Γ fun δ => F (δ + R)
def MonotoneConstantFamilyCondition_2 : Prop := MvPolynomialSubringCondition_3 fun _ _ _ _ _ B _ e => SiegelModularVarieties.PrimesPminLogPminData fun M => 3 ∣ M → ∀ Γ, e.SubgroupSubMembershipCondition M Γ → ∃ c, Monotone c ∧
  ConstantFamilyImpl e (intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M)) M Γ c
def IsAlgClosedIntermediateField : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Γ C, MixedShimura.DimCondition D μ₀ Γ → OptimalBound D.numberFieldEqOne μ₀ Γ C → OptimalBound D μ₀ Γ C
def OneCardCondition : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ Λ Γ R (C : ℕ → ℕ), ContainsSpecialLinearImpl R → MatrixDerivationCondition D R → Index D μ₀ Λ R → Index D μ₀ Γ R → Monotone C →
  OptimalBound D μ₀ Λ C → OptimalBound D μ₀ Γ fun δ => A 1 (C (A 1 (δ + R)) + R)
def HImageDisjointAckConditionCondition : Prop := IsAlgClosedIntermediateField → OneCardCondition → ∀ F S, SubmoduleCompletionPairIdentityData F → (∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 21 R) → ForAllDataIdealCondition F S → SubmoduleCardCondition_8 F → FactorialCardCarrierCondition F → SubringConstantFamilyCondition F S → SubringAevalIdentityCondition F S → EffectiveBound
def ContainsSpecialLinearSubCondition_7 : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ R, ContainsSpecialLinearImpl R → MatrixDerivationCondition D R →
  (∀ x ∈ grImpl D.L D.w ℚ 0, (∀ v ∈ grImpl D.L D.w ℚ 1 ∪ grImpl D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
    ∃ (g r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r) (e : RankMatrixCondition D μ₀ r B 𝔲), B.D.n = 0 ∧ AevalIffMatrixCondition e (F R)
def SubringConstantFamilyCondition_2 : Prop := MvPolynomialSubringCondition_3 fun _ _ _ g _ B _ e => B.D.n = 0 → ∀ R M Γ, AevalIffMatrixCondition e R → MixedSiegelBounds.subringInProof 9 g M → M ≤ R → e.SubgroupSubMembershipCondition M Γ →
  ConstantFamilyImpl e (fun x => OptimalSubvarieties.co M x.1) M Γ fun δ => F (δ + R)
def SubmoduleCompletionContainsSpecial_3 : Prop := IsAlgClosedIntermediateField → OneCardCondition → ∀ F, submoduleCompletion F → (∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 10 R) → ContainsSpecialLinearSubCondition_7 F → FactorialCardCarrierCondition F → SubringConstantFamilyCondition_2 F → SubgroupPtsCondition_3
def ModelSpecCondition_4 : Prop := IsAlgClosedIntermediateField → OneCardCondition → ∀ S, MonotoneConstantFamilyCondition_2 S → MonotoneCondition_9 S → SubgroupPtsCondition_2
end MixedShimuraBounds

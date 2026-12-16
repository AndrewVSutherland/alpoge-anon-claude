import P.SpecialClosureComplexity.HilbertFunctionBounds.TrueMinimal
import P.SpecialClosureComplexity.AdicGaloisRepresentations.DetBound
import P.SpecialClosureComplexity.HilbertFunctionBounds.EvalLePow
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight
import P.PureShimuraBounds.CanonicalModels.ValSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NumberFieldFullCondition
open PureShimura ValInvImpTheory ReplaceNormAddLeOfLeTheory Matrix
open PureShimura.Top (SubmoduleForAllDataCondition)
open InvariantKernel (PlaceValuationIdentityCondition)
abbrev IsUltrametricDistFderivIdentity (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c
variable (S : EvenAevalIdentityValuationData) (D D' : Dt) (U₀ : CoeffConstantZeroCondition D.n) (factInProof_3 : CoeffConstantZeroCondition D'.n) (n s a R : ℕ)

def subgroupZMod_53 := valuationLePow fun h : SpecialClosureComplexity.SubmoduleCompletionMatrixCondition => h n
def subgroupZMod_68 := valuationLePow fun h : SpecialClosureComplexity.MvPolynomialExpCondition_2 => h n
def subgroupZMod_55 := valuationLePow fun h : SpecialClosureComplexity.SubringSubCondition_3 => h n
def subgroupZModSubmoduleCondition := valuationLePow fun h : SpecialClosureComplexity.IntermediateFieldFiniteDimensional_8 => h n
def subgroupZModSubmoduleCondition_2 := valuationLePow fun h : SpecialClosureComplexity.MatrixDepGtCondition => h n s
def subgroupZModSubmoduleCondition_3 := valuationLePow fun _ : True => AdelicGaloisAction.FiniteDimensionalMatrixCondition.cardEqLinearMap n
def submoduleCondition_38 := valuationLePow fun h : SpecialClosureComplexity.topInProof_5 => h D
def submoduleConditionSubringSubgroup := valuationLePow fun h : SpecialClosureComplexity.ContainsSpecialLinearSubmodule_2 => h D
def submoduleConditionSubringSubgroup_2 := valuationLePow fun h : SpecialClosureComplexity.SubmoduleCondition_27 => h D
def subringSubgroupAlg := valuationLePow fun h : SpecialClosureComplexity.SubringSubgroupCondition S => h D
def subringSubgroupAlg_2 := valuationLePow fun h : SpecialClosureComplexity.IsCompactNNRealCondition S => h D
def subringSubgroupAlg_3 := valuationLePow fun h : SpecialClosureComplexity.ContainsSpecialLinearAlgCondition ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def subringSubgroup := valuationLePow fun h : SpecialClosureComplexity.subalgebraInProof_28 ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def algInProof_4 := valuationLePow fun h : SpecialClosureComplexity.CardConditionLogCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def subringSubgroup_2 := valuationLePow fun h : SpecialClosureComplexity.PlaceGenusCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def evalGtSubmoduleCondition := valuationLePow fun h : SpecialClosureComplexity.SubalgebraValuationPrimesCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def submoduleBinaryPolynomial_4 := valuationLePow fun h : SpecialClosureComplexity.ContainsSpecialLinearCardCondition_2 S ∧ PlaceValuationIdentityCondition D => h.1 D h.2
def evalGtSubmoduleCondition_3 := valuationLePow fun h : AdicIndexBounds.PolynomialIsIntegralCondition ∧ W.IsStarProjectionCondition D => h.1 D h.2
def evalGtSubmoduleCondition_2 := valuationLePow fun h : AdicIndexBounds.NumberFieldSubringCondition_2 ∧ W.IsStarProjectionCondition D => h.1 D h.2 n
def evalGtSubmoduleCondition_4 := evalGt_3 fun h : SpecialClosureComplexity.SubmoduleCondition_36 ∧ W.IsStarProjectionCondition D => h.1 D h.2
def algMatrixCondition := valuationLePow fun h : InvariantKernel.PrimrecPrimrecRelCondition_2 => h n
def algInProof_6 := valuationLePow fun h : InvariantKernel.ValuationSubringOverCondition_3 => h n
def algInProof_5 := valuationLePow fun h : InvariantKernel.matrixCondition_8 => h n
def algAlg := valuationLePow fun h : W.MvPolynomialExpCondition => h n
def cardConditionAlg := valuationLePow fun h : AuxiliaryModularForms.NumberFieldPolynomialCondition_2 S => h n
def algInProof_3 := valuationLePow fun h : AuxiliaryModularForms.AlgEtaleCoordinatesCondition S ∧ PlaceValuationIdentityCondition D ∧ IsAlgebraicSubringCondition_2.AlgImpl (S.C D) => h.1 D h.2.1 h.2.2 n
def valueInProof_3 := valuationLePow fun h : SpecialClosureComplexity.SubmoduleCoprimeCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2 n
def submoduleInProof_334 (j : ℕ) := valuationLePow fun h : valuationLePow (fun h : SpecialClosureComplexity.SubringPullCondition ∧ PlaceValuationIdentityCondition D => h.1 D D' h.2) n => h j
def submoduleSubalgebra := valuationLePow fun h : SpecialClosureComplexity.InrGtCondition S ∧ SubmoduleForAllDataCondition D U₀ ∧ PlaceValuationIdentityCondition D ∧ SubmoduleForAllDataCondition D' factInProof_3 => h.1 D U₀ D' factInProof_3 h.2.1 h.2.2.1 h.2.2.2
def subalgebraInProof_118 (α : SpecialClosureComplexity.submoduleInProof_31 D D') := valuationLePow fun h : E.SubalgebraFinrankCondition_2 S ∧ D.Hom D' α => h.1 D D' α h.2
def subalgebraInProof_47 := valuationLePow fun h : E.subalgebraInProof_25 S => h D
def minimalInProof_2 := trueInProof_2 fun h : InvariantKernel.EtaleCoordinatesCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2 n
def minimalInProof := trueInProof_2 fun h : AlgebraicCoordinates.EtaleCoordinatesCondition S ∧ PlaceValuationIdentityCondition D => h.1 D h.2 n

structure SizedSubringUnivDescPochhammerClass : Prop where
  factorialBound : ContainsSpecialLinearImpl R
  sz : ValInvImpTheory.TotalDegreeCondition D R
  red : MemPtsEvalGtCondition D R
  smImpl : IsUltrametricDistFderivIdentity R (submoduleMvPolynomial_6 D)
  subgroupZModEqSingle : IsUltrametricDistFderivIdentity R (submoduleConditionSubringSubgroup D)
  existsLeNatAbs : IsUltrametricDistFderivIdentity R (submoduleCondition_38 D)
def CardSubringCondition : Prop := (S.C D).r 3 ≤ R ∧ ∃ k ≤ R, mvPolynomialInProof_2.submoduleInProof_3 D 3 ((S.C D).θ 3) k
def CardConditionSpanBoundCondition : Prop := ∃ c ≤ R, ∃ r z, minimalInProof_2 S D n c r z
abbrev detBound : ℕ := (isKillingDistinct D.L ℤ).det.natAbs
def submoduleInProof_61 : Prop := ∃ c ≤ R, ∃ r z, minimalInProof S D n c r z ∧ ∀ Q : ℕ, ∃ Ξ, W.SubringLamCondition_2 D 3 Q Ξ ∧ ∀ y ∈ Ξ,
  W.submoduleAddSubmonoid D ((detBound D + Q + 5) ^ c) y ∧ W.CardCondition ((detBound D + Q + 5) ^ c : ℕ) (z D 3 y)
def TrueCondition {r : ℕ} (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop := ∀ w, W.RankMatrixCondition D 3 w z a →
  ∃ ρ d : ℂ, ∃ k ≤ R, ρ ≠ 0 ∧ d ≠ 0 ∧ W.PowLePowRightOneLeTwoCondition R d ∧ 0 < k ∧ W.KeepKeepData D.X R d k w (fun x => ρ • z x) ((S.C D).θ 3)
def IntermediateFieldDisjointCondition : Prop := ∃ c ≤ R, ∃ r z, minimalInProof S D n c r z ∧ TrueCondition S D ((detBound D + 5) ^ c) R (z D 3)
def LogDetBoundCondition (c : ℕ) : Prop := ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
  W.PowLePowRightOneLeTwoCondition ((Real.log N + 2) ^ c) d ∧ ∀ α, W.PrimeMatrixCondition D D α N (detBound D + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.OpensDifferentiableAtToMulData j ∧
    W.KeepKeepData D.X ((Real.log N + 2) ^ c) d w w' (fun y i => j y * (S.C D).θ 3 (W.aevalIff_2 α y) i ^ e) ((S.C D).θ 3)

def RangeGenCondition : Prop := ∀ e, subgroupZMod_53 e (e.factorial + 3 * e + 4) ∧ subgroupZMod_68 e (2 * e + 3) ∧ subgroupZMod_55 e (e + 4) ∧ subgroupZModSubmoduleCondition e (e + 2) ∧
  ∀ s, subgroupZModSubmoduleCondition_2 e s (e * e * s + e + (e.factorial + 2 * e + (1 + e ^ 2 + 3 * e ^ 2)))
def FinrankSubringCondition : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → IsUltrametricDistFderivIdentity (A 20 R) (subgroupZModSubmoduleCondition_3 n)
def topInProof_5 : Prop := ∀ D R, ContainsSpecialLinearImpl R → ValInvImpTheory.TotalDegreeCondition D R → IsUltrametricDistFderivIdentity R (addBoundEvalGt (1 + D.n + D.n)) → IsUltrametricDistFderivIdentity (A 30 R) (submoduleCondition_38 D)
def ContainsSpecialLinearSubmodule_2 : Prop := FinrankSubringCondition → ∀ D R, ContainsSpecialLinearImpl R → ValInvImpTheory.TotalDegreeCondition D R → SubgroupZModMemPtsCondition D R → IsUltrametricDistFderivIdentity (A 60 R) (submoduleConditionSubringSubgroup D)
def SubmoduleCondition_27 : Prop := PrimeSubMembershipCondition → ∀ D R, SizedSubringUnivDescPochhammerClass D R → IsUltrametricDistFderivIdentity R (addBoundEvalGt (1 + D.n + D.n)) → IsUltrametricDistFderivIdentity (A 40 R) (submoduleConditionSubringSubgroup_2 D)
def ContainsSpecialLinearAlgCondition : Prop := RangeGenCondition → ∀ D R, PlaceValuationIdentityCondition D → SizedSubringUnivDescPochhammerClass D R → CardConditionSpanBoundCondition S D D.n R → IsUltrametricDistFderivIdentity (A 40 R) (subringSubgroupAlg_3 D)
def PlaceGenusCondition : Prop := RangeGenCondition → ∀ D R, ContainsSpecialLinearImpl R → D.n ≤ R → CardSubringCondition S D R → IsUltrametricDistFderivIdentity R (subringSubgroupAlg_2 S D) → IsUltrametricDistFderivIdentity R (algInProof_4 S D) → IsUltrametricDistFderivIdentity (A 60 R) (subringSubgroup_2 S D)
def SubringSubgroupCondition : Prop := ∀ D R, SizedSubringUnivDescPochhammerClass D R → IsUltrametricDistFderivIdentity (A 40 R) (subringSubgroupAlg S D)
def SubalgebraValuationPrimesCondition : Prop := RangeGenCondition → ∀ D R, SizedSubringUnivDescPochhammerClass D R → CardSubringCondition S D R → IsUltrametricDistFderivIdentity R (subringSubgroupAlg_3 D) → IsUltrametricDistFderivIdentity R (subringSubgroup_2 S D) → IsUltrametricDistFderivIdentity R (subringSubgroupAlg S D) → IsUltrametricDistFderivIdentity (A 40 R) (evalGtSubmoduleCondition S D)
def ContainsSpecialLinearCardCondition_2 : Prop := FinrankSubringCondition → ∀ D R, SizedSubringUnivDescPochhammerClass D R → IsUltrametricDistFderivIdentity R (evalGtSubmoduleCondition S D) →
  (∃ y k, (S.C D).subalgebraInProof k y ∧ (S.C D).DerivationMvPolynomialCondition k y R ∧ Module.finrank ℚ k ≤ R) → IsUltrametricDistFderivIdentity (A 60 R) (submoduleBinaryPolynomial_4 S D)
def SubmoduleCondition_36 : Prop := FactorialPrimeCondition → ∀ D R R', W.IsStarProjectionCondition D → ContainsSpecialLinearImpl R → D.n ≤ R → R ≤ R' → IsUltrametricDistFderivIdentity R' (submoduleConditionSubringSubgroup_2 D) → IsUltrametricDistFderivIdentity R' (evalGtSubmoduleCondition_3 D) →
  (∀ f ≤ A 9 R, IsUltrametricDistFderivIdentity R' (primeInProof_10 f) ∧ IsUltrametricDistFderivIdentity R' (evalGtSubmoduleCondition_2 D f)) → ∃ n ≤ R', IsUltrametricDistFderivIdentity (A 20 R') (evalGtSubmoduleCondition_4 D n)
def subalgebraInProof_28 : Prop := ∀ D n R, PlaceValuationIdentityCondition D → ContainsSpecialLinearImpl R → ValInvImpTheory.TotalDegreeCondition D R → n ≤ R → IsUltrametricDistFderivIdentity R (evalGtSubmoduleCondition_4 D n) → CardConditionSpanBoundCondition S D (n + D.n) R → IsUltrametricDistFderivIdentity (A 30 R) (subringSubgroup D)
def NumberFieldPolynomialCondition_2 : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → IsUltrametricDistFderivIdentity R (algMatrixCondition n) → IsUltrametricDistFderivIdentity R (algInProof_6 n) → IsUltrametricDistFderivIdentity R (algInProof_5 n) → IsUltrametricDistFderivIdentity (A 60 R) (cardConditionAlg S n)
def SubmoduleCoprimeCondition : Prop := ∀ D n R, PlaceValuationIdentityCondition D → ContainsSpecialLinearImpl R → D.n ≤ R → IsUltrametricDistFderivIdentity R (algInProof_3 S D n) → IsUltrametricDistFderivIdentity R (cardConditionAlg S n) → IsUltrametricDistFderivIdentity R (algInProof_4 S D) → IsUltrametricDistFderivIdentity (A 40 R) (valueInProof_3 S D n)
def ValuationSubringAdjoinCondition : Prop := ∀ F, submoduleCompletion F → ExplicitInequalitiesImpl F S → ∀ D R y, mvPowerSeries_3 D R → CanonicalModels.subgroupEquiv_3 D R y → CanonicalModels.expAevalIdentity (casesZero F R) ((S.C D).θ 3 y)
def IsHomogeneousEvalCondition_5 : Prop := ∀ D n R R', ContainsSpecialLinearImpl R → ValInvImpTheory.TotalDegreeCondition D R → CardSubringCondition S D R → IsUltrametricDistFderivIdentity R (algAlg D.n) → submoduleInProof_61 S D n R → A 20 R ≤ R' →
  (∀ y, W.submoduleAddSubmonoid D (A 20 R) y → W.CardCondition R' ((S.C D).θ 3 y)) → IntermediateFieldDisjointCondition S D n (A 9 R')
def AlgEtaleCoordinatesCondition : Prop := ∀ D n R, PlaceValuationIdentityCondition D → ContainsSpecialLinearImpl R → ValInvImpTheory.TotalDegreeCondition D R → IntermediateFieldDisjointCondition S D (n + D.n) R →
  IsUltrametricDistFderivIdentity (A 30 R) (algInProof_3 S D n) ∧ IsUltrametricDistFderivIdentity (A 30 R) (LogDetBoundCondition S D) ∧ IsUltrametricDistFderivIdentity (A 40 R) (algInProof_4 S D)
def InrGtCondition : Prop := ∀ D U₀ D' factInProof_3 R n subalgebraMatrixOfReal spanBoundSubmodule, ContainsSpecialLinearImpl R → valueInProof_3 S D n subalgebraMatrixOfReal → submoduleBinaryPolynomial_4 S D spanBoundSubmodule → IsUltrametricDistFderivIdentity R (submoduleInProof_334 D D' n ((2 * spanBoundSubmodule + 4) * subalgebraMatrixOfReal)) →
  IsUltrametricDistFderivIdentity R (subalgebraInProof_45 S D D' U₀ factInProof_3 (n + 1)) → IsUltrametricDistFderivIdentity (A 60 R) (submoduleSubalgebra S D D' U₀ factInProof_3)
def MonoCondition : Set (CoeffConstantZeroCondition D.n) := {W | ∃ γ ∈ D.subMembership 3, W = U₀.map (algebraMapIffMul γ).mulVecLin}
variable {D D'} in
structure SubmoduleSubalgebraMonoConditionData (α : SpecialClosureComplexity.submoduleInProof_31 D D') : Prop where
  hom : D.Hom D' α ∧ SubmoduleForAllDataCondition D' factInProof_3 ∧ (∀ a, α *ᵥ a ∈ factInProof_3) ∧ ∃ N ≤ R, D'.MatrixSubmoduleCondition factInProof_3 N
  totalDegreeEqElim : SizedSubringUnivDescPochhammerClass D' R ∧ SubgroupZModMemPtsCondition D' R
  ht : IsUltrametricDistFderivIdentity R (subalgebraInProof_118 S D D' α) ∧ IsUltrametricDistFderivIdentity R (evalGtSubmoduleCondition S D') ∧ ∀ W ∈ MonoCondition D' factInProof_3, IsUltrametricDistFderivIdentity R (IntermediateFieldAdjoinCondition_10 S D' W)
def SubmoduleIsHomogeneousCondition : Prop := ∀ (D : Dt) R (ι : Type) [Fintype ι] (E : ι → Dt) (α : ∀ j, SpecialClosureComplexity.submoduleInProof_31 D (E j)) (β : ∀ j, SpecialClosureComplexity.submoduleInProof_31 (E j) D) (U₀ : ∀ j, CoeffConstantZeroCondition (E j).n),
  ContainsSpecialLinearImpl R → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, SubmoduleSubalgebraMonoConditionData S (U₀ j) R (α j) ∧ subalgebraInProof_3 R (β j) ∧ ∀ j', ∀ W ∈ MonoCondition _ (U₀ j), ∀ W' ∈ MonoCondition _ (U₀ j'),
    IsUltrametricDistFderivIdentity R (submoduleSubalgebra S (E j) (E j') W W')) → (∀ U y, PureShimura.E.PushLamCondition D U y → Minimal (fun V => D.valuationPrimes V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → IsUltrametricDistFderivIdentity (A 99 R) (subalgebraInProof_47 S D)
end PureShimuraBounds.NumberFieldFullCondition

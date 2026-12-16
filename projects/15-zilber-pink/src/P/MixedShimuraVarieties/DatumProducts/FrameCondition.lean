import P.MixedShimuraVarieties.LieAlgebraLifts.SubMembershipValuationPrimes
import P.MixedShimuraVarieties.MixedSiegelBounds.OfAssociativeAlgebraOfAssociativeRing

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter
open SiegelModularVarieties (Pt PrimesPminLogPminData IdealIndRenameBindData MvPolynomialMetricCondition existsNeZeroInjective)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition SubValuationSubringCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open SubmoduleFinAttributeCandData
def _root_.ModSpecTheory.SubringBaseCondition_4 (infinitePlaceInProof : ℕ) (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  MixedSiegelBounds.OfAssociativeAlgebraCondition infinitePlaceInProof fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (intermediateFieldIdentity 𝒟.θ θ)
def _root_.ModSpecTheory.SubringModelCondition (infinitePlaceInProof : ℕ) (S : EvenAevalIdentityValuationData) (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  MixedSiegelBounds.OfAssociativeAlgebraCondition infinitePlaceInProof fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : SubmoduleFinAttributeCandData g, Q g r M 𝔲 B _ (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M))
def _root_.ModSpecTheory.ModelSubmoduleSubmoduleCondition (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, SiegelModularVarieties.F.ModelInProof (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, IdealIndRenameBindData (θ x) (θ z) ↔ z ∈ fixedFieldMemIcc M (submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap _ 𝔲, ⊥) x)
def _root_.ModSpecTheory.MatrixOptCondition (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun g r M 𝔲 B _ _ θ => ∀ l x, SubSubmoduleCondition l x → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 →
  SiegelModularVarieties.F.Subvariety (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧
    SiegelModularVarieties.F.dim (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) + Module.finrank ℚ 𝔲 = minpolyIdentity l x
def _root_.ModSpecTheory.BaseMetricCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => 3 ∣ M → ∀ r (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, MetricBallCondition x → (∀ t ∈ Metric.ball (0 : ℂ) 1, intermediateFieldIdentity (OptimalSubvarieties.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, SubSubmoduleCondition l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) ∧ ∀ a b,
    MvPolynomialMetricCondition a (fun t => Sum.elim (existsNeZeroInjective (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    MvPolynomialMetricCondition b (fun t => SiegelModularVarieties.F.totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ (x t)) → minpolyIdentity l (x 0) + 1 ≤ a + b
def _root_.ModSpecTheory.ClosedDimCondition_2 (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), SiegelModularVarieties.F.ClosedImpl (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ SiegelModularVarieties.F.dim (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (aevalIdentity_2 M 𝔲 p) = k ∧ OptimalSubvarieties.ThetaGaloisOrbits.LieTCondition 𝔲 N s.1 p.1 ∧ mulIdentity B.E N (B.filterInProof_4 p) (B.filterInProof_4 s)) →
    (∀ p ∈ F, ∀ q ∈ F, IdealIndRenameBindData (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V p
def _root_.ModSpecTheory.AevalIdentityIsAlgebraicCondition (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun _ r M 𝔲 B _ _ θ => SiegelModularVarieties.F.ClosedDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) (EncArrTopEncData M)
def _root_.ModSpecTheory.IsAlgebraicSpecCondition (infinitePlaceInProof : ℕ) (S : EvenAevalIdentityValuationData) : Prop := ModSpecTheory.SubringModelCondition infinitePlaceInProof S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ SiegelModularVarieties.F.Spec (B.X r) θ (subMembershipSubalgebra M 𝔲) (aevalIdentity_2 M 𝔲) (EncArrTopEncData M) ζ
def _root_.ModSpecTheory.SubfieldFiniteDimensionalCondition (infinitePlaceInProof : ℕ) (S : EvenAevalIdentityValuationData) : Prop := ModSpecTheory.SubringModelCondition infinitePlaceInProof S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  SiegelModularVarieties.F.ClosedImpl (B.X r) (SiegelModularVarieties.F.mvPolynomialIsHomogeneous_3 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, SiegelModularVarieties.F.IntermediateFieldFiniteDimensional K d (θ p) →
    ¬ SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V p → EncArrTopEncData M (aevalIdentity_2 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      SiegelModularVarieties.F.ClosedConditionDimCondition_2 (B.X r) θ σ p p' ∧ (SubValuationSubringCondition 𝔲 c p'.1 ∨ H.MatrixDerivationCondition B.D p'.2 c)
end MixedShimura
end
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData MvPolynomialMetricCondition existsNeZeroInjective)
open SiegelModularVarieties.F (isHomogeneousIdentity mvPolynomialIsHomogeneous_3 AlgebraicNumbersImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.ModSpecTheory.InfinitePlaceSubgroupZModCondition (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun _ r _ _ B _ _ θ => ∀ W, AdelicGaloisAction.submoduleResidueField B.E 3 W → SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) {x ∈ B.X r | B.filterInProof_4 x ∈ W}
def _root_.ModSpecTheory.InfinitePlaceIsAlgebraicCondition (infinitePlaceInProof : ℕ) (S : EvenAevalIdentityValuationData) : Prop := ModSpecTheory.SubringModelCondition infinitePlaceInProof S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', SiegelModularVarieties.F.ClosedConditionDimCondition_2 (B.X r) θ σ x x') ∧ ∀ x', SiegelModularVarieties.F.ClosedConditionDimCondition_2 (B.X r) θ σ x x' → ∃ u, (S.C B.E).SrcTgtCoreConditionToRData σ (B.filterInProof_4 x) (B.filterInProof_4 x') u
def _root_.ModSpecTheory.InfinitePlaceClosedCondition_3 (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun g r M 𝔲 B _ _ θ => ∀ V (Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲) (x : ℂ → B.P r), SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) V → MetricBallCondition x →
  (x 0).1 ∈ Z.idealMvPowerSeries → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, SubSubmoduleCondition l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) → MvPolynomialMetricCondition (1 + minpolyIdentity (l ⊓ lieInProof_2 𝔲 (x 0)) (x 0)) fun t => contDiffAtEqFderiv (x t)) →
    SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V (x 0)
def _root_.ModSpecTheory.InfinitePlaceClosedCondition_2 (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun _ r M 𝔲 B _ _ θ => ∀ V, SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) V → ∀ p ∈ V,
  ¬ SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V p → OptimalSubvarieties.ThetaGaloisOrbits.MetricBallCondition_4 𝔲 {T | (T, p.2) ∈ V} p.1
def _root_.ModSpecTheory.InfinitePlaceBaseCondition (infinitePlaceInProof : ℕ) (Q : ∀ (g r M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (_ : OptimalSubvarieties.distLeAdd g r M 𝔲) (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ], (MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  MixedSiegelBounds.OfAssociativeAlgebraCondition infinitePlaceInProof fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def _root_.ModSpecTheory.InfinitePlaceModelCondition (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.InfinitePlaceBaseCondition infinitePlaceInProof fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, SiegelModularVarieties.F.ModelInProof (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, SiegelModularVarieties.F.ClosedImpl (B.X r) (mvPolynomialIsHomogeneous_3 (intermediateFieldIdentity 𝒟.θ θ) K) W ↔
      SiegelModularVarieties.F.ClosedImpl (B.X r) (mvPolynomialIsHomogeneous_3 (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) K) W ∧ ∀ x ∈ W, submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity 𝒟.θ θ x) ≤ OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ x) ∧
      OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ x) ≤ OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x ⊆ SiegelModularVarieties.F.detLog (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) K x →
        OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ x) = OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, OptimalSubvarieties.baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, SiegelModularVarieties.F.SubInfinitePlaceBasicTagCases (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = valuationStrictBound γ δ x
def _root_.ModSpecTheory.InfinitePlaceLieCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r (𝔩 : SiegelModularVarieties.Lie (g + r)) T, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T →
  SiegelModularVarieties.F.ClosedImpl (OptimalSubvarieties.detEqUniv g r) (isHomogeneousIdentity (OptimalSubvarieties.co M)) (SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔩 T))
def _root_.ModSpecTheory.InfinitePlaceSubfieldCondition_2 (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.InfinitePlaceBaseCondition infinitePlaceInProof fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, SubSubmoduleCondition l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ submoduleSubmodule l x, OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) ≤ minpolyIdentity l x
def _root_.ModSpecTheory.coreCondition_5 (infinitePlaceInProof : ℕ) : Prop := BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → MinpolyIdentityIsOpenCondition → ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof → IsCompactSubgroupCondition → ModSpecTheory.InfinitePlaceSubfieldCondition_2 infinitePlaceInProof → ModSpecTheory.MatrixOptCondition infinitePlaceInProof
def _root_.ModSpecTheory.SubgroupCanonicalHeightsCondition (infinitePlaceInProof : ℕ) : Prop := LieValuationPrimesCondition_2 → BaseVarSubMembershipCondition → MemPtsBaseVarCondition → LieMinpolyIdentityCondition → MinpolyIdentityIsOpenCondition → IsOpenIsConnectedCondition_2 → SubmoduleSubmoduleCondition_4 → ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof → ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof → ModSpecTheory.MatrixOptCondition infinitePlaceInProof → ValuationConditionClosureCondition → AlgebraicNumbersCondition_3 → ∀ S, ModSpecTheory.InfinitePlaceIsAlgebraicCondition infinitePlaceInProof S → ModSpecTheory.IsAlgebraicSpecCondition infinitePlaceInProof S
def _root_.ModSpecTheory.InfinitePlaceSubfieldCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => 3 ∣ M → ∀ r 𝔲 subInProof_188 (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) (onBaseInProof : OptimalSubvarieties.distLeAdd g r M subInProof_188) (B B' : SubmoduleFinAttributeCandData g) (E₂ : Dt) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) (θ' : MatrixMvPolynomialCondition B'.D.n ℝ → κ' → ℂ) 𝒯 finiteSet (K : Subfield ℂ),
  AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' finiteSet → AlgebraicNumbersImpl ≤ K → (∀ y, B.D.FiniteDimensionalStarCondition y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.FiniteDimensionalStarCondition y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 Y → ∃ T T', Y = OptimalSubvarieties.boundedDegreeMembership T T' ∧
    ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g subInProof_188) T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership Z Z')) →
  SiegelModularVarieties.F.ClosedImpl (B.X r ×ˢ B'.X r) (mvPolynomialIsHomogeneous_3 (fun x (i : _ × _) => intermediateFieldIdentity 𝒟.θ θ x.1 i.1 * intermediateFieldIdentity onBaseInProof.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ fixedFieldMemIcc M {p.1}, ∃ z' ∈ fixedFieldMemIcc M {p.2}, KeepKeepData B B' e₂ 𝔥 G z z'}
def _root_.ModSpecTheory.IntCardCondition (infinitePlaceInProof : ℕ) : Prop := IsAlgClosedSubmoduleCondition → BaseVarSubMembershipCondition → MemPtsBaseVarCondition → LieMinpolyIdentityCondition → IsOpenIsConnectedCondition_2 → ModSpecTheory.ModelSubmoduleSubmoduleCondition infinitePlaceInProof → ModSpecTheory.InfinitePlaceModelCondition infinitePlaceInProof → ModSpecTheory.MatrixOptCondition infinitePlaceInProof → MeasurableSpaceMeasureCondition → ModSpecTheory.InfinitePlaceClosedCondition_3 infinitePlaceInProof → BaseMvPolynomialCondition → ModSpecTheory.ClosedDimCondition_2 infinitePlaceInProof ∧ ModSpecTheory.AevalIdentityIsAlgebraicCondition infinitePlaceInProof
def _root_.ModSpecTheory.FrameElimCondition_2 (infinitePlaceInProof : ℕ) (Q : ∀ (S : EvenAevalIdentityValuationData) (g M : ℕ), (∀ a : toLexInProof g M, AddSubgroupDiffDifferentiableData S a) → toLexInProof g M → Prop) : Prop :=
  ∀ (S : EvenAevalIdentityValuationData) g, MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => 3 ∣ M → ∀ f a, Q S g M f a
def _root_.ModSpecTheory.InfinitePlaceSubgroupZModCondition_2 (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.FrameElimCondition_2 infinitePlaceInProof fun _ g M f a => ∀ (l : a.B.L a.r) x₀, SubSubmoduleCondition l x₀ → OptimalSubvarieties.detNeAlgebraMap g a.𝔲 ≤ l.1 →
  ∃ 𝔮 lieInProof_139 subInProof_23 ptrInProof t, ∃ (E' : Dt), ∃ e', ∃ h : AdelicGaloisAction.SubgroupZModCondition_2 (E := E') e', OptimalSubvarieties.LieSubNormalizerClsData 𝔮 l.1 lieInProof_139 subInProof_23 ∧
    (∀ x, SubSubmoduleCondition l x → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 ∧ minpolyIdentity l x = minpolyIdentity l x₀ ∧ ∃ x', submoduleInProof_25 l lieInProof_139 t x x') ∧
    ∃ R : (f a).aevalIdentity_2.ValuationSubmonoidCondition (f ⟨a.r, subInProof_23, ptrInProof, a.B.up h⟩).aevalIdentity_2, R.lam + Module.finrank ℚ a.𝔲 = minpolyIdentity l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ fixedFieldMemIcc M {p}, ∃ x' ∈ fixedFieldMemIcc (B := a.B.up h) M {p'}, submoduleInProof_25 l lieInProof_139 t x x'
def _root_.ModSpecTheory.InfinitePlaceSubmoduleCondition (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun _ r M 𝔲 B _ _ θ => SiegelModularVarieties.F.ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity θ) (submoduleInProof_61 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
end MixedShimura
end
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData MvPolynomialMetricCondition idealMvPowerSeries_2)
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 sym SubmoduleSubmonoidMatrixCondition_5)
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus IooCarrierCondition submonoidMatrix MatrixSubmodulePosIsConnectedData MvPolynomialSubgroupMemZeroLocusData inrIdentitySubmodule castMatrixMatrix)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.ModSpecTheory.InfinitePlaceMvPolynomialCondition (infinitePlaceInProof : ℕ) : Prop := MixedSiegelBounds.OfAssociativeAlgebraCondition infinitePlaceInProof fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : snocLast) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ OptimalSubvarieties.detEqUniv g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    OptimalSubvarieties.ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (𝒟.θ T) i ∈ k) → OptimalSubvarieties.ThetaGaloisOrbits.MvPolynomialAevalCondition M T k₁ y → OptimalSubvarieties.ThetaGaloisOrbits.matrixInProof_2 M 𝔲 T → OptimalSubvarieties.ThetaGaloisOrbits.MetricBallCondition_4 𝔲 V T →
    submoduleInProof_3 k (OptimalSubvarieties.ThetaGaloisOrbits.DimFinrankCondition M 𝔲 T) t → ht y ≤ C * (logDiscr_2 k + t + Module.finrank ℚ k + ht a)
end MixedShimura
end
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.ModSpecTheory.IsTranscendenceBasisSubringCondition (infinitePlaceInProof : ℕ) (Q : ∀ (n : ℕ) (D : Datum n) (_ : MatrixMvPolynomialCondition n ℂ) (κ : Type) [Fintype κ], (MatrixMvPolynomialCondition n ℂ → κ → ℂ) → Subgroup (memPts n) → Prop) : Prop :=
  ModSpecTheory.SubringBaseCondition_4 infinitePlaceInProof fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : RankMatrixCondition D μ₀ r B 𝔲) Γ, μ₀ ∈ pts D → e.SubgroupSubMembershipCondition M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def _root_.ModSpecTheory.AddSubgroupMatrixCondition_3 (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.IsTranscendenceBasisSubringCondition infinitePlaceInProof fun _ D μ₀ _ _ Θ _ => ∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (isHomogeneousIdentity Θ) W → SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (castGtDet D μ₀) W
def _root_.ModSpecTheory.InfinitePlaceClosedCondition (infinitePlaceInProof : ℕ) : Prop := ModSpecTheory.IsTranscendenceBasisSubringCondition infinitePlaceInProof fun _ D μ₀ _ _ Θ Γ => ∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) W → SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (isHomogeneousIdentity Θ) W
end MixedShimura
end
namespace ModSpecTheory
def NumberFieldLieCondition (infinitePlaceInProof : ℕ) : Prop := ∀ g, MixedSiegelBounds.SubringSubCondition_4 infinitePlaceInProof g fun M => ∀ r, OptimalSubvarieties.ThetaGaloisOrbits.SubNumberFieldCondition_2 g r M fun _ _ _ => True
structure FrameCondition (infinitePlaceInProof : ℕ) : Prop where
  (good : OptimalSubvarieties.InfinitePlaceValuationCondition infinitePlaceInProof) (valueEqZero_17 : OptimalSubvarieties.InfinitePlaceSubCondition infinitePlaceInProof) (pair : OptimalSubvarieties.InfinitePlaceLieCondition_2 infinitePlaceInProof) (as : OptimalSubvarieties.InfinitePlaceMetricCondition infinitePlaceInProof)
end ModSpecTheory

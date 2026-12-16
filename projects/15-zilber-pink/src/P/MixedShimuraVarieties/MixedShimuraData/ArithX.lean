import P.MixedShimuraVarieties.MixedShimuraData.BallSub
import P.MixedShimuraVarieties.MixedShimuraData.PUltrafilter

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData MvPolynomialMetricCondition existsNeZeroInjective)
open SiegelModularVarieties.F (isHomogeneousIdentity mvPolynomialIsHomogeneous_3 AlgebraicNumbersImpl)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SubmoduleFinAttributeCandData
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g}
def valuationStrictBound (γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)) (δ : memPts B.D.n) (x : B.P r) : B.P r := (SiegelModularVarieties.arithmeticActionImpl γ.1 x.1, arithmeticAction δ x.2)
def contDiffAtEqFderiv (x : B.P r) : OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ := Sum.elim (OptimalSubvarieties.padicIntIffValuation x.1) (B.D.co B.D.y₀ x.2)
def aevalNeElim (W : Set (B.P r)) (x : B.P r) : Submodule ℂ (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ) := Submodule.span ℂ
  {Δ | ∃ β : ℂ → B.P r, β 0 = x ∧ (∀ᶠ t in 𝓝 0, β t ∈ W) ∧ HasDerivAt (fun t => contDiffAtEqFderiv (β t)) Δ 0}
def KillingFormToSubmoduleCondition (P : memPts B.E.n) (a : B.D.IsCompactIndLinearIndependentYData) (c : ℝ) (x : B.P r) : Prop := OptimalSubvarieties.MorGtSubmoduleCondition c x.1 ∧ x.2 ∈ a.set ∧ B.E.KillingFormToSubmoduleCondition P c (B.filterInProof_4 x)
def up (B : SubmoduleFinAttributeCandData g) {E' : Dt} {e' : Fin B.DsImpl.n ⊕ Fin B.E.n ≃ Fin E'.n} (h : AdelicGaloisAction.SubgroupZModCondition_2 e') : SubmoduleFinAttributeCandData g := ⟨B.E, B.DsImpl, E', B.ρ, B.π, e', B.singleIdentity_6, h⟩
def submoduleInProof_25 (l : B.L r) (lieInProof_139 : SiegelModularVarieties.Lie (g + r)) (t : MatrixMvPolynomialCondition B.E.n ℤ) (x : B.P r) (x' : Pt (g + r) × MatrixMvPolynomialCondition B.E.n ℝ) : Prop :=
  SubSubmoduleCondition l x ∧ x'.1 ∈ OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 x'.1 ∧ x'.2 ∈ B.E.submoduleSubmodule l.2 (B.filterInProof_4 x) ∧ AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData B.E l.2 t x'.2
end SubmoduleFinAttributeCandData
def IsAlgClosedCharZeroCondition_5 (Q : ∀ (g _r : ℕ), SubmoduleFinAttributeCandData g → Prop) : Prop := ∀ g r B, Q g r B

def IsAlgClosedSubmoduleCondition : Prop := ∀ g (D : Dt), ∃ B : SubmoduleFinAttributeCandData g, B.D = D
def SubMembershipIsFormCondition : Prop := AdelicGaloisAction.DerivationSubringCondition fun g D ρ π => (∀ U, D.Sub U → ∃ 𝔥 : SiegelModularVarieties.Lie g, SiegelModularVarieties.MatrixMatrixCondition 𝔥 ∧ U = 𝔥.toSubmodule.comap ρ) ∧
  ∀ τ ∈ SiegelModularVarieties.pNeEval g, D.subDep (π τ) = (SiegelModularVarieties.subDep τ).toSubmodule.comap ρ ∧ ∀ 𝔥 : SiegelModularVarieties.Lie g, SiegelModularVarieties.MatrixMatrixCondition 𝔥 →
    (SiegelModularVarieties.SubSubmoduleCondition 𝔥 τ ↔ D.SubSubmoduleCondition (𝔥.toSubmodule.comap ρ) (π τ)) ∧ π '' SiegelModularVarieties.submoduleSubmodule 𝔥 τ = D.submoduleSubmodule (𝔥.toSubmodule.comap ρ) (π τ) ∧
      SiegelModularVarieties.minpolyIdentity 𝔥 τ = D.minpolyIdentity (𝔥.toSubmodule.comap ρ) (π τ)
def BaseVarSubMembershipCondition : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => (∀ γ, OptimalSubvarieties.baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, ∃ η, PureShimura.ArithmeticActionCondition_2 B.E.L B.E.y₀ η ∧
    (SiegelModularVarieties.CoreCondition 3 (OptimalSubvarieties.coeffMembership γ.1) 1 ∨ SiegelModularVarieties.CoreCondition 3 (OptimalSubvarieties.coeffMembership γ.1) (-1) → η ∈ B.E.subMembership 3) ∧
    (∀ x ∈ B.X r, valuationStrictBound γ δ x ∈ B.X r ∧ B.filterInProof_4 (valuationStrictBound γ δ x) = arithmeticAction η (B.filterInProof_4 x)) ∧ ∀ l : B.L r, ∃ l' : B.L r, SiegelModularVarieties.numberFieldHeight (SiegelModularVarieties.derivationInProof γ.1) l.1 l'.1 ∧
      l'.2 = l.2.map (algebraMapIffMul η).mulVecLin ∧ (∀ N, TotalDegreeCondition l N → TotalDegreeCondition l' N) ∧ ∀ x, SubSubmoduleCondition l x → SubSubmoduleCondition l' (valuationStrictBound γ δ x) ∧
        (IntegralIdentityLogCondition l x → IntegralIdentityLogCondition l' (valuationStrictBound γ δ x)) ∧ valuationStrictBound γ δ '' submoduleSubmodule l x = submoduleSubmodule l' (valuationStrictBound γ δ x) ∧ minpolyIdentity l' (valuationStrictBound γ δ x) = minpolyIdentity l x ∧
        ∀ 𝔲, l = lieInProof_2 𝔲 x → l' = lieInProof_2 𝔲 (valuationStrictBound γ δ x)) ∧
  ∀ η ∈ B.E.subMembership 3, ∃ γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r), OptimalSubvarieties.baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, ∀ x ∈ B.X r, B.filterInProof_4 (valuationStrictBound γ δ x) = arithmeticAction η (B.filterInProof_4 x)
def MemPtsBaseVarCondition : Prop := IsAlgClosedCharZeroCondition_5 fun _ r B => ∃ (c : ℝ) (F : Set (memPts B.E.n × B.D.IsCompactIndLinearIndependentYData)), 0 < c ∧ F.Finite ∧
  ∀ x ∈ B.X r, ∃ γ, OptimalSubvarieties.baseVarInProof γ ∧ ∃ δ ∈ B.D.subMembership 3, ∃ p ∈ F, KillingFormToSubmoduleCondition p.1 p.2 c (valuationStrictBound γ δ x)
def InfinitePlaceSubgroupZModCondition : Prop := SubringBaseCondition_4 fun _ r _ _ B _ _ θ => ∀ W, AdelicGaloisAction.submoduleResidueField B.E 3 W → SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) {x ∈ B.X r | B.filterInProof_4 x ∈ W}
def InfinitePlaceIsAlgebraicCondition (S : EvenAevalIdentityValuationData) : Prop := SubringModelCondition S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', SiegelModularVarieties.F.ClosedConditionDimCondition_2 (B.X r) θ σ x x') ∧ ∀ x', SiegelModularVarieties.F.ClosedConditionDimCondition_2 (B.X r) θ σ x x' → ∃ u, (S.C B.E).SrcTgtCoreConditionToRData σ (B.filterInProof_4 x) (B.filterInProof_4 x') u

def LieMinpolyIdentityCondition : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => (∀ 𝔲, OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲 → ∀ x ∈ B.X r, IntegralIdentityLogCondition (lieInProof_2 𝔲 x) x ∧ SubSubmoduleCondition (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x ∧
    minpolyIdentity (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x = Module.finrank ℚ 𝔲 ∧ minpolyIdentity (lieInProof_2 𝔲 x) x + SiegelModularVarieties.sd (OptimalSubvarieties.rankLeMinpoly x.1) = OptimalSubvarieties.minpolyIdentity (OptimalSubvarieties.lieInProof_2 𝔲 x.1) x.1 + B.E.sd (B.filterInProof_4 x)) ∧
  ∀ (l : B.L r) x, (IntegralIdentityLogCondition l x → SubSubmoduleCondition l x ∧ ∀ z, z ∈ submoduleSubmodule l x ↔ IntegralIdentityLogCondition l z) ∧ (SubSubmoduleCondition l x → x ∈ submoduleSubmodule l x ∧ submoduleSubmodule l x ⊆ B.X r ∧
    (∀ z ∈ submoduleSubmodule l x, SubSubmoduleCondition l z ∧ submoduleSubmodule l z = submoduleSubmodule l x ∧ minpolyIdentity l z = minpolyIdentity l x ∧ ∀ 𝔲, OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 →
      minpolyIdentity (lieInProof_2 𝔲 z) z + minpolyIdentity (l ⊓ lieInProof_2 𝔲 x) x ≤ minpolyIdentity (lieInProof_2 𝔲 x) x + minpolyIdentity l x) ∧
    ∀ k, SubSubmoduleCondition k x → SubSubmoduleCondition (l ⊓ k) x ∧ submoduleSubmodule (l ⊓ k) x = submoduleSubmodule l x ∩ submoduleSubmodule k x ∧ minpolyIdentity (l ⊓ k) x ≤ minpolyIdentity l x ∧
      (submoduleSubmodule l x ⊆ submoduleSubmodule k x ↔ minpolyIdentity l x ≤ minpolyIdentity (l ⊓ k) x))
def MinpolyIdentityIsOpenCondition : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => ∀ (l : B.L r) x, SubSubmoduleCondition l x → (∃ (Ω : Set (Fin (minpolyIdentity l x) → ℂ)) (Φ : (Fin (minpolyIdentity l x) → ℂ) → B.P r),
    IsOpen Ω ∧ Convex ℝ Ω ∧ 0 ∈ Ω ∧ Φ 0 = x ∧ Φ '' Ω = submoduleSubmodule l x ∧ AnalyticOnNhd ℂ (fun w => contDiffAtEqFderiv (Φ w)) Ω ∧
    (∀ w ∈ Ω, Function.Injective (fderiv ℂ (fun w => contDiffAtEqFderiv (Φ w)) w)) ∧
    ∃ (Ξ : Fin (minpolyIdentity l x) → Pt (g + r)) (b : Fin (minpolyIdentity l x) → MatrixMvPolynomialCondition B.D.n ℂ), ∀ w, ∀ z ∈ B.X r, (w ∈ Ω ∧ Φ w = z) ↔
      (∃ k : Pt (g + r), k.det ≠ 0 ∧ SiegelModularVarieties.matrixInProof_37 z.1 * k = OptimalSubvarieties.vEqZero x.1 * fromRows 1 (∑ i, w i • Ξ i)) ∧ B.D.co x.2 z.2 = ∑ i, w i • b i) ∧
  Module.finrank ℂ (aevalNeElim (submoduleSubmodule l x) x) = minpolyIdentity l x ∧ (∀ k, SubSubmoduleCondition k x → aevalNeElim (submoduleSubmodule (l ⊓ k) x) x = aevalNeElim (submoduleSubmodule l x) x ⊓ aevalNeElim (submoduleSubmodule k x) x) ∧
  ∃ 𝒬 : Set (MvPolynomial (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n) ℂ), (∀ P ∈ 𝒬, ∀ z ∈ submoduleSubmodule l x, eval (contDiffAtEqFderiv z) P = 0) ∧
    ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => eval (contDiffAtEqFderiv x + t • Δ) P) 0 = 0) → Δ ∈ aevalNeElim (submoduleSubmodule l x) x
def IsOpenIsConnectedCondition_2 : Prop := IsAlgClosedCharZeroCondition_5 fun _ r B => ∀ (κ : Type) [Fintype κ] (Ω : Set (κ → ℂ)) (β : (κ → ℂ) → B.P r) (𝒳 : Set (Set (B.P r))),
  IsOpen Ω → IsConnected Ω → AnalyticOnNhd ℂ (fun w => contDiffAtEqFderiv (β w)) Ω → β '' Ω ⊆ B.X r → 𝒳.Countable →
  (∀ Z ∈ 𝒳, ∃ l x, SubSubmoduleCondition l x ∧ Z = submoduleSubmodule l x) → (∃ w ∈ Ω, ∀ᶠ w' in 𝓝 w, β w' ∈ ⋃₀ 𝒳) → ∃ Z ∈ 𝒳, β '' Ω ⊆ Z
def SubmoduleSubmoduleCondition_4 : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => (∀ (l : B.L r) x, SubSubmoduleCondition l x → ∃ N, TotalDegreeCondition l N) ∧ ∀ P a (c : ℝ) N, 0 < c → ∃ 𝒩 : Set (B.L r),
  𝒩.Finite ∧ ∀ l x, KillingFormToSubmoduleCondition P a c x → TotalDegreeCondition l N → (IntegralIdentityLogCondition l x → l ∈ 𝒩) ∧ (SubSubmoduleCondition l x → ∃ l' ∈ 𝒩, l'.1 ≤ l.1 ∧ l'.2 = l.2 ∧ SubSubmoduleCondition l' x ∧
    OptimalSubvarieties.submoduleSubmodule l'.1 x.1 = OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ ∀ 𝔲, OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l'.1)
def SubgroupZModSubmoduleCondition : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => ∀ (E' : Dt) e' (h : AdelicGaloisAction.SubgroupZModCondition_2 (E := E') e') (l : B.L r) 𝔮 lieInProof_139 𝔲 subInProof_23 t (x : B.P r) (x' : (B.up h).P r),
  OptimalSubvarieties.LieSubNormalizerClsData 𝔮 l.1 lieInProof_139 subInProof_23 → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 → submoduleInProof_25 l lieInProof_139 t x x' →
    minpolyIdentity (lieInProof_2 subInProof_23 x') x' + minpolyIdentity (l ⊓ lieInProof_2 𝔲 x) x = minpolyIdentity (lieInProof_2 𝔲 x) x + Module.finrank ℚ subInProof_23 ∧
    B.E.sd x'.2 + B.E.minpolyIdentity (l.2 ⊓ B.E.subDep (B.filterInProof_4 x)) (B.filterInProof_4 x) = B.E.sd (B.filterInProof_4 x) ∧ ∀ x'', submoduleInProof_25 l lieInProof_139 t x x'' → x''.2 = x'.2
def SubgroupZModMinpolyIdentityCondition : Prop := IsAlgClosedCharZeroCondition_5 fun _ r B => ∀ (l : B.L r) x (k : CoeffConstantZeroCondition B.D.n), SubSubmoduleCondition l x → (∀ a, a ∈ k ↔ AdelicGaloisAction.degreeOfEqMinpoly B.e 0 a ∈ l.2) →
  B.D.SubSubmoduleCondition k x.2 ∧ minpolyIdentity l x ≤ OptimalSubvarieties.minpolyIdentity l.1 x.1 + B.D.minpolyIdentity k x.2

def InfinitePlaceClosedCondition_3 : Prop := SubringBaseCondition_4 fun g r M 𝔲 B _ _ θ => ∀ V (Z : OptimalSubvarieties.mvPowerSeries_2 g r M 𝔲) (x : ℂ → B.P r), SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) V → MetricBallCondition x →
  (x 0).1 ∈ Z.idealMvPowerSeries → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, SubSubmoduleCondition l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) → MvPolynomialMetricCondition (1 + minpolyIdentity (l ⊓ lieInProof_2 𝔲 (x 0)) (x 0)) fun t => contDiffAtEqFderiv (x t)) →
    SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V (x 0)
def InfinitePlaceClosedCondition_2 : Prop := SubringBaseCondition_4 fun _ r M 𝔲 B _ _ θ => ∀ V, SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) V → ∀ p ∈ V,
  ¬ SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V p → OptimalSubvarieties.ThetaGaloisOrbits.MetricBallCondition_4 𝔲 {T | (T, p.2) ∈ V} p.1
def BaseMvPolynomialCondition : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => ∀ (M δ : ℕ) (κ β : Type) [Fintype κ] [Fintype β] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯 P a (c ε : ℝ),
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → 0 < c → 0 < ε → ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r)) (l : B.P r → B.L r)
    (f : β → MvPolynomial (OptimalSubvarieties.elimAddCases g r M × κ) ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, KillingFormToSubmoduleCondition P a c p ∧ IntegralIdentityLogCondition (l p) p ∧ TotalDegreeCondition (l p) N ∧ ∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ submoduleSubmodule (l p') p' ∧ ∃ x : ℂ → B.P r, MetricBallCondition x ∧ x 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ (x t)) (f k) = 0) ∧
      ∀ k, SubSubmoduleCondition k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule k p) → MvPolynomialMetricCondition (1 + minpolyIdentity (k ⊓ l p') p) fun t => contDiffAtEqFderiv (x t)

def InfinitePlaceBaseCondition (Q : ∀ (g r M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (_ : OptimalSubvarieties.distLeAdd g r M 𝔲) (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ], (MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  OptimalSubvarieties.subringInProof_10 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def StarRingEndNcardCondition : Prop := ∀ (A A' κ κ' : Type) [Fintype κ] [Fintype κ'] (X : Set A) (X' : Set A') (θ : A → κ → ℂ) (θ' : A' → κ' → ℂ) 𝒯 finiteSet,
  SiegelModularVarieties.F.ModelInProof X θ 𝒯 → SiegelModularVarieties.F.ModelInProof X' θ' finiteSet → (∃ modelInProof_54, SiegelModularVarieties.F.ModelInProof (X ×ˢ X') (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) modelInProof_54) ∧
    ∀ (K : Subfield ℂ) (W : Set (A × A')), W ⊆ X ×ˢ X' → (SiegelModularVarieties.F.ClosedImpl (X ×ˢ X') (mvPolynomialIsHomogeneous_3 (fun x (i : κ × κ') => θ x.1 i.1 * θ' x.2 i.2) K) W ↔
      ∃ 𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ), (∀ f ∈ 𝓡, OptimalSubvarieties.Over K f) ∧ ∀ p ∈ X, ∀ p' ∈ X', ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
        ((∀ f ∈ 𝓡, eval (Sum.elim (a • θ p) (b • θ' p')) f = 0) ↔ (p, p') ∈ W))
def InfinitePlaceModelCondition : Prop := InfinitePlaceBaseCondition fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, SiegelModularVarieties.F.ModelInProof (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, SiegelModularVarieties.F.ClosedImpl (B.X r) (mvPolynomialIsHomogeneous_3 (intermediateFieldIdentity 𝒟.θ θ) K) W ↔
      SiegelModularVarieties.F.ClosedImpl (B.X r) (mvPolynomialIsHomogeneous_3 (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) K) W ∧ ∀ x ∈ W, submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity 𝒟.θ θ x) ≤ OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ x) ∧
      OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ x) ≤ OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲, ⊥) x ⊆ SiegelModularVarieties.F.detLog (B.X r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) K x →
        OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ x) = OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, OptimalSubvarieties.baseVarInProof γ → ∀ δ ∈ B.D.subMembership 3, SiegelModularVarieties.F.SubInfinitePlaceBasicTagCases (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = valuationStrictBound γ δ x
def InfinitePlaceLieCondition : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => ∀ r (𝔩 : SiegelModularVarieties.Lie (g + r)) T, OptimalSubvarieties.SubSubmoduleCondition 𝔩 T →
  SiegelModularVarieties.F.ClosedImpl (OptimalSubvarieties.detEqUniv g r) (isHomogeneousIdentity (OptimalSubvarieties.co M)) (SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔩 T))
def IsCompactSubgroupCondition : Prop := IsAlgClosedCharZeroCondition_5 fun _ r B => ∀ M (l : B.L r) x, 0 < M → SubSubmoduleCondition l x → ∀ K ⊆ B.X r, IsCompact K →
  {Z | (∃ γ ∈ OptimalSubvarieties.subgroupInProof_5 _ r M, ∃ δ ∈ B.D.subMembership M, Z = valuationStrictBound γ δ '' submoduleSubmodule l x) ∧ (Z ∩ K).Nonempty}.Finite ∧ IsClosed (submoduleSubmodule l x ∩ K)
def InfinitePlaceSubfieldCondition_2 : Prop := InfinitePlaceBaseCondition fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, SubSubmoduleCondition l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ submoduleSubmodule l x, OptimalSubvarieties.finrankLeMinpoly K (intermediateFieldIdentity (OptimalSubvarieties.co M) θ z) ≤ minpolyIdentity l x
def coreCondition_5 : Prop := BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → MinpolyIdentityIsOpenCondition → InfinitePlaceModelCondition → IsCompactSubgroupCondition → InfinitePlaceSubfieldCondition_2 → MatrixOptCondition
def ValuationConditionClosureCondition : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => ∀ M c 𝒯, OptimalSubvarieties.ValuationCondition g M c 𝒯 → ∀ (l : B.L r) x, IntegralIdentityLogCondition l x →
  x ∈ closure {z ∈ submoduleSubmodule l x | (∀ c₀ k, OptimalSubvarieties.co M z.1 k / OptimalSubvarieties.co M z.1 c₀ ∈ AlgebraicNumbersImpl) ∧ B.D.FiniteDimensionalStarCondition z.2}
def AlgebraicNumbersCondition_3 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M y, 0 < M → 3 ∣ M → D.FiniteDimensionalStarCondition y → ∀ i j, C.θ M y i / C.θ M y j ∈ AlgebraicNumbersImpl
def SubgroupCanonicalHeightsCondition : Prop := LieValuationPrimesCondition_2 → BaseVarSubMembershipCondition → MemPtsBaseVarCondition → LieMinpolyIdentityCondition → MinpolyIdentityIsOpenCondition → IsOpenIsConnectedCondition_2 → SubmoduleSubmoduleCondition_4 → ModelSubmoduleSubmoduleCondition → InfinitePlaceModelCondition → MatrixOptCondition → ValuationConditionClosureCondition → AlgebraicNumbersCondition_3 → ∀ S, InfinitePlaceIsAlgebraicCondition S → IsAlgebraicSpecCondition S

def KeepKeepData {g r : ℕ} (B B' : SubmoduleFinAttributeCandData g) {E₂ : Dt} (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (𝔥 : SiegelModularVarieties.Lie ((g + g) + (r + r))) (G : CoeffConstantZeroCondition E₂.n)
    (x : B.P r) (x' : B'.P r) : Prop := OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership x.1 x'.1) ∧ E₂.IntegralIdentityLogCondition G (AdelicGaloisAction.degreeOfEqMinpoly e₂ (B.filterInProof_4 x) (B'.filterInProof_4 x'))
def MeasurableSpaceMeasureCondition : Prop := ∀ g r (B B' : SubmoduleFinAttributeCandData g) (B₂ : SubmoduleFinAttributeCandData (g + g)) e (E₂ : Dt) e₂, AdelicGaloisAction.SubgroupZModCondition_2 (E := B₂.D) e → AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ →
  (∀ x ∈ B.X r, ∀ (k : B'.L r) x', SubSubmoduleCondition k x' → ∃ k₂ : B₂.L (r + r), let j := fun z : B'.P r => (OptimalSubvarieties.boundedDegreeMembership x.1 z.1, AdelicGaloisAction.degreeOfEqMinpoly e x.2 z.2)
    SubSubmoduleCondition k₂ (j x') ∧ submoduleSubmodule k₂ (j x') = j '' submoduleSubmodule k x' ∧ minpolyIdentity k₂ (j x') = minpolyIdentity k x') ∧ ∃ c : ℕ,
  ∀ G : CoeffConstantZeroCondition E₂.n, ∃ U : CoeffConstantZeroCondition B₂.E.n, (∀ N y, E₂.SubSubmoduleCondition G y → E₂.MatrixSubmoduleCondition G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.MatrixSubmoduleCondition U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), IntegralIdentityLogCondition (B := B₂) (𝔥, U) (OptimalSubvarieties.boundedDegreeMembership x.1 x'.1, AdelicGaloisAction.degreeOfEqMinpoly e x.2 x'.2) ↔ KeepKeepData B B' e₂ 𝔥 G x x'
def InfinitePlaceSubfieldCondition : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun M => 3 ∣ M → ∀ r 𝔲 subInProof_188 (𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲) (onBaseInProof : OptimalSubvarieties.distLeAdd g r M subInProof_188) (B B' : SubmoduleFinAttributeCandData g) (E₂ : Dt) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) (θ' : MatrixMvPolynomialCondition B'.D.n ℝ → κ' → ℂ) 𝒯 finiteSet (K : Subfield ℂ),
  AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' finiteSet → AlgebraicNumbersImpl ≤ K → (∀ y, B.D.FiniteDimensionalStarCondition y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.FiniteDimensionalStarCondition y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 Y → ∃ T T', Y = OptimalSubvarieties.boundedDegreeMembership T T' ∧
    ∀ Z ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g subInProof_188) T', OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (OptimalSubvarieties.boundedDegreeMembership Z Z')) →
  SiegelModularVarieties.F.ClosedImpl (B.X r ×ˢ B'.X r) (mvPolynomialIsHomogeneous_3 (fun x (i : _ × _) => intermediateFieldIdentity 𝒟.θ θ x.1 i.1 * intermediateFieldIdentity onBaseInProof.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ fixedFieldMemIcc M {p.1}, ∃ z' ∈ fixedFieldMemIcc M {p.2}, KeepKeepData B B' e₂ 𝔥 G z z'}
def IntCardCondition : Prop := IsAlgClosedSubmoduleCondition → BaseVarSubMembershipCondition → MemPtsBaseVarCondition → LieMinpolyIdentityCondition → IsOpenIsConnectedCondition_2 → ModelSubmoduleSubmoduleCondition → InfinitePlaceModelCondition → MatrixOptCondition → MeasurableSpaceMeasureCondition → InfinitePlaceClosedCondition_3 → BaseMvPolynomialCondition → ClosedDimCondition_2 ∧ AevalIdentityIsAlgebraicCondition

structure toLexInProof (g M : ℕ) where
  r : ℕ
  𝔲 : OptimalSubvarieties.Sub r
  𝒟 : OptimalSubvarieties.distLeAdd g r M 𝔲
  B : SubmoduleFinAttributeCandData g
section
variable (S : EvenAevalIdentityValuationData) {g M : ℕ} (a : toLexInProof g M)
abbrev toLexInProof.θ := intermediateFieldIdentity a.𝒟.θ ((S.C a.B.D).θ M)
def toLexInProof.idealMvPolynomial_6 (c : ℕ) (p : a.B.P a.r) : Prop := OptimalSubvarieties.ThetaGaloisOrbits.SubValuationSubringCondition a.𝔲 c p.1 ∨ H.MatrixDerivationCondition a.B.D p.2 c
structure AddSubgroupDiffDifferentiableData where
  𝒯 : Finset (Finset (Fin a.𝒟.n × Fin ((S.C a.B.D).r M)))
  ζ : ℂ
  model : SiegelModularVarieties.F.ModelInProof (a.B.X a.r) (a.θ S) 𝒯
  spec : SiegelModularVarieties.F.Spec (a.B.X a.r) (a.θ S) (subMembershipSubalgebra M a.𝔲) (aevalIdentity_2 M a.𝔲) (EncArrTopEncData M) ζ
  alg : IsAlgebraic ℚ ζ
  orbit : SiegelModularVarieties.F.ClosedDimCondition (a.B.X a.r) (a.θ S) (aevalIdentity_2 M a.𝔲) (EncArrTopEncData M)
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → SiegelModularVarieties.F.ClosedImpl (a.B.X a.r) (mvPolynomialIsHomogeneous_3 (a.θ S) K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    SiegelModularVarieties.F.IntermediateFieldFiniteDimensional K d (a.θ S p) → ¬ SiegelModularVarieties.F.ClosedConditionDimCondition (a.B.X a.r) (a.θ S) (aevalIdentity_2 M a.𝔲) V p → EncArrTopEncData M (aevalIdentity_2 M a.𝔲 p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : _), (∀ t ∈ K, σ t = t) ∧ SiegelModularVarieties.F.ClosedConditionDimCondition_2 (a.B.X a.r) (a.θ S) σ p p' ∧ a.idealMvPolynomial_6 c p'
variable {S a}
def AddSubgroupDiffDifferentiableData.aevalIdentity_2 (f : AddSubgroupDiffDifferentiableData S a) : FinModelModelPData := ⟨_, _, _, _, _, _, _, _, _, a.idealMvPolynomial_6, f.model, f.spec, f.alg, f.orbit, f.arith⟩
end
def FrameElimCondition_2 (Q : ∀ (S : EvenAevalIdentityValuationData) (g M : ℕ), (∀ a : toLexInProof g M, AddSubgroupDiffDifferentiableData S a) → toLexInProof g M → Prop) : Prop :=
  ∀ (S : EvenAevalIdentityValuationData) g, SiegelModularVarieties.PrimesPminLogPminData fun M => 3 ∣ M → ∀ f a, Q S g M f a
def InfinitePlaceSubgroupZModCondition_2 : Prop := FrameElimCondition_2 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, SubSubmoduleCondition l x₀ → OptimalSubvarieties.detNeAlgebraMap g a.𝔲 ≤ l.1 →
  ∃ 𝔮 lieInProof_139 subInProof_23 ptrInProof t, ∃ (E' : Dt), ∃ e', ∃ h : AdelicGaloisAction.SubgroupZModCondition_2 (E := E') e', OptimalSubvarieties.LieSubNormalizerClsData 𝔮 l.1 lieInProof_139 subInProof_23 ∧
    (∀ x, SubSubmoduleCondition l x → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 x.1 ∧ minpolyIdentity l x = minpolyIdentity l x₀ ∧ ∃ x', submoduleInProof_25 l lieInProof_139 t x x') ∧
    ∃ R : (f a).aevalIdentity_2.ValuationSubmonoidCondition (f ⟨a.r, subInProof_23, ptrInProof, a.B.up h⟩).aevalIdentity_2, R.lam + Module.finrank ℚ a.𝔲 = minpolyIdentity l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ fixedFieldMemIcc M {p}, ∃ x' ∈ fixedFieldMemIcc (B := a.B.up h) M {p'}, submoduleInProof_25 l lieInProof_139 t x x'
def AevalIdentitySubmoduleCondition : Prop := FrameElimCondition_2 fun _ _ _ f a => IntermediateFieldDisjointCondition (fun a => (f a).aevalIdentity_2) a
def AevalIdentitySubmoduleCondition_3 : Prop := FrameElimCondition_2 fun _ _ _ f a => LamIsAlgebraicCondition (fun a => (f a).aevalIdentity_2) a
def AevalIdentitySubmoduleCondition_2 : Prop := FrameElimCondition_2 fun _ _ _ f a => SubfieldAlgebraicIndependent (fun a => (f a).aevalIdentity_2) a
def InfinitePlaceSubmoduleCondition : Prop := SubringBaseCondition_4 fun _ r M 𝔲 B _ _ θ => SiegelModularVarieties.F.ClosedConditionIsLeastCondition (B.X r) (isHomogeneousIdentity θ) (submoduleInProof_61 M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
def ClsConditionCondition : Prop := BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → SubgroupZModSubmoduleCondition → MatrixOptCondition → InfinitePlaceSubmoduleCondition → ClosedConditionSubmoduleCondition_3 → InfinitePlaceSubgroupZModCondition_2 → AevalIdentitySubmoduleCondition
def ClsConditionCondition_4 : Prop := LieValuationPrimesCondition_2 → BaseVarSubMembershipCondition → MemPtsBaseVarCondition → LieMinpolyIdentityCondition → SubmoduleSubmoduleCondition_4 → SubgroupZModSubmoduleCondition → MatrixOptCondition → (∀ S, InfinitePlaceIsAlgebraicCondition S) → InfinitePlaceSubgroupZModCondition_2 → AevalIdentitySubmoduleCondition_3
def ClsConditionCondition_3 : Prop := LieMinpolyIdentityCondition → StarRingEndNcardCondition → InfinitePlaceModelCondition → MatrixOptCondition → AevalIdentitySubmoduleCondition_2
def ClsConditionCondition_2 : Prop := SubringPullCondition → ClsCondition → AevalIdentitySubmoduleCondition → AevalIdentitySubmoduleCondition_3 → AevalIdentitySubmoduleCondition_2 → BallConditionCondition_2
end MixedShimura

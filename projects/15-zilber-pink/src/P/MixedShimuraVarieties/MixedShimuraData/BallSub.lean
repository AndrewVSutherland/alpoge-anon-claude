import P.MixedShimuraVarieties.MixedShimuraData.Datum
import P.PureShimuraVarieties.GeneralPosition.YU
import P.SiegelThetaBounds.ThetaMapImages.CanonicalHeights
import P.SiegelModularVarieties.LieNormalizers.TSub

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter
open SiegelModularVarieties (Pt PrimesPminLogPminData IdealIndRenameBindData MvPolynomialMetricCondition existsNeZeroInjective)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition SubValuationSubringCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def SubalgebraNumberFieldCondition_2 {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) (k : snocLast) (ξ : Fin (C.r 3) × Fin (C.r 3) → k) : Prop :=
  C.subalgebraInProof k y ∧ ∀ i, (ξ i : ℂ) = rtImpl (C.θ 3 y) i
def NumberFieldSubalgebraCondition_4 (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : snocLast) [NumberField k] ξ, SubalgebraNumberFieldCondition_2 (S.C D) y k ξ →
  (S.C D).subalgebraInProof k y' → H.MatrixDerivationCondition D y (A ^ c) ∨ submoduleInProof_3 k (fun O => H.notInPrime (S.C D) y O ∨
    (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y')) O ∧ y' ∉ fixedFieldMemIcc (D.subMembership 3) {y})) (ht ξ / A + A ^ c)
def NumberFieldSubmoduleCondition_5 (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℝ, ∀ y (k : snocLast) [NumberField k] ξ (t : ℝ), SubalgebraNumberFieldCondition_2 (S.C D) y k ξ →
  submoduleInProof_3 k (H.notInPrime (S.C D) y) t → ht ξ ≤ c * (logDiscr_2 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def NumberFieldLamCondition_2 : Prop := ∃ c : ℝ, ∀ (K k : snocLast) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = OptimalSubvarieties.ThetaGaloisOrbits.numberFieldHeight K ξ \ {ξ} →
  (∀ finiteIndexInProof ∈ T, ∀ (k' : snocLast) [NumberField k'], k ≤ k' → (∀ i, finiteIndexInProof i ∈ k') → submoduleInProof_3 k' (NotInPrimeSubalgebraCondition ξ finiteIndexInProof) (lam finiteIndexInProof)) →
    logDiscr_2 k ≤ logDiscr_2 K + c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ finiteIndexInProof ∈ T, lam finiteIndexInProof
def mulIdentity (D : Dt) (X : ℝ) (y y' : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  ∃ (U : CoeffConstantZeroCondition D.n) (N : ℕ), D.valuationPrimes U y ∧ U ≤ D.subDep y ∧ D.MatrixSubmoduleCondition U N ∧ (N : ℝ) ≤ X ∧ y' ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y)
def NumberFieldSubalgebraCondition_10 (S : EvenAevalIdentityValuationData) : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : snocLast) [NumberField k₀] [NumberField k],
  (S.C D).subalgebraInProof k₀ y → k₀ ≤ k → (S.C D).subalgebraInProof k y' → mulIdentity D (A ^ c) y y' ∨
    submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y'))) (logDiscr_2 k₀ / A + (A + Module.finrank ℚ k) ^ c)
def SubgroupZModModelCondition_7 : Prop := SubmoduleIsHomogeneousCondition → LieDerivationCondition → LieValuationPrimesCondition_2 → AdelicGaloisAction.modelInProof_2 → AdelicGaloisAction.K → AdelicGaloisAction.SubmoduleSubmoduleCondition_2 → AdelicGaloisAction.LieCastCondition → AdelicGaloisAction.T2Impl → AdelicGaloisAction.SpanBoundArithmeticActionCondition → AdelicGaloisAction.ArithmeticActionSpanBoundCondition → AdelicGaloisAction.PrimesIntegralIdentityCondition → AdelicGaloisAction.MatrixCondition_3 → AdelicGaloisAction.ValuationPrimesExpSymCondition →
  NumberFieldLamCondition_2 → ∀ S, NumberFieldSubalgebraCondition_4 S → NumberFieldSubmoduleCondition_5 S → NumberFieldSubalgebraCondition_10 S

structure SubmoduleFinAttributeCandData (g : ℕ) where
  (D DsImpl E : Dt)
  ρ : MatrixMvPolynomialCondition DsImpl.n ℚ →ₗ[ℚ] SiegelModularVarieties.matrixSymplecticGroup g ℚ
  π : Pt g → MatrixMvPolynomialCondition DsImpl.n ℝ
  e : Fin DsImpl.n ⊕ Fin D.n ≃ Fin E.n
  singleIdentity_6 : AdelicGaloisAction.InjectiveLinearMapCondition DsImpl ρ π
  prodIdentity_2 : AdelicGaloisAction.SubgroupZModCondition_2 e
namespace SubmoduleFinAttributeCandData
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (B : SubmoduleFinAttributeCandData g)
abbrev P (r : ℕ) := Pt (g + r) × MatrixMvPolynomialCondition B.D.n ℝ
def X (r : ℕ) : Set (B.P r) := OptimalSubvarieties.detEqUniv g r ×ˢ B.D.X
def filterInProof_4 (x : B.P r) : MatrixMvPolynomialCondition B.E.n ℝ := AdelicGaloisAction.degreeOfEqMinpoly B.e (B.π (OptimalSubvarieties.rankLeMinpoly x.1)) x.2
abbrev L (r : ℕ) := SiegelModularVarieties.Lie (g + r) × CoeffConstantZeroCondition B.E.n
variable {B}
def submoduleSubmodule (l : B.L r) (x : B.P r) : Set (B.P r) := {z | z.1 ∈ OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ B.filterInProof_4 z ∈ B.E.submoduleSubmodule l.2 (B.filterInProof_4 x)}
def SubSubmoduleCondition (l : B.L r) (x : B.P r) : Prop := OptimalSubvarieties.SubSubmoduleCondition l.1 x.1 ∧ B.E.SubSubmoduleCondition l.2 (B.filterInProof_4 x)
def IntegralIdentityLogCondition (l : B.L r) (x : B.P r) : Prop := OptimalSubvarieties.IntegralIdentityLogCondition l.1 x.1 ∧ B.E.IntegralIdentityLogCondition l.2 (B.filterInProof_4 x)
def TotalDegreeCondition (l : B.L r) (N : ℕ) : Prop := OptimalSubvarieties.TotalDegreeCondition l.1 N ∧ ∃ N' ≤ N, B.E.MatrixSubmoduleCondition l.2 N'
def minpolyIdentity (l : B.L r) (x : B.P r) : ℕ := OptimalSubvarieties.minpolyIdentity (l.1 ⊓ LieSubalgebra.lieSpan ℚ _ {A | OptimalSubvarieties.LowLieCondition A ∧ OptimalSubvarieties.coeffMembership A = 0}) x.1 +
  B.E.minpolyIdentity (l.2 ⊓ Submodule.span ℚ {a | ∃ A ∈ l.1, OptimalSubvarieties.coeffMembership A = B.ρ fun i => a (B.e (.inl i))}) (B.filterInProof_4 x)
def lieInProof_2 (𝔲 : OptimalSubvarieties.Sub r) (x : B.P r) : B.L r := (OptimalSubvarieties.lieInProof_2 𝔲 x.1, B.E.subDep (B.filterInProof_4 x))
def fixedFieldMemIcc (M : ℕ) (W : Set (B.P r)) : Set (B.P r) :=
  {z | ∃ γ ∈ OptimalSubvarieties.subgroupInProof_5 g r M, ∃ δ ∈ B.D.subMembership M, ∃ x ∈ W, z = (SiegelModularVarieties.arithmeticActionImpl γ.1 x.1, arithmeticAction δ x.2)}
def intermediateFieldIdentity {κ κ' : Type} (θ : Pt (g + r) → κ → ℂ) (θ' : MatrixMvPolynomialCondition B.D.n ℝ → κ' → ℂ) (x : B.P r) (i : κ × κ') : ℂ := θ x.1 i.1 * θ' x.2 i.2
def subMembershipSubalgebra (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, IntegralIdentityLogCondition l x ∧ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 ∧ S = fixedFieldMemIcc M (submoduleSubmodule l x)
def submoduleInProof_61 (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, SubSubmoduleCondition l x ∧ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 ∧ S = fixedFieldMemIcc M (submoduleSubmodule l x)
def aevalIdentity_2 (M : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (x : B.P r) : Set (B.P r) := fixedFieldMemIcc M (submoduleSubmodule (lieInProof_2 𝔲 x) x)
def EncArrTopEncData (M : ℕ) (S : Set (B.P r)) (N : ℕ) : Prop := ∃ l x, IntegralIdentityLogCondition l x ∧ TotalDegreeCondition l N ∧ S = fixedFieldMemIcc M (submoduleSubmodule l x)
def MetricBallCondition (x : ℂ → B.P r) : Prop := OptimalSubvarieties.MetricBallCondition_3 (fun t => (x t).1) ∧ SiegelModularVarieties.OpensDifferentiableAtToMulData (fun t => B.D.co B.D.y₀ (x t).2) ∧
  (∀ t ∈ Metric.ball (0 : ℂ) 1, (x t).2 ∈ B.D.X) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, x t ≠ x 0
end SubmoduleFinAttributeCandData
open SubmoduleFinAttributeCandData
def SubringBaseCondition_4 (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  OptimalSubvarieties.subringInProof_10 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (intermediateFieldIdentity 𝒟.θ θ)
def SubringModelCondition (S : EvenAevalIdentityValuationData) (Q : ∀ (g r _M : ℕ) (_ : OptimalSubvarieties.Sub r) (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  OptimalSubvarieties.subringInProof_10 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : SubmoduleFinAttributeCandData g, Q g r M 𝔲 B _ (intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ M))
def ModelSubmoduleSubmoduleCondition : Prop := SubringBaseCondition_4 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, SiegelModularVarieties.F.ModelInProof (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, IdealIndRenameBindData (θ x) (θ z) ↔ z ∈ fixedFieldMemIcc M (submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap _ 𝔲, ⊥) x)
def MatrixOptCondition : Prop := SubringBaseCondition_4 fun g r M 𝔲 B _ _ θ => ∀ l x, SubSubmoduleCondition l x → OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 →
  SiegelModularVarieties.F.Subvariety (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) ∧
    SiegelModularVarieties.F.dim (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (fixedFieldMemIcc M (submoduleSubmodule l x)) + Module.finrank ℚ 𝔲 = minpolyIdentity l x
def BaseMetricCondition : Prop := ∀ g, PrimesPminLogPminData fun M => 3 ∣ M → ∀ r (B : SubmoduleFinAttributeCandData g) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, MetricBallCondition x → (∀ t ∈ Metric.ball (0 : ℂ) 1, intermediateFieldIdentity (OptimalSubvarieties.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, SubSubmoduleCondition l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ submoduleSubmodule l (x 0)) ∧ ∀ a b,
    MvPolynomialMetricCondition a (fun t => Sum.elim (existsNeZeroInjective (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    MvPolynomialMetricCondition b (fun t => SiegelModularVarieties.F.totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ (x t)) → minpolyIdentity l (x 0) + 1 ≤ a + b
def ClosedConditionSubmoduleCondition_3 : Prop := SubringBaseCondition_4 fun g r M 𝔲 B _ _ θ => ∀ V, SiegelModularVarieties.F.Subvariety (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, SiegelModularVarieties.F.Optimal (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (submoduleInProof_61 M 𝔲) V W → ∃ l ∈ 𝒰, ∃ x, SubSubmoduleCondition l x ∧ OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1 ∧
    IsLeast {Z | submoduleInProof_61 M 𝔲 Z ∧ W ⊆ Z} (fixedFieldMemIcc M (submoduleSubmodule l x))
def ClosedDimCondition_2 : Prop := SubringBaseCondition_4 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), SiegelModularVarieties.F.ClosedImpl (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ SiegelModularVarieties.F.dim (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (aevalIdentity_2 M 𝔲 p) = k ∧ OptimalSubvarieties.ThetaGaloisOrbits.LieTCondition 𝔲 N s.1 p.1 ∧ mulIdentity B.E N (B.filterInProof_4 p) (B.filterInProof_4 s)) →
    (∀ p ∈ F, ∀ q ∈ F, IdealIndRenameBindData (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V p
def AevalIdentityIsAlgebraicCondition : Prop := SubringBaseCondition_4 fun _ r M 𝔲 B _ _ θ => SiegelModularVarieties.F.ClosedDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) (EncArrTopEncData M)
def IsAlgebraicSpecCondition (S : EvenAevalIdentityValuationData) : Prop := SubringModelCondition S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ SiegelModularVarieties.F.Spec (B.X r) θ (subMembershipSubalgebra M 𝔲) (aevalIdentity_2 M 𝔲) (EncArrTopEncData M) ζ
def SubfieldFiniteDimensionalCondition (S : EvenAevalIdentityValuationData) : Prop := SubringModelCondition S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  SiegelModularVarieties.F.ClosedImpl (B.X r) (SiegelModularVarieties.F.mvPolynomialIsHomogeneous_3 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, SiegelModularVarieties.F.IntermediateFieldFiniteDimensional K d (θ p) →
    ¬ SiegelModularVarieties.F.ClosedConditionDimCondition (B.X r) θ (aevalIdentity_2 M 𝔲) V p → EncArrTopEncData M (aevalIdentity_2 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      SiegelModularVarieties.F.ClosedConditionDimCondition_2 (B.X r) θ σ p p' ∧ (SubValuationSubringCondition 𝔲 c p'.1 ∨ H.MatrixDerivationCondition B.D p'.2 c)
def BallCondition (S : EvenAevalIdentityValuationData) : Prop := SubringModelCondition S fun _ r M 𝔲 B _ _ θ => SiegelModularVarieties.F.ClosedConditionCondition_2 (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity θ) (subMembershipSubalgebra M 𝔲)
def BallConditionCondition_2 : Prop := ModelSubmoduleSubmoduleCondition → MatrixOptCondition → ClosedConditionSubmoduleCondition_3 → AevalIdentityIsAlgebraicCondition → ∀ S, IsAlgebraicSpecCondition S → SubfieldFiniteDimensionalCondition S → BallCondition S
def BallConditionCondition : Prop := ModelSubmoduleSubmoduleCondition → MatrixOptCondition → (∃ S, BallCondition S) → ZilberPink
def BallCondition_2 : Prop := (∃ S, ContainsSpecialLinearCondition S) → ZilberPink
end MixedShimura

import P.MixedShimuraVarieties.MixedShimuraData.ArithX
import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.SiegelModularVarieties.ArithmeticSubgroupGrowth.StabEqv
import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleFieldHscalarCondition
import P.SiegelModularVarieties.UniformizingMaps.InlInrSymConditionCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData MvPolynomialMetricCondition idealMvPowerSeries_2)
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 sym SubmoduleSubmonoidMatrixCondition_5)
open SiegelModularVarieties.F (isHomogeneousIdentity totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus IooCarrierCondition submonoidMatrix MatrixSubmodulePosIsConnectedData MvPolynomialSubgroupMemZeroLocusData inrIdentitySubmodule castMatrixMatrix)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure AddSubmonoidAevalCondition {g : ℕ} (B : SubmoduleFinAttributeCandData g) (r L M : ℕ) where
  c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData B.D
  ε : OptimalSubvarieties.subgroupInProof_5 g r L →* ℤˣ
  a : OptimalSubvarieties.subgroupInProof_5 g r L × B.D.subMembership M → (matrixInProof_34 (g + r) ⊕ Fin c.N → ℂ) → matrixInProof_34 (g + r) ⊕ Fin c.N → ℂ
  ρ : OptimalSubvarieties.subgroupInProof_5 g r L × B.D.subMembership M →* Matrix (idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) (idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) ℤ
  (TotalDegreeValuationSubringCondition matrixInProof_24 : Matrix (idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) (idealMvPowerSeries_2 (g + r) ⊕ Fin B.D.n) (MvPolynomial (matrixInProof_34 (g + r) ⊕ Fin c.N) ℂ))
  op : IsOpen {v : matrixInProof_34 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ OptimalSubvarieties.UniformizingMaps.submoduleZModIdentity g r ∧ v ∘ .inr ∈ c.Ω}
  law : ∀ v ∈ {v : matrixInProof_34 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ OptimalSubvarieties.UniformizingMaps.submoduleZModIdentity g r ∧ v ∘ .inr ∈ c.Ω}, a 1 v = v ∧ ∀ γ,
    a γ v ∈ {v : matrixInProof_34 (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ OptimalSubvarieties.UniformizingMaps.submoduleZModIdentity g r ∧ v ∘ .inr ∈ c.Ω} ∧ AnalyticAt ℂ (a γ) v ∧
      ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : matrixInProof_24 * TotalDegreeValuationSubringCondition = 1 ∧ fromBlocks (fromBlocks 0 0 0 1 : SiegelModularVarieties.matrixSymplecticGroup (g + r) ℂ) 0 0 (B.D.natDegreeNeEval_2 B.D.y₀) *
    fromBlocks (fromBlocks 0 0 0 1 : SiegelModularVarieties.matrixSymplecticGroup (g + r) ℂ) 0 0 (B.D.natDegreeNeEval_2 B.D.y₀) = fromBlocks (fromBlocks 0 0 0 1) 0 0 (B.D.natDegreeNeEval_2 B.D.y₀)
  ha : ∀ γ v, a γ v = Sum.elim (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1.1 (v ∘ .inl)) (c.cd (arithmeticAction γ.2.1 (c.pt (v ∘ .inr)))) ∧
    ρ γ = fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1
  hT : ∀ v, TotalDegreeValuationSubringCondition.map (eval v) = fromBlocks (fromBlocks 1 (sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (c.B *ᵥ v ∘ .inr)) ∧
    matrixInProof_24.map (eval v) = fromBlocks (fromBlocks 1 (-sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (-(c.B *ᵥ v ∘ .inr)))
section
variable {g r L M : ℕ} {B : SubmoduleFinAttributeCandData g} (G : AddSubmonoidAevalCondition B r L M)
abbrev AddSubmonoidAevalCondition.aMemIntermediateField : MatrixMvPolynomialMatrixZeroLocus := ⟨_, _, _, _, G.a, G.ρ, G.TotalDegreeValuationSubringCondition, G.matrixInProof_24, _, G.op, G.law, G.inv⟩
def AddSubmonoidAevalCondition.mvPolynomialEqAeval (v : matrixInProof_34 (g + r) ⊕ Fin G.c.N → ℂ) : B.P r := (sym (v ∘ .inl), G.c.pt (v ∘ .inr))
end
def BaseConditionCondition_4 (Q : ∀ (g r L M : ℕ) (B : SubmoduleFinAttributeCandData g), AddSubmonoidAevalCondition B r L M → Prop) : Prop := ∀ g, SiegelModularVarieties.PrimesPminLogPminData fun L => ∀ r M B G, 3 ∣ L → 0 < M → 3 ∣ M → Q g r L M B G
def BaseCondition_6 : Prop := ∀ g r L M (B : SubmoduleFinAttributeCandData g) ε, ∃ G : AddSubmonoidAevalCondition B r L M, G.ε = ε
def BaseSubmonoidMatrixCondition : Prop := ∀ g r L M M' (B : SubmoduleFinAttributeCandData g) c₀ (X : OptimalSubvarieties.UniformizingMaps.MatrixIsOpenConvexIsConnectedData g r M' L c₀) (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ) 𝒯 k₀,
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → ∀ x ∈ B.X r, SiegelModularVarieties.SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg x.1 ∈ X.U.Ω → θ x.2 k₀ ≠ 0 →
  ∃ (G : AddSubmonoidAevalCondition B r L M) (U : IooCarrierCondition G.aMemIntermediateField (Fin X.n ⊕ Option κ)) (v₁ : _) (C : submonoidMatrix U v₁), G.mvPolynomialEqAeval v₁ = x ∧ U.Γ = ⊤ ∧ MonodromyFramework.SubmoduleLiftCondition U ∧
    (∃ P, MonodromyFramework.IsPrimeMvPolynomialCondition_2 U P) ∧ (∀ v ∈ U.Ω, v ∘ .inl ∈ X.U.Ω ∧ U.x v ∘ .inl = X.U.x (v ∘ .inl) ∧ θ (G.mvPolynomialEqAeval v).2 k₀ ≠ 0 ∧
      ∀ k, U.x v (.inr (some k)) = totalDegreeEqAeval θ k₀ (G.mvPolynomialEqAeval v).2 k) ∧ (∀ p, ∃ k, C.f (.inr p) = .inr (some k)) ∧
    (∀ p, C.f (.inl p) = .inl (X.C.f p)) ∧ ∀ v ∈ C.W, ∃ Y, C.G v = fromBlocks (X.C.subgroupInProof_15 (v ∘ .inl)) 0 0 Y
def FilterFromBlocksCondition : Prop := BaseConditionCondition_4 fun _ _ _ _ B G => ∃ R : H.PrImpl B.E G.aMemIntermediateField, ∀ j v, R.pt j v = B.filterInProof_4 (G.mvPolynomialEqAeval v)
def FromBlocksCoeffMembershipCondition : Prop := BaseConditionCondition_4 fun g _ _ _ B G => ∃ R : MatrixSubmodulePosIsConnectedData G.aMemIntermediateField ((idealMvPowerSeries_2 g ⊕ Fin B.D.n) ⊕ Unit),
  (∀ γ, R.ρ γ = fromBlocks (fromBlocks (OptimalSubvarieties.coeffMembership γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
    ∀ v, R.K v = fromBlocks (fromBlocks (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly (G.mvPolynomialEqAeval v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.mvPolynomialEqAeval v).2)) 0 0 0
def MvPolynomialSubmoduleCondition_10 : Prop := BaseConditionCondition_4 fun _ _ _ _ B G => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (inrIdentitySubmodule G.aMemIntermediateField d e)) Γ
  (𝔥 : Submodule ℂ (MonodromyFramework.matrixSymplecticGroup G.aMemIntermediateField ℂ)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S → SubmoduleSubmonoidMatrixCondition_5 𝔥 → (∀ γ ∈ Γ, SiegelModularVarieties.SequenceOfBlowupsCondition.NotInPrimeSubalgebraCondition 𝔥 (castMatrixMatrix ℂ γ)) →
  (∀ b ∈ 𝔥, b.toBlocks₁₂ = 0 ∧ b.toBlocks₂₁ = 0) → ∃ U : CoeffConstantZeroCondition B.E.n, (∀ p ∈ S, B.E.valuationPrimes U (B.filterInProof_4 (G.mvPolynomialEqAeval p.2.1)) ∧
    ∀ q ∈ S, B.filterInProof_4 (G.mvPolynomialEqAeval q.2.1) ∈ B.E.submoduleSubmodule U (B.filterInProof_4 (G.mvPolynomialEqAeval p.2.1))) ∧
    ∀ a, AdelicGaloisAction.degreeOfEqMinpoly B.e 0 a ∈ U → fromBlocks 0 0 0 ((ad B.D.L ℚ a).map (Rat.cast : ℚ → ℂ)) ∈ 𝔥
def SymConditionCondition : Prop := MonodromyFramework.MvPolynomialIsConnectedCondition_2 → H.MvPolynomialIsConnectedCondition_3 → FilterFromBlocksCondition → FromBlocksCoeffMembershipCondition → MvPolynomialSubmoduleCondition_10
def SubmoduleConditionUniformBounds_2 : Prop := OptimalSubvarieties.UniformizingMaps.SymCondition → OptimalSubvarieties.UniformizingMaps.SubfieldAddSubmonoidCondition → MonodromyFramework.SubmoduleSubmonoidMatrixCondition → MonodromyFramework.SubmoduleSubmonoidMatrixCondition_2 → MonodromyFramework.SubmoduleSubmonoidMatrixCondition_3 → MonodromyFramework.SubringPullCondition → LieMinpolyIdentityCondition → IsOpenIsConnectedCondition_2 → SubgroupZModMinpolyIdentityCondition → BaseSubmonoidMatrixCondition → MvPolynomialSubmoduleCondition_10 → BaseMetricCondition

def SubmoduleMatrixCondition_21 : Prop := InfinitePlaceBaseCondition fun g r M _ _ B κ _ θ => ∃ L, ∃ G : AddSubmonoidAevalCondition B r L M, ∀ x₁ ∈ B.X r, ∃ (c₀ : OptimalSubvarieties.elimAddCases g r M × κ) (m : ℕ) (e : OptimalSubvarieties.elimAddCases g r M × κ → Fin m)
  (Ω : Set (MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField)) (φ : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField → Fin m → ℂ) (H : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField → MonodromyFramework.matrixSymplecticGroup G.aMemIntermediateField ℂ) (X : MonodromyFramework.matrixInProof_34 G.aMemIntermediateField → MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField → MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField)
  (a : MonodromyFramework.matrixInProof_34 G.aMemIntermediateField → Fin m → MvPolynomial (Fin m) ℂ) (C : MonodromyFramework.matrixInProof_34 G.aMemIntermediateField → MonodromyFramework.matrixSymplecticGroup G.aMemIntermediateField (MvPolynomial (Fin m) ℂ)) (h : B.P r → ℂ),
  h ∈ isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co L) θ) ∧ h x₁ ≠ 0 ∧ Ω = {v ∈ G.aMemIntermediateField.X | h (G.mvPolynomialEqAeval v) ≠ 0} ∧ AnalyticOnNhd ℂ φ Ω ∧
  (∀ z, (∀ f, (∀ v ∈ Ω, eval (φ v) f = 0) → eval z f = 0) → z ∈ φ '' Ω) ∧ ∀ v ∈ Ω, intermediateFieldIdentity (OptimalSubvarieties.co M) θ (G.mvPolynomialEqAeval v) c₀ ≠ 0 ∧
    φ v ∘ e = totalDegreeEqAeval (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) c₀ (G.mvPolynomialEqAeval v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧ MonodromyFramework.MatrixInProof_2 v (H v)⁻¹ ∧
    (H v).toBlocks₁₂ = 0 ∧ (H v).toBlocks₂₁ = 0 ∧ (∀ z, ∃ s : MonodromyFramework.matrixInProof_34 G.aMemIntermediateField → ℂ, z = ∑ k, s k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => φ v o) v (X k v) = eval (φ v) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((C k).map (eval (φ v)) * H v) p q
def ClosedConditionSubmoduleCondition_2 : Prop := InfinitePlaceBaseCondition fun _ r M _ _ B _ _ θ => ∀ V, SiegelModularVarieties.F.Subvariety (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, SiegelModularVarieties.F.Optimal (B.X r) (isHomogeneousIdentity (intermediateFieldIdentity (OptimalSubvarieties.co M) θ)) (submoduleInProof_61 M ⊥) V W → ∃ l ∈ 𝒰, ∃ x, SubSubmoduleCondition l x ∧
    IsLeast {Z | submoduleInProof_61 M ⊥ Z ∧ W ⊆ Z} (fixedFieldMemIcc M (submoduleSubmodule l x))
def MatrixConditionCondition_15 : Prop := G.MatrixCondition_13 → BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → MinpolyIdentityIsOpenCondition → IsOpenIsConnectedCondition_2 → InfinitePlaceModelCondition → MatrixOptCondition → InfinitePlaceSubmoduleCondition → InfinitePlaceSubfieldCondition → BaseSubmonoidMatrixCondition → BaseMetricCondition → SubmoduleMatrixCondition_21 → ClosedConditionSubmoduleCondition_2
def UniqCondition : Prop := BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → IsOpenIsConnectedCondition_2 → InfinitePlaceModelCondition → MatrixOptCondition → InfinitePlaceSubmoduleCondition → ClosedConditionSubmoduleCondition_2 → ClosedConditionSubmoduleCondition_3

def InfinitePlaceMvPolynomialCondition : Prop := OptimalSubvarieties.subringInProof_10 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : snocLast) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ OptimalSubvarieties.detEqUniv g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    OptimalSubvarieties.ThetaGaloisOrbits.mvPolynomialInProof_7 M ∈ k → (∀ i, rtImpl (𝒟.θ T) i ∈ k) → OptimalSubvarieties.ThetaGaloisOrbits.MvPolynomialAevalCondition M T k₁ y → OptimalSubvarieties.ThetaGaloisOrbits.matrixInProof_2 M 𝔲 T → OptimalSubvarieties.ThetaGaloisOrbits.MetricBallCondition_4 𝔲 V T →
    submoduleInProof_3 k (OptimalSubvarieties.ThetaGaloisOrbits.DimFinrankCondition M 𝔲 T) t → ht y ≤ C * (logDiscr_2 k + t + Module.finrank ℚ k + ht a)
def NumberFieldValuationSubringCondition_4 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) M, 0 < M → 3 ∣ M → ∃ (c : ℝ) (N : ℕ), 0 < N ∧ ∀ y ∈ D.X, ∀ (k : snocLast) [NumberField k]
  (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k → (∀ i, (η i : ℂ) = rtImpl (C.θ M y) i) →
  (∃ ξ, SubalgebraNumberFieldCondition_2 C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 →
    NotInPrimeSubalgebraCondition (rtImpl (C.θ M y)) (rtImpl (C.θ M y')) O → NotInPrimeSubalgebraCondition (rtImpl (C.θ 3 y)) (rtImpl (C.θ 3 y')) O ∧
      (¬ H.notInPrime C y O → y' ∈ fixedFieldMemIcc (D.subMembership 3) {y} → y' ∈ fixedFieldMemIcc (D.subMembership M) {y})
def SubmoduleCondition_54 : Prop := OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldLieCondition → OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldLieCondition_2 → InfinitePlaceMvPolynomialCondition → NumberFieldLamCondition_2 → NumberFieldValuationSubringCondition_4 → BaseVarSubMembershipCondition → LieMinpolyIdentityCondition → StarRingEndNcardCondition → ModelSubmoduleSubmoduleCondition → MatrixOptCondition → InfinitePlaceClosedCondition_2 → ClosedDimCondition_2 →
  ∀ S, InfinitePlaceIsAlgebraicCondition S → IsAlgebraicSpecCondition S → NumberFieldSubalgebraCondition_4 S → NumberFieldSubmoduleCondition_5 S → NumberFieldSubalgebraCondition_10 S → ToRCondition S → SubfieldFiniteDimensionalCondition S
def ExpSymCondition_2 : Prop := Z.IdealIdentityAlgebraicNumbers → Z.AlgebraicNumbersCondition_4 → Z.SubringSubCondition → Z.FiniteDimensionalFinrankCondition → Z.PrimeOddCondition → NumberFieldLamCondition_2 → ∀ S, NumberFieldSubmoduleCondition_5 S
def TwoNegPosLieSubalgebraData {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (y : MatrixMvPolynomialCondition D.n ℝ) (v : FlipCondition D.n ℤ) : Prop :=
  ∀ σ u, C.SrcTgtCoreConditionToRData σ y y u → ∀ M, 0 < M → expSym M (u M * v) (v * u M)
def ValuationPrimesCastCondition (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (v w : FlipCondition D.n ℤ) : Prop := ∃ (V : CoeffConstantZeroCondition D.n) (N : ℕ) (p : FlipCondition D.n ℤ) (q : ℚ), D.valuationPrimes V y ∧ D.AddSubmonoidFormIsHomogeneousData V N p ∧
  w.map (Int.cast : ℤ → ℚ) = q • ∑ i, ∑ j, (p.map (Int.cast : ℤ → ℚ) * (isKillingDistinct D.L ℚ)⁻¹) i j •
    ⁅ad D.L ℚ (Pi.single i 1), ⁅ad D.L ℚ (Pi.single j 1), v.map (Int.cast : ℤ → ℚ)⁆⁆
def SubgroupSubalgebraStabCondition_2 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) y v w, TwoNegPosLieSubalgebraData C y v → ValuationPrimesCastCondition D y v w → TwoNegPosLieSubalgebraData C y w
def SubgroupSubalgebraStabCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → FlipCondition D.n ℤ) (B : ℝ), D.SubSubmoduleCondition U y → D.AddSubmonoidFormIsHomogeneousData U N v → 2 ≤ B →
  (∀ i, SiegelModularVarieties.GaloisOrbitLemmas.Bd B (x i)) → MonodromyBounds.Stab (MonodromyBounds.Dd y y) (Set.range x) → ∃ V, D.valuationPrimes V y ∧
    (∀ a ∈ D.pp y, a ∈ submoduleInProof_2 V ↔ ∀ z : FlipCondition D.n ℝ, (∀ i, Commute (MonodromyBounds.spanInsert (x i)) z) → MonodromyBounds.Dd a a z = 0) ∧
    ((∀ a ∈ submoduleInProof_2 V, MonodromyBounds.Dd a a (MonodromyBounds.spanInsert v) = 0) ∨ ∃ (w : FlipCondition D.n ℤ) (m : ℕ), ValuationPrimesCastCondition D y v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ i, Commute (H.fractionRingAlgebraMap l (x i)) (H.fractionRingAlgebraMap l w)) → l ∣ m)
end MixedShimura

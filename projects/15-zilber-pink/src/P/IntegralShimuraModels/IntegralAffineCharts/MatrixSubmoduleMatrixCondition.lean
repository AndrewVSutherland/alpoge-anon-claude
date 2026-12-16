import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.AutomorphicGradedModel.MatRelIndex

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is)

structure periodPair_4 {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (ε : m.κ ≃ Fin (C.r 3)) (W : DetIdentityAlgAlgebraicNumbersToData D C s K)
    (ψ : W.F ≃+* T.F) : Prop where
  is : Is o 1 C 3 m ∧ MulSemiringActionCarrier.ProjectiveVarietiesCondition_3 C o m ε ∧ W.k = T.k
  cs : ∀ c, T.φ (ψ (algebraMap _ _ c)) = IntegralExpansions.distBound_5 T c
  ev : ∀ x a z, W.subringInProof_10 (o.pr x) a z ↔ IntegralLieConnections.Val ⊥ x (ψ a) z
  pi : ∀ g a, T.φ (ψ (W.π (o.mat g) a)) = T.ext (T.ρ g⁻¹).toRingEquiv (T.φ (ψ a))
  subringInProof_18 : ∀ g l, T.φ (ψ (W.ζ (o.mat g) l)) * T.ι T.ν = T.ι (T.ρ g⁻¹ (m.z (ε.symm l)))
def SubringSubmoduleCondition_2 (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} (_ : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (_ : m.κ ≃ Fin (C.r 3)) (W : DetIdentityAlgAlgebraicNumbersToData D C s K)
    (_ : W.F ≃+* T.F) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (N : ℕ), (W.FinFiniteDimensionalAlgebraicData H N → W.FinFiniteDimensionalAlgebraicData H N) → Prop) : Prop :=
  ∀ D C s K T o m ε W ψ l H N, periodPair_4 o m ε W ψ → @Q D C s K T o m ε W ψ l H N id
def SubMembershipIsFormCondition : Prop := SubringSubmoduleCondition_2 fun {D _ _ _ T} o m ε W ψ _ _ _ _ => ∀ (V : ValuationSubring ℂ) i, W.ζ 1 i ≠ 0 → ∀ a,
  (a ∈ W.Z V.toSubring i ↔ ∃ j, ∃ f ∈ m.A V ⊤, T.matrixInProof_16 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧
  (a ∈ W.toSubringIff (W.Z V.toSubring i) ↔ ∃ j, ∃ f ∈ m.B V ⊥, T.matrixInProof_16 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f) ∧ ∀ M A, PrimesPminLogPminData M →
    MBImpl.MatrixZModCondition (D' := D) o 1 M A → (a ∈ W.B V.toSubring M i ↔ ∃ j, ∃ f ∈ m.B V A, T.matrixInProof_16 j f ∧ T.φ (ψ a) * T.ι (m.z (ε.symm i)) ^ j = T.ι f)
def submoduleMatrix_10 : Prop := SubringSubmoduleCondition_2 fun o m ε W _ _ _ _ F => PrimrecPrimrecRelCondition (F · |>.loc) ∧ PrimrecPrimrecRelCondition (F · |>.den) ∧ PrimrecPrimrecRelCondition (F · |>.pull) ∧ PrimrecPrimrecRelCondition (F · |>.val) ∧ PrimrecPrimrecRelCondition (F · |>.castGtDistinct) ∧
  PrimrecPrimrecRelCondition (F · |>.maxIdentity) ∧ PrimrecPrimrecRelCondition (F · |>.reg) ∧ PrimrecPrimrecRelCondition (F · |>.pts) ∧ PrimrecPrimrecRelCondition (F · |>.sep) ∧ PrimrecPrimrecRelCondition (F · |>.free) ∧ PrimrecPrimrecRelCondition (F · |>.idealEqLog) ∧ W.SubmoduleParSubalgebraMatrixBindData o m ε.symm
def submoduleMatrix_4 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) T (o : SubgroupMatRangeMatData T D) m, Is o 1 C 3 m → ∃ K₀ : dualNumber, FiniteDimensional ℚ K₀ ∧ ∀ s K ε (W : DetIdentityAlgAlgebraicNumbersToData D C s K) ψ l
  (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) N, periodPair_4 o m ε W ψ → K₀ ≤ K → PrimrecPrimrecRelCondition (FinFiniteDimensionalAlgebraicData.act (W := W) (H := H) (N := N)) ∧ PrimrecPrimrecRelCondition (FinFiniteDimensionalAlgebraicData.idealMembership_2 (W := W) (H := H) (N := N))
def BallEncardCondition : Prop := SubringSubmoduleCondition_2 fun {D _ _ _ _} o m _ W _ _ _ N F => PrimrecPrimrecRelCondition (F · |>.fin) → PrimrecPrimrecRelCondition (F · |>.gen) → PrimrecPrimrecRelCondition (F · |>.valuationEqMinpoly) ∧
  ∀ (V : ValuationSubring ℂ) M A, PrimesPminLogPminData M → V.valuation N = 1 → MBImpl.MatrixZModCondition (D' := D) o 1 M A → m.Et V A → W.Et V.toSubring M
def BallSigCondition : Prop := SubringSubmoduleCondition_2 fun {D _ _ _ _} o m _ W _ _ H N _ => W.FinFiniteDimensionalAlgebraicData H N → ∀ p (v : valuationSubringInProof p), IntegralExpansions.TwoFamGenSymData m v.V p → ¬ p ∣ N → PrimrecPrimrecRelCondition (PrimeSubgroupEquivEtaleLamToData.evalGt_4 (W := W) (N := N) (v := v)) ∧
  ((∀ (M : ℕ) A, M.Coprime p → MBImpl.MatrixZModCondition (D' := D) o 1 M A → PrimesPminLogPminData M → m.Et v.V A) → PrimrecPrimrecRelCondition (PrimeSubgroupEquivEtaleLamToData.evalGt_3 (W := W) (N := N) (v := v)))
def BallDifferentiableOnCondition : Prop := IntegralLieConnections.SubalgebraEndCondition fun {T D} o m => ∀ (C : D.BaseBaseIsAlgebraicYData) ε, Is o 1 C 3 m → MulSemiringActionCarrier.ProjectiveVarietiesCondition_3 C o m ε → ∀ (N : ℕ) (K₁ : dualNumber), 0 < N →
  FiniteDimensional ℚ K₁ → ∃ (s : DepTauCardDepData) (l : ℕ) (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : dualNumber) (W : DetIdentityAlgAlgebraicNumbersToData D C s K) (ψ : W.F ≃+* T.F),
    MulSemiringActionCarrier.SubalgebraStdCondition_2 s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧ periodPair_4 o m ε W ψ ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 →
      ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V) ∧ ∀ F : W.FinFiniteDimensionalAlgebraicData H N₀ → W.FinFiniteDimensionalAlgebraicData H N₀, PrimrecPrimrecRelCondition (F · |>.fin) ∧ PrimrecPrimrecRelCondition (F · |>.gen) ∧ PrimrecPrimrecRelCondition (F · |>.evalEqFderiv) ∧
        PrimrecPrimrecRelCondition (F · |>.etaleLam) ∧ PrimrecPrimrecRelCondition (F · |>.mvPolynomialIff_4) ∧ PrimrecPrimrecRelCondition (F · |>.fr) ∧ PrimrecPrimrecRelCondition (F · |>.constantCoeffEqAlgebraMap) ∧ PrimrecPrimrecRelCondition (F · |>.hk)
def MatrixSubmoduleMatrixCondition_2 : Prop := MBImpl.AlgSubfieldCondition → MBImpl.ForAllDataIsLocalRingCondition → MBImpl.CharZeroIsAlgClosedCondition_4 → MBImpl.AlgRationalPointCondition → MBImpl.ExistsSingleSubringCondition → IntegralExpansions.cardOnePoint → HeckeFrobenius.IsIntegralMatrixCondition → HeckeFrobenius.CoprimeSubalgebraConditionCondition_2 → HeckeFrobenius.SubringExistsSingleCondition → HeckeFrobenius.matrixInProof_72 → SubMembershipExpSymCondition → BinaryPolynomialTotalDegreeCondition → SubMembershipIsFormCondition → submoduleMatrix_10 → submoduleMatrix_4 →
  BallEncardCondition → BallSigCondition → BallDifferentiableOnCondition → ∀ S, PrimeValuationSubringCondition_2 S → hcoordEachInl S

end PureShimura.IntegralAffineCharts

module
public import P.GaloisPrimeEstimates.TelescopingSums.AdjoinMembershipZMod
public import P.GaloisReductionEstimates.RationalPointHeights.ToRingHomEqFinrank
public import P.GaloisReductionEstimates.RationalPointHeights.MatrixNonneg2
public import P.GaloisReductionEstimates.RationalPointHeights.LogLeZMod
public import P.GaloisReductionEstimates.RationalPointHeights.UnionEqNumberField
public import P.GaloisReductionEstimates.RationalPointHeights.MonoSubsetUnionLeft
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {adjoinMembership : κ → ℕ} [∀ α, NeZero (adjoinMembership α)] {powIdentityMembership : ℕ} [NeZero powIdentityMembership]

namespace AdjoinMembershipNeZeroScData
variable (D : AdjoinMembershipNeZeroScData w c c₁ k κ adjoinMembership powIdentityMembership) {X : κ × Fin D.N → MixedSampleSpace → expIdentity w.D powIdentityMembership}

open Classical in
theorem algebraMapLog_2 (hX : IsUniformLocal fun o i => X i o) {submoduleSubfield_4 ofApplyExtIffEq ŷ subringMvPolynomial : w.W.M.F} {carrierInProof : Type} [Fintype carrierInProof] {Z : MixedSampleSpace → carrierInProof}
    {R B B₁ B₂ δ κ' ρ E E₀ U₁ U₂ : ℝ}
    (hyA : w.IsRat submoduleSubfield_4 R B) (hyBImpl : w.IsRat ofApplyExtIffEq R B) (hSuppLogBound : w.suppLog (D.ν X) submoduleSubfield_4 ≤ U₁) (hPolynomialIdentity_2 : w.suppLog (D.ν X) ofApplyExtIffEq ≤ U₂)
    (hdA : dist submoduleSubfield_4 (w.spanUniv_2 (fun i : κ × Fin D.N => D.adjoinMembership_3 i.1) (fun i o => zModQ (adjoinMembership i.1) (X i o))) ≤ E)
    (hdB : dist ofApplyExtIffEq (w.spanUniv_2 (fun i : κ × Fin D.N => D.JB i.1) X) ≤ E)
    (hΦ₁ : w.IsHomogeneousSubalgebraCondition (entropyFiltration w.W fun o i => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)) R B₁ δ)
    (hΦ₂ : w.IsHomogeneousSubalgebraCondition (entropyFiltration w.W fun o i => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o)) R B₁ δ)
    (hZImpl : IsUniformLocal fun o => ((fun i => X i o), Z o))
    (hMatrixConditionEqSubmoduleMatrix : IsPolarToInvariants ŷ ∧ ŷ.firstMoment = 0 ∧ IsFixedByStabilizer (fun o i => X i o) ŷ) (distInProof_12 : dist (D.adjoinMembershipZMod X) ŷ ≤ E₀)
    (hS : IsPolarToInvariants subringMvPolynomial ∧ subringMvPolynomial.firstMoment = 0 ∧ IsFixedByStabilizer Z subringMvPolynomial)
    (hIsRatBound : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * R + 56) (2 * B + 2 * B₁ + 100 * w.algebraMapInProof * R * Real.log (100 * R / δ)) ∧
      SubmoduleMatrixSubmoduleSize_2 S₁ ∧ dist S₁ subringMvPolynomial ≤ κ')
    (hFa : ∃ f : w.W.M.F, w.IsRat f (22 * R + 56) B₂ ∧ SubmoduleMatrixSubmoduleSize_2 f ∧ dist f (ρ.toNNReal • D.IsAlgebraicCoeffCondition X) ≤ κ')
    (hcap : ∀ p ∈ D.Ps, (w.surjectiveIffValuation p).b (ŷ ⊞₂ subringMvPolynomial) ((D.ν X).n p) ≤
      ∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + Real.log (Nat.card (D.TopGoodCutEqnData i.1)) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
      D.g.β / D.scInProof.T)
    (hip : conePairing (ŷ ⊞₂ subringMvPolynomial) (D.IsAlgebraicCoeffCondition X) ≤ ∑ i : κ × Fin D.N, Real.log (Nat.card (D.TopGoodCutEqnData i.1)) +
      Fintype.card κ * D.N / D.scInProof.T)
    (sqrtLog_7 : radius (ŷ ⊞₂ subringMvPolynomial) ^ 2 ≤ D.scInProof.T ^ 9)
    (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκ : 0 < κ')
    (hOneStrictBound_3 : κ' ≤ 1) (hρ : 0 < ρ) (hE : 0 ≤ E) (hValueNonneg_69 : 0 ≤ E₀) :
    let R' := 22 * R + 56
    let B' := 2 * B + 2 * B₁ + 100 * w.algebraMapInProof * R * Real.log (100 * R / δ)
    let mapDomainEqDegree := w.suppLog_2 (D.ν X)
    0 ≤ U₁ + U₂ + 2 * B₁ + B₂ + 100 * w.algebraMapInProof * R * Real.log (100 * R / δ) + 30 * δ * mapDomainEqDegree +
      ∑ p ∈ D.Ps, w.logCard p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scInProof.T) +
      ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * (Fintype.card κ * D.N / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ))) +
      100 * w.algebraMapInProof ^ 3 * R' * Real.log (100 * w.algebraMapInProof * R' * (B' + B₂ + 3) / κ') ^ 2 +
      10 * w.algebraMapInProof * (2 * E + 30 * δ + E₀ + κ') * mapDomainEqDegree := by
  dsimp only
  have hExpLeMul_4 : Loc (fun o (i : κ × Fin D.N) => X i o) := hX.1
  have conjInProof_6 : Indep (fun o (i : κ × Fin D.N) => X i o) Z := IsUniformLocal.pEqZero hZImpl
  have hValueEqZero_47 : (entropyFiltration w.W fun o (i : κ × Fin D.N) => zMod_18 (adjoinMembership i.1) (D.v' i.1) (X i o)).firstMoment = 0 :=
    (w.W.normIdentity (setoidKer (hExpLeMul_4.comp fun x (i : κ × Fin D.N) => zMod_18 (adjoinMembership i.1) (D.v' i.1) (x i)))).1
  have hValueEqZero_48 : (entropyFiltration w.W fun o (i : κ × Fin D.N) => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (X i o)).firstMoment = 0 :=
    (w.W.normIdentity (setoidKer (hExpLeMul_4.comp fun x (i : κ × Fin D.N) => zModExpIdentity_2 w.m0 (D.M i.1) D.v₁ (adjoinMembership i.1) (x i)))).1
  obtain ⟨y, hyR, distInProof_13, hyU⟩ := MetricSpaceCountablePolynomialDep.toRingHomEqFinrank w (D.ν X) hyA hyBImpl hSuppLogBound hPolynomialIdentity_2 hdA hdB hValueEqZero_47 hValueEqZero_48 hΦ₁ hΦ₂ hR hδ hδ1
  have hDistLeE_2 : dist y ŷ ≤ 2 * E + 30 * δ + E₀ := by
    have h1 : dist y (D.adjoinMembershipZMod X) ≤ 2 * E + 30 * δ := distInProof_13
    linarith [dist_triangle y (D.adjoinMembershipZMod X) ŷ]
  have hAlgebraMapLeT : 0 ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have differentiableOnEqExp : 0 ≤ Real.log (100 * R / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
  have hB' : 0 ≤ 2 * B + 2 * B₁ + 100 * w.algebraMapInProof * R * Real.log (100 * R / δ) := by
    have : 0 ≤ 100 * w.algebraMapInProof * R * Real.log (100 * R / δ) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 100) hAlgebraMapLeT) (by linarith : (0:ℝ) ≤ R)) differentiableOnEqExp
      exact this
    linarith
  have hwt : ∀ p : valuationSubringInProof L, 0 ≤ w.logCard p := fun p =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.prop.one_lt.le)) (Nat.cast_nonneg _)
  have ha₂ : 0 ≤ D.a₂ :=
    le_trans (div_nonneg D.g.hValuePos.le (by linarith [D.sc.tEqLeSelfPowLe])) D.hLe_25
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := suppEqPs _ _
  have hn : ∀ p ∈ (D.ν X).supp, (D.ν X).n p = (w.surjectiveIffValuation p).isUnitIffEval (D.submoduleToNNReal X p) := fun p hp =>
    quantitativeEq _ (hsupp ▸ hp)
  have hP₂ : ∀ p ∈ D.P₂, D.submoduleToNNReal X p = D.a₂.toNNReal • D.IsAlgebraicCoeffCondition X := fun p hp => by
    have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.disjointInProof_5 hp
    simp only [AdjoinMembershipNeZeroScData.submoduleToNNReal, if_neg hp']
  obtain ⟨hF0, linkInProof_3, hFW⟩ := D.matrixConditionIdentity hX
  have hyf : SubmoduleMatrixSubmoduleSize_2 y := Ext.RangeStepCondition.monoSubsetUnionLeft hyR.fin
  have key := MetricSpaceCountablePolynomialDep.matrixNonneg_17 w.toSubmoduleMaskElimMaskData w.algebraMapInProof_5 hExpLeMul_4 conjInProof_6.2.1 conjInProof_6 (D.ν X) D.disjointInProof_5 hsupp (D.submoduleToNNReal X) hn
    (fun p _ => ⟨D.matrixCondition_31 hX p, D.unfoldLoc hX p, D.submoduleMatrixGt_5 hX p⟩) hP₂ hF0 linkInProof_3 hFW le_rfl hyR hyf hDistLeE_2
    hMatrixConditionEqSubmoduleMatrix.1 hMatrixConditionEqSubmoduleMatrix.2.1 hMatrixConditionEqSubmoduleMatrix.2.2 hyU hS.1 hS.2.1 hS.2.2 hIsRatBound hFa (by linarith) hB' hB₂ (by linarith) hκ hOneStrictBound_3
    (Real.toNNReal_pos.mpr hρ)
  rw [Real.coe_toNNReal _ ha₂, Real.coe_toNNReal _ hρ.le] at key
  have h1 : ∑ p ∈ D.Ps, w.logCard p * (w.surjectiveIffValuation p).b (ŷ ⊞₂ subringMvPolynomial) ((D.ν X).n p) ≤
      ∑ p ∈ D.Ps, w.logCard p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.TopGoodCutEqnData i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T) :=
    Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcap p hp) (hwt p)
  have h2 : ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * (conePairing (ŷ ⊞₂ subringMvPolynomial) (D.IsAlgebraicCoeffCondition X) + radius (ŷ ⊞₂ subringMvPolynomial) ^ 2 / (2 * ρ))) ≤
      ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.TopGoodCutEqnData i.1)) +
        Fintype.card κ * D.N / D.scInProof.T) + D.scInProof.T ^ 9 / (2 * ρ))) := by
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ha₂) (hwt p)
    have := div_le_div_of_nonneg_right sqrtLog_7 (by positivity : (0:ℝ) ≤ 2 * ρ)
    linarith
  have h3 := D.logLeZMod hX
  have h4 : ∑ p ∈ D.Ps ∪ D.P₂, w.logCard p * ∑ i : κ × Fin D.N, D.toNNRealInProof i.1 p * Real.log (Nat.card (D.TopGoodCutEqnData i.1)) =
      ∑ p ∈ D.Ps, w.logCard p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.TopGoodCutEqnData i.1)) +
      ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.TopGoodCutEqnData i.1))) := by
    rw [Finset.sum_union D.disjointInProof_5]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp only [AdjoinMembershipNeZeroScData.toNNRealInProof, if_pos hp]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p ∉ D.Ps := Finset.disjoint_right.mp D.disjointInProof_5 hp
      simp only [AdjoinMembershipNeZeroScData.toNNRealInProof, if_neg hp', if_pos hp, Finset.mul_sum]
  have h5 : ∑ p ∈ D.Ps, w.logCard p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) +
        Real.log (Nat.card (D.TopGoodCutEqnData i.1)) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) *
        (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.scInProof.T) =
      ∑ p ∈ D.Ps, w.logCard p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
        200 * D.sc.n * Real.log (D.g.β * D.scInProof.T) * (D.g.β * Real.exp (D.iA i.1 * D.g.η)) / (p.1.P : ℕ)) +
        D.g.β / D.scInProof.T) +
      ∑ p ∈ D.Ps, w.logCard p * ∑ i : κ × Fin D.N, D.s i.1 p * Real.log (Nat.card (D.TopGoodCutEqnData i.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_add]
    congr 1
    rw [add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have h6Impl : ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * ((∑ i : κ × Fin D.N, Real.log (Nat.card (D.TopGoodCutEqnData i.1)) +
        Fintype.card κ * D.N / D.scInProof.T) + D.scInProof.T ^ 9 / (2 * ρ))) =
      ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * (Fintype.card κ * D.N / D.scInProof.T + D.scInProof.T ^ 9 / (2 * ρ))) +
      ∑ p ∈ D.P₂, w.logCard p * (D.a₂ * ∑ i : κ × Fin D.N, Real.log (Nat.card (D.TopGoodCutEqnData i.1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  linarith [key, h1, h2, h3, h4, h5, h6Impl]

end AdjoinMembershipNeZeroScData
end ZeroFreeHalfPlane.Field.QuantitativeImpl

module

public import P.RationalPointApproximation.PlaceApproximation.IndepCondition
public import P.GaloisGaussianGeometry.GaloisExtensionGeometry.AppMem
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.GaloisGeometryBaseChange.ResidueStepBounds.StepCondition
public import P.RationalPointApproximation.PlaceApproximation.IsRatExt
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

namespace ArtinLSeries.PlaceApproximation

open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field ArtinLSeries.PlaceApproximation.ClosedImpl
open scoped NNReal NumberField

namespace K1HstTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distIdentity_164 (h : Ext L) (g : renamingGroup MixedAlphabetIndex) (a b : h.W.M.F) : dist (g • a) (g • b) = dist a b :=
  (h.W.isometryInProof_2 g).dist_eq a b

theorem matrixIdentityPowLeftInjEq (h : Ext L) (g : renamingGroup MixedAlphabetIndex) (a : h.W.M.F) : radius (g • a) = radius a := by
  show dist (g • a) 0 = dist a 0
  rw [← distIdentity_164 h g a 0]
  congr 1
  exact (h.W.existsFilter g).symm

theorem indepConditionEq_3 (h : Ext L) (g : renamingGroup MixedAlphabetIndex) (a : h.W.M.F) : (g • a).firstMoment = a.firstMoment := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq]

theorem indepConditionEq_8 (h : Ext L) (g : renamingGroup MixedAlphabetIndex) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) := by
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq, ← GaussianGeometry.arithmeticActionLeftMulMatrix]

theorem indepConditionEq_5 (h : Ext L) (g : renamingGroup MixedAlphabetIndex) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  simp only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivNatAbsEq, GaussianGeometry.subgroupEquivNatAbsEq_2]

theorem indepCondition_11 (h : Ext L) {I : Finset MixedAlphabetIndex} {a : h.W.M.F} (ha : RenamingDisjointCondition I a) (c : ℝ≥0) :
    RenamingDisjointCondition I (c • a) := fun g I' hg hd => by
  rw [indepConditionEq_8 h g c a, ha g I' hg hd]

theorem monoLeftSubsetUnionLeft (h : Ext L) {I : Finset MixedAlphabetIndex} {a b : h.W.M.F} (ha : RenamingDisjointCondition I a) (hb : RenamingDisjointCondition I b) :
    RenamingDisjointCondition I (a ⊞₂ b) := fun g I' hg hd => by
  have e1 : g • a = a := ha g I' hg hd
  have e2 : g • b = b := hb g I' hg hd
  rw [GaussianGeometry.arithmeticActionLeftMulMatrix] at e1 e2 ⊢
  rw [GaussianGeometry.subgroupEquivNatAbsEq_2, e1, e2]

theorem existsNilCons_3 (h : Ext L) : ∀ l : List h.W.M.F, (∀ x ∈ l, ∃ I : Finset MixedAlphabetIndex, RenamingDisjointCondition I x) →
    ∃ J₀ : Finset MixedAlphabetIndex, ∀ x ∈ l, RenamingDisjointCondition J₀ x
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨Ia, ha⟩ := hl a (by simp)
    obtain ⟨J₀, hJ₀⟩ := existsNilCons_3 h l fun x hx => hl x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono (by intro n hn; simp [hn])
    · exact (hJ₀ x hx).mono (by intro n hn; simp [hn])

theorem unfoldMulIdentity_2 (h : Ext L) : CardFilterCondition (0 : h.W.M.F) := by
  show (0 : h.W.M.F).firstMoment = 0
  rw [← RadialMetricAction.valueEqZero_3 (0 : h.W.M.F), L2Filtration.mulIdentity_2]
  simp

theorem indepCondition_13 {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {n : (h.detEqFromCols p).T.toLatticeSystem.X} (hn : n ∈ integralIdentity_15 (h.detEqFromCols p))
    {Y Y₀ U₂ U₀ W₂ w : h.W.M.F} {A : ℝ≥0} {θ ρ : ℝ}
    (hY : CardFilterCondition Y) (hValuationIdentity_5 : CardFilterCondition Y₀) (hU₂ : CardFilterCondition U₂) (hU₀ : CardFilterCondition U₀) (hW₂ : CardFilterCondition W₂)
    (hw : CardFilterCondition w) (hDistBound_10 : dist Y Y₀ ≤ θ) (hdU : dist U₂ U₀ ≤ θ) (distInProof_16 : dist (A • W₂) (A • w) ≤ θ)
    (hnW : radius W₂ ≤ ρ) (hLe_146 : radius Y₀ ≤ ρ) (hθ : 0 ≤ θ) (hA : 1 ≤ (A : ℝ)) :
    |(h.detEqFromCols p).surjectiveIffValuation.b Y (mvPolynomialEqLam (h.detEqFromCols p) n (A • (U₂ ⊞₂ W₂))) -
        (h.detEqFromCols p).surjectiveIffValuation.b Y (mvPolynomialEqLam (h.detEqFromCols p) n (A • U₂))| ≤
      |(h.detEqFromCols p).surjectiveIffValuation.b Y₀ (mvPolynomialEqLam (h.detEqFromCols p) n (A • (U₀ ⊞₂ w))) -
        (h.detEqFromCols p).surjectiveIffValuation.b Y₀ (mvPolynomialEqLam (h.detEqFromCols p) n (A • U₀))| + 4 * A * θ * ρ := by
  have hρ : 0 ≤ ρ := (RadialMetricAction.valueNonneg _).trans hLe_146
  have cs : ∀ a : h.W.M.F, CardFilterCondition a → CardFilterCondition (A • a) := fun a ha => by
    have e : a.firstMoment = 0 := ha
    show (A • a).firstMoment = 0
    rw [L2Filtration.mulIdentity_2, e, mul_zero]
  have cbImpl : ∀ a b : h.W.M.F, CardFilterCondition a → CardFilterCondition b → CardFilterCondition (a ⊞₂ b) := fun a b ha hb => by
    have e : a.firstMoment = 0 := ha
    have e' : b.firstMoment = 0 := hb
    show (a ⊞₂ b).firstMoment = 0
    rw [L2Filtration.addIdentity, e, e', add_zero]
  have hm : ∀ z : h.W.M.F, CardFilterCondition z → mvPolynomialEqLam (h.detEqFromCols p) n z ∈ integralIdentity_19 (h.detEqFromCols p) :=
    fun z hz => (PairCondition.subInProof_54 (h.detEqFromCols p)).hZMembership n hn z hz
  have k1Impl := cs _ (cbImpl _ _ hU₂ hW₂)
  have k2Impl := cs _ hU₂
  have k1' := cs _ (cbImpl _ _ hU₀ hw)
  have matrixIdentity_41 := cs _ hU₀
  have E1Impl := distHm (hm _ k1Impl) (hm _ k2Impl) hY hValuationIdentity_5
  have E2 := distHm (hm _ k1Impl) (hm _ k1') hValuationIdentity_5 (unfoldMulIdentity_2 h.toExt)
  have E3 := distHm (hm _ k2Impl) (hm _ matrixIdentity_41) hValuationIdentity_5 (unfoldMulIdentity_2 h.toExt)
  have SubmoduleMatrixCondition_2 := valueEqZero_221 (hm _ k1Impl)
  have hK1Identity := valueEqZero_221 (hm _ k1')
  have DerivationMvPowerSeriesCondition := valueEqZero_221 (hm _ k2Impl)
  have hAck := valueEqZero_221 (hm _ matrixIdentity_41)
  have derivationMatrixGt : dist (mvPolynomialEqLam (h.detEqFromCols p) n (A • (U₂ ⊞₂ W₂))) (mvPolynomialEqLam (h.detEqFromCols p) n (A • U₂)) ≤ A * ρ := by
    refine (distBound_211 hn k1Impl k2Impl).trans ?_
    rw [RadialMetricAction.distIdentity, dist_comm, RadialMetricAction.distIdentity_4]
    exact mul_le_mul_of_nonneg_left hnW (NNReal.coe_nonneg A)
  have hDistBound_14 : dist (mvPolynomialEqLam (h.detEqFromCols p) n (A • (U₂ ⊞₂ W₂))) (mvPolynomialEqLam (h.detEqFromCols p) n (A • (U₀ ⊞₂ w))) ≤
      A * θ + θ := by
    refine (distBound_211 hn k1Impl k1').trans ?_
    rw [RadialMetricAction.boxIdentity, RadialMetricAction.boxIdentity]
    refine (RadialMetricAction.distBound _ _ _ _).trans ?_
    rw [RadialMetricAction.distIdentity]
    have := mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
    linarith
  have hDistEqBy_18 : dist (mvPolynomialEqLam (h.detEqFromCols p) n (A • U₂)) (mvPolynomialEqLam (h.detEqFromCols p) n (A • U₀)) ≤ A * θ := by
    refine (distBound_211 hn k2Impl matrixIdentity_41).trans ?_
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
  have hDistIdentity_25 : dist Y₀ 0 ≤ ρ := hLe_146
  have colIdentityMemValuationSubring := mul_le_mul hDistBound_10 derivationMatrixGt dist_nonneg hθ
  have BinaryPolynomialImpl := mul_le_mul hDistIdentity_25 hDistBound_14 dist_nonneg hρ
  have subIff := mul_le_mul hDistIdentity_25 hDistEqBy_18 dist_nonneg hρ
  have IsNoetherianRingIsAlgebraicCondition : θ * ρ ≤ A * (θ * ρ) := le_mul_of_one_le_left (mul_nonneg hθ hρ) hA
  have L1 := le_abs_self ((h.detEqFromCols p).surjectiveIffValuation.b Y₀ (mvPolynomialEqLam (h.detEqFromCols p) n (A • (U₀ ⊞₂ w))) -
    (h.detEqFromCols p).surjectiveIffValuation.b Y₀ (mvPolynomialEqLam (h.detEqFromCols p) n (A • U₀)))
  have L2 := neg_abs_le ((h.detEqFromCols p).surjectiveIffValuation.b Y₀ (mvPolynomialEqLam (h.detEqFromCols p) n (A • (U₀ ⊞₂ w))) -
    (h.detEqFromCols p).surjectiveIffValuation.b Y₀ (mvPolynomialEqLam (h.detEqFromCols p) n (A • U₀)))
  rw [abs_le] at E1Impl E2 E3 ⊢
  constructor <;>
    linarith [E1Impl.1, E1Impl.2, E2.1, E2.2, E3.1, E3.2, colIdentityMemValuationSubring, BinaryPolynomialImpl, subIff, IsNoetherianRingIsAlgebraicCondition, SubmoduleMatrixCondition_2, hK1Identity, DerivationMvPowerSeriesCondition, hAck, L1, L2]

end K1HstTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {p : valuationSubringInProof L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace IndepCondition

theorem toExtInProof_4 (U : IndepCondition h p ℓ A ρ o) {γ : ℝ}
    (hγ : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ SingleLieSubalgebraCases h.toExt ℓ o → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z →
      MatrixDerivationCondition h.toExt ρ w → OrderDualCondition h.toExt {y, u} {z, w} →
        |U.s.toExtInProof_2.b y (U.s.toExtInProof_2.isUnitIffEval (A • (u ⊞₂ w))) - U.s.toExtInProof_2.b y (U.s.toExtInProof_2.isUnitIffEval (A • u))| ≤ A * γ := by
  intro y u hyuImpl z w _ hw hap
  simp only [SingleLieSubalgebraCases, Set.mem_setOf_eq] at hyuImpl
  obtain ⟨hy0, hu0, i, g, hdy, hdu⟩ := hyuImpl
  obtain ⟨hw0, hLe_83⟩ := hw
  obtain ⟨k, I, J, hFinsuppIdentityToExt, -, hA, hB⟩ := finsuppIdentity h.toExt hap g⁻¹ U.I₀
  obtain ⟨uInProof_2, hyI⟩ := hA y (Set.mem_insert _ _)
  obtain ⟨hku, hIntegerIdentity_2⟩ := hA u (Set.mem_insert_of_mem _ (Set.mem_singleton u))
  have hwJ : RenamingDisjointCondition J (k • w) := hB w (Set.mem_insert_of_mem _ (Set.mem_singleton w))
  obtain ⟨J₀, hJ₀⟩ := K1HstTheory.existsNilCons_3 h.toExt U.s.logDetEqMax fun x hx =>
    let ⟨I', _, hI'⟩ := U.s.signIdentity x hx; ⟨I', hI'⟩
  obtain ⟨σ, hToExt_14, hToExt_15, labOfApply, hfarImpl, -, hSigEqMulLeMulOfNonnegRight⟩ := existsSubgroupEquivInl U.s J₀ hJ₀ hFinsuppIdentityToExt.symm
  obtain ⟨g₀, hg₀⟩ := (inlInProof_7 h.toExt).spec (I ∪ J ∪ U.I₀)
  have hK1 : I ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hK2 : J ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have subgroupInProof_124 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have subIffAsIdeal : (inlInProof_7 h.toExt).φ (k • y) = g₀ • k • y := hg₀ _ (hyI.mono hK1)
  have isUnitComap : (inlInProof_7 h.toExt).φ (k • u) = g₀ • k • u := hg₀ _ (hIntegerIdentity_2.mono hK1)
  have padicIntDistinct : (inlInProof_7 h.toExt).φ (k • w) = g₀ • k • w := hg₀ _ (hwJ.mono hK2)
  have c1 : (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 = g₀ • (U.hMap_8 i).1 := hg₀ _ ((U.overLine i).1.mono subgroupInProof_124)
  have c2 : (inlInProof_7 h.toExt).φ (U.hMap_8 i).2 = g₀ • (U.hMap_8 i).2 := hg₀ _ ((U.overLine i).2.mono subgroupInProof_124)
  have hInlIdentity_39 : (inlInProof_7 h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((inlInProof_7 h.toExt).φ (k • u) ⊞₂ (inlInProof_7 h.toExt).φ (k • w)) := by
    rw [hg₀ _ (K1HstTheory.indepCondition_11 h.toExt
      (K1HstTheory.monoLeftSubsetUnionLeft h.toExt (hIntegerIdentity_2.mono hK1) (hwJ.mono hK2)) A), isUnitComap, padicIntDistinct,
      K1HstTheory.indepConditionEq_5 h.toExt]
  have hInlIdentity_41 : (inlInProof_7 h.toExt).φ (A • (k • u)) = A • (inlInProof_7 h.toExt).φ (k • u) := by
    rw [hg₀ _ (K1HstTheory.indepCondition_11 h.toExt (hIntegerIdentity_2.mono hK1) A), isUnitComap, K1HstTheory.indepConditionEq_8 h.toExt]
  have submoduleZMod_11 : σ • (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 = (inlInProof_7 h.toExt).φ (U.hMap_8 i).1 := hToExt_15 _ (U.overLine i).1
  have fU : σ • (inlInProof_7 h.toExt).φ (U.hMap_8 i).2 = (inlInProof_7 h.toExt).φ (U.hMap_8 i).2 := hToExt_15 _ (U.overLine i).2
  have eg : ∀ a b : h.W.M.F, dist (g⁻¹ • a) b = dist a (g • b) := fun a b => by
    rw [← K1HstTheory.distIdentity_164 h.toExt g (g⁻¹ • a) b, smul_inv_smul]
  have detLaw : dist (σ • (inlInProof_7 h.toExt).φ (k • y)) ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) ≤ U.θ := by
    rw [← submoduleZMod_11, K1HstTheory.distIdentity_164 h.toExt, subIffAsIdeal, c1, K1HstTheory.distIdentity_164 h.toExt, uInProof_2]
    have t1 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.hMap_8 i).1
    have t3Impl : dist (g⁻¹ • y) (ℓ i).1 ≤ o := by rw [eg]; exact hdy
    linarith [(U.isOpenMemTarget i).1, dist_comm (U.hMap_8 i).1 (ℓ i).1]
  have logDetGt : dist (σ • (inlInProof_7 h.toExt).φ (k • u)) ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) ≤ U.θ := by
    rw [← fU, K1HstTheory.distIdentity_164 h.toExt, isUnitComap, c2, K1HstTheory.distIdentity_164 h.toExt, hku]
    have t1 := dist_triangle (g⁻¹ • u) (ℓ i).2 (U.hMap_8 i).2
    have t3Impl : dist (g⁻¹ • u) (ℓ i).2 ≤ o := by rw [eg]; exact hdu
    linarith [(U.isOpenMemTarget i).2, dist_comm (U.hMap_8 i).2 (ℓ i).2]
  have divisorsImageInr : CardFilterCondition (σ • (inlInProof_7 h.toExt).φ (k • y)) := by
    show (σ • (inlInProof_7 h.toExt).φ (k • y)).firstMoment = 0
    rw [subIffAsIdeal, K1HstTheory.indepConditionEq_3 h.toExt, K1HstTheory.indepConditionEq_3 h.toExt, K1HstTheory.indepConditionEq_3 h.toExt]
    exact hy0
  have mU : CardFilterCondition (σ • (inlInProof_7 h.toExt).φ (k • u)) := by
    show (σ • (inlInProof_7 h.toExt).φ (k • u)).firstMoment = 0
    rw [isUnitComap, K1HstTheory.indepConditionEq_3 h.toExt, K1HstTheory.indepConditionEq_3 h.toExt, K1HstTheory.indepConditionEq_3 h.toExt]
    exact hu0
  have maxInProof_2 : CardFilterCondition (σ • (inlInProof_7 h.toExt).φ (k • w)) := by
    show (σ • (inlInProof_7 h.toExt).φ (k • w)).firstMoment = 0
    rw [padicIntDistinct, K1HstTheory.indepConditionEq_3 h.toExt, K1HstTheory.indepConditionEq_3 h.toExt, K1HstTheory.indepConditionEq_3 h.toExt]
    exact hw0
  have hnW : radius (σ • (inlInProof_7 h.toExt).φ (k • w)) = radius w := by
    rw [padicIntDistinct, K1HstTheory.matrixIdentityPowLeftInjEq h.toExt, K1HstTheory.matrixIdentityPowLeftInjEq h.toExt, K1HstTheory.matrixIdentityPowLeftInjEq h.toExt]
  have hLe_146 : radius ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) ≤ ρ := by
    rw [c1, K1HstTheory.matrixIdentityPowLeftInjEq h.toExt]; exact (U.norm_le i).1
  have hρ : 0 ≤ ρ := (RadialMetricAction.valueNonneg _).trans (U.norm_le i).1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.rBound_4
  have hA0Impl : A ≠ 0 := fun h0 => by
    have := U.rBound_4
    rw [h0] at this
    exact absurd this (by norm_num)
  have hLtOfLtOfLeDistinct : (A : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hA1).ne'
  obtain ⟨hLogBound_48, -⟩ := U.polynomialMvPolynomial_10
  have hValuationIdentity_5 : CardFilterCondition ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1) := (hLogBound_48 _ (U.mem i).1).1
  have hU₀ : CardFilterCondition ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2) := by
    have e1 : (A • (inlInProof_7 h.toExt).φ (U.hMap_8 i).2).firstMoment = 0 := (hLogBound_48 _ (U.mem i).2.1).1
    rw [L2Filtration.mulIdentity_2] at e1
    exact (mul_eq_zero.1 e1).resolve_left hLtOfLtOfLeDistinct
  have monicInProof_36 : (A • σ • (inlInProof_7 h.toExt).φ (k • w)).firstMoment = 0 := by
    have e : (σ • (inlInProof_7 h.toExt).φ (k • w)).firstMoment = 0 := maxInProof_2
    rw [L2Filtration.mulIdentity_2, e, mul_zero]
  obtain ⟨kInProof_2, hzcImpl, hzb, hzJ, hDistStrictBound⟩ :=
    distBound_29 h.toExt monicInProof_36 (K1HstTheory.indepCondition_11 h.toExt (hSigEqMulLeMulOfNonnegRight _ hwJ) A) U.hValuePos_15
  have mvPolynomialCastRingHom_6 : A • (A⁻¹ • kInProof_2) = kInProof_2 := by rw [smul_smul, mul_inv_cancel₀ hA0Impl, one_smul]
  have hwc : CardFilterCondition (A⁻¹ • kInProof_2) := by
    have e : kInProof_2.firstMoment = 0 := hzcImpl
    show (A⁻¹ • kInProof_2).firstMoment = 0
    rw [L2Filtration.mulIdentity_2, e, mul_zero]
  have hAdm : A • (A⁻¹ • kInProof_2) ∈ artinLSeries_12 h.toExt U.r' := by
    rw [mvPolynomialCastRingHom_6]
    simp only [artinLSeries_12, Set.mem_setOf_eq]
    refine ⟨hzcImpl, hzb, ?_, labOfApply, hfarImpl, hzJ⟩
    have t1 : radius kInProof_2 ≤ dist kInProof_2 (A • σ • (inlInProof_7 h.toExt).φ (k • w)) +
        radius (A • σ • (inlInProof_7 h.toExt).φ (k • w)) := dist_triangle kInProof_2 (A • σ • (inlInProof_7 h.toExt).φ (k • w)) 0
    rw [RadialMetricAction.valuationIdentity_3, hnW, dist_comm] at t1
    have t2 := mul_le_mul_of_nonneg_left hLe_83 (NNReal.coe_nonneg A)
    have t3Impl := U.powBoundInProof_5
    have univPiFinset : U.θ ≤ A * U.θ := le_mul_of_one_le_left U.hValuePos_15.le hA1
    linarith
  have hst := MetricSpaceStepConditionConcaveOn.DerivationIntermediateFieldCondition.toExtInProof_4 (PairCondition.subInProof_54 (h.detEqFromCols p)) U.s.elimMemRange U.intermediateFieldAlgebraicNumbers U.polynomialMvPolynomial_10 U.adm
    (U.mem i).2.2.1 hU₀ hwc hAdm U.hValueNonneg_3
  have hg : ∀ (Y : h.W.M.F) (m m' : (h.detEqFromCols p).T.toLatticeSystem.X),
      (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval Y m - (PairCondition.subInProof_54 (h.detEqFromCols p)).mvPolynomialInProof_4 U.s.mvPolynomialEqAeval Y m' =
        (h.detEqFromCols p).surjectiveIffValuation.b Y m - (h.detEqFromCols p).surjectiveIffValuation.b Y m' := fun Y m m' => by
    show (h.detEqFromCols p).surjectiveIffValuation.b Y m - (h.detEqFromCols p).surjectiveIffValuation.b Y U.s.mvPolynomialEqAeval -
      ((h.detEqFromCols p).surjectiveIffValuation.b Y m' - (h.detEqFromCols p).surjectiveIffValuation.b Y U.s.mvPolynomialEqAeval) = _
    ring
  have hst' : |(h.detEqFromCols p).surjectiveIffValuation.b ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1)
        (mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval (A • ((inlInProof_7 h.toExt).φ (U.hMap_8 i).2 ⊞₂ A⁻¹ • kInProof_2))) -
      (h.detEqFromCols p).surjectiveIffValuation.b ((inlInProof_7 h.toExt).φ (U.hMap_8 i).1)
        (mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval (A • (inlInProof_7 h.toExt).φ (U.hMap_8 i).2))| ≤ U.r * √(2 * (U.e + U.κ)) + U.ε := by
    rw [← hg]; exact hst
  have distInProof_16 : dist (A • σ • (inlInProof_7 h.toExt).φ (k • w)) (A • (A⁻¹ • kInProof_2)) ≤ U.θ := by rw [mvPolynomialCastRingHom_6]; exact hDistStrictBound
  have hInlIdentity_64 : radius (σ • (inlInProof_7 h.toExt).φ (k • w)) ≤ ρ := by rw [hnW]; exact hLe_83
  have valuationAlgebraMap_5 := K1HstTheory.indepCondition_13 U.s.elimMemRange divisorsImageInr hValuationIdentity_5 mU hU₀ maxInProof_2 hwc detLaw logDetGt distInProof_16 hInlIdentity_64 hLe_146 U.hValuePos_15.le hA1
  have logInProof_154 : ∀ Z : h.W.M.F, (h.aevalEqValuationSubring p).shiftBoundSubtype σ (mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval Z) = mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval (σ • Z) := by
    intro Z
    rw [hnAppEq (h.detEqFromCols p) (h.aevalEqValuationSubring p) (⟨h.W.act, h.W.rank_act⟩ : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) h.W.M)
      (by intro g' κ _ S; exact h.actIdentity_2 p g' S) σ U.s.mvPolynomialEqAeval Z, hToExt_14]
    rfl
  have hb : ∀ (Y : h.W.M.F) (m : (h.detEqFromCols p).T.toLatticeSystem.X),
      (h.detEqFromCols p).surjectiveIffValuation.b Y m = (h.detEqFromCols p).surjectiveIffValuation.b (σ • Y) ((h.aevalEqValuationSubring p).shiftBoundSubtype σ m) :=
    fun Y m => (TendstoOrderLeOfForallPosLeAddTheory.sumCongrEq h p σ Y m).symm
  have e1 : (h.detEqFromCols p).surjectiveIffValuation.b ((inlInProof_7 h.toExt).φ (k • y))
      (mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval (A • ((inlInProof_7 h.toExt).φ (k • u) ⊞₂ (inlInProof_7 h.toExt).φ (k • w)))) =
      (h.detEqFromCols p).surjectiveIffValuation.b (σ • (inlInProof_7 h.toExt).φ (k • y)) (mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval
        (A • (σ • (inlInProof_7 h.toExt).φ (k • u) ⊞₂ σ • (inlInProof_7 h.toExt).φ (k • w)))) := by
    rw [hb, logInProof_154, K1HstTheory.indepConditionEq_5 h.toExt]
  have e2 : (h.detEqFromCols p).surjectiveIffValuation.b ((inlInProof_7 h.toExt).φ (k • y))
      (mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval (A • (inlInProof_7 h.toExt).φ (k • u))) =
      (h.detEqFromCols p).surjectiveIffValuation.b (σ • (inlInProof_7 h.toExt).φ (k • y)) (mvPolynomialEqLam (h.detEqFromCols p) U.s.mvPolynomialEqAeval
        (A • σ • (inlInProof_7 h.toExt).φ (k • u))) := by
    rw [hb, logInProof_154, K1HstTheory.indepConditionEq_8 h.toExt]
  have hPolynomialBound : ∀ x : h.W.M.F, U.s.toExtInProof_2.b y (U.s.toExtInProof_2.isUnitIffEval x) = U.s.toExtInProof_2.b (k • y) (U.s.toExtInProof_2.isUnitIffEval (k • x)) :=
    fun x => by rw [ArtinLSeries.LamDenseIsDenseLamData.artinLSeriesEq U.s.toExtInProof_2 k x, ArtinLSeries.LamDenseIsDenseLamData.sumCongrEq U.s.toExtInProof_2 k y]
  have hvol : ∀ x : h.W.M.F, U.s.toExtInProof_2.integralIdentity (U.s.toExtInProof_2.isUnitIffEval x) = 0 := fun x => by
    show U.s.toExtInProof_2.surjectiveIffValuation.integralIdentity (U.s.toExtInProof_2.surjectiveIffValuation.realizeFiltration x.shiftByNegFirstMoment) = 0
    rw [ArithmeticProofFramework.GeometryPlace.integralIdentityIdentity_8]
    exact L2Filtration.valueEqZero_13 (IntegralNonposBasicTheory.matrixIdentity_7 h.toExt) x
  rw [hPolynomialBound, hPolynomialBound, K1HstTheory.indepConditionEq_5 h.toExt, K1HstTheory.indepConditionEq_8 h.toExt,
    U.s.toExtEqPairCondition (k • y) (hvol _), U.s.toExtEqPairCondition (k • y) (hvol _), U.s.toExtEqInl, U.s.toExtEqInl, hInlIdentity_39, hInlIdentity_41,
    hg, e1, e2]
  have key : 0 ≤ (A : ℝ) * U.θ * (6 * ρ + 5 * U.θ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg A) U.hValuePos_15.le) (by linarith [U.hValuePos_15])
  linarith [valuationAlgebraMap_5, hst', hγ, key]

end IndepCondition

end ArtinLSeries.PlaceApproximation

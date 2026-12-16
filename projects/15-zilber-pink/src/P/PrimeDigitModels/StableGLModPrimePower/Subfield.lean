module

public import P.PrimeDigitModels.StableGLModPrimePower.Base

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
export _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift (topEqZero)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (aevalEqRange iocIdentity)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry _root_.ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ} {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j}

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem cLeMatrix (h : ∀ i, c ≤ conePairing (u i) z) (N : ℕ) : c ≤ conePairing (grpOver u N) z := by
  refine le_trans ?_ ((grpOverMembership u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  calc c * (N + 1) = ∑ _i ∈ Finset.range (N + 1), c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
omit [IsCompleteCAT0 X] in
theorem cLeMatrix_2 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ conePairing (u i) z) : c ≤ conePairing x z := by
  have hc : Continuous fun y : X => conePairing y z := by unfold conePairing radius; fun_prop
  exact ge_of_tendsto ((hc.tendsto x).comp lim) (Eventually.of_forall h)
end Cone

def zModSubmoduleZMod (O : LiftingModel D η l G) (a b : VectorModPow p j) : O.T.N.F :=
  hiEndNNReal η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (windowTent η l) (reduceModP a)
def submoduleZMod_27 (D : PrimeDigitModel W) (η l : ℝ) (j : ℕ) : W.M.F :=
  liftDigitFiltration D η l j (hiEndNNReal η l) (windowTent η l) (submoduleZMod_6 p j 0) ⊞₂ liftDigitFiltration D η l j (hiEndNNReal η l) 0 (submoduleZMod_6 p j 1)

theorem matrixBound_8 (O : LiftingModel D η l G) (u u' : W.M.F) : conePairing u u' ≤ conePairing (O.embed u) (O.embed u') :=
  O.T.embed.matrixNonpos u u'
theorem matrixIdentityEq_2 (O : LiftingModel D η l G) (u : W.M.F) : radius (O.embed u) = radius u :=
  O.T.embed.matrixIdentityEq_3 u
variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG
theorem leSuccSubmoduleZMod : IsCenteredEquivariant (G.up (j + 1)) :=
  (hG.matrixGtIndicatorBase h j.le_succ).1
theorem submoduleZModIdentity_2 {a b : ℕ} (hab : a ≠ b) :
    O.G' (basisVec a) ⊞₂ O.G' (basisVec b) = O.embed (G.up (j + 1) (submoduleZMod_6 p j a) ⊞₂ G.up (j + 1) (submoduleZMod_6 p j b)) := by
  have e := finrankIdentityIdentity_2 O h hG 1 hab
  rw [columnBoxSum, spanIdentity_14 hab] at e
  exact e
theorem succCondition_3 {a b : VectorModPow p j} (ha : reduceModP a ≠ 0) (hb : reduceModP b ≠ 0) : O.Z.SuccCondition
    (O.G' a ⊞₂ O.G' b) := by
  exact O.Z.succCondition.cone.box _ (O.succCondition_2 h hG ha) _ (O.succCondition_2 h hG hb)
theorem powEqMul_5 {L : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal L) : radius (G.up (j + 1) L) ^ 2 = j * windowMass η :=
    by
  rw [PrimePowerFiltrationRule.up]
  exact hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ))
theorem matrixEqZero_17 {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))} (hL : IsUniformLocal (pairVariables L L')) :
    conePairing (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  obtain ⟨u₁, lamSubmodule, ind⟩ := indepIff.1 hL
  have n := leSuccSubmoduleZMod h hG
  exact matrixEqZero_3 ind (n.isCentered _ u₁) (n.eqv.aevalEqU u₁) (n.eqv.aevalEqU lamSubmodule)
theorem powEqMul_11 : radius (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1)) ^ 2 = 2 * (j * windowMass η) := by
  have u := (generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one).valuationIdentity_2
  rw [submoduleZModIdentity_2 O h hG zero_ne_one, matrixIdentityEq_2, powEqMatrix, powEqMul_5 h hG (indepIff.1 u).1,
      powEqMul_5 h hG (indepIff.1 u).2.1,
    matrixEqZero_17 h hG u]
  ring
theorem powEqMeasure_2 : radius (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) ^ 2 =
    hiEndNNReal η l ^ 2 * (2 * (j * windowMass η)) + ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂logMeasure p := by
  have hψ := unfoldFunProp (p := p) η l
  have k := ((O.Z.succCondition.cone.smul (hiEndNNReal η l) _
    (succCondition_3 O h hG (zModNeZero_2 (p := p) (j := j) 0) (zModNeZero_2 (p := p) (j :=
        j) 1))).coneAckMembershipNe hψ).1 _ (zModNeZero_2 (p := p) (j := j) 0)
  rw [zModSubmoduleZMod, powEqMatrix, k, valuationIdentity_3, mul_pow, powEqMul_11 O h hG, ← matrixEqPow,
      O.Z.matrixEqIntegral hψ hψ (zModNeZero_2 (p := p) (j := j) 0), O.castGtNeSec h hG]
  ring
omit hG in
theorem submoduleZModEqMeasure : radius (submoduleZMod_27 D η l j) ^ 2 =
    hiEndNNReal η l ^ 2 * (2 * (j * windowMass η)) + ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂logMeasure p := by
  obtain ⟨u₀, u₁, ind⟩ := indepIff.1 (generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one).valuationIdentity_2
  have hψ := unfoldFunProp (p := p) η l
  have h0 : IsBoundedWeight p (0 : ℝ → ℝ≥0) := IsBoundedWeight.const 0
  have hAuxBnd : IsCenteredEquivariant (liftDigitFiltration D η l j (hiEndNNReal η l) (windowTent η l)) := spanRange_5 fun i => exactsConst hψ i
  have powBoundInProof_14 : IsCenteredEquivariant (liftDigitFiltration D η l j (hiEndNNReal η l) 0) := spanRange_5 fun i => exactsConst h0 i
  rw [submoduleZMod_27, powEqMatrix, ← matrixEqPow, ← matrixEqPow, matrixEqMeasure h hψ hψ u₀, matrixEqMeasure h h0 h0 u₁,
    matrixEqZero_3 ind (hAuxBnd.isCentered _ u₀) (hAuxBnd.eqv.aevalEqU u₀) (powBoundInProof_14.eqv.aevalEqU u₁)]
  simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, MeasureTheory.integral_zero]
  ring
theorem finsuppSingle_9 (g : stableGLModPow p j) (a : ℕ) : AtTopMatrixCondition G g (Finsupp.single a (-1)) ((matrixZModSubgroupZMod evenEmbedding g a).existsCharZeroIsAlgClosed W) := by
  have e := monoOffPar h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rw [finsuppIdentity_8, one_smul] at e
  simpa using e
omit [Fact p.Prime] [W.IsDense] h hG in
theorem finsuppSingleEq (i : ℕ) : submoduleAddSubmonoid (subgroupZMod_7 p j i) {0, 1} = submoduleAddSubmonoid 1 {0, 1} := by
  have e := (finrankIdentityEqSubmoduleSubfield (p := p) (j := j) i).2.2
  exact coePairImagePairEq (e 0 (by omega) (by omega)) (e 1 (by omega) (by omega))
theorem finsuppSingle_10 (i : ℕ) : AtTopMatrixCondition G (subgroupZMod_7 p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (submoduleZMod_24 W j (2 * i + 2) (2 * i + 3)) := by
  rw [← subgroupZModEqSubmoduleZMod, matrixZModTopIdentityEq _ zero_ne_one]
  exact (finsuppSingle_9 h hG _ 0).box h hG (finsuppSingle_9 h hG _ 1)
variable {O} {primeInProof_36 primeInProof_37 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem finsuppSingleAevalIdentity (hu : AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} (aevalIdentity_8 p l)) u) (i : ℕ) :
    AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} (hiEndNNReal η l)) (submoduleZModMatrix j (aevalIdentity_4 η l) u i) := by
  have hb := (finsuppSingle_5 h hG (finsuppSingleEq i).symm hu).box h hG ((finsuppSingle_10 h hG i).smul h hG (aevalIdentity_4 η l))
  unfold submoduleZModMatrix
  refine finsuppSingle_5 h hG (finsuppSingleEq i) ?_
  convert hb using 1
  rw [finsuppSingleEqFinsupp zero_ne_one, finsuppSingleEqFinsupp zero_ne_one, vojtaConjectureEqArithmetic h]
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      NNReal.coe_add]
  split_ifs <;> ring
theorem finitePlaceLeInfinitePlace (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hu : MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) (S.indicator primeInProof_36) (S.indicator primeInProof_37) u) (i : ℕ) :
    radius (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) ^ 2 ≤ conePairing (O.embed (submoduleZModMatrix j (aevalIdentity_4 η l) u i)) (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) := by
  set g := subgroupZMod_7 p j i
  set n : ℕ → W.M.F := fun k => (matrixZModSubgroupZMod evenEmbedding g k).existsCharZeroIsAlgClosed W
  set θ := aevalIdentity_4 η l
  have hψ := unfoldFunProp (p := p) η l
  have ha := hb.hp.indicatorInProof hS
  have ha' := hb.hm.indicatorInProof hS
  have e0 := zModNeZero_2 (p := p) (j := j) 0
  have e1 := zModNeZero_2 (p := p) (j := j) 1
  have sup : ∀ x y z : O.T.N.F, conePairing x z + conePairing y z ≤ conePairing (x ⊞₂ y) z := fun x y z => by
    simpa only [matrixIdentity _ z] using matrixBound z x y
  have subsetAdjoinInlMem : ∀ k, n k ∈ subInProof_15 G g := fun k => xMembership_3 (finsuppSingle_9 h hG g k)
  have univIdentityMemSpan : O.embed (submoduleZModMatrix j θ u i) = O.embed u ⊞₂ θ • (O.embed (n 0) ⊞₂ O.embed (n 1)) := by
    have a : O.embed (submoduleZModMatrix j θ u i) = O.embed u ⊞₂ O.embed (θ • submoduleZMod_24 W j (2 * i + 2) (2 * i + 3)) :=
      (distIdentity_9 h hG O.T (xMembership_3 (finsuppSingle_5 h hG (finsuppSingleEq i).symm hu.finsuppSingle_2))
        (xMembership_3 ((finsuppSingle_10 h hG i).smul h hG θ))).2.1
    have b : O.embed (submoduleZMod_24 W j (2 * i + 2) (2 * i + 3)) = O.embed (n 0) ⊞₂ O.embed (n 1) := by
      rw [← subgroupZModEqSubmoduleZMod, matrixZModTopIdentityEq _ zero_ne_one]; exact (distIdentity_9 h hG O.T (subsetAdjoinInlMem 0) (subsetAdjoinInlMem 1)).2.1
    rw [a, ← b]; exact congrArg _ (O.T.embed.continuousContinuousEq_2 _ _)
  have hMatrixEqMul_3 : ∀ k m, m < 2 → conePairing (O.embed (n k)) (O.G' (basisVec m)) = if k = m then -(j * windowMass η) else 0 := by
    intro k m hm
    have boundedDegreeRename_2 := zModNeZero g m
    have on : ∀ {x : W.M.F},
        IsFixedByStabilizer (evenForm (column g m)) x → (matrixZModSubgroupZMod evenEmbedding g m).subringInProof_3 x := fun hx => hx.on (submoduleZModFinrankIdentity_2 g m).ge
    have hEqvReflIdentity := on ((leSuccSubmoduleZMod h hG).eqv.aevalEqU (submoduleZMod_15 boundedDegreeRename_2))
    rw [← (finrankIdentityEqSubmoduleSubfield i).2.2 m (by omega) (by omega), matrixIdentity]
    refine ((distIdentity_9 h hG O.T (xMembership_3 (LiftingModel.finsuppGeSubmoduleZMod h hG g m)) (subsetAdjoinInlMem k)).2.2).trans ?_
    split_ifs with injRingHom
    · subst injRingHom
      have e := IsDenseAtTopTheory.matrixEqMul_27 h hG g k
      rw [(IsDenseAtTopTheory.topInProof_9 (on ((hG.subalgebraMatrixMatrix h).eqv.aevalEqU (submoduleZMod_15 boundedDegreeRename_2)))).matrixBound (IsDenseAtTopTheory.spanRangeEqZero _)
        (IsDenseAtTopTheory.topInProof_9 hEqvReflIdentity), matrixIdentity _ (offWindowHighDigits _ _ _ _ _), (hG.matrixIdentity_57 h (submoduleZMod_15 boundedDegreeRename_2)).2.1] at e
      linarith
    refine matrixEqZero_8 ((leSuccSubmoduleZMod h hG).isCentered _ (submoduleZMod_15 boundedDegreeRename_2)) hEqvReflIdentity ?_
    simp only [FamElimInrDepNilData.subalgebraMvPolynomial, n, matrixZModSubgroupZMod, FamElimInrDepNilData.existsCharZeroIsAlgClosed, inv_smul_smul]
    refine (moveIdentity_4 (PartitionPath.submoduleCondition_2 le_top) : RenamingDisjointCondition _ (negCoordinateFiltration W _)).existsMvPolynomialAeval
        (Finset.disjoint_singleton.2 fun e => ?_)
    exact injRingHom (evenEmbedding.injective (congrArg Prod.snd e : evenEmbedding m = evenEmbedding k)).symm
  have ms : ∀ k, conePairing (O.embed (n k)) (O.Z.F (windowTent η l) (reduceModP (basisVec 0 : VectorModPow p j))) =
      -(if k = 0 then ∫ μ, (windowTent η l μ : ℝ) ∂O.Z.m else 0) := fun k => by
    rw [← (finrankIdentityEqSubmoduleSubfield i).2.2 0 (by omega) (by omega)]; exact (O.eNNRealLeMetric h hG hψ _ k 0).2
  have kV := succCondition_3 O h hG e0 e1
  have pV : ∀ {γ}, IsBoundedWeight p γ → ∀ {d : FpSpace p},
      d ≠ 0 → conePairing (O.Z.F γ d) (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1)) = 0 :=
    fun hγ _ hd => (matrixIdentity _ _).trans ((kV.coneAckMembershipNe hγ).1 _ hd)
  have isUnitDet_2 := hu.grImpl
  rw [← zModEqFinsupp, ← zModEqFinsupp] at isUnitDet_2
  have ind := linearIndependentZMod_2 (p := p) (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [← zModEqFinsupp (p := p) (j := j) 0, ← zModEqFinsupp (p := p) (j := j) 1] at ind
  have bV : aevalIdentity_8 p l * hiEndNNReal η l * (2 * (j * windowMass η)) ≤
      conePairing (O.embed u) (hiEndNNReal η l • (O.G' (basisVec 0) ⊞₂ O.G' (basisVec 1))) := by
    rw [isUnitDet_2]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [matrixIdentity_9, matrixEqPow, powEqMul_11 O h hG, matrixIdentity_2, matrixIdentity_2, pV ha e0, pV ha' e1]
    simp
  have bindEqAlgebraMap : ∫ μ, (S.indicator primeInProof_36 μ * windowTent η l μ : ℝ) ∂O.Z.m ≤
      conePairing (O.embed u) (O.Z.F (windowTent η l) (reduceModP (basisVec 0 : VectorModPow p j))) := by
    rw [isUnitDet_2]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [matrixIdentity_4, matrixIdentity _ (O.Z.F (windowTent η l) _), pV hψ e0, O.Z.matrixEqIntegral ha hψ e0,
        O.Z.matrixEqZero_7 ha' hψ ind]
    simp
  have bN : ∀ k, hiEndNNReal η l * ((if k = 0 then -(j * windowMass η) else 0) + if k = 1 then -(j * windowMass η) else 0) -
      (if k = 0 then ∫ μ,
          (windowTent η l μ : ℝ) ∂O.Z.m else 0) ≤ conePairing (O.embed (n k)) (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) := fun k => by
    refine le_trans ?_ (matrixBound _ _ _)
    rw [matrixIdentity_2, ms k, ← hMatrixEqMul_3 k 0 (by norm_num), ← hMatrixEqMul_3 k 1 (by norm_num)]
    have := matrixBound (O.embed (n k)) (O.G' (basisVec 0)) (O.G' (basisVec 1))
    have := (hiEndNNReal η l).coe_nonneg
    nlinarith
  have hm : O.Z.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := O.Z.icoEqZero
  have hint : ∫ μ, (S.indicator primeInProof_36 μ * windowTent η l μ : ℝ) ∂O.Z.m =
      ∫ μ, (windowTent η l μ * windowTent η l μ : ℝ) ∂O.Z.m + θ * ∫ μ, (windowTent η l μ : ℝ) ∂O.Z.m := by
    rw [← integral_const_mul, ← integral_add (by simpa using (hψ.mul hψ).integrableInProof hm)
      ((hψ.integrableInProof hm).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ μ ∂O.Z.m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact hm] with μ hμ
    exact hb.indicatorEqAdd h hA hμ
  have hTendstoEqDist := powEqMeasure_2 O h hG
  rw [← O.castGtNeSec h hG] at hTendstoEqDist
  have b0Impl := bN 0
  have b1Impl := bN 1
  simp only [if_true, if_false, one_ne_zero, zero_ne_one, zero_add, add_zero] at b0Impl b1Impl
  have hMulLeMulOfNonnegLeftIdentity_12 := mul_le_mul_of_nonneg_left (le_trans (add_le_add b0Impl b1Impl) (sup _ _ _)) θ.coe_nonneg
  rw [univIdentityMemSpan]
  refine le_trans ?_ (sup _ _ _)
  rw [matrixIdentity_4]
  have bu : _ ≤ conePairing (O.embed u) (zModSubmoduleZMod O (basisVec 0) (basisVec 1)) := le_trans (add_le_add bV bindEqAlgebraMap) (matrixBound _ _ _)
  rw [show ((aevalIdentity_8 p l : ℝ≥0) : ℝ) = hiEndNNReal η l + θ by rw [vojtaConjectureEqArithmetic h, NNReal.coe_add], hint] at bu
  rw [hTendstoEqDist]
  ring_nf at bu hMulLeMulOfNonnegLeftIdentity_12 ⊢
  linarith
structure subfieldInProof_3 (O : LiftingModel D η l G) (u Φ : W.M.F) : Prop where
  isUnitComap : Φ ∈ prodMapInProof G 1 {0, 1} (hiEndNNReal η l)
  grImpl : O.embed Φ = zModSubmoduleZMod O (basisVec 0) (basisVec 1)
  on : RenamingDisjointCondition (flatInProof p j 0 1) Φ
  isOpenMemTarget : IsAsymptotic (matrixSubmoduleZMod_2 W j) Φ (submoduleZMod_27 D η l j)
  cut : IsFixedByStabilizer (submoduleZMod_9 p j 0 1) Φ → aevalEqRange W (aevalIdentity_4 η l) u = Φ

theorem existsLimSig (hb : PrimeIcoLinearIndependentIndicator p η l primeInProof_36 primeInProof_37) (hS : MeasurableSet S) (hA : window η l ⊆ S)
    (hu : MvPolynomialPolynomialConstBallData O (aevalIdentity_8 p l) (S.indicator primeInProof_36) (S.indicator primeInProof_37) u) : ∃ Φ, subfieldInProof_3 O u Φ := by
  have hψ := unfoldFunProp (p := p) η l
  have ha := hb.hp.indicatorInProof hS
  have ha' := hb.hm.indicatorInProof hS
  obtain ⟨u₀, u₁, -⟩ := indepIff.1 (generalPositionSubmoduleZMod (p := p) (j := j) zero_ne_one).valuationIdentity_2
  obtain ⟨C,
      hC⟩ := logHeightLeFinrank_3 D (by linarith [h.seven_le]) (exactsConst ha) (exactsConst ha')
          (aevalIdentity_4 η l) hu.fix
    hu.isOpenMemTarget (ξ := submoduleZMod_27 D η l j) (by
      rw [submoduleZMod_27, liftDigitFiltration, liftDigitFiltration]
      congr 1
      · exact spanIdentityMemRangeEq D (exactsConst hψ) (fun i =>
          (exactsConst ha i).intermediateFieldGt measurable_const)
          (fun i hi μ hμ => (hb.aIdentity h hA hi hμ).1.symm) u₀
      · exact spanIdentityMemRangeEq D (exactsConst (IsBoundedWeight.const 0)) (fun i => (exactsConst ha' i).intermediateFieldGt
          measurable_const) (fun i hi μ hμ => (hb.aIdentity h hA hi hμ).2.symm) u₁)
  set ξ := zModSubmoduleZMod O (basisVec 0) (basisVec 1)
  set v := submoduleZModMatrix j (aevalIdentity_4 η l) u with hvImpl
  set b : ℕ → ℕ → W.M.F := fun m N => grpOver (fun i => v (m + i)) N
  set δ : ℕ → ℝ := fun N => √(C / (N + 1))
  have submoduleInProof_8 : ∀ m N, AtTopMatrixCondition G 1 (finsuppSingle_6 {0, 1} (hiEndNNReal η l)) (b m N) :=
    fun m N => AtTopMatrixCondition.mvPolynomialNeIsHomogeneous h hG (fun i => finsuppSingleAevalIdentity h hG hu.finsuppSingle_2 (m + i)) N
  have e : ∀ {X : Type} [MetricSpace X] [RadialMetricAction X] (x y : X),
      dist x y ^ 2 = radius x ^ 2 + radius y ^ 2 - 2 * conePairing x y :=
    fun x y => by unfold conePairing; ring
  have key : ∀ m N, dist (O.embed (b m N)) ξ ≤ δ N ∧
      ∀ z, RenamingDisjointCondition (flatInProof p j 0 1) z → asymptoticDist (matrixSubmoduleZMod_2 W j) z (submoduleZMod_27 D η l j) ≤ dist (b m N) z + 2 * δ N :=
          by
    intro m N
    obtain ⟨r, -, hr, hx⟩ := hC m N
    have lo : radius ξ ^ 2 ≤ conePairing (O.embed (b m N)) ξ := by
      show _ ≤ conePairing (O.T.embed.mapFiltration (grpOver (fun i => submoduleZModMatrix j (aevalIdentity_4 η l) u (m + i)) N)) _
      rw [grpOverIdentity_4 h hG O.T (fun i => xMembership_3 (finsuppSingleAevalIdentity h hG hu.finsuppSingle_2 (m + i)))]
      exact cLeMatrix (fun i => finitePlaceLeInfinitePlace h hG hb hS hA hu (m + i)) N
    have c := (le_abs_self _).trans (matrixLeMul (O.embed (b m N)) ξ)
    rw [matrixIdentityEq_2] at c
    have n := submoduleZModEqMeasure (D := D) (j := j) h
    rw [← powEqMeasure_2 O h hG] at n
    have := valueNonneg ξ
    have := valueNonneg (b m N)
    have : radius ξ ≤ radius (b m N) := by nlinarith
    have := pow_le_pow_left₀ (valueNonneg ξ) this 2
    refine ⟨Real.le_sqrt_of_sq_le (by rw [e, matrixIdentityEq_2]; linarith [sq_nonneg r]),
        fun z hz => (hx z hz).trans ?_⟩
    have : r ≤ δ N := (le_abs_self r).trans (Real.abs_le_sqrt (by linarith))
    rw [dist_comm]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto
        (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0))
    rwa [Real.sqrt_zero] at t
  have tg : ∀ m, Tendsto (fun N => O.embed (b m N)) atTop (𝓝 ξ) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (key m N).1) hδ)
  have iso : ∀ m m' N N', dist (b m N) (b m' N') = dist (O.embed (b m N)) (O.embed (b m' N')) :=
    fun m m' N N' => (distIdentity_9 h hG O.T (xMembership_3 (submoduleInProof_8 m N)) (xMembership_3 (submoduleInProof_8 m' N'))).1.symm
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1
        (tg 0).cauchySeq ε hε).imp fun K hK a ha c hc => iso 0 0 a c ▸ hK a ha c hc)
  have all : ∀ m, Tendsto (b m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun N => (dist_triangle _ (b 0 N) _).trans (add_le_add
      ((iso m 0 N N).trans_le ((dist_triangle_right _ _ ξ).trans (add_le_add (key m N).1
          (key 0 N).1))) le_rfl))
      (by have := (hδ.add hδ).add (tendsto_iff_dist_tendsto_zero.1 hΦ); rwa [add_zero,
          add_zero] at this)
  have hTendstoIffDistTendstoZero_2 : O.embed Φ = ξ :=
      tendsto_nhds_unique ((O.T.embed.lipschitzWithInProof_2.continuous.tendsto Φ).comp hΦ) (tg 0)
  have hFlatEqBy_2 : RenamingDisjointCondition (flatInProof p j 0 1) Φ := by
    intro g I' hg hd
    obtain ⟨m, hm⟩ := atTopIdentity (p := p) (j := j) I'
    have cone := isClosedIdentity_2 (X := W.M.F) {g}
    have fix : ∀ N, b m N = g • b m N := fun N => by
      have e := (grpOverMembership (fun i => v (m + i)) N).2.2.2 _ (cone.1.projIdentitySmul cone.2) fun i _ => by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        exact boxZeroNeOne hu.fix _ (m + i) g I' hg (Finset.disjoint_union_left.2 ⟨hd,
            hm _ (by omega)⟩)
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq] at e
      exact e.symm
    exact tendsto_nhds_unique (((continuous_const_smul g).tendsto Φ).comp (all m))
        ((all m).congr fix)
  refine ⟨Φ, ⟨mem_closure_of_tendsto hΦ (Eventually.of_forall (submoduleInProof_8 0)), hTendstoIffDistTendstoZero_2, hFlatEqBy_2,
      le_antisymm (ge_of_tendsto'
    (by have := (tendsto_iff_dist_tendsto_zero.1 hΦ).add (hδ.const_mul 2); rwa [mul_zero,
        add_zero] at this)
      fun N => (key 0 N).2 Φ hFlatEqBy_2) (distMeasureNonneg _ _ _), fun hToRingHomIdentity => ?_⟩⟩
  have toXInProof := submoduleMatrixIsClosed (X := W.M.F) (submoduleZMod_9 p j 0 1)
  have szpiroCount : ∀ i, (matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).top W = (matrixZModSubgroupZMod_2 (subgroupZMod_7 p j 0) 0 1).top W := fun i => by
    simp only [FamElimInrDepNilData.top]; rw [← subgroupZModSubmoduleZMod i, ← subgroupZModSubmoduleZMod 0]
  have par : ∀ {y} i, IsFixedByStabilizer (submoduleZMod_9 p j 0 1) y →
      RadialMetricAction.IdealIndRenameBindData ((matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).top W) ((matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).existsCharZeroIsAlgClosed W) y :=
    fun i hy => topInProof_4 (hy.on (le_of_eq (subgroupZModSubmoduleZMod i).symm))
  have isRegularInProof : ∀ y, IsFixedByStabilizer (submoduleZMod_9 p j 0 1) y → ∀ i, conePairing (v i) y = conePairing (v 0) y := by
    suffices ∀ y, IsFixedByStabilizer (submoduleZMod_9 p j 0 1) y → ∀ i,
        conePairing (v i) y = conePairing y u - aevalIdentity_4 η l * conePairing y ((matrixZModSubgroupZMod_2 (subgroupZMod_7 p j 0) 0 1).top W)
      from fun y hy i => by rw [this y hy, this y hy]
    intro y hy i
    have pyImpl := par i hy
    unfold RadialMetricAction.IdealIndRenameBindData at pyImpl
    rw [matrixIdentity, ← szpiroCount i, hvImpl, submoduleZModMatrix, ← subgroupZModEqSubmoduleZMod, ((par i hu.fix).symm.stepCondition (aevalIdentity_4 η l)).matrixBound
      (valueEqZero_12 (topEqZero _) _) ((par i hy).symm.stepCondition _), matrixIdentity_2]
    linear_combination (aevalIdentity_4 η l : ℝ) * pyImpl
  have nb : ∀ i, radius (v i) ≤ radius u + aevalIdentity_4 η l * radius ((matrixZModSubgroupZMod_2 (subgroupZMod_7 p j 0) 0 1).top W) := fun i => by
    rw [hvImpl, submoduleZModMatrix, ← subgroupZModEqSubmoduleZMod, ← szpiroCount i, (matrixIdentity_21 (topEqZero _)).1, ← valuationIdentity_3]
    simpa [radius] using distBound u (aevalIdentity_4 η l • (matrixZModSubgroupZMod_2 (subgroupZMod_7 p j i) 0 1).existsCharZeroIsAlgClosed W) 0 0
  have pc := projIdentity toXInProof.1 toXInProof.2 (v 0)
  set P := proj {y : W.M.F | IsFixedByStabilizer (submoduleZMod_9 p j 0 1) y} (v 0)
  have hContinuousEqUnfold : ∀ z : W.M.F, Continuous fun y => conePairing y z := fun z => by unfold conePairing radius; fun_prop
  have matrixInProof_86 : radius P ^ 2 ≤ conePairing Φ P :=
    ge_of_tendsto ((hContinuousEqUnfold _).continuousAt.tendsto.comp hΦ) (Eventually.of_forall fun N => le_trans
        (le_of_eq (by
      rw [Finset.sum_congr rfl fun i _ => isRegularInProof P pc.1 (0 + i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        pc.2.1]
      push_cast; field_simp)) ((grpOverMembership (fun i => v (0 + i)) N).1 _))
  have hTendstoIffDistTendstoZero : ∀ N,
      radius (b 0 N) ^ 2 ≤ conePairing (v 0) Φ + (radius u + aevalIdentity_4 η l * radius ((matrixZModSubgroupZMod_2 (subgroupZMod_7 p j 0) 0 1).top W)) *
      dist (b 0 N) Φ := by
    intro N
    have s := (grpOverMembership (fun i => v (0 + i)) N).2.1
    rw [Finset.sum_congr rfl fun i _ => (show dist (b 0 N) (v (0 + i)) ^ 2 =
        radius (b 0 N) ^ 2 + radius (v (0 + i)) ^ 2 -
      2 * conePairing (v (0 + i)) (b 0 N) by rw [e, matrixIdentity]), Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s
    have t : ∑ i ∈ Finset.range (N + 1), conePairing (v (0 + i)) (b 0 N) ≤ ∑ i ∈ Finset.range (N + 1),
        (conePairing (v 0) Φ + (radius u + aevalIdentity_4 η l * radius ((matrixZModSubgroupZMod_2 (subgroupZMod_7 p j 0) 0 1).top W)) * dist (b 0 N) Φ) :=
      Finset.sum_le_sum fun i _ => by
        have := matrixLeDist (v (0 + i)) (b 0 N) Φ
        rw [isRegularInProof Φ hToRingHomIdentity] at this
        nlinarith [nb (0 + i), dist_nonneg (x := b 0 N) (y := Φ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
    push_cast at s t
    have hN : (0 : ℝ) < N + 1 := by positivity
    field_simp at s
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have cn : Continuous (radius : W.M.F → ℝ) := by unfold radius; fun_prop
  have t := tendsto_const_nhds (x := conePairing (v 0) Φ) |>.add
    ((tendsto_const_nhds (x := radius u + aevalIdentity_4 η l * radius ((matrixZModSubgroupZMod_2 (subgroupZMod_7 p j 0) 0 1).top W))).mul
      (tendsto_iff_dist_tendsto_zero.1 hΦ))
  rw [mul_zero, add_zero] at t
  have := le_of_tendsto_of_tendsto' (((cn.tendsto Φ).comp hΦ).pow 2) t hTendstoIffDistTendstoZero
  have := pc.2.2.2.2 Φ hToRingHomIdentity
  have := e Φ P
  rw [iocIdentity (subgroupZModSubmoduleZMod 0) hu.fix (aevalIdentity_4 η l), subgroupZModEqSubmoduleZMod]
  show P = Φ
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith)
      (sq_nonneg _)))).symm
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.LevelLift

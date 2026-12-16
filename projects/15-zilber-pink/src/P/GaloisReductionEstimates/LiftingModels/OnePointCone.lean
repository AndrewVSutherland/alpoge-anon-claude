module

public import P.GaloisReductionEstimates.LiftingModels.XLeExp
public import P.GaloisReductionEstimates.LiftingModels.OnePointZMod
import P.GaloisReductionEstimates.LiftingModels.RangeRenamingOnePoint

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (asymptoticDist distMeasureIdentity matrixBound_6)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}
variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace IsDenseAtTopTheory
omit [W.IsDense] in
theorem sumBound_10 {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (C : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) : ∑ v ∈ C, conePairing (z v) u ≤ conePairing (fibZMod p C z s) u := by
  simpa only [fibZMod, Finset.sum_map, Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective _] using
    matrixBound_6 p (C.map (onePointEmbedding p)) (fun v => z (Function.invFun (onePointEmbedding p) v)) (onePointEmbedding p s) u
omit [W.IsDense] in
theorem finsuppNeZero (v : OnePoint (ZMod p)) :
    onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  intro e
  cases v with
  | infty => simpa [onePointZMod_9] using DFunLike.congr_fun e 1
  | coe s => simpa [onePointZMod_9] using DFunLike.congr_fun e 0
omit [W.IsDense] in
theorem univFinsuppEqUniv {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M) (c : ℝ≥0) :
    B.univFinsupp c = radius (fibZMod p Finset.univ
      (fun v => B.F (c • 1) (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v))
      OnePoint.infty) ^ 2 := by
  rw [WeightedProjectiveModel.univFinsupp, DupNamespaceIsDenseTheory.memMapInvFunEq _ fun v _ =>
    (B.smulEq (show IsBoundedWeight p 1 from IsBoundedWeight.const 1) c (finsuppNeZero v)).symm]
omit [W.IsDense] in
theorem submoduleZModFinrankIdentity : IsUniformLocal (pairVariables (evenForm (basisVec 0 : VectorModPow p j)) (evenForm (basisVec 1 : VectorModPow p j))) :=
  ExportDependsOnTheory.submoduleIndep (submoduleZModGt (1 : stableGLModPow p j) Fin.valEmbedding)
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))
theorem starIdentity_5 (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) {L : MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hL : IsUniformLocal L) :
    liftDigitFiltration D η l j c (c • γ) L = c • liftDigitFiltration D η l j 1 γ L := by
  have hp := exactsConst (η := η) (l := l) (j := j) (ϱ := 1) hγ
  rw [liftDigitFiltration, liftDigitFiltration, ← (spanRangeIdentity hp hp c hL).2.1]
  congr 1
  funext i μ
  simp only [liftDigitWeight, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_add, mul_assoc]
def onePointZMod_11 (G : PrimePowerFiltrationRule W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  lab (fun L => c • lowDigitExtension G L) (fun L => c • G.up (j + 1) L) (evenForm (basisVec 0)) (evenForm (basisVec 1))

omit [W.IsDense] in
theorem submoduleZModIdentity_16 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    onePointZMod_11 G c v = c • lowDigitExtension G (evenForm (onePointZMod_27 j v)) ⊞₂ c • G.up (j + 1) (evenForm (onePointZMod_28 j v)) := by
  rw [inftyEq, submoduleZModIdentity_8]
  rfl
variable (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
include h hG

theorem univBound_2 (c : ℝ≥0) : radius (fibZMod p Finset.univ (onePointZMod_11 G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * windowMass η) +
      (D.B evenEmbedding).univFinsupp c := by
  have one : IsBoundedWeight p (1 : ℝ → ℝ≥0) := IsBoundedWeight.const 1
  have evalEqOne : ∀ {Ξ x y : W.M.F}, IsAsymptotic Ξ x y → IsAsymptotic Ξ (c • x) (c • y) := fun e => by
    rw [IsAsymptotic, distMeasureIdentity, show asymptoticDist _ _ _ = 0 from e, mul_zero]
  refine (spanUnivGeMatrixCondition_2 h (one.smul c)
    (fun g E hE => by beta_reduce; rw [smul_comm, (hG.eqvReflInd h).eqv g E hE])
    (fun g E hE => by beta_reduce; rw [smul_comm, (eqvReflSubmoduleMatrix h hG).eqv g E hE])
    (fun L hL => by rw [starIdentity_5 c one hL]; exact evalEqOne (hG.matrixInProof_207 h hL).1) (fun L hL => by
      have e := starIdentity_5 (D := D) (η := η) (l := l) c (show IsBoundedWeight p 0 from IsBoundedWeight.const 0) hL
      rw [_root_.smul_zero] at e
      exact e ▸ evalEqOne (hG.matrixInProof_207 h hL).2) submoduleZModFinrankIdentity _ _).1.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [univFinsuppEqUniv,
    (powEqIntegral_2 _).choose_spec.2.2 _ (D.B evenEmbedding) _ _ (linearIndependentZMod_2 zero_ne_one) _ (one.smul c),
    D.m_B, D.measureIdentity_2 (le_trans (by norm_num) h.seven_le)]
theorem finsuppSingle_16 (g : stableGLModPow p j) (i : ℕ) (c : ℝ≥0) :
    AtTopMatrixCondition G g (Finsupp.single i c) (c • lowDigitExtension G (evenForm (column g i))) ∧
    AtTopMatrixCondition G g (Finsupp.single i c) (c • G.up (j + 1) (evenForm (column g i))) := by
  rw [← (by simp : (c : ℝ) • Finsupp.single i (1 : ℝ) = Finsupp.single i (c : ℝ))]
  constructor <;> refine AtTopMatrixCondition.smul h hG ?_ c
  · simpa using finsuppSingle_4 h hG g i (hG.eqvReflInd h).eqv (ϱ := 1) (by simpa using hG.eqvReflEqv h)
      (by simpa using fun _ hL => (hG.matrixIdentity_57 h hL).1)
  · simpa using finsuppSingle_4 h hG g i (eqvReflSubmoduleMatrix h hG).eqv (ϱ := 1)
      (by simpa using (hG.matrixGtIndicatorBase h j.le_succ).2.2.1)
      (by simpa [matrixEqPow] using fun L (hL : IsUniformLocal L) =>
        hG.powEqFinrank h (hL.comp (polynomialIdentityZMod j.le_succ)))
theorem finsuppSingle_22 (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    AtTopMatrixCondition G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (onePointZMod_11 G c v) := by
  obtain ⟨g, h0, h1, hs⟩ := finrankIdentityIdentity_8 (j := j) v
  have hu := (finsuppSingle_16 h hG g 0 c).1.box h hG (finsuppSingle_16 h hG g 1 c).2
  rw [h0, h1, ← submoduleZModIdentity_16] at hu
  refine hu.congr h hG (onesFinsuppEq h hG g 1 {0, 1} {0, 1} hs c _ _ ?_ ?_) <;>
    intro i <;> rcases i with _ | _ | i <;> simp [Finsupp.single_apply] <;> omega
end IsDenseAtTopTheory

namespace LiftingModel
variable (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)
open IsDenseAtTopTheory
include h hG

omit h hG [W.IsDense] in
def eqvInProof_8 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (onePointZMod_28 j v) ⊞₂ O.G' (onePointZMod_27 j v))

private theorem rangeRenamingIdentity_3 (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.eqvInProof_8 c v = c • O.embed (coordBoxSum G 2) := by
  obtain ⟨g, h0, h1, hs⟩ := finrankIdentityIdentity_8 (j := j) v
  rw [eqvInProof_8, ← h0, ← h1, boxIdentity, ← O.T.huMatrixEq, ← O.T.huMatrixEq, ← (distIdentity_9 h hG O.T
      (subset_closure ⟨_, (finsuppSingle_16 h hG g 1 c).2⟩)
      (subset_closure ⟨_, (finsuppSingle_16 h hG g 0 c).2⟩)).2.1,
    ← boxIdentity, O.T.huMatrixEq, boxMidIdentityEq, coordBoxSum, (by decide : Finset.range 2 = {0, 1}),
    leSuccSubgroupZModEq h hG 1 g _ _ hs.symm, columnBoxSum,
    spanIdentity_59 g (i := 0) (by simp) fun l => matrixConditionSubmoduleZMod h hG (zModNeZero g l),
    Finset.erase_insert (by simp), SupportSingleSubsetIsDenseTheory.spanIdentity_8]

theorem succConditionEqFinsupp (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.SuccCondition (O.eqvInProof_8 c v) ∧ O.embed (onePointZMod_11 G c v) =
    O.Z.F (c • 1) (onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.eqvInProof_8 c v := by
  obtain ⟨g, h0, h1, -⟩ := finrankIdentityIdentity_8 (j := j) v
  have k := fun i => O.succCondition_2 h hG (zModNeZero g i)
  have one : IsBoundedWeight p (1 : ℝ → ℝ≥0) := IsBoundedWeight.const 1
  obtain ⟨φ, hφ, hHasDerivAtEqDifferentiableAt⟩ := isHomogeneousIffClosure (zModNeZero g 0)
  have cone := O.Z.succCondition.cone
  rw [eqvInProof_8, submoduleZModIdentity_16, ← zModEqFinsupp_3 (j := j), ← h0, ← h1]
  refine ⟨cone.smul c _ (cone.box _ (k 1) _ (k 0)), ?_⟩
  simp only [(distIdentity_9 h hG O.T (subset_closure ⟨_, (finsuppSingle_16 h hG g 0 c).1⟩)
    (subset_closure ⟨_, (finsuppSingle_16 h hG g 1 c).2⟩)).2.1, O.T.huMatrixEq, O.xLeExp h hG (zModNeZero g 0),
    O.Z.smulEq one c (zModNeZero g 0)]
  rw [← boxIdentity, ← boxIdentity]
  exact congrArg _ ((boxMidIdentityEq _ _).trans (((O.Z.topInProof one hφ hHasDerivAtEqDifferentiableAt).elimShiftEq (k 1 _ φ hφ hHasDerivAtEqDifferentiableAt)
    (k 0 _ φ hφ hHasDerivAtEqDifferentiableAt)).symm.trans (boxMidIdentityEq _ _)))
theorem cardLePow_28 (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * windowMass η) ≤ radius (fibZMod p C (O.eqvInProof_8 c) s) ^ 2 := by
  have hP : j * windowMass η = radius (O.embed (coordBoxSum G 2)) ^ 2 / 2 := by
    rw [O.matrixIdentityEq_2, ← matrixEqPow, matrixEqMul_4 h hG]
    norm_num
  have lo := sumBound_10 C (O.eqvInProof_8 c) s (O.embed (coordBoxSum G 2))
  simp only [O.rangeRenamingIdentity_3 h hG, matrixIdentity_4, matrixEqPow, Finset.sum_const, nsmul_eq_mul] at lo
  rw [hP]
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg C.card) c.coe_nonneg)
    (sub_nonneg.2 (lo.trans ((le_abs_self _).trans (matrixLeMul _ _)))),
    sq_nonneg (radius (fibZMod p C (O.eqvInProof_8 c) s) - C.card * c * radius (O.embed (coordBoxSum G 2)))]
theorem univFinsuppBound (c : ℝ≥0) : O.Z.univFinsupp c ≤ (D.B evenEmbedding).univFinsupp c := by
  have one : IsBoundedWeight p (1 : ℝ → ℝ≥0) := IsBoundedWeight.const 1
  have sp := O.Z.indicatorIdentityIdentity (linearIndependentZMod_2 zero_ne_one) (one.smul c) Finset.univ
    (O.eqvInProof_8 c) (fun v _ => (O.succConditionEqFinsupp h hG c v).1) OnePoint.infty
  have up := univBound_2 h hG c
  have e := labEqCard h hG O.T Finset.univ (fun v _ => finsuppSingle_22 h hG c v) OnePoint.infty
  rw [← O.matrixIdentityEq_2] at up
  rw [show O.embed (fibZMod p Finset.univ (onePointZMod_11 G c) OnePoint.infty) = _ from e,
    DupNamespaceIsDenseTheory.memMapInvFunEq _ (fun v _ => (O.succConditionEqFinsupp h hG c v).2), sp.1, powEqMatrix, sp.2] at up
  rw [univFinsuppEqUniv]
  linarith [O.cardLePow_28 h hG c Finset.univ OnePoint.infty]
theorem castGtNeSec : O.Z.m = logMeasure p := by
  rw [← D.measureIdentity_2 (le_trans (by norm_num) h.seven_le), ← D.m_B evenEmbedding]
  refine O.Z.measureRealEq (D.B evenEmbedding) ?_ (O.univFinsuppBound h hG)
  have prodEqMul : (D.B evenEmbedding).m.real Set.univ = Real.log p := by
    rw [D.m_B]
    exact D.isFiniteMeasureEqReal.2.2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((O.realEqLog h hG).trans prodEqMul.symm)
end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry

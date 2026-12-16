module

public import P.PrimeDigitModels.StableGLModPrimePower.GroupTheoryLemmas
public import P.PrimeDigitModels.StableGLModPrimePower.Shift
public import P.PrimeDigitModels.StableGLModPrimePower.SubgroupZModOnePointZModPairAddData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

theorem spanIdentity_14 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : ℕ → X) :
    boxSum ({0, 1} : Finset ℕ) u = u 0 ⊞₂ u 1 := by
  rw [show boxSum ({0, 1} : Finset ℕ) u =
      boxSum {0, 1} fun i => if i ∈ ({0, 1} : Finset ℕ) then u i else 0 by
    unfold boxSum; congr 1; exact List.map_congr_left fun i hi => by simp [Finset.mem_toList.1 hi],
    ConjMetricSpaceTheory.spanIdentity_34 (by decide) subset_rfl fun i hi => by simp [hi]]
  simp

abbrev finsuppSingle_14 (ϱ : ℝ≥0) : ℕ →₀ ℝ := Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ)

abbrev matrixIdentity_10 (g : stableGLModPow p j) (s : OnePoint (ZMod p)) : FpSpace p := onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) s

abbrev onePointZMod_11 (q y : PrimePowerFiltrationRule W (j + 1)) (g : stableGLModPow p j) : OnePoint (ZMod p) → W.M.F :=
  lab q y (evenForm (column g 0)) (evenForm (column g 1))

theorem matrixIdentityNeZero (g : stableGLModPow p j) (s) : matrixIdentity_10 g s ≠ 0 := valueNeZero_60 (linearIndependentZMod g) s

theorem AtTopMatrixCondition.uMembership {g : stableGLModPow p j} {β} {u : W.M.F} (hu : AtTopMatrixCondition G g β u) : u ∈ subInProof_15 G g :=
  ArithmeticProofFramework.ResidueGeometry.AtTopMatrixCondition.zModIff hu

variable [W.IsDense] (O : LiftingModel D η l G) (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)

abbrev V' (g : stableGLModPow p j) : O.T.N.F := O.G' (column g 0) ⊞₂ O.G' (column g 1)

abbrev finrankIdentityLowRange (g : stableGLModPow p j) : O.T.N.F → Prop :=
  KeepCondition (O.G' (column g 0)) (O.lowRange g 0) (O.G' (column g 1)) (O.lowRange g 1)

include h hG

theorem eqvInProof_17 : Eqv (G.up (j + 1)) := (IsGoodRule.matrixGtIndicatorBase h hG (n := j + 1) (Nat.le_succ j)).1.eqv

theorem starIdentity (g : stableGLModPow p j) : KeepKeepData (O.G' (column g 0)) (O.lowRange g 0) (O.G' (column g 1)) (O.lowRange g 1) :=
  ⟨O.finrankIdentityLowRange_2 h hG g 0, O.finrankIdentityLowRange_2 h hG g 1,
    (O.finrankIdentityLowRange_2 h hG g 0).iffStepAddComm.1 ((O.finrankIdentityEqZero h hG g 0).2 _ (depDependsOn (eqvInProof_17 h hG) g)).1⟩

theorem memInProof (g : stableGLModPow p j) {γ} (hγ : IsBoundedWeight p γ) {d : FpSpace p} (hd : d ≠ 0) :
    finrankIdentityLowRange O g (O.Z.F γ d) :=
  ⟨(O.finrankIdentityLowRange_2 h hG g 0).iffStepAddComm.1 (O.finrankIdentityEqZero_2 h hG hγ g 0 hd).1,
    (O.finrankIdentityLowRange_2 h hG g 1).iffStepAddComm.1 (O.finrankIdentityEqZero_2 h hG hγ g 1 hd).1⟩

theorem topEqMatrix {y : W.M.F} (hy : SubmoduleDependsOnCondition p j y) : finrankIdentityLowRange O 1 (O.embed y) :=
  ⟨(O.finrankIdentityLowRange_2 h hG 1 0).iffStepAddComm.1 ((O.finrankIdentityEqZero h hG 1 0).2 y (SubmoduleDependsOnCondition.existsMvPolynomialAeval hy 0)).1,
    (O.finrankIdentityLowRange_2 h hG 1 1).iffStepAddComm.1 ((O.finrankIdentityEqZero h hG 1 1).2 y (SubmoduleDependsOnCondition.existsMvPolynomialAeval hy 1)).1⟩

theorem liftGtAdd (ϱ : ℝ≥0) : O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := O.liftGtAdd h hG ϱ

theorem powEqMul_25 (g : stableGLModPow p j) : radius (V' O g) ^ 2 = 2 * (j * windowMass η) := by
  rw [V', RadialMetricAction.powEqMatrix, ← RadialMetricAction.matrixEqPow, ← RadialMetricAction.matrixEqPow, O.matrixEqMul_17 h hG g 0, O.matrixEqMul_17 h hG g 1]
  change _ + 2 * conePairing (O.G' (column g 0)) (O.embed _) = _
  rw [((O.finrankIdentityEqZero h hG g 0).2 _ (depDependsOn (eqvInProof_17 h hG) g)).2]
  ring

variable {O} {ϱ : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}

abbrev aevalIdentity_3 (O : LiftingModel D η l G) (γ : ℝ → ℝ≥0) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) :
    OnePoint (ZMod p) → O.T.N.F := fibZMod p C fun v => O.Z.F γ (matrixIdentity_10 g v)

theorem aevalIdentity_75 (hγ : IsBoundedWeight p γ) (g : stableGLModPow p j) (C) (s) : finrankIdentityLowRange O g (aevalIdentity_3 O γ g C s) :=
  (starIdentity O h hG g).boxKeep (fun v _ => memInProof O h hG g hγ (matrixIdentityNeZero g v)) s

private theorem powIdentity_244 (g : stableGLModPow p j) {x : O.T.N.F} (hx : finrankIdentityLowRange O g x)
    (hi : ∀ i, conePairing x (O.G' (column g i)) = 0) (c : ℝ≥0) :
    radius (x ⊞₂ c • V' O g) ^ 2 = 2 * c ^ 2 * (j * windowMass η) + radius x ^ 2 := by
  rw [RadialMetricAction.powEqMatrix, valuationIdentity_3, mul_pow, powEqMul_25 O h hG g, matrixIdentity_2,
    (starIdentity O h hG g).topSetoidMembershipEq hx.1, hi 0, hi 1]
  ring

variable (hq : O.Lift ϱ γ q)
include hq

private theorem matrixEqZero_83 (g : stableGLModPow p j) (i : ℕ) (s) : conePairing (O.Z.F γ (matrixIdentity_10 g s)) (O.G' (column g i)) = 0 := by
  have k := O.finrankIdentityEqZero_2 h hG hq.isBoundedWeight g i (matrixIdentityNeZero g s)
  have e : conePairing _ (O.G' (column g i)) + conePairing _ (O.lowRange g i) = 0 := (O.finrankIdentityLowRange_2 h hG g i).iffStepAddComm.1 k.1
  rw [matrixIdentity _ (O.lowRange g i), k.2] at e; linarith

theorem finsuppSingleEqMatrixIdentity (hq' : O.Lift ϱ γ' q') (g : stableGLModPow p j) (s) :
    AtTopMatrixCondition G g (finsuppSingle_14 ϱ) (onePointZMod_11 q q' g s) ∧
    O.embed (onePointZMod_11 q q' g s) = O.Z.F γ (matrixIdentity_10 g s) ⊞₂ O.Z.F γ' (matrixIdentity_10 g (onePointZMod_15 s)) ⊞₂ ϱ • V' O g := by
  obtain ⟨g', hg'⟩ := fieldIdentityEqCoord g s
  have hlab : onePointZMod_11 q q' g s = q (evenForm (column g' 0)) ⊞₂ q' (evenForm (column g' 1)) := by
    simp only [onePointZMod_11, lab, hg'.line, hg'.hSubmoduleZModIdentity]
  have hd₀ : reduceModP (column g' 0) ≠ 0 := hg'.hZModIdentity_5 ▸ matrixIdentityNeZero g s
  have hd₁ : reduceModP (column g' 1) ≠ 0 := hg'.hZModIdentity_4 ▸ matrixIdentityNeZero g (onePointZMod_15 s)
  have minimalPeriodInProof := hq.finsuppSingle_2 h hG g' 0
  have hu₁ := hq'.finsuppSingle_2 h hG g' 1
  have hw : ∀ i, finsuppSingle_14 ϱ i = if i ∈ ({0, 1} : Finset ℕ) then (ϱ : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  refine ⟨hlab ▸ ArithmeticProofFramework.ResidueGeometry.AtTopMatrixCondition.congr h hG (ArithmeticProofFramework.ResidueGeometry.AtTopMatrixCondition.box h hG minimalPeriodInProof hu₁)
    (onesFinsuppEq h hG g' g {0, 1} {0, 1} hg'.span ϱ _ _ hw hw), ?_⟩
  rw [hlab, O.huMatrixEq_2 h hG minimalPeriodInProof.zModIff hu₁.zModIff, hq.submoduleZModEqZMod h hG hd₀, hq'.submoduleZModEqZMod h hG hd₁,
    (starIdentity O h hG g').shiftElimEq (memInProof O h hG g' hq.isBoundedWeight hd₀) (memInProof O h hG g' hq'.isBoundedWeight hd₁),
    hg'.hZModIdentity_5, hg'.hZModIdentity_4]
  congr 2
  simp only [V']
  rw [← O.huMatrixEq_2 h hG (LiftingModel.finsuppGeSubmoduleZMod h hG g' 0).zModIff (LiftingModel.finsuppGeSubmoduleZMod h hG g' 1).zModIff,
    ← O.huMatrixEq_2 h hG (LiftingModel.finsuppGeSubmoduleZMod h hG g 0).zModIff (LiftingModel.finsuppGeSubmoduleZMod h hG g 1).zModIff,
    hg'.line, hg'.hSubmoduleZModIdentity]
  have key := Le.valuationLeSize (eqvInProof_17 h hG) (eqvInProof_17 h hG)
    (IsGoodRule.matrixGtIndicatorBase h hG (n := j + 1) (Nat.le_succ j)).2.1
  induction s using OnePoint.rec with
  | infty => simp only [onePointZMod, onePointZMod_2]; rw [boxMidIdentityEq]
  | coe s =>
    simp only [onePointZMod, onePointZMod_2]
    simpa only [nsmul_eq_mul] using congrArg O.embed (key s.val (submoduleZModFinrankIdentity_4 g))

theorem finsuppSingleEqMatrixIdentity_2 (g : stableGLModPow p j) (s) :
    AtTopMatrixCondition G g (finsuppSingle_14 ϱ) (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) ∧
    O.embed (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) = O.Z.F γ (matrixIdentity_10 g s) ⊞₂ ϱ • V' O g := by
  have key := finsuppSingleEqMatrixIdentity h hG hq (O.liftGtAdd h hG ϱ) g s
  rwa [valueEqZero_25 O.Z (matrixIdentityNeZero g _), boxEqTop] at key

theorem addEqAevalIdentity (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s ∈ subInProof_15 G g ∧
    O.embed (fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s) =
      aevalIdentity_3 O γ g C s ⊞₂ ((C.card : ℝ≥0) * ϱ) • V' O g := by
  have mem := fun v (_ : v ∈ C) => (finsuppSingleEqMatrixIdentity_2 h hG hq g v).1
  refine ⟨(ArithmeticProofFramework.ResidueGeometry.AtTopMatrixCondition.ringHomBound h hG C mem s).zModIff, ?_⟩
  show O.T.embed.mapFiltration (fibZMod p C _ s) = _
  rw [labEqCard h hG O.T C mem s, memMapInvFunEq C s (fun v _ => (finsuppSingleEqMatrixIdentity_2 h hG hq g v).2)]
  exact (starIdentity O h hG g).cardIdentity_31 (fun v _ => memInProof O h hG g hq.isBoundedWeight (matrixIdentityNeZero g v)) _ s

theorem split (C : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ C, SubmoduleDependsOnCondition p j (y v)) (s) :
    fibZMod p C (fun v => onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) s =
      fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) 1) s ⊞₂ fibZMod p C y s := by
  have T := starIdentity O h hG 1
  have instFintypeInProof := fun v => memInProof O h hG 1 hq.isBoundedWeight (matrixIdentityNeZero (1 : stableGLModPow p j) v)
  have grpOverEqSpan := fun v hvImpl => topEqMatrix O h hG (hy v hvImpl)
  have valuationBound := fun v (_ : v ∈ C) => (finsuppSingleEqMatrixIdentity_2 h hG hq 1 v).1
  have my := fun v hvImpl => subgroupMono h hG 1 (hy v hvImpl)
  have hValuationBoundIdentity_3 := fun v hvImpl => AtTopMatrixCondition.box h hG (valuationBound v hvImpl) (my v hvImpl)
  have e : ∀ v ∈ C, O.embed (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) 1 v ⊞₂ y v) =
      (O.Z.F γ (matrixIdentity_10 1 v) ⊞₂ O.embed (y v)) ⊞₂ ϱ • V' O 1 := fun v hvImpl => by
    rw [O.huMatrixEq_2 h hG (valuationBound v hvImpl).zModIff (my v hvImpl).zModIff, (finsuppSingleEqMatrixIdentity_2 h hG hq 1 v).2,
      boxMidIdentityEq _ (O.embed (y v)), ← T.elimInProof (grpOverEqSpan v hvImpl) (instFintypeInProof v), boxMidIdentityEq (O.embed (y v))]
  have fx := AtTopMatrixCondition.ringHomBound h hG C valuationBound s
  have xEqZero := AtTopMatrixCondition.ringHomBound h hG C my s
  refine O.uIdentity_3 h hG (AtTopMatrixCondition.ringHomBound h hG C hValuationBoundIdentity_3 s).zModIff (AtTopMatrixCondition.box h hG fx xEqZero).zModIff ?_
  rw [O.huMatrixEq_2 h hG fx.zModIff xEqZero.zModIff, (addEqAevalIdentity h hG hq 1 C s).2]
  change O.T.embed.mapFiltration _ = _ ⊞₂ O.T.embed.mapFiltration _
  rw [labEqCard h hG O.T C hValuationBoundIdentity_3 s, labEqCard h hG O.T C my s, memMapInvFunEq C s e]
  show _ = _ ⊞₂ fibZMod p C (fun v => O.embed (y v)) s
  rw [T.cardIdentity_31 (z := fun v => O.Z.F γ (matrixIdentity_10 1 v) ⊞₂ O.embed (y v))
      (fun v hvImpl => T.boxOnePoint (instFintypeInProof v) (grpOverEqSpan v hvImpl)),
    (O.Z.indicatorIdentityIdentity (linearIndependentZMod 1) hq.isBoundedWeight C _ (fun v hvImpl => O.succCondition_5 h hG (hy v hvImpl)) s).1]
  exact ((congrArg (· ⊞₂ _) (boxMidIdentityEq _ _)).trans
    (T.elimInProof (T.boxKeep grpOverEqSpan s) (aevalIdentity_75 h hG hq.isBoundedWeight 1 C s) _)).trans (boxMidIdentityEq _ _)

theorem powEqMatrixIdentity (g : stableGLModPow p j) (s) :
    radius (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) ^ 2 =
      2 * ϱ ^ 2 * (j * windowMass η) + radius (O.Z.F γ (matrixIdentity_10 g s)) ^ 2 := by
  rw [← O.matrixIdentityEq_2, (finsuppSingleEqMatrixIdentity_2 h hG hq g s).2]
  exact powIdentity_244 h hG g (memInProof O h hG g hq.isBoundedWeight (matrixIdentityNeZero g s))
    (matrixEqZero_83 h hG hq g · s) ϱ

theorem powEqCard (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    radius (fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s) ^ 2 =
      2 * (C.card * ϱ) ^ 2 * (j * windowMass η) + radius (aevalIdentity_3 O γ g C s) ^ 2 := by
  rw [← O.matrixIdentityEq_2, (addEqAevalIdentity h hG hq g C s).2, powIdentity_244 h hG g (aevalIdentity_75 h hG hq.isBoundedWeight g C s) fun i =>
    valueEqZero_115 (O.finrankIdentityLowRange_2 h hG g i) (fun v _ =>
      ⟨matrixEqZero_83 h hG hq g i v, (matrixIdentity _ _).trans (O.finrankIdentityEqZero_2 h hG hq.isBoundedWeight g i (matrixIdentityNeZero g v)).2⟩) s]
  push_cast; ring

theorem distIdentity_49 (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    dist (fibZMod p C (onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g) s)
      ((C.card : ℝ≥0) • onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) g s) =
      dist (aevalIdentity_3 O γ g C s) (O.Z.F ((C.card : ℝ≥0) • γ) (matrixIdentity_10 g s)) := by
  rw [← O.distIdentity_38 h hG (addEqAevalIdentity h hG hq g C s).1
      ((isClosedInProof_3 h hG g).1.smul _ _ (finsuppSingleEqMatrixIdentity_2 h hG hq g s).1.zModIff), (addEqAevalIdentity h hG hq g C s).2,
    O.huMatrixEq, (finsuppSingleEqMatrixIdentity_2 h hG hq g s).2, boxIdentity (C.card : ℝ≥0), smul_smul,
    ← O.Z.smulEq hq.isBoundedWeight _ (matrixIdentityNeZero g s)]
  exact (starIdentity O h hG g).distBound ((starIdentity O h hG g).boxKeep (fun v _ =>
    memInProof O h hG g hq.isBoundedWeight (matrixIdentityNeZero g v)) s)
    (memInProof O h hG g (hq.smul h hG (C.card : ℝ≥0)).isBoundedWeight (matrixIdentityNeZero g s)) _

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.OnePointIcoTheory

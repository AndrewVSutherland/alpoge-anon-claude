import P.AbcPolynomialMethod.AllDegreesAbc.ScalarColumnImage
import P.GaussianGeometryEstimates.PrimeResidueTransfer.BoxCondition

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 NumberField ArithmeticProofFramework.Ultralimits

structure SubmoduleMaskElimMaskData where
  F : Type
  [detIdentity_2 : Field F]
  [existsNumberFieldFinrank : NumberField F]
  A₀ : ArithmeticGaussianGeometry
  d₀ : ArakelovDegree A₀
  B : NumberFieldPrimesPlaceDegData A₀ F
  dg : NumberFieldDegSubDegData d₀ B
attribute [instance] SubmoduleMaskElimMaskData.detIdentity_2 SubmoduleMaskElimMaskData.existsNumberFieldFinrank

namespace SubmoduleMaskElimMaskData
variable (A : SubmoduleMaskElimMaskData)
abbrev toMassActSubmoduleSystemChainData : GaussianGeometry A.F := A.B.toGaussianGeometry
abbrev M : FiniteMassSubmoduleSystem.{0} A.F := A.B.toGaussianGeometry.M
abbrev arithmeticActionImpl := A.B.toGaussianGeometry.act
abbrev idealMvPowerSeries : Type := 𝓞 A.F
abbrev PrImpl : Type := Pair A.F
def dim : ℝ := Module.finrank ℚ A.F
abbrev finrankBound (P : A.PrImpl) := A.A₀.res P.1
abbrev polynomialIdentity (P : A.PrImpl) : A.M.Sub Unit →o (A.finrankBound P).M.Sub Unit := A.B.red P
abbrev resInProof (P : A.PrImpl) (y : A.M.F) : (A.finrankBound P).M.F := A.B.resInProof P y
abbrev natDegreeNeEval_2 (q : Nat.Primes) : GeometryPlace (A.M.Sub Unit) := A.B.pl q
abbrev X (q : Nat.Primes) := A.B.X q
abbrev SubGenBotBotMemCases (S : A.M.Sub Unit) : Prop := A.B.toGaussianGeometry.IsStepGenerated S
def RangeStepCondition (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.SubGenBotBotMemCases (y.step a)
abbrev cardPos_2 (g : subgroupEquiv) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.arithmeticActionImpl.hom g).app Unit T
def asIdealEqP (S : A.M.Sub Unit) : ℝ := A.dg.deg S
def D (y : A.M.F) : ℝ := -∫ a, A.asIdealEqP (y.step a)
def polynomialInProof_2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.asIdealEqP T + Real.log q * A.B.grpOverPrimes q T n
def logInProof_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.natDegreeNeEval_2 q).b y n

theorem eNNRealLeMetric : A.M.mass = 1 := A.B.mass
theorem one_le_dim : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
theorem finrankBoundPolynomialIdentity (P : A.PrImpl) (S : A.M.Sub Unit) : FiniteMassSubmoduleSystem.rank (M := (A.finrankBound P).M) (A.polynomialIdentity P S) = FiniteMassSubmoduleSystem.rank S := A.B.finrankBoundPolynomialIdentity P S
theorem redEqTop_2 (P : A.PrImpl) : A.polynomialIdentity P ⊤ = ⊤ := A.B.redEqTop_2 P
theorem polynomialIdentityEqFinrankBound (P : A.PrImpl) (g : subgroupEquiv) (S : A.M.Sub Unit) : A.polynomialIdentity P (A.cardPos_2 g S) = ((A.finrankBound P).act.hom g).app Unit (A.polynomialIdentity P S) :=
  A.B.polynomialIdentityEqFinrankBound P g Unit S
theorem degEqZero_2 : A.asIdealEqP ⊤ = 0 := by
  rw [asIdealEqP, ← A.B.ext_top, A.dg.hDegIdentity _ ArithmeticGaussianGeometry.subInProof_24, A.d₀.degEqZero_2]
theorem degEqZero : A.asIdealEqP ⊥ = 0 := by
  rw [asIdealEqP, ← L2Filtration.botIdentity_2 (L' := A.M.Sub Unit) A.B.ext A.B.hEqInProof_11, A.dg.hDegIdentity _ ArithmeticGaussianGeometry.subInProof_21, A.d₀.degEqZero]
theorem submonoidEndNonpos {S : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) : A.asIdealEqP S ≤ 0 := A.dg.nonpos S h
theorem cardPosIdentity (g : subgroupEquiv) {S : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) : A.asIdealEqP (A.cardPos_2 g S) = A.asIdealEqP S := A.dg.act g S h
theorem integralIdentityIdentity_3 (ℓ) (g : subgroupEquiv) (n : A.X ℓ) :
    (A.natDegreeNeEval_2 ℓ).integralIdentity (g • n) = (A.natDegreeNeEval_2 ℓ).integralIdentity n ∧ g • (L2Point.o : A.X ℓ) = L2Point.o :=
  ⟨(A.B.aevalEqValuationSubring ℓ).integralIdentity g n.pt.2, (A.B.aevalEqValuationSubring ℓ).baseIdentityMulActionEq g⟩
private theorem hyRangeEq (ℓ) (g : subgroupEquiv) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.natDegreeNeEval_2 ℓ).realizeFiltration (A.toMassActSubmoduleSystemChainData.actFiltration g y) = (A.B.aevalEqValuationSubring ℓ).shiftBoundSubtype g ((A.natDegreeNeEval_2 ℓ).realizeFiltration y) := by
  have hy' : (Set.range (A.toMassActSubmoduleSystemChainData.actFiltration g y).step).Finite :=
    (hy.image ((A.arithmeticActionImpl.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.natDegreeNeEval_2 ℓ).realize S ∈ (A.natDegreeNeEval_2 ℓ).T.C Unit := fun S => ((A.natDegreeNeEval_2 ℓ).pure S).1
  refine L2Point.ext (Subtype.ext ((A.B.aevalEqValuationSubring ℓ).appIdentity_16 g (fun β => (A.natDegreeNeEval_2 ℓ).T.scale_mem_C _ _ (hC _))
    ((A.natDegreeNeEval_2 ℓ).T.L_le_C _ ((A.natDegreeNeEval_2 ℓ).realizeFiltration y).pt.2) ((A.natDegreeNeEval_2 ℓ).T.L_le_C _ ((A.natDegreeNeEval_2 ℓ).realizeFiltration _).pt.2) ((A.natDegreeNeEval_2 ℓ).isLUB_realizeFiltration y hy) ?_))
  simp only [(A.B.aevalEqValuationSubring ℓ).scale g _ _ (hC _)]
  simpa only [← A.B.hGrpOverIdentity_2, A.B.hAppEqGrpOver, GaussianGeometry.stepEqAct] using (A.natDegreeNeEval_2 ℓ).isLUB_realizeFiltration _ hy'
theorem placeEq (ℓ) (g : subgroupEquiv) (y z : A.M.F) (n : A.X ℓ) :
    (A.natDegreeNeEval_2 ℓ).isUnitIffEval (A.toMassActSubmoduleSystemChainData.actFiltration g y) = g • (A.natDegreeNeEval_2 ℓ).isUnitIffEval y ∧
    (A.natDegreeNeEval_2 ℓ).b (A.toMassActSubmoduleSystemChainData.actFiltration g z) (g • n) = (A.natDegreeNeEval_2 ℓ).b z n := by
  have key := (A.natDegreeNeEval_2 ℓ).continuousPlaceEq _ ((A.B.aevalEqValuationSubring ℓ).isometryInProof_3 g) (A.toMassActSubmoduleSystemChainData.actFiltration g)
    (A.toMassActSubmoduleSystemChainData.isometryInProof_2 g).continuous (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq g)
    (fun y => by rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq, A.toMassActSubmoduleSystemChainData.natAbsIdentity_3])
    fun _ hy => A.hyRangeEq ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩

variable {A}
theorem subInProof_21 : A.SubGenBotBotMemCases ⊥ := SubmoduleSystem.GeneratedBy.bot Unit
theorem subInProof_24 : A.SubGenBotBotMemCases ⊤ := SubmoduleSystem.GeneratedBy.top Unit
theorem submoduleSystemInf {S S' : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) (h' : A.SubGenBotBotMemCases S') : A.SubGenBotBotMemCases (S ⊓ S') := SubmoduleSystem.GeneratedBy.inf h h'
theorem submoduleSystemSup {S S' : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) (h' : A.SubGenBotBotMemCases S') : A.SubGenBotBotMemCases (S ⊔ S') := SubmoduleSystem.GeneratedBy.sup h h'
theorem actApp (g : subgroupEquiv) {S : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) : A.SubGenBotBotMemCases (A.cardPos_2 g S) := h.arithmeticActionImpl g
variable {y z : A.M.F} {δ : ℝ}
theorem RangeStepCondition.totalDegreeEqC {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.SubGenBotBotMemCases S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.RangeStepCondition y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ subInProof_24, e ▸ subInProof_21, hs _ e]
theorem RangeStepCondition.subBound_6 (hz : A.RangeStepCondition z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.RangeStepCondition y :=
  RangeStepCondition.totalDegreeEqC hz.1 (Set.forall_mem_range.2 hz.2) h
theorem RangeStepCondition.aevalIff : A.RangeStepCondition 0 :=
  RangeStepCondition.totalDegreeEqC Set.finite_empty (by simp) fun a => by rw [L2Filtration.stepEqBot]; split_ifs <;> simp
theorem RangeStepCondition.adjoinEqTop {S : A.M.Sub Unit} (h : A.SubGenBotBotMemCases S) : A.RangeStepCondition (L2Filtration.ofLatticeElement S) :=
  RangeStepCondition.totalDegreeEqC (Set.finite_singleton S) (by simpa using h) fun a => by rw [L2Filtration.stepEqBot_2]; split_ifs <;> simp
theorem RangeStepCondition.smul (h : A.RangeStepCondition y) (ξ : ℝ≥0) : A.RangeStepCondition (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.zero_smul']; exact RangeStepCondition.aevalIff
  · exact h.subBound_6 fun a => .inr (.inr ⟨_, (L2Filtration.stepBoundInProof hξ y a).symm⟩)
theorem RangeStepCondition.natAbsInProof (h : A.RangeStepCondition y) (c : ℝ) : A.RangeStepCondition (y.shift c) :=
  h.subBound_6 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem RangeStepCondition.inlConditionLeDist (h : A.RangeStepCondition y) (a : ℝ≥0) : A.RangeStepCondition (y.truncate a) :=
  h.subBound_6 fun b => by rw [L2Filtration.stepIdentity]; split_ifs <;> simp
theorem RangeStepCondition.inlBound (h : A.RangeStepCondition y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.RangeStepCondition (y.discretize δ θ hδ) :=
  h.subBound_6 fun _ => .inr (.inr ⟨_, rfl⟩)
theorem RangeStepCondition.valuationStrictBound (h : A.RangeStepCondition y) (g : subgroupEquiv) : A.RangeStepCondition (A.toMassActSubmoduleSystemChainData.actFiltration g y) :=
  ⟨(h.1.image ((A.arithmeticActionImpl.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => actApp g (h.2 a)⟩
theorem RangeStepCondition.box (h : A.RangeStepCondition y) (h' : A.RangeStepCondition z) : A.RangeStepCondition (y ⊞₂ z) :=
  ⟨L2Filtration.rangeStep_4 h.1 h'.1, L2Filtration.stepMembership (𝒟 := {S | A.SubGenBotBotMemCases S}) (fun _ => FiniteMassSubmoduleSystem.submoduleSystemSSup)
    (fun _ => FiniteMassSubmoduleSystem.submoduleSystemSInf) h.1 h'.1 h.2 h'.2⟩

section Reduction
variable (P : A.PrImpl)
theorem resEqRed (y : A.M.F) (a : ℝ) : (A.resInProof P y).step a = A.polynomialIdentity P (y.step a) := rfl
theorem resIdentity (ξ : ℝ≥0) (y : A.M.F) : A.resInProof P (ξ • y) = ξ • A.resInProof P y := L2Filtration.lipschitzWithMkOneEq _ _ _ ξ y
theorem resIdentity_9 (y : A.M.F) (c : ℝ) : A.resInProof P (y.shift c) = (A.resInProof P y).shift c := rfl
theorem resIdentity_10 (y : A.M.F) (a : ℝ≥0) : A.resInProof P (y.truncate a) = (A.resInProof P y).truncate a :=
  L2Filtration.stepIdentityApplyIteEq_2 _ _ _ a y
theorem resIdentity_24 (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.resInProof P (y.discretize δ θ hδ) = (A.resInProof P y).discretize δ θ hδ := rfl
theorem resIdentity_5 (g : subgroupEquiv) (y : A.M.F) : A.resInProof P (A.toMassActSubmoduleSystemChainData.actFiltration g y) = (A.finrankBound P).actFiltration g (A.resInProof P y) :=
  L2Filtration.ext (funext fun a => A.polynomialIdentityEqFinrankBound P g (y.step a))
theorem resEqRed_2 (S : A.M.Sub Unit) : A.resInProof P (L2Filtration.ofLatticeElement S) = L2Filtration.ofLatticeElement (A.polynomialIdentity P S) := L2Filtration.stepIdentityApplyIteEq _ _ _ S
theorem resIdentity_20 (y : A.M.F) : (A.resInProof P y).rankMeasure = y.rankMeasure := L2Filtration.stepIdentityEq _ _ _ y
theorem resIdentity_2 (y : A.M.F) : (A.resInProof P y).firstMoment = y.firstMoment := L2Filtration.measurableSndEq _ _ _ y
theorem resIdentity_3 (y : A.M.F) : radius (A.resInProof P y) = radius y := (L2Filtration.matrixIdentity_18 _ _ _ y y).2
theorem distBound_3 : LipschitzWith 1 (A.resInProof P) := L2Filtration.lipschitzWithInProof _ (A.finrankBoundPolynomialIdentity P) (A.redEqTop_2 P)
theorem matrixBound_4 (y z : A.M.F) : conePairing y z ≤ conePairing (A.resInProof P y) (A.resInProof P z) := (L2Filtration.matrixIdentity_18 _ _ _ y z).1
theorem supportMonomialRes {y : A.M.F} {R : ℕ} (h : BinaryForms.IsIntegerStepWithin y R) : BinaryForms.IsIntegerStepWithin (A.resInProof P y) R :=
  ⟨fun a => congrArg (A.polynomialIdentity P) (h.1 a), (congrArg (A.polynomialIdentity P) h.2.1).trans (A.redEqTop_2 P),
    (congrArg (A.polynomialIdentity P) h.2.2).trans (L2Filtration.botIdentity_2 _ (A.finrankBoundPolynomialIdentity P))⟩


theorem resIdentity_27 (y : A.A₀.M.F) : A.resInProof P (A.B.derivationInProof_8 y) = A.A₀.reduceFiltration P.1 y := L2Filtration.ext (funext fun _ => A.B.hRedIdentity P _)
end Reduction

section Height
variable (A)
variable {y z : A.M.F}
theorem integrableGtDeg (h : A.RangeStepCondition y) : Integrable fun a => A.asIdealEqP (y.step a) :=
  L2Filtration.integrableGtStep_3 h.1 A.asIdealEqP A.degEqZero A.degEqZero_2
theorem valueNonneg_4 (h : A.RangeStepCondition y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
theorem depEqOne : A.D 0 = 0 := by
  simp only [D, L2Filtration.stepEqBot, apply_ite A.asIdealEqP, A.degEqZero_2, A.degEqZero, ite_self, integral_zero, neg_zero]
theorem degIdentity {S : A.M.Sub Unit} : A.D (L2Filtration.ofLatticeElement S) = -A.asIdealEqP S := by
  have e : (fun a => A.asIdealEqP ((L2Filtration.ofLatticeElement S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.asIdealEqP S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2Filtration.stepEqTop S h₀, A.degEqZero_2, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2Filtration.stepEqS S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2Filtration.stepEqBot_3 S h₁, A.degEqZero, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem actNatAbsEq (g : subgroupEquiv) (h : A.RangeStepCondition y) : A.D (A.toMassActSubmoduleSystemChainData.actFiltration g y) = A.D y := by
  simp only [D, asIdealEqP, GaussianGeometry.stepEqAct, A.dg.act g _ (h.2 _)]
theorem natAbsEqMul_2 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).shift c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).shift c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.asIdealEqP ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RadialMetricAction.zero_smul', A.depEqOne, NNReal.coe_zero, zero_mul]
  · simp only [D, L2Filtration.stepBoundInProof hξ]
    rw [Measure.integral_comp_div fun a => A.asIdealEqP (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem mulIdentity_24 (h : A.RangeStepCondition y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.discretize δ θ hδ) ≤ A.D y := by
  simpa only [D, integral_neg] using L2Filtration.inlBoundLeStep h.1 hδ (fun S => -A.asIdealEqP S) (by rw [A.degEqZero, neg_zero])
    (by rw [A.degEqZero_2, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
theorem negLeNegIntegralMonoLe (h : A.RangeStepCondition y) (a : ℝ≥0) : A.D (y.truncate a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.integrableGtDeg h) (A.integrableGtDeg (h.inlConditionLeDist a)) fun b => ?_)
  simp only [L2Filtration.stepIdentity]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero_2.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero.symm
theorem natAbsIdentity_5 (y : A.M.F) (c : ℝ) : A.D (y.shift c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.asIdealEqP (y.step a)) c)
theorem supportMonomialLeDist (xEqZero : A.RangeStepCondition y) {r : ℝ} (hy : y.LowStepFtopData r) (t : ℝ≥0) :
    ∃ y', A.RangeStepCondition y' ∧ BinaryForms.IsIntegerStepWithin y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧ dist y' (t • y) ≤ 2 := by
  have mass : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  obtain ⟨θ, hθ, hD⟩ := A.mulIdentity_24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBound θ one_pos).natAbsInProof _,
    TransIsBigOCeilLtAddOneTheory.inlBoundOnePos (hy.smul t) hθ, ?_, ?_⟩
  · rw [natAbsIdentity_5, ← A.natAbsEqMul_2 t 0 y, L2Filtration.natAbsEqX]
    exact hD
  · have shift := L2Filtration.distIdentity_14 mass ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2Filtration.distLeMul (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]
end Height
end SubmoduleMaskElimMaskData

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

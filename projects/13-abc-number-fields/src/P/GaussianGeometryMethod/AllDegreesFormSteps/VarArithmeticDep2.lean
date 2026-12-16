import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition depInProof_3)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem depGtInr (hR : RangeInclusionDepDepData K dep τ) :
    SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexInProof K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injectiveInProof_2 h), fun β β' => ?_⟩
  change zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) ≠ _
  exact hR.hDepNeInr β β' _

omit [DecidableEq ι] in
private theorem depIdentity_29 (hR : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) (β : FamElimInrDepNilData dep)
    (h : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)) :
    (fun j => (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (algebraMapIdentity K dep τ (β, false), j)) =
      fun j => (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : depInProof_19 K dep τ ω (algebraMapIdentity K dep τ (β, false), j) = 0 := (hR.hDepIdentity ω).1 (β, false) j
  change aevalEqCoeff K dep τ (algebraMapIdentity K dep τ (β, false), j) + depInProof_19 K dep τ ω (algebraMapIdentity K dep τ (β, false), j) =
    0 + polynomialMvPolynomial K dep τ ω ((β, true), j)
  rw [h₁, hR.hDepEqTop β j]
  simp [polynomialMvPolynomial, h]

theorem depLeTrans : DepConditionCondition_8 := by
  intro liouvilleInProof liouvilleInProof_2 liouvilleInProof_6 liouvilleInProof_5 liouvilleInProof_3 A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := liouvilleInProof K dep τ hK hS
  have L := liouvilleInProof_2 K hK R.Z (K.mvPolynomialIffEval (toLexInProof K dep))
  have mulLeAdd := (liouvilleInProof_6 K).1 (toLexInProof K dep)
  have hloc := R.hElimGt.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have h6Impl : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  set top : FamElimInrDepNilData dep → toLexInProof K dep := fun β => algebraMapIdentity K dep τ (β, false)
  set bot : FamElimInrDepNilData dep → toLexInProof K dep := fun β => Sum.inr (β, true)
  have hsep : SubmoduleLiftCondition top bot := depGtInr hR
  have hSubalgebraMemArithmetic : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have subringInProof_507 : K.subsemiringMvPolynomial R.Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.erImpl 60 + K.erImpl 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.depInProof_9 (R.depInProof_16 ω) h2
  have hTopGtDep : K.subsemiringMvPolynomial R.Z (matrixInProof_31 top bot (fun _ => (0 : A.idealMvPowerSeries)) (K.mvPolynomialIffEval _)) (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.erImpl 60 + K.erImpl 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.mvPolynomialDvdAeval top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 subringInProof_507
  have hpullImpl := (mulLeAdd.mvPolynomialDvdAeval top bot (fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) hsep).2.2 hSubalgebraMemArithmetic fun _ => 0
  have hoff' : subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := liouvilleInProof_2 K hK R.Z (matrixInProof_31 top bot (fun _ => (0 : A.idealMvPowerSeries)) (K.mvPolynomialIffEval (toLexInProof K dep)))
  have submoduleInProof_2 := L₀.carry R.Z (depInProof_11 K dep τ z) _ g _ _ _ 99 1 _ hloc hoff' hpullImpl hTopGtDep
  have algebraMapEqSingle : K.subsemiringMvPolynomial R.Z (K.mvPolynomialIffEval _) (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.erImpl 60 + K.erImpl 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.mvPolynomialDvdAeval top bot _ _ _ _ _ _ hsep fun β => ?_).1 submoduleInProof_2
    by_cases h : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => subMembership f l) (depIdentity_29 hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, RealDepData.val]
  have evalEqZero_3 : K.S.FamImpl R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleInProof_5 K hK).2 R.Z (logHeightLeFinrank_2 K dep) R.hElimGt hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := liouvilleInProof_3 K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ evalEqZero_3 algebraMapEqSingle subringInProof_507 (by norm_num) (by norm_num) h6Impl
  have one_le := hK.oneBound_7 (i := 60) (by norm_num)
  have hDistBound_9 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.erImpl 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.subInProof_19 q m ω) (R.subInProof_19 q m ω) ≤ m * (7 * K.erImpl 60) := by
    unfold DepSubmoduleSubgroupEquivDepData.subInProof_19
    rw [← (A.placeEq q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 L2Point.o).1]
    refine ((A.natDegreeNeEval_2 q).distBound_26 _ _).trans ?_
    rw [GaussianGeometry.subgroupEquivNatAbsEq, ← GaussianGeometry.arithmeticActionLeftMulMatrix, RadialMetricAction.distIdentity, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hDistBound_9 (Nat.cast_nonneg m)
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.logDetEqMax.1])
  have hfin : K.L * (7 * K.erImpl 60) ≤ K.erImpl 10 * K.J := by
    have e₁ := hK.mulBoundInProof_6 (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.valuePos_4 73
    have e₃ := RealDepData.LamLowDepData.mulEqAdd_2 (K := K) 60
    have hJImpl := hK.valuePos_3
    calc K.L * (7 * K.erImpl 60) = 7 * (K.erImpl 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.erImpl 73 * K.J := by nlinarith
      _ ≤ K.erImpl 10 * K.J := mul_le_mul_of_nonneg_right e₁ hJImpl.le
  calc Real.log (q : ℕ) * dist (g • R.subInProof_19 q m ω) (R.subInProof_19 q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.erImpl 60)) := mul_le_mul_of_nonneg_left hν differentiableOnEqExp
    _ = (m * Real.log (q : ℕ)) * (7 * K.erImpl 60) := by ring
    _ ≤ K.L * (7 * K.erImpl 60) := mul_le_mul_of_nonneg_right hLogLeL (by linarith)
    _ ≤ K.erImpl 10 * K.J := hfin

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open Arithmetic.E (submoduleInProof_16 subalgebraMvPolynomial submoduleInProof_21)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDepData A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem mulLeRangeInclusion (hN : K.LamLowDepData) (hS : DepTauCardDepData K dep τ) (hR : RangeInclusionDepDepData K dep τ)
    {R : DepSubmoduleSubgroupEquivDepData K dep τ} {q : Nat.Primes} {m : ℕ} (hg : ValuationCondition R q m) (l : ι) :
    τ l * K.J ≤ (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ∧
      (m * rangeInclusion K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J := by
  obtain ⟨-, -, h3, h4⟩ := hR.ringHomMembership_2 l
  have hcast : ((m * rangeInclusion K τ l : ℕ) : ℝ) * Real.log (q : ℕ) =
      (rangeInclusion K τ l : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) := by
    push_cast; ring
  rw [hcast]
  have hlo := hg.lo
  have hhi := hg.hi
  have maxNonnegative_9 := hN.logDetEqMax.1
  have hp : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.powLeF (i := 0) (j := 13) (by norm_num)
  have hpL : (K.Q : ℝ) ^ 13 * K.L = K.J := hN.powIdentity_14
  have hb : (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) = K.J / (K.Q : ℝ) ^ 47 :=
    hN.powIdentity_15 K.J (by norm_num)
  have hb2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.L :=
    hN.powBoundInProof_20 hN.valuePos_3.le (i := 13) (j := 47) (by norm_num)
  have ha0 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hN.valuePos_3.le (hN.powStrictBound_2 60).le
  have hL0Impl : 0 ≤ K.L := hN.valuePos_8.le
  have ht0Impl : (0 : ℝ) ≤ τ l := (τ l).coe_nonneg
  have ht1Impl : (τ l : ℝ) ≤ 1 := by exact_mod_cast hS.tau l
  have hRrNonneg : (0 : ℝ) ≤ rangeInclusion K τ l := Nat.cast_nonneg _
  generalize K.J / (K.Q : ℝ) ^ 60 = a at *
  generalize K.J / (K.Q : ℝ) ^ 47 = b at *
  generalize (K.Q : ℝ) ^ 13 = p at *
  generalize (m : ℝ) * Real.log (q : ℕ) = x at *
  generalize (rangeInclusion K τ l : ℝ) = r at *
  generalize (τ l : ℝ) = t at *
  have hb0Impl : 0 ≤ b := by rw [← hb]; exact mul_nonneg (by linarith) ha0
  have hab : a ≤ b := by rw [← hb]; exact le_mul_of_one_le_left ha0 (by linarith)
  have lamInProof_78 : 0 ≤ K.L - a := by linarith
  constructor
  · have e1 : t * (p * K.L) = t * K.J := by rw [hpL]
    have e2 : t * (p * a) = t * b := by rw [hb]
    nlinarith [mul_le_mul_of_nonneg_left hlo hRrNonneg, mul_le_mul_of_nonneg_right h3 lamInProof_78,
      mul_le_of_le_one_left hb0Impl ht1Impl]
  · have htp : t * p ≤ p := mul_le_of_le_one_left (by linarith) ht1Impl
    have hxL : x ≤ K.L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hxL hRrNonneg,
      mul_le_mul_of_nonneg_right (h4.trans (by linarith) : r ≤ p + 2) hL0Impl,
      mul_le_mul_of_nonneg_right hp hL0Impl]

omit [DecidableEq ι] in
private theorem depGtInr_2 (hR : RangeInclusionDepDepData K dep τ) :
    SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexInProof K dep) := by
  refine ⟨fun β β' h => (Prod.mk.inj (hR.injectiveInProof_2 h)).1, fun β β' h => ?_⟩
  exact Bool.false_ne_true (Prod.mk.inj (hR.injectiveInProof_2
    (show algebraMapIdentity K dep τ (β, false) = algebraMapIdentity K dep τ (β', true) from h))).2

private theorem expDep (hN : K.LamLowDepData) (hR : RangeInclusionDepDepData K dep τ) {R : DepSubmoduleSubgroupEquivDepData K dep τ}
    {q : Nat.Primes} {m : ℕ} (hg : ValuationCondition R q m) {z : ι → K.C → ℤ}
    (hz : ExpLogCondition K q (fun l => m * rangeInclusion K τ l) 2 z) (β : FamElimInrDepNilData dep) (I : K.C) :
    |(z (G.FamElimInrDepNilData.submatrixIdentity β) I : ℝ)| * Real.exp (logHeightLeFinrank_2 K dep (Sum.inr (β, true)) + 2 * K.x * K.r + K.realInProof_2) ≤
      Real.exp (logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ (β, false))) := by
  have hX : logHeightLeFinrank_2 K dep (Sum.inr (β, true)) = K.realInProof_2 := rfl
  have hW : logHeightLeFinrank_2 K dep (algebraMapIdentity K dep τ (β, false)) = K.realInProof_5 + (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L :=
    hR.hDepEqAdd β _ (hR.ringHomMembership_2 _).2.1
  rw [hX, hW]
  have hq : (0 : ℝ) < ((q : ℕ) : ℝ) := Nat.cast_pos.2 q.2.pos
  have maxNonnegative_9 := hN.logDetEqMax.1
  have hzs := hN.logDetEqMax.2.2.2.1
  have hhi := hg.hi
  have hr0 : (0 : ℝ) ≤ (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) := Nat.cast_nonneg _
  have hpowImpl : ((q : ℕ) : ℝ) ^ (m * rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) ≤
      Real.exp ((rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L) := by
    rw [← Real.exp_log (pow_pos hq _), Real.log_pow, Real.exp_le_exp]
    push_cast
    have h1 : (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * ((m : ℝ) * Real.log (q : ℕ)) ≤
        (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℝ) * K.L :=
      mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hr0)
    linarith
  have hz' : |(z (G.FamElimInrDepNilData.submatrixIdentity β) I : ℝ)| ≤
      2 * (((q : ℕ) : ℝ) ^ (m * rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) * Real.exp (K.J / (K.Q : ℝ) ^ 12)) := by
    exact_mod_cast hz (G.FamElimInrDepNilData.submatrixIdentity β) I
  have h2 : (2 : ℝ) ≤ Real.exp K.realInProof_2 := by linarith [Real.add_one_le_exp K.realInProof_2]
  calc |(z (G.FamElimInrDepNilData.submatrixIdentity β) I : ℝ)| * Real.exp (K.realInProof_2 + 2 * K.x * K.r + K.realInProof_2)
      ≤ Real.exp K.realInProof_2 * (Real.exp ((rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L) *
          Real.exp (K.J / (K.Q : ℝ) ^ 12)) * Real.exp (K.realInProof_2 + 2 * K.x * K.r + K.realInProof_2) :=
        mul_le_mul_of_nonneg_right (hz'.trans (mul_le_mul h2
          (mul_le_mul_of_nonneg_right hpowImpl (Real.exp_pos _).le) (by positivity)
          (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = Real.exp (K.realInProof_2 + (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L + K.J / (K.Q : ℝ) ^ 12 +
          (K.realInProof_2 + 2 * K.x * K.r + K.realInProof_2)) := by
        simp only [Real.exp_add]; ring
    _ ≤ Real.exp (K.realInProof_5 + (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) * K.L) := Real.exp_le_exp.2 (by linarith)

private theorem submoduleDep_14 (hN : K.LamLowDepData) (Z : toLexInProof K dep × K.C → submoduleInProof_16) :
    subalgebraMvPolynomial (submoduleInProof_21 1 Z) (eNNRealIdentity (depInProof_11 K dep τ 0) Z) K.π := by
  have e1 : submoduleInProof_21 1 Z = Z := rfl
  have e2 : eNNRealIdentity (depInProof_11 K dep τ 0) Z = Z := by
    funext x ω
    simp [eNNRealIdentity, depInProof_11, topBot_2]
  rw [e1, e2]
  simp [subalgebraMvPolynomial, ArithmeticProofFramework.ResidueGeometry.eventProbability, hN.arithmeticOrder.1.le]

private theorem submoduleMatrixDep_2 (depInProof_133 : DepFinrankIdentityInlDepData K dep τ) {R : DepSubmoduleSubgroupEquivDepData K dep τ} {g : subgroupEquiv}
    {z : ι → K.C → ℤ} {p : ℝ} (h : subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) p) :
    subalgebraMvPolynomial (submoduleInProof_21 g R.F) (eNNRealIdentity (matrixDep_3 K dep z) R.F) p := by
  have hmapImpl := Arithmetic.E.arithmeticElimInr.2.2.2.2.1 _ _ _ h
    (fun (α : matrixInProof_2 dep × K.C) v => v (Prod.map (algebraMapIdentity K dep τ) id α))
  have e : eNNRealIdentity (matrixDep_3 K dep z) R.F =
      fun α ω => eNNRealIdentity (depInProof_11 K dep τ z) R.Z (Prod.map (algebraMapIdentity K dep τ) id α) ω := by
    funext α ω
    exact (congrFun (depInProof_133.hDepEqFinrankIdentity z fun x => R.Z x ω) α).symm
  rw [e]
  exact hmapImpl

theorem varArithmeticDep : DepConditionCondition_3 := by
  intro injectiveAlgebraMap_26 modMonomialInProof hMBound_8 A n ι _ _ K dep τ hN hS R q m hg
  have hR := injectiveAlgebraMap_26 K dep τ hN hS
  have depInProof_133 := modMonomialInProof K dep τ hN hS
  refine ⟨fun l => mulLeRangeInclusion hN hS hR hg l, ?_⟩
  have hex : ∀ z : ι → K.C → ℤ, ∃ g : subgroupEquiv, ExpLogCondition K q (fun l => m * rangeInclusion K τ l) 2 z →
      subalgebraMvPolynomial (submoduleInProof_21 g R.Z) (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π := by
    intro z
    by_cases hz : ExpLogCondition K q (fun l => m * rangeInclusion K τ l) 2 z
    · obtain ⟨g, hg'⟩ := ((hMBound_8 K hN).2 R.Z (logHeightLeFinrank_2 K dep) R.hElimGt hR.card.1).2.2
        (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) (fun β => Sum.inr (β, true))
        (fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) (depGtInr_2 hR) (expDep hN hR hg hz)
      refine ⟨g, fun _ => ?_⟩
      unfold subalgebraMvPolynomial at hg' ⊢
      exact hg'.trans (by linarith [hN.arithmeticOrder.1])
    · exact ⟨1, fun h => absurd h hz⟩
  classical
  refine ⟨fun z => if z = 0 then 1 else Classical.choose (hex z), by simp, fun z hz => ?_⟩
  have key : subalgebraMvPolynomial (submoduleInProof_21 (if z = 0 then 1 else Classical.choose (hex z)) R.Z)
      (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) K.π := by
    split_ifs with h0
    · subst h0
      exact submoduleDep_14 hN R.Z
    · exact Classical.choose_spec (hex z) hz
  exact ⟨key, submoduleMatrixDep_2 depInProof_133 key⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

theorem hframeDep : DepConditionCondition_14 := by
  intro hptImpl mulLeAdd A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := hptImpl K.S P (matrixDep_4 K dep z) E hP (((mulLeAdd K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.finrankBound P).act.hom h).app Unit ((K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.mvPolynomialEqAeval (matrixDep_4 K dep z) (G.wt dep s t) P E).step b
    rw [← GaussianGeometry.stepEqAct, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.finrankBound P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [SubmoduleSystem.Hom.appIdentity_3, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.finrankBound P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [SubmoduleSystem.Hom.appIdentity, ihx, ihy]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem depMvPolynomial : DepConditionCondition_13 := by
  intro finishInProof_2 liouvilleInProof liouvilleInProof_4 arithmeticCondition _ liouvilleInProof_5 liouvilleInProof_3 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hSphereMembership := a.mvPolynomialInProof_4 N s t y hN hst hrp
  have hmid : K.SubmoduleSubmoduleConditionCondition y := (arithmeticCondition K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hLevelFrame := (finishInProof_2 K.S a.F).rep _ _ y _ _ _ hrp.2
  have hPowEqBy_143 : K.S.NatDegreeBoundedDegreeCondition_2 a.F y (N * K.erImpl 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hLevelFrame
    exact hLevelFrame
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJImpl := hK.valuePos_3
  have hlam := hK.lamBound_3
  have subNeZero := hK.valuePos_4 10
  have hSubmoduleZModIdentity_2 := hK.valuePos_4 40
  have hZeroLeIdentity_3 := hK.valuePos_4 50
  have he0 : 0 ≤ (N : ℝ) * K.erImpl 50 := mul_nonneg (Nat.cast_nonneg N) hZeroLeIdentity_3.le
  have htop := a.top y (N * K.erImpl 50) hmid he0 hPowEqBy_143
  unfold SubmoduleMaskElimMaskData.logInProof_2 at htop
  have hfam := ((liouvilleInProof_5 K hK).2 a.F a.wittVector_4 a.hElimGt (liouvilleInProof K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundInProof_13 (show 10 <        59 by norm_num)
  have sqrtLog_7 := (liouvilleInProof_3 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hfam hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : radius y.shiftByNegFirstMoment ≤ N * (9 / 10 * K.Q * K.lam) + N * K.erImpl 50 := by
    have hw := ((liouvilleInProof_4 K dep τ hK hS).depInProof_13 N s t hst).1
    have := (abs_le.1 sqrtLog_7).2
    linarith
  have hQe : (K.Q : ℝ) * K.erImpl 10 = K.erImpl 9 := hK.addIdentity_58 9
  have pointsInProof_15 : (K.Q : ℝ) ^ 11 * K.erImpl 50 = K.erImpl 39 := hK.powIdentity_4 (by norm_num)
  have hLamEqZeroLe : K.erImpl 50 ≤ K.lam := by
    have := hK.powLePowOfLeOneInvPosLe (show 0 ≤ 50 by norm_num)
    rwa [RealDepData.LamLowDepData.lamIdentity_3] at this
  have valuePosOneNeZero := hK.mulBoundInProof_6 (show 9 < 10 by norm_num)
  have hMulBoundIdentity_4 := hK.mulBoundInProof_6 (show 9 < 39 by norm_num)
  have hMulBoundIdentity_3 := hK.mulBoundInProof_6 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hJImpl.le) (zero_le_one.trans hlam)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hlam
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hJImpl.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.erImpl 10 * K.J * radius y.shiftByNegFirstMoment ≤
      K.erImpl 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.erImpl 50) :=
    mul_le_mul_of_nonneg_left hX (mul_nonneg subNeZero.le hJImpl.le)
  have a2 : K.erImpl 10 * K.J * (N * K.erImpl 50) ≤ K.erImpl 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.erImpl 10 * K.J * (N * K.erImpl 50) = (K.erImpl 10 * K.J * N) * K.erImpl 50 := by ring
      _ ≤ (K.erImpl 10 * K.J * N) * K.lam :=
        mul_le_mul_of_nonneg_left hLamEqZeroLe (mul_nonneg (mul_nonneg subNeZero.le hJImpl.le) (Nat.cast_nonneg N))
      _ = K.erImpl 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.erImpl 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) =
      9 / 10 * K.erImpl 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a4Impl : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.erImpl 50) =
      K.erImpl 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← pointsInProof_15]; ring
  have ackBound_2 : K.erImpl 40 * K.J ≤ K.erImpl 40 * ((N : ℝ) * K.J * K.lam) :=
    mul_le_mul_of_nonneg_left hP1 hSubmoduleZModIdentity_2.le
  have hMulEqMulLeMul_2 := mul_le_mul_of_nonneg_right valuePosOneNeZero hP0
  have hMulLeMulOfNonnegRightIdentity_23 := mul_le_mul_of_nonneg_right hMulBoundIdentity_4 hP0
  have hMulLeMulOfNonnegRightIdentity_25 := mul_le_mul_of_nonneg_right hMulBoundIdentity_3 hP0
  have reindexFromBlocks := mul_nonneg (hK.valuePos_4 9).le hP0
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

theorem varArithmeticDep_7 : DepConditionCondition_12 := by
  intro levelInProof submoduleConditionFilter residueEqZero A n ι _ _ K dep τ a hK _ w x b hx sqrtLog_7 hD
  have ExpSpanBoundCondition := submoduleConditionFilter K hK
  have matrixInProof_72 := residueEqZero K hK a.F (K.mvPolynomialIffEval (matrixInProof_2 dep))
  have SL := levelInProof K.S a.F
  obtain ⟨hLe, hL2, hAbsPosIdentity, hLinearCombinationIdentity_3⟩ := hK.mulBoundInProof_13
  set L : ℕ := ⌈K.erImpl 4⌉₊
  have hx1 : K.SubmoduleCondition_8 1 x := hx.1
  obtain ⟨hfin, hlab, hDx⟩ := hx1
  obtain ⟨⟨hrf, hrlImpl, hRangeIdentity_4⟩, hrn, -, c, hc1, hc2Impl, hCutEqMin⟩ :=
    K.S.bGt.twist.logPos a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.integralIdentity hfin hlab hAbsPosIdentity
  set r := Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr2Impl : K.SubmoduleCondition_8 2 r := by
    unfold RealDepData.SubmoduleCondition_8
    refine ⟨hrf, hrlImpl.mono (by omega), ?_⟩
    have h0 := hK.valuePos_12
    push_cast at hDx ⊢
    linarith
  have hMulLeQ_2 : 2 ≤ K.Q ^ 10 :=
    le_trans (by norm_num) (hK.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have separableInProof_20 : K.SubmoduleSubmoduleConditionCondition r := ExpSpanBoundCondition.mid 2 r hr2Impl hMulLeQ_2
  have hMatrixIdentity_47 := matrixInProof_72.levelInProof w x (K.erImpl 60) 100 1 hx
  have computableInProof_145 := SL.comp x (K.erImpl 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (AddMonoidAlgebraCondition.maxMin_9 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (AddMonoidAlgebraCondition.maxMin_8 _ _) (AddMonoidAlgebraCondition.lipschitzWithMaxMin _ _) hMatrixIdentity_47
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hAevalNeZero_4 := hK.oneLeLam 10
  have hPowIdentity_198 : K.S.NatDegreeBoundedDegreeCondition_2 a.F r (K.erImpl 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ computableInProof_145 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.erImpl 60) separableInProof_20 (hK.valuePos_4 60).le hPowIdentity_198
  have hJImpl := hK.valuePos_3
  have hlam := hK.lamBound_3
  have hLamEqDivEqMulInv : 0 ≤ K.lam * K.J := by positivity
  have intermediateFieldIndepConditionMap : (K.Q : ℝ) * K.erImpl 10 = K.erImpl 9 := hK.addIdentity_58 9
  have hPowEqPowIdentity_3 : (K.Q : ℝ) ^ 11 * K.erImpl 60 = K.erImpl 49 := hK.powIdentity_4 (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.erImpl 4 * K.erImpl 4 = K.erImpl 8 * K.lam := RealDepData.LamLowDepData.mulEqLam (K := K) 4 4
  have addLePow_15 := hK.mulBoundInProof_6 (i := 9) (j := 40) (by norm_num)
  have hMulBoundIdentity_5 := hK.mulBoundInProof_6 (i := 9) (j := 49) (by norm_num)
  have modelInProof_5 := hK.mulBoundInProof_6 (i := 8) (j := 9) (by norm_num)
  have primrecGtPair := hK.valuePos_4 4
  have hLowerIdentity := hK.valuePos_4 10
  have hValuePosIdentity_3 := hK.valuePos_4 40
  have t1 : K.erImpl 10 * K.J * radius r.shiftByNegFirstMoment ≤ K.erImpl 9 * (K.lam * K.J) := by
    calc K.erImpl 10 * K.J * radius r.shiftByNegFirstMoment ≤ K.erImpl 10 * K.J * (K.Q * K.lam) :=
          mul_le_mul_of_nonneg_left (hrn.trans sqrtLog_7) (by positivity)
      _ = (K.Q * K.erImpl 10) * (K.lam * K.J) := by ring
      _ = K.erImpl 9 * (K.lam * K.J) := by rw [intermediateFieldIndepConditionMap]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.erImpl 60 = K.erImpl 49 * (K.lam * K.J) := by
    rw [← hPowEqPowIdentity_3]; ring
  have t3Impl : K.erImpl 40 * K.J ≤ K.erImpl 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hlam (mul_nonneg hValuePosIdentity_3.le hJImpl.le)
    nlinarith
  have univPiFinset : K.erImpl 49 * (K.lam * K.J) + K.erImpl 40 * (K.lam * K.J) ≤ K.erImpl 9 * (K.lam * K.J) := by
    nlinarith
  have ltOfLeOfNeSubAddCancel : 4 * (K.erImpl 9 * (K.lam * K.J)) ≤ K.erImpl 8 * (K.lam * K.J) := by nlinarith
  have hAddLePow : -A.logInProof_2 a.q a.Λ r + A.logInProof_2 a.q a.Λ x ≤ K.erImpl 8 * (K.lam * K.J) := by
    have hD' : A.logInProof_2 a.q a.Λ x ≤ 2 * (K.erImpl 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hc2Impl
    linarith [Int.floor_le b]
  · by_contra! hlt
    have hHComp : (0 : ℝ) < L := by exact_mod_cast hAbsPosIdentity
    have h1 : (L : ℝ) * A.polynomialInProof_2 a.q a.Λ (x.step c) < (L : ℝ) * (-(K.erImpl 4 * K.J)) :=
      mul_lt_mul_of_pos_left hlt hHComp
    have h2 : (L : ℝ) * (-(K.erImpl 4 * K.J)) ≤ K.erImpl 4 * (-(K.erImpl 4 * K.J)) :=
      mul_le_mul_of_nonpos_right hLe (by nlinarith)
    have h3 : K.erImpl 4 * (-(K.erImpl 4 * K.J)) = -(K.erImpl 8 * (K.lam * K.J)) := by
      rw [show K.erImpl 4 * (-(K.erImpl 4 * K.J)) = -((K.erImpl 4 * K.erImpl 4) * K.J) by ring, e8]; ring
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

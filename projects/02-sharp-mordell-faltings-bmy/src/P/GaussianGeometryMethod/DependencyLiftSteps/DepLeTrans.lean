import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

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
  exact hR.hDepNeInr β β' _

omit [DecidableEq ι] in
private theorem depIdentity_29 (hR : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) (β : FamElimInrDepNilData dep)
    (h : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)) (h' : top K τ (G.FamElimInrDepNilData.submatrixIdentity β) = rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) :
    (fun j => (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (algebraMapIdentity K dep τ (β, false), j)) =
      fun j => (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : depInProof_19 K dep τ ω (algebraMapIdentity K dep τ (β, false), j) = 0 := (hR.hDepIdentity ω).1 (β, false) j
  change aevalEqCoeff K dep τ (algebraMapIdentity K dep τ (β, false), j) + depInProof_19 K dep τ ω (algebraMapIdentity K dep τ (β, false), j) =
    0 + polynomialMvPolynomial K dep τ ω ((β, true), j)
  rw [h₁, hR.hDepEqTop β j]
  simp [polynomialMvPolynomial, h, h']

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
    by_cases h : z (G.FamElimInrDepNilData.submatrixIdentity β) = 0
    · exact Or.inl (by simp [h, RealDepData.val])
    · have h' := not_or.1 (mt (hz _) h)
      exact Or.inr fun l => (congrArg (subMembership · l) (depIdentity_29 hR ω β (not_not.1 h'.1) (not_not.1 h'.2))).le
  have evalEqZero_3 : K.S.FamImpl R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleInProof_5 K hK).2 R.Z (logHeightLeFinrank_2 K dep τ) R.hElimGt hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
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

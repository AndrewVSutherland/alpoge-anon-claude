import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E.InlCondition Arithmetic.E.ValuationSubringMvPolynomial
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : RealDepData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem RangeInclusionDepDepData.depGtInr (hR : RangeInclusionDepDepData K dep τ) :
    SubmoduleLiftCondition (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) fun β => (Sum.inr (β, true) : toLexInProof K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.injectiveInProof_2 h), fun β β' => ?_⟩
  show zModGtSub K dep β (rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) ≠ _
  exact hR.hDepNeInr β β' _

theorem RangeInclusionDepDepData.depIdentity_29 (hR : RangeInclusionDepDepData K dep τ) (ω : ι → ℝ≥0) (β : FamElimInrDepNilData dep)
    (h : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)) :
    (fun j => (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (algebraMapIdentity K dep τ (β, false), j)) =
      fun j => (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : depInProof_19 K dep τ ω (algebraMapIdentity K dep τ (β, false), j) = 0 := (hR.hDepIdentity ω).1 (β, false) j
  show aevalEqCoeff K dep τ (algebraMapIdentity K dep τ (β, false), j) + depInProof_19 K dep τ ω (algebraMapIdentity K dep τ (β, false), j) =
    0 + polynomialMvPolynomial K dep τ ω ((β, true), j)
  rw [h₁, hR.hDepEqTop β j]
  simp [polynomialMvPolynomial, h]

theorem depLeTrans : DepConditionCondition_8 := by
  intro _ liouvilleInProof liouvilleInProof_2 liouvilleInProof_44 liouvilleInProof_3 liouvilleInProof_73
  intro A d n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := liouvilleInProof K dep τ hK hS
  have L := liouvilleInProof_2 K hK (toLexInProof K dep)
  have h2 : 1 + 1 ≤ K.Q ^ 60 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have h6Impl : 3 + 3 ≤ K.Q ^ 59 := le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have subringInProof_507 : K.subsemiringMvPolynomial R.Z (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (R.y₀ ⊞₂ R.Θ ω) (K.erImpl 60 + K.erImpl 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ _ R.depInProof_9 (R.depInProof_16 ω) h2
  have coeffIffRange := L.mv _ _ _ _ _ _ g R.hElimGt.1 subringInProof_507
  have submoduleInProof_2 := L.off _ (eNNRealIdentity (depInProof_11 K dep τ z) R.Z) _ _ _ 99 _ hoff coeffIffRange
  have algebraMapEqSingle : K.subsemiringMvPolynomial R.Z (aevalEqCoeff K dep τ + depInProof_19 K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω)) (K.erImpl 60 + K.erImpl 60 + 1) 99 (1 + 1 + 1) := by
    refine (liouvilleInProof_73 K (fun β : FamElimInrDepNilData dep => algebraMapIdentity K dep τ (β, false)) (fun β => (Sum.inr (β, true) : toLexInProof K dep))
      (fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)) R.Z _ _ _ 99 _ hR.depGtInr fun β => ?_).1 submoduleInProof_2
    by_cases h : ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => subMembership f l) (hR.depIdentity_29 ω β h)
    · exact Or.inl (hz _ h)
  have evalEqZero_3 := (liouvilleInProof_44 K hK R.Z R.Z (logHeightLeFinrank_2 K dep) g R.hElimGt (fun α => (hR.size α).2) hR.card.1).2.1
  have hd := (liouvilleInProof_3 K hK R.Z _ _ _ _ _ _ 99 100 _ _ evalEqZero_3 algebraMapEqSingle subringInProof_507 (by norm_num) (by norm_num) h6Impl)
  have one_le := hK.oneBound_7 (i := 60) (by norm_num)
  have hDistBound_9 : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.erImpl 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.subInProof_19 q m ω) (R.subInProof_19 q m ω) ≤ m * (7 * K.erImpl 60) := by
    unfold DepSubmoduleSubgroupEquivDepData.subInProof_19
    rw [← (A.placeEq q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 L2Point.o).1]
    refine ((A.pl q).distBound_26 _ _).trans ?_
    rw [GaussianGeometry.subgroupEquivNatAbsEq, ← GaussianGeometry.arithmeticActionLeftMulMatrix, RadialMetricAction.distIdentity, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hDistBound_9 (Nat.cast_nonneg m)
  have differentiableOnEqExp : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hLogLeL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (sub_le_self _ hK.logDetEqMax.1)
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

end Arithmetic.E.RuleSystemTransfer

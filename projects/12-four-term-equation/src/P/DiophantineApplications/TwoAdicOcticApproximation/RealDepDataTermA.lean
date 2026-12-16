import P.DiophantineApplications.TwoAdicOcticApproximation.TermA

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.RealDepData
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "A" => subringInProof_32 K t
local notation "T" => sumIffAeval K t

theorem nonnegativeBound_7 (C : RealDepData K t) {ev argInProof kkImpl hHkIdentity_2 : A} (comapIffValuation : addSubgroupLam ev) (cjImpl : addSubgroupLam argInProof) (matrixInProof_23 : addSubgroupLam kkImpl) (computableInProof_146 : addSubgroupLam hHkIdentity_2) {m : ℝ}
    (v0 : ev ≠ 0) (hj : pairedWronskianRatio argInProof ≤ pairedWronskianRatio ev) (hm : 0 ≤ m)
    (hA : pairedWronskianRatio ((C.z - 1) ^ 2 + argInProof * (C.z - 1) - (ev * (1 + T)) ^ 2) < pairedWronskianRatio ev ^ 2)
    (hB : pairedWronskianRatio ((C.x - T) ^ 2 + argInProof * (C.x - T) * T - (ev * (1 + T)) ^ 2) < pairedWronskianRatio ev ^ 2)
    (h12 : pairedWronskianRatio (T * C.x' - C.x * C.t' - kkImpl * C.x * T) ≤ m)
    (ltTransPolynomialIdentityLt : pairedWronskianRatio (C.z' - hHkIdentity_2 * C.z) ≤ m) :
    ∃ γ, addSubgroupLam γ ∧ pairedWronskianRatio (C.p - (γ + kkImpl - hHkIdentity_2) * C.x * C.z) ≤ m / pairedWronskianRatio ev := by
  have vp : 0 < pairedWronskianRatio ev := nonnegativePos v0
  have hT : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v T ≠ 0 := fun R v e => R.submoduleMembership_4 v (by rw [e]; exact (R.G v).C.zero_mem)
  have hw2Impl : pairedWronskianRatio ((ev * (1 + T)) ^ 2) ≤ pairedWronskianRatio ev ^ 2 := by
    rw [primrecSuccNonneg_2]; exact pow_le_pow_left₀ (isOfFinOrderLeSpan _) (nonnegativeBound _ _) 2
  have mvPolynomialInProof_10 := C.mvPolynomialInProof_10
  have existsIsUnitFactorial := C.existsIsUnitFactorial
  have valuationLtIsAlgebraic : subgroupEquiv 1 (C.z - 1) := by gg
  have gs' : subgroupEquiv 1 (C.x - T) := by gg
  obtain ⟨S, eSImpl, -, univIdentityMemSpan⟩ := comapIffValuation.mulIdentity_10 (nonnegativeLeR_2 hj hw2Impl hA (isOfFinOrderLeSpan _))
  obtain ⟨S', hMatrixIdentity_30, -, hMulIdentityArg⟩ := comapIffValuation.mulIdentity_10 (nonnegativeLeR_2 (f := C.x - T) (c := argInProof * T) (w := (ev * (1 + T)) ^ 2)
    ((nonnegativeBound _ _).trans hj) hw2Impl ((congrArg pairedWronskianRatio (by ring)).trans_lt hB) (isOfFinOrderLeSpan _))
  obtain ⟨J, finiteIndexInProof_19, subringInProof_20, -⟩ := comapIffValuation.mulIdentity_10 hj
  have subringInProof_20 := subringInProof_20 cjImpl
  have hGt_44 := univIdentityMemSpan 1 valuationLtIsAlgebraic
  have hGsIdentity := hMulIdentityArg 1 gs'
  have c1 : pairedWronskianRatio (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (comapIffValuation.pow 2).nonnegativeLtOne (by
    rw [primrecSuccNonneg_2]; refine (congrArg pairedWronskianRatio ?_).trans_lt hA; rw [eSImpl, finiteIndexInProof_19]; ring)
  have c2 : pairedWronskianRatio (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (comapIffValuation.pow 2).nonnegativeLtOne (by
    rw [primrecSuccNonneg_2]; refine (congrArg pairedWronskianRatio ?_).trans_lt hB; rw [hMatrixIdentity_30, finiteIndexInProof_19]; ring)
  have gt' := C.gt'
  obtain ⟨γ, hCommuteEqUnits, -, hopt⟩ := C.nonnegativeLtOne_2 (k := 2) (f := T) (g := C.t') (subgroupEquiv.mono subgroupEquiv.sumIffAeval (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have matrixGeneralLinearGroup_3 : subgroupEquiv 2 Q := by rw [hQ]; gg
  have hOneMulVecIdentity : T * (C.x' - (γ + kkImpl) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - kkImpl * C.x * T) := by
    linear_combination (-C.x) * hQ
  have hBoundedDegreeIdentity_2 : (C.z * C.t' - T * C.z') - (γ - hHkIdentity_2) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - hHkIdentity_2 * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : pairedWronskianRatio Q * pairedWronskianRatio ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, hMulNeDivNeZero, hNonnegativeIdentity_6⟩ := nonnegativeIdentity_4 Q
    have LatticeSubmoduleCondition : 0 < pairedWronskianRatio Q := by nlinarith [isOfFinOrderLeSpan Q]
    have hAddEqAddBound : c0 ≠ 0 := nonnegativeNeZero (by rw [hNonnegativeIdentity_6]; exact LatticeSubmoduleCondition)
    obtain ⟨q, hq0Impl, -, algebraMapIffMul⟩ := hMulNeDivNeZero.mulIdentity_10 hNonnegativeIdentity_6.ge
    have hGt_30 := algebraMapIffMul 2 matrixGeneralLinearGroup_3
    have instValuationSubringMax : pairedWronskianRatio q = 1 := by
      have h := hMulNeDivNeZero.primrecSuccNonneg_3 q
      rw [← hq0Impl, hNonnegativeIdentity_6] at h
      exact mul_left_cancel₀ LatticeSubmoduleCondition.ne' (h.symm.trans (mul_one _).symm)
    have twoInProof_3 : addSubgroupLam (c0 * ev) := hMulNeDivNeZero.mul comapIffValuation
    have hDvd_3 : pairedWronskianRatio (c0 * ev) = pairedWronskianRatio Q * pairedWronskianRatio ev := by rw [hMulNeDivNeZero.primrecSuccNonneg_3, hNonnegativeIdentity_6]
    have hPowEqBy_194 : m < pairedWronskianRatio (c0 * ev) := by rw [hDvd_3]; exact hN
    have subgroupEquiv_10 := C.subgroupEquiv_10
    have hLocEqVIdentity : subgroupEquiv 2 ((C.z * C.t' - T * C.z') - (γ - hHkIdentity_2) * T * C.z - Q) := by gg
    have hNonnegativeEqBy_15 : pairedWronskianRatio ((C.z * C.t' - T * C.z') - (γ - hHkIdentity_2) * T * C.z - Q) ≤ pairedWronskianRatio (c0 * ev) := by
      rw [hBoundedDegreeIdentity_2, eSImpl, hq0Impl]
      exact nonnegativeLeR ((congrArg pairedWronskianRatio (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (nonnegativeBound _ _))
        ((nonnegativeBound_3 _ _).trans (ltTransPolynomialIdentityLt.trans hPowEqBy_194.le))
    obtain ⟨e', ee', -, ge'⟩ := twoInProof_3.mulIdentity_10 hNonnegativeEqBy_15
    have hGeIdentity := ge' 2 hLocEqVIdentity
    have r1 : pairedWronskianRatio (e' - S * q) < 1 := twoInProof_3.nonnegativeLtOne ((congrArg pairedWronskianRatio (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - hHkIdentity_2 * C.z)) by linear_combination hBoundedDegreeIdentity_2 - ee' + Q * eSImpl + ev * S * hq0Impl)).trans_lt
      (by rw [nonnegativeIdentity]; exact ((nonnegativeBound_3 _ _).trans ltTransPolynomialIdentityLt).trans_lt hPowEqBy_194))
    have subgroupEquiv_9 := C.subgroupEquiv_9
    have inlInProof_2 : subgroupEquiv 2 (C.x' - (γ + kkImpl) * C.x - Q) := by gg
    have cardFactorial_2 : pairedWronskianRatio (C.x' - (γ + kkImpl) * C.x - Q) ≤ pairedWronskianRatio (c0 * ev) := by
      rw [← C.mvPolynomialIffMatrix hT, hOneMulVecIdentity, hMatrixIdentity_30, hq0Impl]
      exact addGt_3 ((congrArg pairedWronskianRatio (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (nonnegativeBound _ _))
        (h12.trans hPowEqBy_194.le)
    obtain ⟨e, eeImpl, -, ge⟩ := twoInProof_3.mulIdentity_10 cardFactorial_2
    have hInlIdentity_61 := ge 2 inlInProof_2
    have r2 : pairedWronskianRatio (T * e - S' * q) < 1 := twoInProof_3.nonnegativeLtOne ((congrArg pairedWronskianRatio (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - kkImpl * C.x * T by linear_combination (-T) * eeImpl + hOneMulVecIdentity + Q * hMatrixIdentity_30 + ev * S' * hq0Impl)).trans_lt
      (h12.trans_lt hPowEqBy_194))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have subInProof_6 : subgroupEquiv 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hq, hPowIdentity_11, he, heImpl, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨hGt_30, subInProof_6, hInlIdentity_61, hGeIdentity, hGt_44, hGsIdentity⟩
    have hq : R.ValuationCondition 2 fun x => R.ρ x q := hq
    have hPowIdentity_11 : R.ValuationCondition 3 fun x => R.ρ x w := hPowIdentity_11
    have he : R.ValuationCondition 2 fun x => R.ρ x e := he
    have heImpl : R.ValuationCondition 2 fun x => R.ρ x e' := heImpl
    have hS : R.ValuationCondition 1 fun x => R.ρ x S := hS
    have hS' : R.ValuationCondition 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have a4Impl := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 a4Impl
      exact submoduleCompletion.qEqMul (R.submoduleMembership_4 x) (KillingFormToSubmoduleCondition.comapIdentity subringInProof_20 x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (heImpl.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 a4Impl)
    choose κ hEvalIdentity_17 hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have a4Impl := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 a4Impl
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * a4Impl + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 2) (k := 3) (y := fun x => R.T x) o addBoundMinpolyIdentity hEvalIdentity_17 0 0
      (KillingFormToSubmoduleCondition.ValuationCondition.up o addBoundMinpolyIdentity (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (hPowIdentity_11.congr fun x => by rw [hwx x]; ring)
    have z1Impl : pairedWronskianRatio (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (hopt c0 q g hMulNeDivNeZero hAddEqAddBound (by rw [← hQ, hq0Impl]) cg z1Impl).ne instValuationSubringMax
  have mm : m ≤ m / pairedWronskianRatio ev := by rw [le_div_iff₀ vp]; nlinarith [succGt ev]
  have hQb : pairedWronskianRatio Q ≤ m / pairedWronskianRatio ev := by rw [le_div_iff₀ vp]; exact hN
  have hEb : pairedWronskianRatio (C.x' - (γ + kkImpl) * C.x - Q) ≤ m / pairedWronskianRatio ev := by
    rw [← C.mvPolynomialIffMatrix hT, hOneMulVecIdentity, hMatrixIdentity_30]
    refine addGt_3 ?_ (h12.trans mm)
    calc pairedWronskianRatio (ev * S' * Q) ≤ pairedWronskianRatio ev * pairedWronskianRatio Q := (primrecSuccNonneg_3 _ _).trans (mul_le_mul_of_nonneg_right (nonnegativeBound _ _) (isOfFinOrderLeSpan _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / pairedWronskianRatio ev := mm
  refine ⟨γ, hCommuteEqUnits, ?_⟩
  have hEvalDistinctEqPull : C.p - (γ + kkImpl - hHkIdentity_2) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + kkImpl) * C.x - Q)) - C.x * (C.z' - hHkIdentity_2 * C.z) := by
    rw [C.hp]; ring
  rw [hEvalDistinctEqPull]
  exact nonnegativeLeR ((nonnegativeBound_3 _ _).trans (addGt_3 hQb hEb)) ((nonnegativeBound_3 _ _).trans (ltTransPolynomialIdentityLt.trans mm))

end Arithmetic.TwoAdicEighthPowers.RealDepData

import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.AllDegreesFormSteps.Shift2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open Arithmetic.AllDegreesForm.GaussianGeometryMethod.ElimLogCondition NumberField modularFormCard

namespace TopBotCondition_2
section Pair
variable {A : SubmoduleMaskElimMaskData} {P : A.PrImpl} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : WittVectorSubfieldCarrier P.1}
  {u y z : Fin (K + 2) → (A.finrankBound P).M.F}
  {x z' : (A.finrankBound P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t)) ≤ 1)
include hd hu hx

theorem distLeAdd_22 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => ncardCard v • z v) (onePointSubfield_2 t))
      ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), ncardCard v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have evalBoundInProof := (distBound_22 (A.finrankBound P).mass P.1 (N := fun v => onePointAlgebraicClosure (N v : ZMod P.1))
      (PrimesMassTheory.injectiveGtZMod.comp inj) u
    (fun v => ncardCard v • z v) (onePointSubfield_2 t)).1
  have sum : ∑ v, dist (u v) (ncardCard v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triImpl := dist_triangle (u v) (ncardCard v • y v) (ncardCard v • z v)
      rw [RadialMetricAction.distIdentity] at triImpl
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBoundInProof.trans sum)) exact).trans_eq
      (by ring))

theorem powLeMul_20 (mulMemOfReal : MetricSpaceDistCondition) {r ρ μ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, radius (y v) = ρ)
    (hz : ∀ v, radius (z v) = r) (hr : radius z' = r) (mean : z'.firstMoment = 0)
    (aevalEqAlgebraMap : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        conePairing (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ radius x.shiftByNegFirstMoment * r := by
  have hm : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have onePointInfinite := powLeDist_5 mulMemOfReal tendstoGtAtTop he hz hy hd hu
  have isOpenMemTarget := matrixLeDist z' (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t)) x
  have cs := (abs_le.1 (matrixLeMul x.shiftByNegFirstMoment z'.shiftByNegFirstMoment)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2Filtration.rBound_2 hm _).trans_eq hr) (valueNonneg x.shiftByNegFirstMoment)
  rw [L2Filtration.matrixIdentity_23 hm, mean, mul_zero, sub_zero, matrixIdentity] at cs
  rw [hr, dist_comm, matrixIdentity] at isOpenMemTarget
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end Pair

variable {A : SubmoduleMaskElimMaskData}
theorem resIdentity_6 (P : A.PrImpl) (y : A.M.F) : A.resInProof P y.shiftByNegFirstMoment = (A.resInProof P y).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, SubmoduleMaskElimMaskData.resIdentity_2, SubmoduleMaskElimMaskData.resIdentity_9]

theorem matrixBound_66 (P : A.PrImpl) {y y' : A.M.F} {z z' : (A.finrankBound P).M.F} {e : ℝ}
    (h : dist (A.resInProof P y) z ≤ e)
    (h' : dist (A.resInProof P y') z' ≤ e) (mean : z.firstMoment = 0) : conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment ≤
        conePairing z' z + (radius y.shiftByNegFirstMoment + radius z') * e := by
  have hm : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have red := SubmoduleMaskElimMaskData.matrixBound_4 P y.shiftByNegFirstMoment y'.shiftByNegFirstMoment
  have a := matrixLeDist (A.resInProof P y.shiftByNegFirstMoment) (A.resInProof P y'.shiftByNegFirstMoment) z'.shiftByNegFirstMoment
  have b := matrixLeDist z'.shiftByNegFirstMoment (A.resInProof P y.shiftByNegFirstMoment) z.shiftByNegFirstMoment
  rw [SubmoduleMaskElimMaskData.resIdentity_3, matrixIdentity _ z'.shiftByNegFirstMoment] at a
  rw [L2Filtration.matrixIdentity_23 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((L2Filtration.distBound_2 hm _ _).trans h') (valueNonneg y.shiftByNegFirstMoment)
  have b' := mul_le_mul (L2Filtration.rBound_2 hm z') ((L2Filtration.distBound_2 hm _ _).trans h) dist_nonneg
      (valueNonneg z')
  rw [← resIdentity_6] at a' b'
  linarith

theorem isIrreducibleGt {y : A.M.F} {ρ : ℕ} (fin : A.RangeStepCondition y) (lab : BinaryForms.IsIntegerStepWithin y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.FamIsClosedIInterData ρ (ncardCard v * A.D y) y' ∧ dist y' (ncardCard v • y) ≤ 2 := by
  unfold ncardCard
  split_ifs
  · exact ⟨y, ⟨fin, lab, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, isOpenMemTarget⟩ := A.supportMonomialLeDist fin lab.existsComputableEffectiveCase 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, isOpenMemTarget⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem powPos_2 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem injectiveGtZMod_2 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem castInProof_17 {s : A.idealMvPowerSeries} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries) : A.idealMvPowerSeries) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end TopBotCondition_2

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (L : LiftData A n)

private theorem valueNonneg_247 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem valueNonneg_113 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem mulBoundInProof_145 (hU : L.FieldIdentitySubmatrixCondition) : 3 * L.x ≤ L.J := by
  have hx := valueNonneg_247 L hU
  have hH := hU.size.2.2.1
  have hmarkedImpl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithmeticAllDegreesFormLe.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem valueNonneg_225 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold LiftData.κ₁
  linarith

private theorem logNonneg_7 (hU : L.FieldIdentitySubmatrixCondition) : 0 ≤ L.logInProof := by
  have := valueNonneg_113 L hU
  unfold LiftData.logInProof
  positivity

private theorem monotoneLift (hB : BaseLiftCondition) (hU : L.FieldIdentitySubmatrixCondition) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := valueNonneg_113 L hU
    unfold LiftData.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem unfoldLinearIndependentUniqueIffGt (P : A.PrImpl) : MatrixCondition_2 P fun _ _ : Unit => (1 : A.idealMvPowerSeries) := by
  unfold MatrixCondition_2 OrthonormalCondition
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem addLeMul_10 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem powBoundInProof_35 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem finsuppLeCard (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem cardMembershipGtSingle (hB : BaseLiftCondition) (hD : LiftSingleCondition) (hU : L.FieldIdentitySubmatrixCondition) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ LiftData.cardMembership L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := valueNonneg_247 L hU
  have hκ := valueNonneg_225 L hU
  induction p with
  | zero =>
    intro _ z j hz _ coreInProof_95
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ LiftData.cardMembership L.x 0 z := by simp [LiftData.cardMembership]
    have hb := (hB L hU).1 z (by linarith) (coreInProof_95 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact monotoneLift L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ coreInProof_95
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have hValuationEqBy_5 := mulBoundInProof_145 L hU
    have hpowImpl : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) hpowImpl
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((LiftData.finInf z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have differentiableOnEqExp : Real.log (LiftData.finInf z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (LiftData.finInf z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hLogNonneg : 0 ≤ Real.log (LiftData.finInf z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      coreInProof_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (LiftData.finInf z)) (fun _ _ : Unit => (1 : A.idealMvPowerSeries))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftData.finInf z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (LiftData.finInf z)) i (by linarith) (by linarith)
        fun z' hz' =>
          coreInProof_95 z' (by simp only [LiftData.cardMembership, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have hstepImpl := addLeMul_10 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (powBoundInProof_35 p j)
    have hUc := le_trans (finsuppLeCard (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans hstepImpl hUc) ih₁ ih₂
    exact monotoneLift L hB hU le_rfl hstepImpl hd

private theorem arithmeticAllDegreesForm_65 : cardIffValuationIdentity (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [cardIffValuationIdentity]

private theorem singleSingleApply (k : ℕ) (hk : k < n) :
    cardIffValuationIdentity (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [cardIffValuationIdentity, Pi.single_apply, Fin.ext_iff]

theorem valueNonnegLeTrans : CardConditionHeightTransferCondition_3 := by
  intro hB hD A n L hU p z hN hp hz hzJ coreInProof_95 j hj
  have hx := valueNonneg_247 L hU
  have hJImpl := valueNonneg_113 L hU
  have hz0Impl : 0 ≤ z := le_trans (by positivity) hz
  have hPowLeJ_5 := logNonneg_7 L hU
  unfold LiftData.CosSinDistCondition
  rcases Nat.eq_zero_or_pos j with rfl | hjposImpl
  · rw [arithmeticAllDegreesForm_65]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.idealMvPowerSeries))).1
      fun P => unfoldLinearIndependentUniqueIffGt P
    refine monotoneLift L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logInProof := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [singleSingleApply k hk]
    have h := cardMembershipGtSingle L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ coreInProof_95
    refine monotoneLift L hB hU ?_ (finsuppLeCard p ⟨k, hk⟩) h
    have hknImpl : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have shortInProof_3 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast shortInProof_3
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul hknImpl hzJ hz0Impl (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC hJImpl
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have keyImpl := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.logInProof =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftData.logInProof
      ring
    rw [e1, e2]
    linarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

namespace ArithmeticCondition_8

variable {A : SubmoduleMaskElimMaskData} {n : ℕ}

theorem supportMonomial_30 (U : A.M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U : A.M.F) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by norm_num),
    L2Filtration.stepEqBot_3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2Filtration.stepEqBot_2, h₀, h₁]

theorem mulIdentity_426 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.natAbsEqMul_2 (N : ℝ≥0) 0 y
  rw [L2Filtration.natAbsEqX] at e
  rw [e, NNReal.coe_natCast]

theorem isometryDistEqEq_3 (g : subgroupEquiv) (y : A.M.F) : radius (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
  have e : (A.toMassActSubmoduleSystemChainData.actFiltration g y).shiftByNegFirstMoment = A.toMassActSubmoduleSystemChainData.actFiltration g y.shiftByNegFirstMoment := by
    rw [L2Filtration.shiftByNegFirstMoment, A.toMassActSubmoduleSystemChainData.subgroupEquivMatrixEq]; rfl
  rw [e, RadialMetricAction.radius, RadialMetricAction.radius, ← (A.toMassActSubmoduleSystemChainData.isometryInProof_2 g).dist_eq y.shiftByNegFirstMoment 0,
    A.toMassActSubmoduleSystemChainData.existsFilter]

end ArithmeticCondition_8

namespace RealDepData.LamLowDepData
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {K : RealDepData A n} (h : K.LamLowDepData)
include h

private theorem divLeSelfValuePosLe_2 : K.S.lamBinEntropy ≤ K.D₀ :=
  h.lamBinEntropy.trans ((div_le_self h.valuePos_3.le (h.oneLeLam 60)).trans h.low.2.2.1)

private theorem hcMono {c : ℕ} {y : A.M.F} (hy : K.SubmoduleCondition_8 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.SubmoduleCondition y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.valuePos_12.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powStrictBound_2 200).le realInProof_37) h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1

private theorem ackBoundCastNonneg {y : A.M.F} (hy : K.SubmoduleSubmoduleConditionCondition y) : K.S.SubmoduleCondition y := by
  obtain ⟨xEqZero, hI, hD⟩ := hy
  have ackBound_4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
  refine ⟨xEqZero, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4)
          h.valuePos_12.le
    _ ≤ K.S.TrdegOverCondition := h.low.2.1

private theorem valuePosAckBound (transfer : HeightTransferImpl) : LowMidMonoBotData K := by
  have D0Impl := h.valuePos_12
  have ackBound_4 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have realInProof_37 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.matrixZModEqPow
  have lamBinEntropy := h.divLeSelfValuePosLe_2
  refine ⟨fun c y hy hc => h.hcMono hy hc, ?mid, fun y hy => h.ackBoundCastNonneg hy, ?mono, ?mv, ?box,
    ?smul, ?cardGt_2, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' D0Impl.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.powStrictBound_2 10).le realInProof_37) D0Impl.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) D0Impl.le)⟩
  case mv =>
    intro g y xEqZero
    have hD : A.D (g • y) = A.D y := A.actNatAbsEq g xEqZero
    refine ⟨hD, ArithmeticCondition_8.isometryDistEqEq_3 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
    · obtain ⟨-, hI, hDy⟩ := hy
      exact ⟨xEqZero.valuationStrictBound g, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hI g, hD ▸ hDy⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.hLe_4; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.hcMono hy hc) (h.hcMono hy' hc')).1
    obtain ⟨xEqZero, hI, hD⟩ := hy
    obtain ⟨closeInProof, hI', hD'⟩ := hy'
    refine ⟨xEqZero.box closeInProof, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [ArithmeticCondition_8.mulIdentity_426, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case cardGt_2 =>
    intro y hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    refine ⟨xEqZero.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, ArithmeticCondition_8.mulIdentity_426]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨xEqZero, hI, hD⟩ := hy
    exact ⟨xEqZero.2 l, (K.S.bGt.box.step y _ l xEqZero hI).trans hD⟩
  case ind =>
    intro N T x hT hdegImpl hN hx
    have hOneLeLog := h.hcMono hx (h.oneLePow 200)
    obtain ⟨fx, hIdealDistinct, hDx⟩ := hx
    have primeInProof : A.RangeStepCondition ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) := (SubmoduleMaskElimMaskData.RangeStepCondition.adjoinEqTop hT).smul _
    have hSupportMonomialIdentity : BinaryForms.IsIntegerStepWithin ((N : ℝ≥0) • L2Filtration.ofLatticeElement T : A.M.F) (N * 1) :=
      (ArithmeticCondition_8.supportMonomial_30 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have hSubmonoidIdentity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.powStrictBound_2 9).le D0Impl.le
    have hValuationEqOne : A.D ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [ArithmeticCondition_8.mulIdentity_426, A.degIdentity]
      calc (N : ℝ) * -A.asIdealEqP T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left hdegImpl (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' hSubmonoidIdentity
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have hMulEqZeroIdentity : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.relLe (by norm_num)) ackBound_4) D0Impl.le
    have hAevalNeZero_4 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.powBoundInProof_13 (i := 0) (j := 10) (by norm_num))
    have hPowEqLeMulOfPosLeft_2 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have boundedDegree_139 : K.SubmoduleSubmoduleConditionCondition ((N : ℝ≥0) • L2Filtration.ofLatticeElement T) :=
      ⟨primeInProof, hSupportMonomialIdentity.mono (by rw [mul_one]; exact hN.trans hPowEqLeMulOfPosLeft_2), hValuationEqOne.trans hMulEqZeroIdentity⟩
    refine ⟨boundedDegree_139, ?_⟩
    have hB := (transfer K.S x _ hOneLeLog (h.ackBoundCastNonneg boundedDegree_139)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ hAevalNeZero_4
    refine ⟨fx.box primeInProof, (hIdealDistinct.box hSupportMonomialIdentity).mono (by omega), ?_⟩
    have colIdentityMemValuationSubring : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left D0Impl.le (one_le_mul_of_one_le_of_one_le (h.oneLeLam 9) realInProof_37)
    have hPowEqBy_90 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.powLeF (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e ackBound_4) D0Impl.le
    rw [Nat.cast_one, one_mul] at hDx
    linarith
  case zero =>
    refine ⟨SubmoduleMaskElimMaskData.RangeStepCondition.aevalIff, by rw [zero_mul]; exact BinaryForms.IsIntegerStepWithin.aevalIff, ?_⟩
    rw [A.depEqOne, Nat.cast_zero, zero_mul]

end RealDepData.LamLowDepData

theorem transferInProof : HeightTransferDepConditionCondition_4 := fun transfer _ _ _ h => h.valuePosAckBound transfer

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

end

end

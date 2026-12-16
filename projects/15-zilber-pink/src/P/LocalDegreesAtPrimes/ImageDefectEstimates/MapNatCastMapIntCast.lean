import P.LocalDegreesAtPrimes.ImageDefectEstimates.PrimesIsCoprimeCondition
import P.LocalDegreesAtPrimes.ImageDefectEstimates.IocIntegrable
import P.LocalDegreesAtPrimes.ImageDefectEstimates.FinCoeInjective
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MDvdMul
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.DivRightStep

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace IocSelfNegLeIffAddNonnegTheory
variable {A : SubmoduleMaskElimMaskData} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem subIdentity_131 (C : A.MvPolynomialPolynomialConstBallData k R H N z) (u : ℕ) (v : Fin k) :
    PadicValIntENNRealTheory.toAffinePoint_18 C.E v ((u : ℤ), 1) = u - N v := by
  simp [PadicValIntENNRealTheory.toAffinePoint_18, C.existsIsUnitFactorial v, PrimesMassTheory.existsIdealMvPolynomial, sub_eq_add_neg]

theorem filterLeB {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) : radius y ≤ R :=
  (supportMonomialIff.2 hy).existsComputableEffectiveCase.filterLeB R.cast_nonneg A.eNNRealLeMetric.le

theorem rBound_2 {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) : radius y.shiftByNegFirstMoment ≤ R :=
  (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem rBound_5 {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R) : |y.firstMoment| ≤ R :=
  (L2Filtration.sqEqSqValueNonnegLe (L := A.M.Sub Unit) A.eNNRealLeMetric y).trans (filterLeB hy)

theorem logBound_410 (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.natDegreeNeEval_2 ℓ).b y ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (radius x.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  have h := (A.natDegreeNeEval_2 ℓ).distBound_13 y ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
  rw [GeometryPlace.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.natDegreeNeEval_2 ℓ).b y ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (radius y.shiftByNegFirstMoment * (m * radius x.shiftByNegFirstMoment)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (radius x.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by ring

theorem sumBound_21 {E : A.B.SupportMonomialDataMatrixDegData k} {q : A.F × A.F} (hp : E.subalgebraMvPolynomial q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.ringHomBound q).shiftByNegFirstMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.ringHomBound q) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.ringHomBound q).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ln v := by
  have dEqAdd : (E.sumR : ℝ) = k * R := by simp [BinaryForms.Data.sumR, hR]
  have hlab : BinaryForms.IsIntegerStepWithin (E.ringHomBound q) E.sumR := E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1
  have spanUniv_33 : (E.ringHomBound q).firstMoment = ∑ v, (E.z v).firstMoment := E.stepIdentityUnusedVariablesEq hp ▸ E.sumIdentity_3 hp.1
  have inner : t * (E.sumR - (E.ringHomBound q).firstMoment) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).firstMoment) * ln v := by
    rw [spanUniv_33, BinaryForms.Data.sumR, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (rBound_5 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (rBound_5 hlab)
  have dualNumber_2 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [L2Filtration.powIdentity_3 (show totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric)]
  rw [dEqAdd] at dualNumber_2 range ⊢
  linarith

theorem primesLePadicValInt (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    IsCoprimePadicValIntTheory.primesLePadicValInt hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjointSpan, mem, lamBinEntropy_2⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← IsCoprimePadicValIntTheory.logIdentity_5 all, Finset.sum_union disjointSpan]
  linarith

theorem logBound_45 {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (hHBound : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hHImpl : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 hHBound).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem logBound_327 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem logIdentity_2 {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end IocSelfNegLeIffAddNonnegTheory

open IocSelfNegLeIffAddNonnegTheory in
theorem mapNatCastMapIntCast (hEvalGtElim : PadicValIntENNRealTheory.PrimesIsCoprimeCondition_2) (midInProof_2 : PadicValIntENNRealTheory.LogDegCondition_2) : LogCondition_7 := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.idealMvPowerSeries) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.idealMvPowerSeries => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have hptImpl : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.idealMvPowerSeries) : A.F), 1) := by simp [p]
  have hp : E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)) := hptImpl ▸ SubBigOperatorsTheory.SupportMonomialCondition_3.existsMvPolynomialAeval C hs
  have hSLeUniv : C.ringHomBound u = E.ringHomBound ((p.1 : A.F), (p.2 : A.F)) := by rw [hptImpl]; rfl
  have hCardLeR : (E.sumR : ℝ) = k * R := by simp [E, BinaryForms.Data.sumR, C.range]
  have hlab : BinaryForms.IsIntegerStepWithin (E.ringHomBound ((p.1 : A.F), (p.2 : A.F))) E.sumR := E.stepIdentityUnusedVariablesEq hp ▸ E.onePointInfty hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.valueNonneg_4 (C.lab v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have hErrBound : 0 ≤ logInProof_7 2000 k R H := by unfold logInProof_7; positivity
  have hAddEqLeMulOfOneLeLeft : logInProof_7 2000 k R H ≤ (k + 1) * logInProof_7 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hErrBound]
  have hny := rBound_2 hlab
  have hNyNonneg := valueNonneg (E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).shiftByNegFirstMoment
  rw [hSLeUniv]
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hR1
  · have hD := PadicValIntENNRealTheory.iocIntegrable A _ E.sumR (hSLeUniv ▸ SubBigOperatorsTheory.SupportMonomialCondition_3.fin C hs) hlab
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : radius (E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).shiftByNegFirstMoment = 0 := le_antisymm hny hNyNonneg
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.sumR = 0 := by simp [E, BinaryForms.Data.sumR, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← hCardLeR]; exact_mod_cast hR1
  have hnz : ∀ v, radius (E.z v).shiftByNegFirstMoment ≤ R := fun v => (rBound_2 (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := primesLePadicValInt (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have normedFieldEqNorm : ∀ v, PadicValIntENNRealTheory.toAffinePoint_18 E v p = u - N v := subIdentity_131 C u
  have main := hEvalGtElim A E p 𝔓 isCoprime_one_right hp hd
  have sec := midInProof_2 A E (2 * E.sumR) (by omega) hR1
  simp only [normedFieldEqNorm] at main
  rw [logIdentity_2 hu] at main
  set y := E.ringHomBound ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := sumBound_21 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := logBound_327 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have expIdentityMemSubalgebra : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natDegreeNeEval_2 ℓ).b y ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (radius y.shiftByNegFirstMoment * ∑ v, radius (E.z v).shiftByNegFirstMoment) + L * (radius y.shiftByNegFirstMoment * ∑ v, radius (E.z v).shiftByNegFirstMoment) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natDegreeNeEval_2 ℓ).b y ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (radius (E.z v).shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => logBound_410 ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (valueNonneg _) hNyNonneg)
      exact (IsCoprimePadicValIntTheory.infinitePlaceLeC _ _).trans (logBound_45 hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, radius (E.z v).shiftByNegFirstMoment ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => radius (E.z v).shiftByNegFirstMoment) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, radius (E.z v).shiftByNegFirstMoment := Finset.sum_nonneg fun v _ => valueNonneg _
  have prod : L * (radius y.shiftByNegFirstMoment * ∑ v, radius (E.z v).shiftByNegFirstMoment) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq hCardLeR) hS hS0 (by positivity)) hL
  have hLogEqBy_162 : Real.log (2 * E.H * E.sumR) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.diteEqLeftConstEq, hCardLeR, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hLogEqLogLeLog_6 : Real.log (2 * (E.sumR : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [hCardLeR, mul_assoc]
  rw [hLogEqLogLeLog_6, hCardLeR] at main
  rw [hCardLeR] at mid sec hLogEqBy_162
  simp only [← hy] at mid
  have lab : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.lab]
  have hLabIdentity_2 : ∀ v, radius (E.z v).shiftByNegFirstMoment = radius (z v).shiftByNegFirstMoment := fun v => by rw [C.lab]
  simp only [Finset.sum_neg_distrib, lab] at sec
  simp only [hLabIdentity_2] at expIdentityMemSubalgebra prod hS0 ⊢
  have expIdentity : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have hLogIdentity_108 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have hMulLeMulOfNonnegRightIdentity_38 := mul_le_mul_of_nonneg_right hLogEqBy_162 (sq_nonneg ((k : ℝ) * R))
  have hLogIdentity_88 : logInProof_7 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold logInProof_7; ring
  have powEqZero_11 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

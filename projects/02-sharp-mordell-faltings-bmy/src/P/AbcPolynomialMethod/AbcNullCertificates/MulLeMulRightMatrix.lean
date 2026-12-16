import P.AbcPolynomialMethod.AbcNullCertificates.MonicConditionCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PolynomialMapAlgHom

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.MonicCondition.filterInProof
open Arithmetic.E.MonicCondition

open WittVectorDegrees WittVectorDegrees.EmbDomainInjectiveTsumSumTheory in
theorem outPrime_3 : ArithmeticMonicConditionCondition_3 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := actionEqY (A := ProjectiveVarietiesCondition n m) (C := Option (Fin q) × IsCMCondition_2 p n m l c T)
    (k := k) (fun a => a.wt (wittVector_10 p)) (fun cc => subMembership p n m l c T cc.2) hx0 hx1
    (by rw [isCMConditionEqSum]; simpa [eNNRealLeMetric] using hx)
    (fun cc a' => algebraMapLeMul p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => subMembershipBound_2 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * algebraMapLeMul p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨starRingEndEqPadicAlgCl u, valueNeZero_61 hu0, supportedMembership_4 u, ?_, fun b i => polynomialConditionArithmetic (hsome b) i,
    fun b e i0 i => arithmeticActionChart (B' b) e i0 i (insertGtMul (hsome b) i),
    fun b e i0 => polynomialConditionArithmetic_2 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := supIdentityEqD (supportedMembership_4 u) hd
  have hupImpl : ∀ i, a.wt (wittVector_8 p i) ≤ (l + c) * T := fun i => by
    have := polynomialConditionArithmetic hnone i (supIdentity a) (by rwa [arithmeticActionEqEval, depEqQ])
    rwa [finsuppIdentity_24] at this
  rw [finsuppIdentity_24, depEqSum]
  calc ∑ i, a.wt (wittVector_8 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hupImpl i
    _ = n * ((l + c) * T) := by simp

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials in
theorem mulLeMulRightMatrix : ArithmeticMonicConditionCondition_2 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWeightTheory.matrixInProof_227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWeightTheory.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Impl : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSubmodule.2 ⟨fun i => depIffSupport.2 fun a ha => ?_, ?_⟩⟩
  · have hupImpl := hP.up 0 i
    rw [show XNeZeroWeightTheory.matrixInProof_227 (WittVector p K) 0 = 1 from rfl, WittVectorDegrees.arithmeticActionEqEval, WittVectorDegrees.depEqQ] at hupImpl
    have hinj : Function.Injective fun v : elimInr (depInProof 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupImpl _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWeightTheory.finsuppIdentity_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsionPoints_2
    refine submoduleIffSig.2 fun I a ha => ?_
    have h := XNeZeroWeightTheory.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Impl (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWeightTheory.sumIdentity_14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end Arithmetic.E.MonicCondition.filterInProof

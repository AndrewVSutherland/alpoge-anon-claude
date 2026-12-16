module

public import P.LocalDegreesAtPrimes.PadicLogBounds.MDvdD
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.ModelCondition
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

theorem primesLeMvPolynomial (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicValIntLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) y z ≤
        A.mvPolynomialInProof_4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := IsCoprimePadicValIntTheory.primesLePadicValInt (u := fun v => E.u v p)
    (fun v => IsCoprimePadicValIntTheory.valueNeZero_23 E hp v) (mul_nonneg (by norm_num) (logNonneg_18 E.H))
    (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := IsCoprimePadicValIntTheory.valueNeZero_23 E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := IsCoprimePadicValIntTheory.logIdentity_5 hs
    rw [Finset.sum_union hPQ] at this
    unfold padicValIntLog
    linarith
  · rw [ArithmeticGaussianGeometry.mvPolynomialEqSum_2 hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.logPadicValInt ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := IsCoprimePadicValIntTheory.padicValIntLog_2 ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.logPadicValInt ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem mulIdentity_636 {R : ℕ} (hR : ∀ v, E.R v = R) : E.sumR = k * R := by
  simp [BinaryForms.Data.sumR, hR]

theorem sumBound_21 (hp : E.subalgebraMvPolynomial (atTopElim p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
      (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * ln v := by
  have hctr := L2Filtration.powIdentity_3 ((FiniteMassSubmoduleSystem.matrixEqRange (M := A.M)).trans A.mass) (E.ringHomBound (atTopElim p))
  have spanUniv_33 := IsCoprimePadicValIntTheory.sumIdentity_3 E hp
  have hCardLeR : (E.sumR : ℝ) = k * R := by exact_mod_cast mulIdentity_636 E hR
  have hSumIdentity_19 : (E.sumR : ℝ) = ∑ v, (E.R v : ℝ) := by simp [BinaryForms.Data.sumR]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).firstMoment ∧ (E.R v : ℝ) - (E.z v).firstMoment ≤ 2 * R := by
    intro v
    have := IsCoprimePadicValIntTheory.rBound_5 (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.sumR : ℝ) + (E.ringHomBound (atTopElim p)).firstMoment ∧ (E.sumR : ℝ) + (E.ringHomBound (atTopElim p)).firstMoment ≤ 2 * E.sumR := by
    have := IsCoprimePadicValIntTheory.rBound_5 (IsCoprimePadicValIntTheory.onePointInfty E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) = E.sumR - (E.ringHomBound (atTopElim p)).firstMoment := by
    rw [Finset.sum_sub_distrib, spanUniv_33, hSumIdentity_19]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) * (t - δ v) =
      t * (E.sumR - (E.ringHomBound (atTopElim p)).firstMoment) - ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have hY0Impl : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).firstMoment) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY hY0Impl (by positivity)
  have e3Impl : (2 * (E.sumR : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [hCardLeR]; ring
  rw [hctr]
  nlinarith

end ZeroFreeHalfPlane.ModelCondition

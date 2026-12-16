module
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.FromColsHS
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RangeEqLog
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MDvdMul
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArakelovDegree
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) (C : ℝ)

def _root_.ArithmeticProofFramework.padicValIntLog (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def PrimesIsCoprimeCondition : Prop :=
  ∀ {k} (E : SupportMonomialDataMatrixDegData A k) (p : ℤ × ℤ) (ν : CharZeroInjectiveCondition A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.subalgebraMvPolynomial (atTopElim p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.degSupp ν (E.sections (2 * E.sumR)) + ht p * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
        (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * ∑ v, (E.R v - (E.z v).firstMoment) * padicValIntLog (𝔓 v) (E.u v p) -
        C * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) - d.suppLog ν (E.ringHomBound (atTopElim p))) ∧
    ∀ v₀, E.existsIsUnitFactorial v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.degSupp ν (E.sections (2 * E.sumR)) + ht p * (radius (E.ringHomBound (atTopElim p)) ^ 2 - E.sumR ^ 2) +
        (E.sumR + (E.ringHomBound (atTopElim p)).firstMoment) * (∑ v, (E.R v - (E.z v).firstMoment) * padicValIntLog (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).firstMoment) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) +
        d.logBound_16 (E.ringHomBound (atTopElim p)) (E.z v₀) E.sumR (E.R v₀) (p.2 / p.1) - d.suppLog ν (E.ringHomBound (atTopElim p))

private theorem logNonneg_20 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem atTopInProof_16 : ∀ᶠ C in atTop, d.PrimesIsCoprimeCondition C := by
  filter_upwards [eventually_ge_atTop 200] with C hC
  intro k E p ν 𝔓 hc hp hd hν
  have hm := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (E.sumR : ℝ)) (logNonneg_20 E.sumR))
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight d E ν hc hp hd hν (fun _ => 0)
      fun j hj => IsCoprimePadicValIntTheory.integralIdentityLeStep d E hc hp hj
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold padicValIntLog
    linarith
  · have h := IsCoprimePadicValIntTheory.infinitePlaceLeLogHeight d E ν hc hp hd hν _
      fun j hj => IsCoprimePadicValIntTheory.integralIdentityLeStep_2 d E hp hv₀ hlt hj
    rw [IsCoprimePadicValIntTheory.rangeEqLog d (IsCoprimePadicValIntTheory.onePointInfty E hp)] at h
    unfold padicValIntLog
    linarith

section CoprimeCardCondition
variable {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ}

private theorem natCastNatAbsCastLeLe (v : Fin k) (i j : Fin 2) : |E.existsIsUnitFactorial v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

private theorem eqZeroOrPosImpRightLe : E.sumR = 0 ∨ (1 : ℝ) ≤ E.sumR ∧ (1 : ℝ) ≤ E.H := by
  rcases Nat.eq_zero_or_pos E.sumR with h | h
  · exact Or.inl h
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := E.R) h.ne'
  refine Or.inr ⟨by exact_mod_cast h, Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun hH => ?_)⟩
  have h0 : ∀ i j, E.existsIsUnitFactorial v i j = 0 := fun i j =>
    abs_nonpos_iff.mp (by have := natCastNatAbsCastLeLe E v i j; omega)
  simpa [Matrix.det_fin_two, h0] using E.one v

private theorem addLeMax_6 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]

private theorem logBound_80 (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  set N := max p.1.natAbs p.2.natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast IsCoprimePadicValIntTheory.oneLeMax_2 hc
  have h1 : |p.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : |p.2| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
  have hb : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * N := by
    exact_mod_cast addLeMax_6 (natCastNatAbsCastLeLe E v 0 0) h1 (natCastNatAbsCastLeLe E v 0 1) h2
  have hu : (1 : ℝ) ≤ |(E.u v p : ℝ)| := by
    exact_mod_cast Int.one_le_abs (IsCoprimePadicValIntTheory.valueNeZero_23 E hp v)
  have hH : (0 : ℝ) < 2 * E.H := by nlinarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * N) := Real.log_le_log (by linarith) hb
    _ = ht p + Real.log (2 * E.H) := by
        rw [Real.log_mul hH.ne' (by positivity), ht, ← hN, add_comm]

private theorem mDvdD (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  set D := E.existsIsUnitFactorial v 0 0 * E.existsIsUnitFactorial w 0 1 - E.existsIsUnitFactorial v 0 1 * E.existsIsUnitFactorial w 0 0
  have hD : D ≠ 0 := fun h0 => E.pairwise_point_ne hvw (by
    rw [E.cast v, E.cast w]
    simp only [intMatrixCast, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0)
  refine ⟨D, hD, ?_, fun m hvImpl hw => IsCoprimePadicValIntTheory.mDvdMul hc hvImpl hw⟩
  have hb : |D| ≤ 2 * (E.H : ℤ) * E.H := by
    have := addLeMax_6 (natCastNatAbsCastLeLe E v 0 0) (natCastNatAbsCastLeLe E w 0 1)
      (by rw [abs_neg]; exact natCastNatAbsCastLeLe E v 0 1) (natCastNatAbsCastLeLe E w 0 0)
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have hbrImpl : |(D : ℝ)| ≤ (2 * E.H) ^ 2 := by
    have : |(D : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by exact_mod_cast hb
    nlinarith [sq_nonneg (E.H : ℝ)]
  calc Real.log |(D : ℝ)| ≤ Real.log ((2 * E.H) ^ 2) :=
        Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD)) hbrImpl
    _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num

end CoprimeCardCondition

variable {d C} in
private theorem LogCondition_6.logLeMul_6 (h : d.LogCondition_6 C) {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) (ν : CharZeroInjectiveCondition A) :
    -∑ v, d.suppLog ν (E.z v) - 4 * C * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log (2 * E.sumR)) ≤
      d.degSupp ν (E.sections (2 * E.sumR)) := by
  refine le_trans (le_of_eq ?_) (h E ν (2 * E.sumR) le_rfl)
  rw [Finset.sum_neg_distrib]; push_cast
  rcases eqZeroOrPosImpRightLe E with h0 | ⟨hR, hH⟩
  · simp [h0]
  · rw [Real.log_mul (x := 2 * (E.H : ℝ)) (y := 2 * (E.sumR : ℝ)) (by positivity) (by positivity)]
    ring

theorem atTopInProof_9 : ∀ᶠ C in atTop, d.IsCoprimeLogCondition C := by
  obtain ⟨C₁, hC₁, hg⟩ := ((eventually_ge_atTop 0).and d.atTopLogCondition).exists
  obtain ⟨C₂, hC₂, hpe⟩ := ((eventually_ge_atTop 0).and d.atTopInProof_16).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC
  intro k E p hc hp
  have h₁ := hg.logLeMul_6 E (CharZeroInjectiveCondition.triv A)
  have h₂ := (hpe E p (CharZeroInjectiveCondition.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) fun _ => Finset.disjoint_empty_left _).1
  simp only [padicValIntLog, Finset.sum_empty, mul_zero, Finset.sum_const_zero, d.trivIdentity,
    d.trivEqDeg] at h₁ h₂
  have hn : 0 ≤ ht p * radius (E.ringHomBound (atTopElim p)) ^ 2 :=
    mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  have hL : 4 * C₁ * (E.sumR ^ 2 * Real.log (2 * E.H) + E.sumR ^ 2 * Real.log (2 * E.sumR)) +
      C₂ * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤ C * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by
    rcases eqZeroOrPosImpRightLe E with h0 | ⟨hR, hH⟩
    · simp [h0]
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.H : ℝ) ≤ 2 * E.H * E.sumR)
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.sumR : ℝ) ≤ 2 * E.H * E.sumR)
    have := logNonneg_20 E.sumR
    calc _ ≤ 4 * C₁ * (E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) +
            E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) +
          C₂ * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by gcongr
      _ = (8 * C₁ + C₂) * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := by ring
      _ ≤ _ := by gcongr; exact Real.log_nonneg (by nlinarith)
  nlinarith

private theorem primesLePadicValInt {k : ℕ} (E : SupportMonomialDataMatrixDegData A k) {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.subalgebraMvPolynomial (atTopElim p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ padicValIntLog (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) y z ≤
        A.mvPolynomialInProof_4 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) := by
  have hu := IsCoprimePadicValIntTheory.valueNeZero_23 E hp
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    IsCoprimePadicValIntTheory.primesLePadicValInt hu (mul_nonneg zero_le_two (logNonneg_20 E.H)) (mDvdD E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hdivImpl, hQ⟩ := h v
  have hs (ℓ : Nat.Primes) (hℓ : ((ℓ : ℕ) : ℤ) ∣ E.u v p) : ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    Finset.mem_union.2 ((hdivImpl ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (hdivImpl ℓ).2 (Or.inl hℓ), ?_, fun y z => ?_⟩
  · have := IsCoprimePadicValIntTheory.logIdentity_5 hs
    rw [Finset.sum_union hPQ] at this
    unfold padicValIntLog
    linarith
  · rw [ArithmeticGaussianGeometry.mvPolynomialEqSum_2 (hu v) y z _ hs, Finset.sum_union hPQ]
    have : ∑ ℓ ∈ 𝔔 v, -A.logPadicValInt ℓ (E.u v p) y z ≤
        ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ * (radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment) :=
      Finset.sum_le_sum fun ℓ _ => (neg_le_abs _).trans (IsCoprimePadicValIntTheory.padicValIntLog_2 ℓ _ y z)
    rw [← Finset.sum_mul, Finset.sum_neg_distrib] at this
    nlinarith [mul_le_mul_of_nonneg_right hQ
      (mul_nonneg dist_nonneg dist_nonneg : 0 ≤ radius z.shiftByNegFirstMoment * radius y.shiftByNegFirstMoment)]

private theorem sumBound_21 {k R : ℕ} (t : ℝ) (mv : Fin k → ℝ) (algebraMapInProof_147 : ∀ v, |mv v| ≤ R) (m : ℝ) (hm : m = ∑ v, mv v)
    (hm' : |m| ≤ (k : ℝ) * R) (ln δ : Fin k → ℝ) (hδ : ∀ v, 0 ≤ δ v) (hln : ∀ v, t - δ v ≤ ln v) :
    t * (((k : ℝ) * R) ^ 2 - m ^ 2) - 4 * k * R ^ 2 * ∑ v, δ v ≤
      ((k : ℝ) * R + m) * ∑ v, ((R : ℝ) - mv v) * ln v := by
  have hsum : t * ((k : ℝ) * R - m) - 2 * R * ∑ v, δ v ≤
      ∑ v, ((R : ℝ) - mv v) * ln v := by
    calc _ = ∑ v, (((R : ℝ) - mv v) * t - 2 * R * δ v) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hm]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
          obtain ⟨h1, h2⟩ := abs_le.1 (algebraMapInProof_147 v)
          nlinarith [mul_le_mul_of_nonneg_left (hln v) (by linarith : (0 : ℝ) ≤ R - mv v),
            mul_le_mul_of_nonneg_right (by linarith : (R : ℝ) - mv v ≤ 2 * R) (hδ v)]
  obtain ⟨h1, h2⟩ := abs_le.1 hm'
  have hTotalDegreeLeS : 0 ≤ 2 * (R : ℝ) * ∑ v, δ v :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hδ v)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ k * R + m),
    mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) * R + m ≤ 2 * (k * R)) hTotalDegreeLeS]

private theorem logBound_110 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * (((k : ℝ) * R) ^ 2 * Real.log (2 * H) + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
        C₂ * ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) + 10 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) ≤
      logInProof_7 C k R H ∧ Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤ logInProof_7 C k R H := by
  have hL := logNonneg_20 H
  have hM : 0 ≤ Real.log (2 * ((k : ℝ) * R)) := by exact_mod_cast logNonneg_20 (k * R)
  have hk : (k : ℝ) ≤ k ^ 3 ∧ (k : ℝ) ^ 2 ≤ k ^ 3 := by
    norm_cast
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    exact ⟨Nat.le_self_pow (by norm_num) k, Nat.pow_le_pow_right hk (by norm_num)⟩
  have b : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := mul_nonneg (by positivity) hL
  have c : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := mul_nonneg (sq_nonneg _) hM
  have a : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 (sq_nonneg _)) hL
  have a' : Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤
      (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    nlinarith [mul_le_mul_of_nonneg_right hk.1 (mul_nonneg (sq_nonneg (R : ℝ)) hL)]
  unfold logInProof_7
  rw [show (2 : ℝ) * k * R = 2 * (k * R) by ring]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hC b, mul_le_mul_of_nonneg_right hC c,
    mul_le_mul_of_nonneg_left a h₁, mul_nonneg h₂ b]

theorem atTopInProof_14 : ∀ᶠ C in atTop, d.IsCoprimeSuppCondition C := by
  obtain ⟨C₁, hG, hC₁⟩ := (d.atTopLogCondition.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, hpreimageSub, hC₂⟩ := (d.atTopInProof_16.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC
  intro k E R p ν hR hc hp hν
  have hCardLeR : E.sumR = k * R := by simp [BinaryForms.Data.sumR, hR]
  have hF := IsCoprimePadicValIntTheory.onePointInfty E hp
  rw [hCardLeR] at hF
  have hznImpl (v) : radius (E.z v).shiftByNegFirstMoment ≤ R := by simpa [hR v] using IsCoprimePadicValIntTheory.rBound_2 (E.int v)
  have hzmImpl (v) : |(E.z v).firstMoment| ≤ R := by simpa [hR v] using IsCoprimePadicValIntTheory.rBound_5 (E.int v)
  have hFn : radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ≤ (k : ℝ) * R := by exact_mod_cast IsCoprimePadicValIntTheory.rBound_2 hF
  have monicInProof_34 : |(E.ringHomBound (atTopElim p)).firstMoment| ≤ (k : ℝ) * R := by exact_mod_cast IsCoprimePadicValIntTheory.rBound_5 hF
  have hL := logNonneg_20 E.H
  have iooCarrier_4 (v) : radius (E.z v).shiftByNegFirstMoment * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment ≤ R * (k * R) :=
    mul_le_mul (hznImpl v) hFn dist_nonneg (by positivity)
  have hctr := L2Filtration.powIdentity_3 (by exact A.mass) (E.ringHomBound (atTopElim p))
  obtain ⟨𝔓, hd, hsh⟩ := primesLePadicValInt E hc hp
  have hDisjointIdentity_7 (v) : Disjoint (𝔓 v) ν.supp :=
    Finset.disjoint_left.2 fun {ℓ} hℓ hs => hν ℓ hs v ((hsh v).1 ℓ hℓ)
  have hg : ∑ v, ∑ ℓ ∈ 𝔓 v, A.logPadicValInt ℓ (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) ≤
      ∑ v, A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) +
        2 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * E.H) := by
    calc _ ≤ ∑ v, (A.mvPolynomialInProof_4 (E.u v p) (E.ringHomBound (atTopElim p)) (E.z v) +
            k * (2 * Real.log (2 * E.H)) * (R * (k * R))) :=
          Finset.sum_le_sum fun v _ => ((hsh v).2.2 _ _).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (iooCarrier_4 v)
              (mul_nonneg k.cast_nonneg (mul_nonneg zero_le_two hL))))
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  obtain ⟨hHpreimageSub, matrixGtSub⟩ := hpreimageSub E p ν 𝔓 hc hp hd hDisjointIdentity_7
  have hCoeffInProof_16 := hG.logLeMul_6 E ν
  have hAlgebraMapBound_9 := logBound_110 hC₁ hC₂ hC k R E.H
  rw [hCardLeR] at hHpreimageSub matrixGtSub hCoeffInProof_16
  push_cast at hHpreimageSub matrixGtSub hCoeffInProof_16
  simp only [hR] at hHpreimageSub matrixGtSub
  have spanUniv_33 := IsCoprimePadicValIntTheory.sumIdentity_3 E hp
  have hValueNonneg (v) : 0 ≤ max (ht p - Real.log |(E.u v p : ℝ)|) 0 := le_max_right _ _
  refine ⟨?_, fun v => ?_, fun v₀ hg1 hlt => ?_⟩
  · have hmid := sumBound_21 (ht p) _ hzmImpl _ spanUniv_33 monicInProof_34 (fun v => padicValIntLog (𝔓 v) (E.u v p))
      (fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (hsh v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith
    rw [Finset.sum_add_distrib] at hmid
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmid
    linear_combination hHpreimageSub + hmid + hCoeffInProof_16 + hg + hAlgebraMapBound_9.1 + ht p * hctr
  · have h0 : 0 ≤ radius (E.z v).shiftByNegFirstMoment * radius (E.ringHomBound (atTopElim p)).shiftByNegFirstMoment := mul_nonneg dist_nonneg dist_nonneg
    linear_combination (le_abs_self _).trans
        (ArithmeticGaussianGeometry.mvPolynomialLog (IsCoprimePadicValIntTheory.valueNeZero_23 E hp v) (E.ringHomBound (atTopElim p)) (E.z v)) +
      mul_le_mul_of_nonneg_right (logBound_80 E hc hp v) h0 +
      mul_le_mul_of_nonneg_left (iooCarrier_4 v) hL + hAlgebraMapBound_9.2
  · have hu0 : E.u v₀ p = p.1 := by simp [SupportMonomialDataMatrixDegData.u, hg1]
    have hp1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hu0 ▸ IsCoprimePadicValIntTheory.valueNeZero_23 E hp v₀
    have hp2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by rintro h0; simp [h0] at hlt : p.2 ≠ 0)
    have hq : Real.log |(p.2 : ℝ) / p.1| = ht p - Real.log |(p.1 : ℝ)| := by
      rw [IsCoprimePadicValIntTheory.logIdentity_15 hlt, abs_div, Real.log_div (abs_ne_zero.2 hp2) (abs_ne_zero.2 hp1)]
    have hmid := sumBound_21 (ht p) _ hzmImpl _ spanUniv_33 monicInProof_34
      (fun v => padicValIntLog (𝔓 v) (E.u v p) + if v = v₀ then Real.log |(p.2 : ℝ) / p.1| else 0)
      (fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (hsh v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        rcases eq_or_ne v v₀ with rfl | hvImpl
        · simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte] at *
          linarith
        · simp only [hvImpl, ne_eq, not_false_eq_true, ↓reduceIte]
          linarith
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter] at hmid
    linear_combination matrixGtSub v₀ hg1 hlt + hmid + hCoeffInProof_16 + hg + hAlgebraMapBound_9.1 + ht p * hctr

end ArakelovDegree
end ArithmeticProofFramework

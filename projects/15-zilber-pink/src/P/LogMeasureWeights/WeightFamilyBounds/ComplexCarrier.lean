module
public import P.PrimeDigitModels.FibRadiusFormulas.NotInPrime
public import P.LogMeasureWeights.ConePointAverages.CardGam
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.MeasureEqLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ComplexCarrier
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def complexCarrier_2 (A : ι → ℕ → ℝ → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i, if x i = v then A i m μ else 0

private theorem sumEqZeroNNRealEq {N : Finset (OnePoint (ZMod p))} {ω ω' : OnePoint (ZMod p) → ℝ≥0}
    (h : ∀ v ∈ N, ω v = ω' v) : onePointZMod_7 N ω = onePointZMod_7 N ω' := by
  have hl := subLeSum N ω ω'
  have h0 : ∑ v ∈ N, |(ω v : ℝ) - ω' v| = 0 := Finset.sum_eq_zero fun v hvImpl => by simp [h v hvImpl]
  rw [h0] at hl
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_nonpos_iff.mp hl))

private theorem continuousOnePoint (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => onePointZMod_7 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  calc |(onePointZMod_7 N ω : ℝ) - onePointZMod_7 N ω'| ≤ ∑ v ∈ N, |(ω v : ℝ) - ω' v| := subLeSum N ω ω'
    _ ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = (N.card : ℝ≥0) * dist ω ω' := by simp

private theorem measurableGtCone_2 (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => ZeroFreeHalfPlane.Cone.toNNRealInProof_5 N g m μ := by
  unfold ZeroFreeHalfPlane.Cone.toNNRealInProof_5
  exact measurable_real_toNNReal.mul ((continuousOnePoint N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hg v).div measurable_real_toNNReal))

private theorem measurableGtCone (N : Finset (OnePoint (ZMod p))) (g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (m : ℕ) (hg : ∀ v, Measurable (g v m)) : Measurable fun μ => ZeroFreeHalfPlane.Cone.toNNRealMin N g m μ := by
  unfold ZeroFreeHalfPlane.Cone.toNNRealMin
  refine measurable_real_toNNReal.comp ((Finset.measurable_sum _ fun v _ => ?_).sub
    (measurable_const.mul measurable_id))
  exact (measurable_const.mul ((hg v).coe_nnreal_real.min measurable_id)).sub (hg v).coe_nnreal_real

private theorem pushEqSum_4 (d : ι → ℝ≥0) (c : ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    push (fun i => d i / c) x = fun v => (∑ i, if x i = v then d i else 0) / c := by
  funext v
  simp only [push, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem coneEqEval_2 (d : ι → ℝ≥0) {μ : ℝ} (hμ : 0 < μ) (x : ι → OnePoint (ZMod p)) :
    (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_22 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 -
        (ZeroFreeHalfPlane.Cone.toNNRealMin (onePointZMod_22 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) ^ 2 =
      μ ^ 2 * evalInProof_2 (fun i => d i / μ.toNNReal) x := by
  have hNormBound_3 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
  have h1 : (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_22 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * onePointZMod_7 (onePointZMod_22 x) (push (fun i => d i / μ.toNNReal) x) := by
    simp only [ZeroFreeHalfPlane.Cone.toNNRealInProof_5, pushEqSum_4, NNReal.coe_mul, hNormBound_3]
  have h2 : (ZeroFreeHalfPlane.Cone.toNNRealMin (onePointZMod_22 x) (fun v _ _ => ∑ i, if x i = v then d i else 0) 0 μ : ℝ) =
      μ * max (minInProof_3 (onePointZMod_22 x) (push (fun i => d i / μ.toNNReal) x)) 0 := by
    simp only [ZeroFreeHalfPlane.Cone.toNNRealMin, minInProof_3, pushEqSum_4, NNReal.coe_div, hNormBound_3, Real.coe_toNNReal']
    rw [mul_max_of_nonneg _ _ hμ.le, mul_zero, mul_sub, Finset.mul_sum]
    congr 2
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_sub, ← mul_assoc, mul_comm μ 2, mul_assoc, mul_comm μ (min _ _), min_mul_of_nonneg _ _ hμ.le,
        div_mul_cancel₀ _ hμ.ne', one_mul, mul_div_cancel₀ _ hμ.ne']
    · ring
  rw [h1, h2, evalInProof_2]
  ring

private theorem pushEqSum_2 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) :
    ∑ v ∈ onePointZMod_22 x, push w x v = ∑ i, w i := by
  simp only [push]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp [onePointZMod_22]

private theorem evalLeSum (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : evalInProof_2 w x ≤ (∑ i, (w i : ℝ)) ^ 2 := by
  have hD : (onePointZMod_7 (onePointZMod_22 x) (push w x) : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := sumBound_6 (onePointZMod_22 x) (push w x)
    rw [pushEqSum_2] at h
    exact_mod_cast h
  have h0 : (0 : ℝ) ≤ onePointZMod_7 (onePointZMod_22 x) (push w x) := NNReal.coe_nonneg _
  unfold evalInProof_2
  nlinarith [sq_nonneg (max (minInProof_3 (onePointZMod_22 x) (push w x)) 0)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

theorem injectiveLeCard_2 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (kInProof : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (d : ι → ℝ≥0) {μ t l : ℝ} (hμ : 1 ≤ μ)
    (hμp : μ < p) (hd : ∀ i, (d i : ℝ) ≤ t) (hl : ∑ i, (d i : ℝ) ≤ l) (hlpImpl : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ((ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_22 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2 -
            (ZeroFreeHalfPlane.Cone.toNNRealMin (onePointZMod_22 fun j => cls j (τ j))
              (fun v _ _ => ∑ i, if cls i (τ i) = v then d i else 0) 0 μ : ℝ) ^ 2) else 0) ≤
      t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
  have hμ0 : 0 < μ := by linarith
  have hNormBound_3 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
  set w : ι → ℝ≥0 := fun i => d i / μ.toNNReal with hw
  have hwc : ∀ i, (w i : ℝ) = d i / μ := fun i => by simp [hw, hNormBound_3]
  have hsum : ∑ i, (w i : ℝ) = (∑ i, (d i : ℝ)) / μ := by simp only [hwc, Finset.sum_div]
  have hS0 : 0 ≤ ∑ i, (d i : ℝ) := Finset.sum_nonneg fun i _ => (d i).2
  have ha : ∀ i, (w i : ℝ) ≤ t / μ := fun i => by rw [hwc]; exact div_le_div_of_nonneg_right (hd i) hμ0.le
  have mvPowerSeriesPderiv : ∑ i, (w i : ℝ) ≤ 2 * p := by
    rw [hsum]; exact (div_le_self hS0 hμ).trans (hl.trans hlpImpl)
  have spanUniv_33 := evalLeCard_2 w cls π hπ hρ ha mvPowerSeriesPderiv
  have hk : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) ^ 2 + 2) := by positivity
  calc _ ≤ ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (μ ^ 2 * evalInProof_2 w fun j => cls j (τ j)) := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_
          (Finset.prod_nonneg fun j _ => (π j (τ j)).2)
        rw [coneEqEval_2 d hμ0]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (sq_nonneg _) (evalNonnegInProof w _)
    _ = μ ^ 2 * ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * evalInProof_2 w fun j => cls j (τ j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
    _ ≤ μ ^ 2 * ((t / μ) ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left spanUniv_33 (sq_nonneg _)
    _ = t ^ 2 + (μ / p) ^ 2 * (Fintype.card ι : ℝ) ^ 2 +
          ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (d i : ℝ)) ^ 2 := by
        rw [hsum]; field_simp
    _ ≤ t ^ 2 + 1 * (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 := by
        have hp0 : (0 : ℝ) < p := by linarith
        have h1 : (μ / p) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          exact pow_le_pow_left₀ hμ0.le hμp.le 2
        have h2 : (∑ i, (d i : ℝ)) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hS0 hl 2
        gcongr
    _ = _ := by ring

theorem injectiveLeLog (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ}
    (kInProof : 0 ≤ ρ)
    (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ) (n : ℕ) (A C : ι → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i m, Measurable (A i m)) (hC : ∀ i m, Measurable (C i m)) (hIooIdentity : ∀ μ ∈ windowRange p, 1 ≤ μ ∧ μ < p)
    {t l : ℝ} (hd : ∀ i m, ∀ μ ∈ windowRange p, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ t)
    (hl : ∀ m, ∀ μ ∈ windowRange p, ∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ) ≤ l) (hlpImpl : l ≤ 2 * p) :
    ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ZeroFreeHalfPlane.Cone.rangeToNNReal p n (onePointZMod_22 fun j => cls j (τ j)) (complexCarrier_2 A fun j => cls j (τ j))
            (complexCarrier_2 C fun j => cls j (τ j)) else 0) ≤
      (1 / 2) * n * Real.log p * (t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2) := by
  have hMeasurableSetIdentity_5 : MeasurableSet (windowRange p) := (show MeasurableSet (windowRange p) from measurableSet_Ioo)
  have hfin : IsFiniteMeasure (logMeasure p) := isFiniteMeasureMeasure
  set K := t ^ 2 + (Fintype.card ι : ℝ) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * l ^ 2 with hK
  set F : ℕ → (ι → OnePoint (ZMod p)) → ℝ → ℝ := fun m x μ =>
    (ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_22 x) (complexCarrier_2 A x - complexCarrier_2 C x) m μ : ℝ) ^ 2 -
      (ZeroFreeHalfPlane.Cone.toNNRealMin (onePointZMod_22 x) (complexCarrier_2 A x - complexCarrier_2 C x) m μ : ℝ) ^ 2 with hArgIdentity
  have hMulLeJ : ∀ x, ZeroFreeHalfPlane.Cone.rangeToNNReal p n (onePointZMod_22 x) (complexCarrier_2 A x) (complexCarrier_2 C x) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in windowRange p, F m x μ ∂logMeasure p := fun x => rfl
  have hsub : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ, ∀ v ∈ onePointZMod_22 x,
      (complexCarrier_2 A x - complexCarrier_2 C x) v m μ = ∑ i, if x i = v then (A i m μ - C i m μ) else 0 := by
    intro x hx m μ v hvImpl
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hvImpl
    have honeImpl : ∀ f : ι → ℝ≥0, (∑ i, if x i = x i0 then f i else 0) = f i0 := fun f => by
      rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hx.ne hb]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    simp only [Pi.sub_apply, complexCarrier_2]
    rw [honeImpl (fun i => A i m μ), honeImpl (fun i => C i m μ), honeImpl (fun i => A i m μ - C i m μ)]
  have hgs : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_22 x) (complexCarrier_2 A x - complexCarrier_2 C x) m μ =
        ZeroFreeHalfPlane.Cone.toNNRealInProof_5 (onePointZMod_22 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold ZeroFreeHalfPlane.Cone.toNNRealInProof_5
    congr 1
    exact sumEqZeroNNRealEq fun v hvImpl => by simp only [hsub x hx m μ v hvImpl]
  have hgi : ∀ x : ι → OnePoint (ZMod p), Function.Injective x → ∀ m μ,
      ZeroFreeHalfPlane.Cone.toNNRealMin (onePointZMod_22 x) (complexCarrier_2 A x - complexCarrier_2 C x) m μ =
        ZeroFreeHalfPlane.Cone.toNNRealMin (onePointZMod_22 x) (fun v _ _ => ∑ i, if x i = v then (A i m μ - C i m μ) else 0) 0 μ := by
    intro x hx m μ
    unfold ZeroFreeHalfPlane.Cone.toNNRealMin
    congr 2
    exact Finset.sum_congr rfl fun v hvImpl => by rw [hsub x hx m μ v hvImpl]
  have hOnePointEqBy_4 : ∀ (x : ι → OnePoint (ZMod p)) (m : ℕ) (v : OnePoint (ZMod p)), Measurable ((complexCarrier_2 A x - complexCarrier_2 C x) v m) := by
    intro x m v
    have hP : ∀ B : ι → ℕ → ℝ → ℝ≥0, (∀ i m, Measurable (B i m)) → Measurable (complexCarrier_2 B x v m) := by
      intro B hB
      unfold complexCarrier_2
      exact Finset.measurable_sum _ fun i _ => by by_cases h : x i = v <;> simp [h, hB i m]
    exact (hP A hA).sub (hP C hC)
  have hIntegrableEqBy_5 : ∀ (m : ℕ) (x : ι → OnePoint (ZMod p)), Function.Injective x → Integrable (F m x) ((logMeasure p).restrict (windowRange p)) := by
    intro m x hx
    refine (integrable_const (l ^ 2)).mono' ?_ ?_
    · exact (((measurableGtCone_2 _ _ m (hOnePointEqBy_4 x m)).coe_nnreal_real.pow_const 2).sub
        ((measurableGtCone _ _ m (hOnePointEqBy_4 x m)).coe_nnreal_real.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hMeasurableSetIdentity_5] with μ hμ
      have hμ0 : 0 < μ := by linarith [(hIooIdentity μ hμ).1]
      have hNormBound_3 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ0.le
      simp only [hArgIdentity]
      rw [hgs x hx m μ, hgi x hx m μ, coneEqEval_2 (fun i => A i m μ - C i m μ) hμ0 x, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (evalNonnegInProof _ _))]
      calc
        _ ≤ μ ^ 2 * (∑ i, (((A i m μ - C i m μ) / μ.toNNReal : ℝ≥0) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (evalLeSum _ x) (sq_nonneg _)
        _ = (∑ i, ((A i m μ - C i m μ : ℝ≥0) : ℝ)) ^ 2 := by
          simp only [NNReal.coe_div, hNormBound_3, ← Finset.sum_div]
          field_simp
        _ ≤ l ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _) (hl m μ hμ) 2
  have hInt : ∀ m (τ : ∀ j, T j), Integrable (fun μ => (∏ j, (π j (τ j) : ℝ)) *
      (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0))
      ((logMeasure p).restrict (windowRange p)) := by
    intro m τ
    by_cases hinj : Function.Injective (fun j => cls j (τ j))
    · simp only [hinj, if_true]
      exact (hIntegrableEqBy_5 m _ hinj).const_mul _
    · simp only [hinj, if_false, mul_zero]
      exact integrable_zero _ _ _
  have step1Impl : ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then
          ZeroFreeHalfPlane.Cone.rangeToNNReal p n (onePointZMod_22 fun j => cls j (τ j)) (complexCarrier_2 A fun j => cls j (τ j))
            (complexCarrier_2 C fun j => cls j (τ j)) else 0) =
      (1 / 2) * ∑ m ∈ Finset.range n, ∫ μ in windowRange p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logMeasure p := by
    have e1 : ∀ m ∈ Finset.range n, (∫ μ in windowRange p, (∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) *
        (if Function.Injective (fun j => cls j (τ j)) then F m (fun j => cls j (τ j)) μ else 0)) ∂logMeasure p) =
        ∑ τ : ∀ j, T j, (∏ j, (π j (τ j) : ℝ)) * (if Function.Injective (fun j => cls j (τ j)) then
          (∫ μ in windowRange p, F m (fun j => cls j (τ j)) μ ∂logMeasure p) else 0) := by
      intro m _
      rw [integral_finset_sum _ fun τ _ => hInt m τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hMulLeJ]
    split_ifs
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    · simp
  have hK0 : 0 ≤ K := by positivity
  have hENNRealGt : (logMeasure p).real (windowRange p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq measureEqLog
  rw [step1Impl]
  calc
    _ ≤ (1 / 2) * ∑ m ∈ Finset.range n, (∫ _ in windowRange p, K ∂logMeasure p) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by norm_num)
      refine integral_mono_ae (integrable_finset_sum _ fun τ _ => hInt m τ) (integrable_const K) ?_
      filter_upwards [ae_restrict_mem hMeasurableSetIdentity_5] with μ hμ
      obtain ⟨h1, h2⟩ := hIooIdentity μ hμ
      refine le_of_eq_of_le ?_ (injectiveLeCard_2 cls π hπ kInProof hρ (fun i => A i m μ - C i m μ) h1 h2
        (fun i => hd i m μ hμ) (hl m μ hμ) hlpImpl)
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hinj
      · simp only [hArgIdentity]
        rw [hgs _ hinj, hgi _ hinj]
      · rfl
    _ = (1 / 2) * n * ((logMeasure p).real (windowRange p) * K) := by
      simp only [setIntegral_const, smul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ (1 / 2) * n * (Real.log p * K) := by gcongr
    _ = _ := by ring

end ZeroFreeHalfPlane.ComplexCarrier

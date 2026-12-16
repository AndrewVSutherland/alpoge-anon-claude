import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace analyticAtInProof_41

open Hyperbolic (Space detIdentity)
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

theorem detIdentityIdentity_12 {n : ℕ} (z : Space (n + 1)) :
    detIdentity z = ‖z 0‖ ^ 2 + detIdentity (Fin.tail z : Space n) := by
  simp [detIdentity, Fin.sum_univ_succ, Fin.tail]

theorem continuousInProof_58 {n : ℕ} (a : Space (n + 1)) : Continuous (normLeN a) := by
  unfold normLeN; fun_prop

theorem analyticAtInProof_46 {n : ℕ} (a z : Space (n + 1)) : AnalyticAt ℂ (normLeN a) z := by
  have hp : ∀ i : Fin (n + 1), AnalyticAt ℂ (fun w : Space (n + 1) => w i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hs : AnalyticAt ℂ (fun w : Space (n + 1) => ∑ i : Fin n, a i.succ * w i.succ) z := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) (Finset.univ : Finset (Fin n))
      (f := fun i (w : Space (n + 1)) => a i.succ * w i.succ)
      (fun i _ => analyticAt_const.mul (hp i.succ))
    convert this using 1
    ext w; simp
  exact (hp 0).sub (analyticAt_const.add hs)

theorem normLeDetIdentity_18 {n : ℕ} (a z : Space (n + 1)) :
    ‖normLeN a z‖ ^ 2 ≤ (1 + detIdentity a) * (1 + detIdentity z) := by
  rw [detIdentityIdentity_12 a, detIdentityIdentity_12 z]
  set p := ‖a 0‖
  set q := ‖z 0‖
  set S := ∑ i : Fin n, ‖a i.succ‖ * ‖z i.succ‖
  set A := detIdentity (Fin.tail a : Space n)
  set Z := detIdentity (Fin.tail z : Space n)
  have hA : A = ∑ i : Fin n, ‖a i.succ‖ ^ 2 := rfl
  have hZImpl : Z = ∑ i : Fin n, ‖z i.succ‖ ^ 2 := rfl
  have hT : ‖normLeN a z‖ ≤ q + p + S := by
    unfold normLeN
    calc ‖z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)‖
        ≤ ‖z 0‖ + ‖a 0 + ∑ i : Fin n, a i.succ * z i.succ‖ := norm_sub_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ‖∑ i : Fin n, a i.succ * z i.succ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ * z i.succ‖) := by
          gcongr; exact norm_sum_le _ _
      _ = q + p + S := by simp [S]; ring
  have hCS : S ^ 2 ≤ A * Z := by
    rw [hA, hZImpl]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hA0Impl : 0 ≤ A := by rw [hA]; positivity
  have hZ0 : 0 ≤ Z := by rw [hZImpl]; positivity
  have hS0 : 0 ≤ S := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0Impl : 0 ≤ q := norm_nonneg _
  set sAImpl := Real.sqrt A
  set sZ := Real.sqrt Z
  have hsA : sAImpl ^ 2 = A := Real.sq_sqrt hA0Impl
  have hsZ : sZ ^ 2 = Z := Real.sq_sqrt hZ0
  have hSqrtNonnegIdentity_6 : 0 ≤ sAImpl := Real.sqrt_nonneg _
  have hSqrtNonnegIdentity_10 : 0 ≤ sZ := Real.sqrt_nonneg _
  have hS : S ≤ sAImpl * sZ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, hsA, hsZ]; exact hCS
  have h1 : ‖normLeN a z‖ ^ 2 ≤ (q + p + sAImpl * sZ) ^ 2 := by
    have := norm_nonneg (normLeN a z)
    gcongr
    linarith
  rw [← hsA, ← hsZ]
  nlinarith [sq_nonneg (1 - p * q), sq_nonneg (sZ - sAImpl * q), sq_nonneg (p * sZ - sAImpl)]

theorem supIdentityIff_3 {n : ℕ} (a z : Space (n + 1)) : normLeN a z = 0 ↔ supIdentity a (Fin.tail z) = z := by
  unfold normLeN supIdentity
  constructor
  · intro h
    rw [sub_eq_zero] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, Fin.tail]
    · simp [Fin.tail]
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    rw [← h0]
    simp [Fin.tail]

theorem differentiableSupIdentity {n : ℕ} (a : Space (n + 1)) : Differentiable ℂ (supIdentity a) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [supIdentity, Fin.cons_zero]; fun_prop
  · simp only [supIdentity, Fin.cons_succ]; fun_prop

theorem volumeLeENNReal_8 (c : ℂ) (ε : ℝ) :
    volume (ball c ε) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rcases le_or_gt ε 0 with h | h
  · rw [ball_eq_empty.2 h, measure_empty]; exact zero_le
  · apply le_of_eq
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem tailLeENNReal {n : ℕ} (a : Space (n + 1)) (G : Space n → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ z in {z | ‖normLeN a z‖ < ε}, G (Fin.tail z) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η := by
  set c : Space n → ℂ := fun η => a 0 + ∑ i : Fin n, a i.succ * η i with hc
  have hmeas : MeasurableSet {z : Space (n + 1) | ‖normLeN a z‖ < ε} :=
    (isOpen_lt (continuousInProof_58 a).norm continuous_const).measurableSet
  rw [← lintegral_indicator hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
  let f : ℂ × Space n → ℝ≥0∞ := fun p => (ball (c p.2) ε).indicator (fun _ => G p.2) p.1
  have hf : (fun z => {z | ‖normLeN a z‖ < ε}.indicator (fun z => G (Fin.tail z)) z) =
      fun z => f (e z) := by
    funext z
    have he : e z = (z 0, Fin.tail z) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [he]
    simp only [f, Set.indicator, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, normLeN, hc, Fin.tail]
    split_ifs <;> rfl
  rw [hf, hmp.lintegral_comp_emb e.measurableEmbedding f, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have hinImpl : ∀ η : Space n,
      ∫⁻ w : ℂ, f (η, w).swap ≤ G η * ENNReal.ofReal (Real.pi * ε ^ 2) := by
    intro η
    simp only [f, Prod.swap]
    rw [lintegral_indicator_const measurableSet_ball]
    gcongr
    exact volumeLeENNReal_8 _ _
  refine (lintegral_mono hinImpl).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end analyticAtInProof_41

theorem analyticAtInProof_41 : IntegralIdentityLogCondition_2 := by
  intro n a
  exact ⟨fun z => ⟨analyticAtInProof_41.analyticAtInProof_46 a z, analyticAtInProof_41.normLeDetIdentity_18 a z,
    analyticAtInProof_41.supIdentityIff_3 a z, analyticAtInProof_41.detIdentityIdentity_12 z⟩, analyticAtInProof_41.differentiableSupIdentity a,
    fun G ε => analyticAtInProof_41.tailLeENNReal a G ε⟩

end Arithmetic.MilnorWood.L2Extension

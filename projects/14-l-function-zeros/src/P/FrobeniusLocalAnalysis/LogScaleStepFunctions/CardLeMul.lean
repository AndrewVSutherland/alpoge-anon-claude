module

public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.LoBlock
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.ExpIdentity
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IicEqExp
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinLSeries.IntervalIntegralFloorMonoTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

namespace MonoFunMeasurableFloorTheory

theorem measurableGtStep {η' : ℝ} {f : ℝ → ℝ} (hst : LiftIndicatorBaseCondition η' f) : Measurable f := by
  have h : f = fun u => (fun k : ℤ => f (η' * k)) ⌊u / η'⌋ := funext hst
  have hm : Measurable fun u : ℝ => ⌊u / η'⌋ := Int.measurable_floor.comp (measurable_id.div_const η')
  have h2 := (measurable_of_countable (fun k : ℤ => f (η' * k))).comp hm
  rw [h]
  exact h2

theorem intervalIntegrableGtVolume_2 {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) MeasureTheory.volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  funext u
  simp [Finset.sum_apply]

theorem intervalIntegrableVolume_7 {g h : ℝ → ℝ} (hg : Measurable g) (hh : Continuous h) (hb : ∀ u, |g u| ≤ h u) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  IntervalIntegrable.mono_fun' (hh.intervalIntegrable a b) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hb u)

theorem sumIdentity_853 {α δ ε : Type*} (X : Finset α) (T : Finset δ) (K : δ → Finset ε) (f : α → δ → ε → ℝ) :
    ∑ x ∈ X, ∑ τ ∈ T, ∑ t ∈ K τ, f x τ t = ∑ τ ∈ T, ∑ t ∈ K τ, ∑ x ∈ X, f x τ t := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

theorem sumIdentity_603 {α β γ δ ε : Type*} (A : Finset α) (B : α → Finset β) (C : Finset γ) (T : Finset δ)
    (K : δ → Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, ∑ τ ∈ T, ∑ t ∈ K τ, f a b c τ t =
      ∑ τ ∈ T, ∑ t ∈ K τ, ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B a, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => sumIdentity_853 C T K _
    _ = ∑ a ∈ A, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => sumIdentity_853 (B a) T K _
    _ = _ := sumIdentity_853 A T K _

end MonoFunMeasurableFloorTheory

theorem cardLeMul_11 (sh : G → ℕ → ℝ) (hsh : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |iicPrime sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (hAlgebraMapEqLL : l < L) (hZImpl : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (intervalIntegrableInProof : ∀ τ, LiftIndicatorBaseCondition η' (F τ))
    (hJImpl : ∀ τ, valuationConditionEffectiveForm η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (hSumMemRange : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (intervalIntegrableInProof_2 : ∀ τ, LiftIndicatorBaseCondition η' (P τ)) :
    rexpInProof l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      iicPrime_2 sh K₀ Z (2 * L) F P := by
  classical
  choose K Δ hKc hK hdec using fun τ =>
    IntegralEqSubOfHasDerivAtOfLeTheory.cardEqSum_7 hη hl (hF0 τ) (hFn τ) (hFs τ) (intervalIntegrableInProof τ) (hJImpl τ)
  have hd0Impl : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hL0Impl : 0 < L := by linarith
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC0Impl : 0 ≤ |C| := abs_nonneg C
  have hRangeEqSumNonneg : ∀ τ, ∑ t ∈ K τ, Δ τ t = 0 := by
    intro τ
    have h := (hdec τ l).symm
    rw [hFs τ l (Or.inr le_rfl)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t ht => (if_pos (hK τ t ht).2.1).symm
  have hENNRealGt : rexpInProof l F = ∑ τ, ∑ t ∈ K τ, Δ τ t * Real.exp (-t) := by
    unfold rexpInProof
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← IntegralEqSubOfHasDerivAtOfLeTheory.expIdentity_93 hl (fun t ht => ⟨(hK τ t ht).1, (hK τ t ht).2.1⟩) (hRangeEqSumNonneg τ)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hdec τ x]
  have hRexpEqBy_3 : 0 ≤ rexpInProof l F := by
    unfold rexpInProof
    exact Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hl fun u _ => mul_nonneg (hF0 τ u) (Real.exp_pos _).le
  have monicInProof_34 : ∀ τ, Measurable (F τ) := fun τ => MonoFunMeasurableFloorTheory.measurableGtStep (intervalIntegrableInProof τ)
  have hSubringGtMvPolynomial : ∀ τ, Measurable (P τ) := fun τ => MonoFunMeasurableFloorTheory.measurableGtStep (intervalIntegrableInProof_2 τ)
  have hDiscrIdentity_3 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have hAbsLeIdentity_11 : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], hSumMemRange τ u⟩
  have hg : ∀ (s : ℝ) (τ σ : G),
      IntervalIntegrable (fun u => F τ (u - s) * P σ u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) := by
    intro s τ σ
    have h1 := monicInProof_34 τ
    have h2 := hSubringGtMvPolynomial σ
    refine MonoFunMeasurableFloorTheory.intervalIntegrableVolume_7 (h := fun u => (n : ℝ) * n * Real.exp (-u)) (by fun_prop) (by fun_prop) ?_ _ _
    intro u
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hDiscrIdentity_3 τ _) (hAbsLeIdentity_11 σ u) (abs_nonneg _) hn0Impl) (Real.exp_pos _).le
  have hPi : ∀ τ, IntervalIntegrable (P τ) MeasureTheory.volume 0 (2 * L) := fun τ =>
    MonoFunMeasurableFloorTheory.intervalIntegrableVolume_7 (h := fun _ => (n : ℝ)) (hSubringGtMvPolynomial τ) continuous_const (hAbsLeIdentity_11 τ) _ _
  have hValuationEqBy_17 : ∀ τ (a b : ℝ), IntervalIntegrable (P τ) MeasureTheory.volume a b := fun τ a b =>
    MonoFunMeasurableFloorTheory.intervalIntegrableVolume_7 (h := fun _ => (n : ℝ)) (hSubringGtMvPolynomial τ) continuous_const (hAbsLeIdentity_11 τ) _ _
  have hA : iicPrime_2 sh K₀ Z (2 * L) F P = ∫ u in (0 : ℝ)..2 * L,
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u) := by
    unfold iicPrime_2
    rw [intervalIntegral.integral_finsetSum fun p _ => MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun j _ =>
      (MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun c _ => (MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun c _ => (MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun c _ =>
      (MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun τ _ => hg _ τ _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun τ _ => hg _ τ _]
  have hB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) =
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * iicPrime sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have key : ∀ (x : ℝ) (σ : G), ∑ τ, F τ x * P (σ * τ) u * Real.exp (-u) =
        ∑ τ, ∑ t ∈ K τ, if t ≤ x then Δ τ t * (P (σ * τ) u * Real.exp (-u)) else 0 := by
      intro x σ
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hdec τ x, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have hSLeUniv : ∀ τ, ∀ t ∈ K τ,
        (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
          Real.log p * ∑ c : G, sh c p *
            (if t ≤ u - j * Real.log p then Δ τ t * (P (c ^ j * τ) u * Real.exp (-u)) else 0)) =
          ∑ σ : G, Δ τ t * (P (σ * τ) u * Real.exp (-u)) * iicPrime sh K₀ σ (Real.exp (u - t)) := by
      intro τ t ht
      have hMem_26 : Real.exp (u - t) ≤ Z :=
        (Real.exp_le_exp.2 (by linarith [hu.2, (hK τ t ht).1])).trans hZImpl
      exact LtOfFloorLtFloorMonoTheory.iicEqExp sh K₀ hMem_26 fun σ => Δ τ t * (P (σ * τ) u * Real.exp (-u))
    simp_rw [key]
    rw [← Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (hSLeUniv τ)]
    simp only [Finset.mul_sum]
    exact MonoFunMeasurableFloorTheory.sumIdentity_603 _ _ _ _ _ _
  set subalgebraInProof_4 : ℝ := |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * J * Real.exp (-(L - l) / 10) with hE0
  have hSqrtNonnegIdentity_2 : 0 ≤ subalgebraInProof_4 := by positivity
  have hCB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      rexpInProof l F * (∑ τ, P τ u) / Fintype.card G - subalgebraInProof_4 ≤
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * iicPrime sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have hmainImpl : rexpInProof l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
        Δ τ t * (P (σ * τ) u * Real.exp (-u)) * (Real.exp (u - t) / Fintype.card G) := by
      have hP : ∀ τ, ∑ σ : G, P (σ * τ) u = ∑ σ, P σ u := fun τ =>
        Equiv.sum_comp (Equiv.mulRight τ) (fun σ => P σ u)
      rw [hENNRealGt, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : Real.exp (-u) * Real.exp (u - t) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hP τ, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← he]
      ring
    have htermImpl : ∀ τ, ∀ t ∈ K τ, ∀ σ : G,
        |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤
          n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
      intro τ t ht σ
      obtain ⟨ht0Impl, htlImpl, hΔ⟩ := hK τ t ht
      have hR : 0 ≤ (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) := by positivity
      rcases lt_or_ge u L with hul | hul
      · rw [hPs (σ * τ) u (Or.inl hul)]
        simpa using hR
      have hξ : 1 ≤ Real.exp (u - t) := Real.one_le_exp (by linarith)
      have hch := hC σ _ hξ
      have hpowImpl : Real.exp (u - t) ^ (9 / 10 : ℝ) = Real.exp ((u - t) * (9 / 10)) := by
        rw [← Real.exp_mul]
      rw [hpowImpl] at hch
      have hexpImpl : Real.exp (-u) * Real.exp ((u - t) * (9 / 10)) ≤ Real.exp (-(L - l) / 10) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hX : Real.exp (-u) * |iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G| ≤
          |C| * Real.exp (-(L - l) / 10) := by
        calc _ ≤ Real.exp (-u) * (C * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
          _ ≤ Real.exp (-u) * (|C| * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = |C| * (Real.exp (-u) * Real.exp ((u - t) * (9 / 10))) := by ring
          _ ≤ |C| * Real.exp (-(L - l) / 10) := mul_le_mul_of_nonneg_left hexpImpl hC0Impl
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_of_nonneg (hP0 _ _)]
      have hPowEqPowLePowLeft_13 := hSumMemRange (σ * τ) u
      have hCoeffNePowNeZero := hP0 (σ * τ) u
      calc |Δ τ t| * (P (σ * τ) u * Real.exp (-u)) *
            |iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|
          = |Δ τ t| * (P (σ * τ) u * (Real.exp (-u) *
            |iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|)) := by ring
        _ ≤ n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
          gcongr
    have hdiff : (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * iicPrime sh K₀ σ (Real.exp (u - t))) -
        rexpInProof l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G) := by
      rw [hmainImpl]
      simp only [mul_sub, Finset.sum_sub_distrib]
    have habs : |∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤ subalgebraInProof_4 := by
      calc _ ≤ ∑ τ, ∑ t ∈ K τ, ∑ σ : G, |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
                Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ τ : G, ∑ t ∈ K τ, ∑ _σ : G, (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) :=
            Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun t ht =>
              Finset.sum_le_sum fun σ _ => htermImpl τ t ht σ
        _ ≤ ∑ sumLeSum : G, (J : ℝ) * ((Fintype.card G : ℝ) * (n * (n * (|C| * Real.exp (-(L - l) / 10))))) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : ((K τ).card : ℝ) ≤ J := by exact_mod_cast hKc τ
            gcongr
        _ = subalgebraInProof_4 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hE0]
            ring
    have := neg_abs_le (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (iicPrime sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G))
    linarith
  have hMatroidIndepIffIdentity : IntervalIntegrable (fun u =>
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) :=
    MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun p _ => MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun j _ =>
      (MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun c _ => (MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun τ _ => hg _ τ _).const_mul _).const_mul _
  have hLe_76 : IntervalIntegrable (fun u => rexpInProof l F * (∑ τ, P τ u) / Fintype.card G - subalgebraInProof_4)
      MeasureTheory.volume 0 (2 * L) :=
    ((((MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun τ _ => hPi τ).const_mul (rexpInProof l F)).div_const _).sub
      intervalIntegrable_const)
  have hlowImpl : ∫ u in (0 : ℝ)..2 * L, (rexpInProof l F * (∑ τ, P τ u) / Fintype.card G - subalgebraInProof_4) ≤
      iicPrime_2 sh K₀ Z (2 * L) F P := by
    rw [hA]
    refine intervalIntegral.integral_mono_on (by linarith) hLe_76 hMatroidIndepIffIdentity fun u hu => ?_
    rw [hB u hu]
    exact hCB u hu
  have hvalImpl : ∫ u in (0 : ℝ)..2 * L, (rexpInProof l F * (∑ τ, P τ u) / Fintype.card G - subalgebraInProof_4) =
      rexpInProof l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G - 2 * L * subalgebraInProof_4 := by
    rw [intervalIntegral.integral_sub (((MonoFunMeasurableFloorTheory.intervalIntegrableGtVolume_2 _ fun τ _ => hPi τ).const_mul _).div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun τ _ => hPi τ, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hsplit : ∑ τ, ∫ u in L..2 * L, P τ u ≤ ∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u := by
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hValuationEqBy_17 τ 0 L) (hValuationEqBy_17 τ L (2 * L))]
    have : 0 ≤ ∫ u in (0 : ℝ)..L, P τ u := intervalIntegral.integral_nonneg hL0Impl.le fun u _ => hP0 τ u
    linarith
  have hJ1 : (J : ℝ) ≤ J + 1 := by linarith
  have hErrBound : 2 * L * subalgebraInProof_4 ≤ 2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L *
      Real.exp (-(L - l) / 10) := by
    rw [hE0]
    have h0 : 0 ≤ 2 * L * (|C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.exp (-(L - l) / 10)) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ1 h0]
  have hmono : rexpInProof l F * (∑ τ, ∫ u in L..2 * L, P τ u) / Fintype.card G ≤
      rexpInProof l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G := by
    gcongr
  linarith

end ArtinLSeries.IntervalIntegralFloorMonoTheory

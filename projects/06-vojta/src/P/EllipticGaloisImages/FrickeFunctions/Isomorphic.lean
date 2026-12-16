module
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups

private lemma qParamEqW {p : ℕ} [NeZero p] {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ∃ τ : ℍ, qParam p τ = w := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have himImpl : 0 < (invQParam p w).im := by
    rw [im_invQParam]
    have differentiableOnEqExp : Real.log ‖w‖ < 0 := Real.log_neg (norm_pos_iff.2 hw0) hw1
    have h2π : 0 < 2 * π := by positivity
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hp) h2π) differentiableOnEqExp
  exact ⟨⟨invQParam p w, himImpl⟩, qParam_right_inv hp.ne' hw0⟩

private lemma SummableExpCondition.summableGtCoeff {p A : ℕ} [NeZero p] {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : SummableExpCondition p A f φ) {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n => ‖φ n * z ^ n‖ := by
  set w : ℂ := (((‖z‖ + 1) / 2 : ℝ) : ℂ) with starInProof_8
  have hw : ‖w‖ = (‖z‖ + 1) / 2 := by
    rw [starInProof_8, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hPosIffNeZeroIdentity : 0 < ‖w‖ := by rw [hw]; positivity
  obtain ⟨τ, hτ⟩ := qParamEqW (p := p) (norm_pos_iff.1 hPosIffNeZeroIdentity) (by rw [hw]; linarith)
  have hs : Summable fun n => φ n * w ^ n := by
    have := (h.2 τ).summable
    rwa [hτ] at this
  obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  have hzw : ‖z‖ / ‖w‖ < 1 := by rw [div_lt_one hPosIffNeZeroIdentity, hw]; linarith
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) hzw).mul_left C)
  have hn : ‖φ n * w ^ n‖ ≤ C := hC ⟨n, rfl⟩
  rw [norm_mul, norm_pow] at hn
  rw [norm_mul, norm_pow, div_pow]
  calc ‖φ n‖ * ‖z‖ ^ n = ‖φ n‖ * ‖w‖ ^ n * (‖z‖ ^ n / ‖w‖ ^ n) := by
        field_simp
    _ ≤ C * (‖z‖ ^ n / ‖w‖ ^ n) := by gcongr

theorem SummableExpCondition.isomorphicImpl {p A : ℕ} [NeZero p] {f : ℍ → ℂ} {φ φ' : ℕ → ℂ}
    (h : SummableExpCondition p A f φ) (h' : SummableExpCondition p A f φ') : φ = φ' := by
  set ψ := φ - φ' with hψ
  have hzeroImpl : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ∑' n, ψ n * w ^ n = 0 := by
    intro w hw0 hw1
    obtain ⟨τ, rfl⟩ := qParamEqW (p := p) hw0 hw1
    have := ((h.2 τ).sub (h'.2 τ)).tsum_eq
    simpa [hψ, sub_mul] using this
  have hsum : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n => ‖ψ n * w ^ n‖ := fun w hw =>
    ((h.summableGtCoeff hw).add (h'.summableGtCoeff hw)).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => by simpa [hψ, sub_mul] using norm_sub_le (φ n * w ^ n) (φ' n * w ^ n)
  let P := FormalMultilinearSeries.ofScalars ℂ ψ
  have hradImpl : (1 : ENNReal) ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => P.le_radius_of_summable ?_
    have hr1 : ‖((r : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, NNReal.abs_eq]
      exact_mod_cast hr
    refine (hsum _ hr1).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, NNReal.abs_eq]
  have hP := (P.hasFPowerSeriesOnBall (zero_lt_one.trans_le hradImpl)).hasFPowerSeriesAt
  have hF : ∀ w : ℂ, P.sum w = ∑' n, ψ n * w ^ n := fun w => by
    simp only [FormalMultilinearSeries.sum, P, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  have logHeightLeFinrank : ∀ᶠ w in 𝓝 (0 : ℂ), w ≠ 0 → P.sum w = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw hw0
    rw [hF]
    exact hzeroImpl w hw0 (mem_ball_zero_iff.1 hw)
  have h0 : P.sum 0 = 0 := by
    have ht : Tendsto P.sum (𝓝[≠] 0) (𝓝 (P.sum 0)) :=
      hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht' : Tendsto P.sum (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_iff.2 (logHeightLeFinrank.mono fun w hw hw0 => (hw hw0).symm))
    exact tendsto_nhds_unique ht ht'
  have hallImpl : P.sum =ᶠ[𝓝 0] 0 := logHeightLeFinrank.mono fun w hw => by
    by_cases hw0 : w = 0
    · rw [hw0, h0]; rfl
    · exact hw hw0
  have hP0 : P = 0 := hP.eq_zero_of_eventually hallImpl
  exact sub_eq_zero.1 ((FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1 hP0)

theorem SummableExpCondition.mul {p A B : ℕ} [NeZero p] {f g : ℍ → ℂ} {φ γ : ℕ → ℂ}
    (hf : SummableExpCondition p A f φ) (hg : SummableExpCondition p B g γ) :
    SummableExpCondition p (A + B) (f * g) fun n =>
      ∑ i ∈ Finset.range (n + 1), φ i * γ (n - i) := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  set q := qParam p τ
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_qParam_lt_one p τ
  have h1 := hf.summableGtCoeff hq
  have h2 := hg.summableGtCoeff hq
  have hs := summable_norm_sum_mul_range_of_summable_norm h1 h2
  have heq := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2
  have htermImpl : ∀ n, ∑ k ∈ Finset.range (n + 1), φ k * q ^ k * (γ (n - k) * q ^ (n - k)) =
      (∑ i ∈ Finset.range (n + 1), φ i * γ (n - i)) * q ^ n := by
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hinImpl : i + (n - i) = n := Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 hi)
    calc φ i * q ^ i * (γ (n - i) * q ^ (n - i)) = φ i * γ (n - i) * q ^ (i + (n - i)) := by
          rw [pow_add]; ring
      _ = _ := by rw [hinImpl]
  simp_rw [htermImpl] at hs heq
  rw [(hf.2 τ).tsum_eq, (hg.2 τ).tsum_eq] at heq
  have hsum := (Summable.of_norm hs).hasSum
  rw [← heq] at hsum
  convert hsum using 1
  simp only [Pi.mul_apply, pow_add]
  ring

theorem SummableExpCondition.add {p A : ℕ} {f g : ℍ → ℂ} {φ γ : ℕ → ℂ}
    (hf : SummableExpCondition p A f φ) (hg : SummableExpCondition p A g γ) :
    SummableExpCondition p A (f + g) (φ + γ) :=
  ⟨hf.1.add hg.1, fun τ => by simpa [add_mul, mul_add] using (hf.2 τ).add (hg.2 τ)⟩

private lemma hasSumIff {φ : ℕ → ℂ} {q s : ℂ} (hq : q ≠ 0) (B : ℕ) :
    HasSum (fun n => (if B ≤ n then φ (n - B) else 0) * q ^ n) (q ^ B * s) ↔
      HasSum (fun n => φ n * q ^ n) s := by
  rw [← hasSum_nat_add_iff' B]
  have h0 : ∑ i ∈ Finset.range B, (if B ≤ i then φ (i - B) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_le.2 (Finset.mem_range.1 hi)]
  have hfunImpl : (fun n => (if B ≤ n + B then φ (n + B - B) else 0) * q ^ (n + B)) =
      fun n => q ^ B * (φ n * q ^ n) := funext fun n => by
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  rw [h0, sub_zero, hfunImpl, hasSum_mul_left_iff (pow_ne_zero B hq)]

theorem SummableExpCondition.shift {p A : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : SummableExpCondition p A f φ) (B : ℕ) :
    SummableExpCondition p (A + B) f fun n => if B ≤ n then φ (n - B) else 0 := by
  refine ⟨hf.1, fun τ => ?_⟩
  have h := (hasSumIff (φ := φ) (qParam_ne_zero (h := (p : ℝ)) (τ : ℂ)) B).2 (hf.2 τ)
  rwa [pow_add, mul_comm (qParam p τ ^ A), mul_assoc]

private lemma SummableExpCondition.existsEqAddOfLeLeAddRight {p A B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : SummableExpCondition p (A + B) f fun n => if B ≤ n then φ (n - B) else 0) :
    SummableExpCondition p A f φ := by
  refine ⟨h.1, fun τ => ?_⟩
  refine (hasSumIff (φ := φ) (qParam_ne_zero (h := (p : ℝ)) (τ : ℂ)) B).1 ?_
  rw [← mul_assoc, mul_comm (qParam p τ ^ B), ← pow_add]
  exact h.2 τ

private lemma mdifferentiableConstHasSumSingleGt {p : ℕ} (z : ℂ) :
    SummableExpCondition p 0 (fun _ => z) fun n => if n = 0 then z else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have h := hasSum_single (f := fun n => (if n = 0 then z else 0) * qParam p τ ^ n) 0
    (fun n hn => by simp [hn])
  simpa using h

private lemma periodicIdentity {p : ℕ} [NeZero p] (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma neZeroOutGt {p : ℕ} [Fact p.Prime] {f : ℍ → ℂ} {c : ℕ → ℤ}
    (hc : SummableExpCondition 1 1 f fun n => (c n : ℂ)) :
    SummableExpCondition p p f fun m =>
      ((if p ∣ m then (c (m / p) : subringInProof_6 p) else 0 : subringInProof_6 p) : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine ⟨hc.1, fun τ => ?_⟩
  have h := hc.2 τ
  simp only [Nat.cast_one, pow_one] at h
  rw [periodicIdentity (p := p)] at h
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hab
  rw [← hinj.hasSum_iff]
  · convert h using 1
    funext n
    simp [← pow_mul, NeZero.ne p]
  · rintro m hm
    have hm' : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [hm']

private lemma polynomialGt_3 {p K : ℕ} [Fact p.Prime] {e : ℕ → subringInProof_6 p}
    (hj : SummableExpCondition p K modularFormDiscriminant fun m => (e m : ℂ))
    (σ : subringInProof_6 p →+* subringInProof_6 p) (he : ∀ m, σ (e m) = e m)
    (Q : Polynomial (subringInProof_6 p)) :
    ∃ (A : ℕ) (a : ℕ → subringInProof_6 p),
      SummableExpCondition p A (fun τ => Polynomial.aeval (modularFormDiscriminant τ) Q) (fun n => (a n : ℂ)) ∧
      SummableExpCondition p A (fun τ => Polynomial.aeval (modularFormDiscriminant τ) (Q.map σ)) (fun n => (σ (a n) : ℂ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  induction Q using Polynomial.induction_on with
  | C r =>
    refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
    · convert mdifferentiableConstHasSumSingleGt (p := p) (r : ℂ) using 1
      · funext τ
        simp only [Polynomial.aeval_C]
        rfl
      · funext n
        by_cases hn : n = 0 <;> simp [hn]
    · convert mdifferentiableConstHasSumSingleGt (p := p) (σ r : ℂ) using 1
      · funext τ
        simp only [Polynomial.map_C, Polynomial.aeval_C]
        rfl
      · funext n
        by_cases hn : n = 0 <;> simp [hn]
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨A₁, a₁, h₁, hFormalMultilinearSeries⟩ := h₁
    obtain ⟨A₂, a₂, h₂, hFormalMultilinearSeries_2⟩ := h₂
    refine ⟨A₁ + A₂, fun n =>
      (if A₂ ≤ n then a₁ (n - A₂) else 0) + (if A₁ ≤ n then a₂ (n - A₁) else 0), ?_, ?_⟩
    · have h₂' := h₂.shift A₁
      rw [Nat.add_comm A₂ A₁] at h₂'
      convert (h₁.shift A₂).add h₂' using 1
      · funext τ
        simp
      · funext n
        simp only [Pi.add_apply]
        split_ifs <;> simp
    · have h₂' := hFormalMultilinearSeries_2.shift A₁
      rw [Nat.add_comm A₂ A₁] at h₂'
      convert (hFormalMultilinearSeries.shift A₂).add h₂' using 1
      · funext τ
        simp
      · funext n
        simp only [Pi.add_apply]
        split_ifs <;> simp
  | monomial n r h =>
    obtain ⟨A, a, ha, hIndexEqResolveLeft⟩ := h
    refine ⟨A + K, fun k => ∑ i ∈ Finset.range (k + 1), a i * e (k - i), ?_, ?_⟩
    · convert ha.mul hj using 1
      · funext τ
        simp [pow_succ, mul_assoc]
      · funext k
        push_cast
        rfl
    · convert hIndexEqResolveLeft.mul hj using 1
      · funext τ
        simp [pow_succ, mul_assoc]
      · funext k
        simp [map_sum, he]

theorem polynomialGt_2 (formalMultilinearSeries_3 : CorollariesCondition_7) {p : ℕ} [Fact p.Prime]
    (P : Polynomial (subringInProof_6 p)) (M : ℕ) (c : ℕ → subringInProof_6 p)
    (hP : SummableExpCondition p M (fun τ => Polynomial.aeval (modularFormDiscriminant τ) P) fun k => (c k : ℂ))
    (σ : subringInProof_6 p ≃+* subringInProof_6 p) :
    SummableExpCondition p M
      (fun τ => Polynomial.aeval (modularFormDiscriminant τ) (P.map (σ : subringInProof_6 p →+* subringInProof_6 p)))
      fun k => (σ (c k) : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨cjImpl, -, hcj⟩ := formalMultilinearSeries_3
  obtain ⟨A, a, ha, hIndexEqResolveLeft⟩ := polynomialGt_3 (neZeroOutGt (p := p) hcj)
    (σ : subringInProof_6 p →+* subringInProof_6 p) (fun m => by split_ifs <;> simp) P
  have h₁ := hP.shift A
  have h₂ := ha.shift M
  rw [Nat.add_comm A M] at h₂
  have hu := h₁.isomorphicImpl h₂
  have hu' : ∀ n, (if A ≤ n then c (n - A) else 0) = (if M ≤ n then a (n - M) else 0) := by
    intro n
    have hn := congrFun hu n
    apply Subtype.ext
    convert hn using 1 <;> split_ifs <;> rfl
  have h₃ := hIndexEqResolveLeft.shift M
  rw [Nat.add_comm A M] at h₃
  refine SummableExpCondition.existsEqAddOfLeLeAddRight (B := A) ?_
  convert h₃ using 1
  funext n
  have hn := congrArg (fun x => ((σ x : subringInProof_6 p) : ℂ)) (hu' n)
  convert hn using 1 <;> split_ifs <;> simp

end Corollaries

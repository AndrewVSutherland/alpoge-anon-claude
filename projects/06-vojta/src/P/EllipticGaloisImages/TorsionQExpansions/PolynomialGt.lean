module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.FrickeFunctions.Isomorphic
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition

@[expose] public section

namespace Corollaries.GenElimCondition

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

private lemma _root_.Corollaries.SummableExpCondition.summableGtCoeff {p A : ℕ} [NeZero p] {f : ℍ → ℂ} {φ : ℕ → ℂ}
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

private lemma _root_.Corollaries.SummableExpCondition.existsEqAddOfLeLeAddRight {p A B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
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

private lemma neZeroOutGt {p : ℕ} [Fact (1 < p)] {f : ℍ → ℂ} {c : ℕ → ℤ}
    (hc : SummableExpCondition 1 1 f fun n => (c n : ℂ)) :
    SummableExpCondition p p f fun m =>
      ((if p ∣ m then (c (m / p) : subringInProof_6 p) else 0 : subringInProof_6 p) : ℂ) := by
  have : NeZero p := ⟨(outInProof p).ne_zero⟩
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

private lemma polynomialGt_3 {p K : ℕ} [Fact (1 < p)] {e : ℕ → subringInProof_6 p}
    (hj : SummableExpCondition p K modularFormDiscriminant fun m => (e m : ℂ))
    (σ : subringInProof_6 p →+* subringInProof_6 p) (he : ∀ m, σ (e m) = e m)
    (Q : Polynomial (subringInProof_6 p)) :
    ∃ (A : ℕ) (a : ℕ → subringInProof_6 p),
      SummableExpCondition p A (fun τ => Polynomial.aeval (modularFormDiscriminant τ) Q) (fun n => (a n : ℂ)) ∧
      SummableExpCondition p A (fun τ => Polynomial.aeval (modularFormDiscriminant τ) (Q.map σ)) (fun n => (σ (a n) : ℂ)) := by
  have : NeZero p := ⟨(outInProof p).ne_zero⟩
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

theorem polynomialGt_2 (formalMultilinearSeries_3 : CorollariesCondition_7) {p : ℕ} [Fact (1 < p)]
    (P : Polynomial (subringInProof_6 p)) (M : ℕ) (c : ℕ → subringInProof_6 p)
    (hP : SummableExpCondition p M (fun τ => Polynomial.aeval (modularFormDiscriminant τ) P) fun k => (c k : ℂ))
    (σ : subringInProof_6 p ≃+* subringInProof_6 p) :
    SummableExpCondition p M
      (fun τ => Polynomial.aeval (modularFormDiscriminant τ) (P.map (σ : subringInProof_6 p →+* subringInProof_6 p)))
      fun k => (σ (c k) : ℂ) := by
  have : NeZero p := ⟨(outInProof p).ne_zero⟩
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

end Corollaries.GenElimCondition

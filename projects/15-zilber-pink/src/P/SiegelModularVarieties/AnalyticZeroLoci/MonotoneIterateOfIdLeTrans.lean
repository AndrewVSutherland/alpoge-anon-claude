import P.SiegelModularVarieties.AnalyticZeroLoci.MemBallSelfAnalyticAtPiIff

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds.Z.MaxStepsAnalyticAtPiIffTheory
open PureShimura PureShimura.Z PureShimura.Z.arithmeticInProof_3 Matrix Filter Topology Metric

def Jb (i N c : ℕ) : Prop := ∀ s (A : CsImpl s → Fin s → CsImpl s) p (z : CsImpl s → CsImpl N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : CsImpl N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, FrameValuationCondition A i (fun w => z w j - z p j) p x) → FrameValuationCondition A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : CsImpl N → CsImpl N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, FrameValuationCondition A i (fun w => U (z w) j) p x) → ∀ j, FrameValuationCondition A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
theorem finValuation (i N : ℕ) : Jb i N (coeffEqConstantCoeff N i 1 + coeffIdentity_3 N 1 i) := fun s A p z r B x hA hz tendstoGtAtTop r1 B1Impl x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ tendstoGtAtTop.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) tendstoGtAtTop r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact ⟨fun F a b c => ((valuationEqOne_3 hK hA hz tendstoGtAtTop a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).mono hK (Nat.le_add_right _ _)).2, fun U a b c d j =>
      ((subInProof_7 hK hA hz tendstoGtAtTop a1 a (fun v m => (b v m).trans a2) c (fun j => ⟨analyticAt_pi_iff.1 ((a _ (mem_ball_self tendstoGtAtTop)).comp hz) j,
        fun l e => (d j l e).trans a3⟩) j).mono hK (Nat.le_add_left _ _)).2⟩
theorem cbImpl {p : ℕ → ℕ} (h : ∀ w, 6 * w + 4 ≤ p w) (h' : ∀ w, w.factorial + w * (w + w) + 1 ≤ p w) {i N y : ℕ} (a : N ≤ y) (b : i < y) :
    coeffEqConstantCoeff N i 1 + coeffIdentity_3 N 1 i ≤ p^[y * (3 * y + 4) + 1] y := by
  have analyticAtInProof : id ≤ p := fun w => by have := h w; simp only [id]; omega
  have l : ∀ k w, w ≤ p^[k] w := Function.id_le_iterate_of_id_le analyticAtInProof
  have k1Impl : ∀ i x y, N ≤ y → i ≤ y → x ≤ y → coeffEqConstantCoeff N i x ≤ p^[2 * i] y := fun i => by
    induction i with
    | zero => exact fun _ _ _ _ => id
    | succ i ih =>
      intro x y a b c
      have := h y
      have := ih (2 * x + 2) (p y) (by omega) (by omega) (by omega)
      have := l (2 * i) (p y)
      have := h (p^[2 * i] (p y))
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply, coeffEqConstantCoeff]; omega
  have k2Impl : ∀ i x y, i ≤ y → x ≤ y → ofRealEqOne i x ≤ p^[i] y := fun i x y => by
    induction i with
    | zero => exact fun _ => id
    | succ i ih =>
      intro b c
      have := ih (by omega) c
      have := l i y
      have := h (p^[i] y)
      rw [Function.iterate_succ_apply', ofRealEqOne]; omega
  have k3 : ∀ i x y, N ≤ y → i ≤ y → x ≤ y → arithmeticInProof_3.contDiffAtEqFderiv N i x + 1 ≤ p y := fun i x y a b c =>
    le_trans (Nat.succ_le_succ (Nat.add_le_add (Nat.factorial_le a) (Nat.mul_le_mul a (Nat.add_le_add b c)))) (h' y)
  have k4 : ∀ i ≤ y, coeffIdentity_3 N 1 i ≤ p^[i * (3 * y + 4)] y := fun i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro b
      have u := ih (by omega)
      have u0 := l (i * (3 * y + 4)) y
      rw [Nat.succ_mul, add_comm (i * _), Function.iterate_add_apply, coeffIdentity_3]
      generalize p^[i * (3 * y + 4)] y = w at *
      refine le_trans ?_ (Function.monotone_iterate_of_id_le analyticAtInProof (show 1 + (i + (2 + (2 * i + 1))) ≤ 3 * y + 4 by omega) w)
      simp only [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_zero_apply]
      have := h w
      have u1 := k1Impl i (2 * 1 + 2 + coeffIdentity_3 N 1 i) (p w) (by omega) (by omega) (by omega)
      have := l (2 * i) (p w)
      generalize p^[2 * i] (p w) = v, coeffEqConstantCoeff N i (2 * 1 + 2 + coeffIdentity_3 N 1 i) = d at *
      have := h v
      have := h (p v)
      have := k3 i (d + 1) (p v) (by omega) (by omega) (by omega)
      have := k2Impl i _ _ (by omega) (k3 i d (p v) (by omega) (by omega) (by omega))
      have := l i (p (p v))
      have := h (p^[i] (p (p v)))
      omega
  have : _ ≤ p^[y * (3 * y + 4)] y := (k1Impl i 1 y a b.le (by omega)).trans
    (Function.monotone_iterate_of_id_le analyticAtInProof (show 2 * i ≤ y * (3 * y + 4) by nlinarith) y)
  have : _ ≤ p^[y * (3 * y + 4)] y := (k4 i b.le).trans (Function.monotone_iterate_of_id_le analyticAtInProof (Nat.mul_le_mul_right _ b.le) y)
  have := h (p^[y * (3 * y + 4)] y)
  rw [Function.iterate_succ_apply']; omega
end PureShimuraBounds.Z.MaxStepsAnalyticAtPiIffTheory

import P.PureShimuraVarieties.HermitianSymmetricDomains.EigenspaceFlat
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasSubstOfConstantCoeffZeroLeOrderMul

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.PbImpl
open Matrix PureShimura.H PureShimura.N PureShimura.N.LeOrderSmulMonomialOneEqTheory
open SiegelModularVarieties.IntegralClosureBounds (PbImpl)
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : elimCard A N)

def symInProof : List (Fin N) → A →ₗ[ℂ] ℂ
  | [] => R.ev.toLinearMap
  | a :: w => symInProof w ∘ₗ (R.d a : A →ₗ[ℂ] A)
theorem elimIdentity_2 : ∀ w f, R.supportMemIdeal w f = symInProof R w f
  | [], _ => rfl
  | _ :: w, _ => elimIdentity_2 w _
theorem chartMatrixLe (a : Fin N) (w : List (Fin N)) (f g : A) :
    R.supportMemIdeal (a :: w) (f * g) = R.supportMemIdeal w (f * R.d a g) + R.supportMemIdeal w (R.d a f * g) := by
  rw [elimCard.supportMemIdeal, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, elimIdentity_2, map_add, elimIdentity_2, elimIdentity_2]
variable {R}
theorem flatInProof_2 {M : ℕ} {f : A} (h : R.Flat M f) (g : A) : R.Flat M (f * g) := fun w l => by
  replace h : R.Flat w.length f := fun v k => h v (k.trans l)
  clear l
  induction w generalizing f g with
  | nil => exact (map_mul R.ev f g).trans (mul_eq_zero_of_left (h [] le_rfl) _)
  | cons a w ih => rw [chartMatrixLe, ih _ fun v k => h v (k.trans (Nat.le_succ _)), ih _ fun v k => h (a :: v) (Nat.succ_le_succ k),
      add_zero]

variable (R) in
def idealInProof_4 (K : snocLast) (M D : ℕ) (f : A) : Prop := ∀ w : List (Fin N), w.length ≤ M → mvPowerSeries_3 K D (R.supportMemIdeal w f)
variable {K : snocLast} {M M' D D' E a b : ℕ} {f g : A}
theorem idealInProof_4.lo (h : idealInProof_4 R K M D f) (l : M' ≤ M) : idealInProof_4 R K M' D f := fun w k => h w (k.trans l)
theorem idealInProof_4.aevalEqPolynomial (h : idealInProof_4 R K (M + 1) D f) (i : Fin N) : idealInProof_4 R K M D (R.d i f) := fun w k => h (i :: w) (Nat.succ_le_succ k)
theorem idealInProof_4.up (h : idealInProof_4 R K M D f) (d : D ∣ D') (p : 0 < D') : idealInProof_4 R K M D' f := fun w k => (h w k).up d p
theorem idealInProof_4.le (h : idealInProof_4 R K M (E ^ a) f) (p : 0 < E) (l : a ≤ b) : idealInProof_4 R K M (E ^ b) f := fun w k => (h w k).le p l
theorem idealAlgebraMap_3 {c : ℂ} (h : mvPowerSeries_3 K D c) : idealInProof_4 R K M D (algebraMap ℂ A c)
  | [], _ => by rw [elimCard.supportMemIdeal, R.ev.commutes]; exact h
  | i :: w, _ => by rw [elimCard.supportMemIdeal, Derivation.map_algebraMap, elimIdentity_2, map_zero]; exact zeroLePosOfMulPosLeft
theorem powEqDen : idealInProof_4 R K M (E ^ 0) (1 : A) := by
  rw [← map_one (algebraMap ℂ A)]; exact idealAlgebraMap_3 (posOfMulPosLeftPowDvdPow one_pos)
theorem idealInProof_61 (w : List (Fin N)) : ∀ {f g : A}, idealInProof_4 R K w.length D f → idealInProof_4 R K w.length D' g →
    mvPowerSeries_3 K (D * D' * 2 ^ w.length) (R.supportMemIdeal w (f * g)) := by
  induction w with
  | nil =>
      intro f g h h'
      rw [List.length_nil, pow_zero, mul_one, elimCard.supportMemIdeal, map_mul]; exact (h [] le_rfl).mul (h' [] le_rfl)
  | cons i w ih =>
      intro f g h h'
      rw [chartMatrixLe, List.length_cons, pow_succ, ← mul_assoc]
      exact (ih (h.lo (Nat.le_succ _)) (h'.aevalEqPolynomial i)).add (ih (h.aevalEqPolynomial i) (h'.lo (Nat.le_succ _))) le_rfl
theorem idealMembership_8 {ι : Type} {s : Finset ι} {F : ι → A} (h : ∀ i ∈ s, idealInProof_4 R K M (E ^ a) (F i)) (c : s.card ≤ E) :
    idealInProof_4 R K M (E ^ (a + 1)) (∑ i ∈ s, F i) := fun w k => by
  rw [elimIdentity_2, map_sum]
  exact sumMembership_10 (fun i m => by rw [← elimIdentity_2]; exact h i m w k) c
theorem idealInProof_53 {ψ : A →ₐ[ℂ] A} {T : FlipCondition N ℂ} (s : R.Sub ψ T) (t : ∀ i j, mvPowerSeries_3 K E (T i j)) (n : N ≤ E) (w : List (Fin N)) :
    ∀ {f : A}, idealInProof_4 R K w.length E f → mvPowerSeries_3 K (E ^ (2 * w.length + 1)) (R.supportMemIdeal w (ψ f)) := by
  induction w with
  | nil =>
      intro f h
      rw [List.length_nil, mul_zero, zero_add, pow_one, elimCard.supportMemIdeal, (s _).1]; exact h [] le_rfl
  | cons i w ih =>
      intro f h
      rw [elimCard.supportMemIdeal, (s _).2, elimIdentity_2, map_sum, show E ^ (2 * (i :: w).length + 1) = E * E ^ (2 * w.length + 1) * E by
        rw [List.length_cons]; ring]
      exact sumMembership_10 (fun j _ => by rw [_root_.map_smul, ← elimIdentity_2]; exact (t j i).mul (ih (h.aevalEqPolynomial j))) (by simpa using n)

section
variable (p : 0 < E) (d : 2 ^ M ∣ E)
include p d
theorem idealInProof_19 (h : idealInProof_4 R K M (E ^ a) f) (h' : idealInProof_4 R K M (E ^ b) g) : idealInProof_4 R K M (E ^ (a + b + 1)) (f * g) := fun w k =>
  (idealInProof_61 w (h.lo k) (h'.lo k)).up (by
    rw [pow_succ, pow_add]; exact mul_dvd_mul_left _ ((pow_dvd_pow 2 k).trans d)) (pow_pos p _)
theorem idealMembership_17 {ι : Type} (s : Finset ι) {F : ι → A} (h : ∀ i, idealInProof_4 R K M (E ^ a) (F i)) :
    idealInProof_4 R K M (E ^ ((a + 1) * s.card)) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact powEqDen
  | cons i s m ih => rw [Finset.prod_cons, Finset.card_cons, mul_comm (F i)]; exact idealInProof_19 p d ih (h i)
theorem idealInProof_33 (h : idealInProof_4 R K M (E ^ a) f) (k : ℕ) : idealInProof_4 R K M (E ^ ((a + 1) * k)) (f ^ k) := by
  simpa using idealMembership_17 p d (Finset.range k) fun _ => h
theorem idealDet {n : ℕ} {X : Matrix (Fin n) (Fin n) A} (c : n.factorial ≤ E) (h : ∀ i j, idealInProof_4 R K M (E ^ a) (X i j)) :
    idealInProof_4 R K M (E ^ ((a + 1) * n + 1)) X.det := by
  rw [det_apply]
  refine idealMembership_8 (fun σ _ w k => ?_) (by simpa [Fintype.card_perm] using c)
  have := idealMembership_17 p d Finset.univ (fun i => h (σ i) i) w k
  rw [Finset.card_univ, Fintype.card_fin] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul, elimIdentity_2, map_neg, ← elimIdentity_2]
    exact this.existsCharZeroIsAlgClosed
end

theorem factorialInProof_111 : ElimCardSubCondition := fun K N k => by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = fun W => ((2 * N + 1 + 1) * k + (2 * W + 1) + 1 + 1) * (N + 1) + 1 := ⟨_, rfl⟩
  have pa : PbImpl a := by
    rw [ha]
    repeat' first | exact .idImpl | exact .const _ | apply PbImpl.add | apply PbImpl.mul
  obtain ⟨c, hc⟩ : PbImpl fun W => (2 * W + (W + (N + 1).factorial)) * (1 + (a W + (a W + 1) * (k - 1) + 1) + 1) := by
    repeat' first | exact pa | exact .idImpl | exact .const _ | apply PbImpl.add | apply PbImpl.mul
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H s h => ?_⟩
  obtain ⟨D, D0Impl, D1, hD⟩ := powPos h
  obtain ⟨E, p, e1, d, e2, e3Impl⟩ : ∃ E, 0 < E ∧ D ∣ E ^ 1 ∧ 2 ^ (M + 1) ∣ E ∧ (N + 1).factorial ≤ E ∧
      E ≤ 2 ^ (2 * (M + H + 2) + (M + H + 2 + (N + 1).factorial)) :=
    ⟨D * (2 ^ (M + 1) * (N + 1).factorial), by positivity, by rw [pow_one]; exact dvd_mul_right _ _,
      (dvd_mul_right _ _).mul_left _, (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ D0Impl), by
      rw [pow_add 2 (2 * _), pow_add 2 (M + H + 2)]
      exact Nat.mul_le_mul (D1.trans (Nat.pow_le_pow_right two_pos (by omega)))
        (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) Nat.lt_two_pow_self.le)⟩
  replace hD := fun a m => (hD a m).up e1 (pow_pos p 1)
  have d' := (pow_dvd_pow 2 M.le_succ).trans d
  have f1 : ∀ i, idealInProof_4 R K (M + 1) (E ^ 1) (φ i) := fun i w l => hD _ (.inl ⟨i, w, l, rfl⟩)
  have t1 := fun g i j => hD (T g i j) (.inr (.inr ⟨g, i, j, rfl⟩))
  have matrixMvPolynomial : ∀ F : Fin (N + 1) → A, (∀ i, idealInProof_4 R K (M + 1) (E ^ ((2 * N + 1 + 1) * k + (2 * (M + H + 2) + 1) + 1)) (F i)) →
      idealInProof_4 R K M (E ^ a (M + H + 2)) (R.matrixMvPolynomial F).det := fun F h => by
    rw [ha]
    refine idealDet p d' e2 fun i j => ?_
    cases j using Fin.cases
    exacts [(h i).lo M.le_succ, (h i).aevalEqPolynomial _]
  refine recCard (pow_pos p _) ((Nat.pow_le_pow_left e3Impl _).trans ((pow_mul _ _ _).symm.trans_le
    (Nat.pow_le_pow_right two_pos (hc _ (by omega))))) ?_
  rintro _ (⟨i, w, l, rfl⟩ | ⟨⟨g, I, i, j⟩, w, l, rfl⟩)
  · exact (f1 i w (l.trans M.le_succ)).le p (by omega)
  beta_reduce
  rw [Algebra.smul_def]
  refine idealInProof_19 p d' (idealAlgebraMap_3 (hD z (.inr (.inl rfl)))) (idealInProof_19 p d' (matrixMvPolynomial _ fun i' => ?_)
    (idealInProof_33 p d' (matrixMvPolynomial _ fun i => (f1 _).le p (by omega)) _)) w l
  rw [Function.update_apply]
  split_ifs
  · rw [Algebra.smul_def, map_pow, RingHom.map_det]
    exact idealInProof_19 p d (idealInProof_33 p d (idealDet p d ((Nat.factorial_le N.le_succ).trans e2) fun i j => idealAlgebraMap_3 (t1 g i j)) k)
      fun w l => (idealInProof_53 (s g) (fun i j => by simpa only [pow_one] using t1 g i j) (N.le_succ.trans ((Nat.self_le_factorial _).trans e2)) w
        (by simpa only [pow_one] using (f1 j).lo l)).le p (by omega)
  · exact (f1 _).le p (by omega)

end PureShimura.HeckeWronskians.PbImpl

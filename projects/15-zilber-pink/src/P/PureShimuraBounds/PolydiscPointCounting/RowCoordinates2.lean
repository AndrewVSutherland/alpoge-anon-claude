import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.N

def valuationBound_10 (F : ℕ → ℕ) (k : ℕ) : ℕ → ℕ := F^[k]
variable {F G : ℕ → ℕ} {i j k R R' a b : ℕ} {x y : ℝ}
theorem factorialBound (b : ℕ) : 2 ^ 2 ^ (b + 5) ≤ ack 6 b := by
  have h : ∀ n, 2 ^ n ≤ ack 3 n := fun n => by rw [ack_three, pow_add]; have := Nat.one_le_two_pow (n := n); omega
  calc 2 ^ 2 ^ (b + 5) ≤ ack 3 (ack 3 (ack 4 b)) := (h _).trans (ack_mono_right 3 ((h _).trans (ack_mono_right 3 (by
        have := add_add_one_le_ack 4 b; omega))))
    _ = ack 4 (b + 1 + 1) := by rw [ack_succ_succ 3, ack_succ_succ 3]
    _ ≤ _ := (ack_succ_right_le_ack_succ_left _ _).trans (ack_succ_right_le_ack_succ_left _ _)
theorem polynomialIdentity_2 (b : ℕ) : (b + 3) ^ (b + 3) ≤ 2 ^ 2 ^ (b + 5) := by
  have h : (b + 3) * (b + 3) ≤ 2 ^ (b + 5) := by
    induction b with
    | zero => simp
    | succ b h => rw [show b + 1 + 5 = b + 5 + 1 from rfl, pow_succ]; nlinarith
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos h))
class Sc (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ b, 2 ^ 2 ^ (b + 5) ≤ F b
class CharZeroSubmoduleCondition (F : ℕ → ℕ) : Prop where le : ∀ b, ack 6 b ≤ F b
variable [γ : Sc F]
omit γ in
theorem addEqPow_8 (k R : ℕ) : valuationBound_10 F (k + 1) R = F (valuationBound_10 F k R) := Function.iterate_succ_apply' _ _ _
omit γ in
theorem addIdentity_45 (j i R : ℕ) : valuationBound_10 F (i + j) R = valuationBound_10 F j (valuationBound_10 F i R) := by rw [add_comm]; exact Function.iterate_add_apply _ _ _ _
theorem monotoneInProof_5 (k : ℕ) (h : R ≤ R') : valuationBound_10 F k R ≤ valuationBound_10 F k R' := γ.mono.iterate k h
theorem rBound_3 (k R : ℕ) : R ≤ valuationBound_10 F k R := Function.id_le_iterate_of_id_le (fun n =>
  (le_self_add.trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self).le).trans (γ.le n)) k R
class AbsNatAbsMaxNoIndexClass (α : Type) where lamBinEntropy : α → ℝ
instance : AbsNatAbsMaxNoIndexClass ℕ := ⟨(↑)⟩
instance : AbsNatAbsMaxNoIndexClass ℝ := ⟨abs⟩
instance : AbsNatAbsMaxNoIndexClass ℤ := ⟨fun z => z.natAbs⟩
instance : AbsNatAbsMaxNoIndexClass ℚ := ⟨fun q => (max q.num.natAbs q.den : ℕ)⟩
variable {α : Type} [AbsNatAbsMaxNoIndexClass α] {c : α} {P Q : α → Prop}
class matrixInProof_2 (G : semiOutParam (ℕ → ℕ)) (R : semiOutParam ℕ) (c : α) : Prop where le : AbsNatAbsMaxNoIndexClass.lamBinEntropy c ≤ G R
class AnalyticOnNhdBallMapsToKroneckerData (F : ℕ → ℕ) (k R : ℕ) (c : α) : Prop where le : AbsNatAbsMaxNoIndexClass.lamBinEntropy c ≤ valuationBound_10 F k R
class CoeffConstantZeroCondition (j k : ℕ) (i : outParam ℕ) : Prop where eq : k = i + j
class TwoFamGenSymData (b : Bool) : Prop where eq : b = true
instance : TwoFamGenSymData (no_index true) := ⟨rfl⟩
class subalgebraInProof (R c : ℕ) : Prop where le : c ≤ R
inductive MatrixNoIndexSubalgebraNoIndexCases (G : ℕ → ℕ) (R : ℕ) (P : α → Prop) : Prop
  | intro (c : α) [n : matrixInProof_2 G R c] (h : P c) : MatrixNoIndexSubalgebraNoIndexCases G R P
instance : CoeffConstantZeroCondition j (no_index (i + j)) i := ⟨rfl⟩
instance [h : subalgebraInProof b a] : subalgebraInProof (R + b) a := ⟨h.le.trans le_add_self⟩
instance [h : subalgebraInProof b a] : subalgebraInProof (b + R) a := ⟨h.le.trans le_self_add⟩
instance : subalgebraInProof a a := ⟨le_rfl⟩
theorem AnalyticOnNhdBallMapsToKroneckerData.contDiffAtEqFderiv_2 (h : AnalyticOnNhdBallMapsToKroneckerData F k R a) : a ≤ valuationBound_10 F k R := Nat.cast_le.1 h.le
theorem AnalyticOnNhdBallMapsToKroneckerData.subringLinearMap (h : a ≤ valuationBound_10 F k R) : AnalyticOnNhdBallMapsToKroneckerData F k R a := ⟨Nat.cast_le.2 h⟩
theorem AnalyticOnNhdBallMapsToKroneckerData.up (h : AbsNatAbsMaxNoIndexClass.lamBinEntropy c ≤ ((valuationBound_10 F k R : ℝ) + 3) ^ (valuationBound_10 F k R + 3)) : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R c := ⟨h.trans (by
  rw [addEqPow_8]; exact_mod_cast (polynomialIdentity_2 _).trans (γ.le _))⟩
theorem AnalyticOnNhdBallMapsToKroneckerData.valuationBound_25 (h : AbsNatAbsMaxNoIndexClass.lamBinEntropy c ≤ ((valuationBound_10 F k R : ℝ) + 3) ^ 2) : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R c :=
  .up (h.trans (pow_le_pow_right₀ (by linarith [(valuationBound_10 F k R).cast_nonneg (α := ℝ)]) (by omega)))
set_option synthInstance.checkSynthOrder false in
instance [TwoFamGenSymData (Nat.ble k k)] [h : AnalyticOnNhdBallMapsToKroneckerData F k R c] : matrixInProof_2 (valuationBound_10 F k) R c := ⟨h.le⟩
instance (priority := 9) AnalyticOnNhdBallMapsToKroneckerData.quotientCarrier [h : matrixInProof_2 id R' c] [h' : AnalyticOnNhdBallMapsToKroneckerData F k R R'] : AnalyticOnNhdBallMapsToKroneckerData F k R c := ⟨h.le.trans h'.le⟩
instance (priority := 10) AnalyticOnNhdBallMapsToKroneckerData.subInProof_2 [h : matrixInProof_2 (valuationBound_10 F j) R' c] [e : CoeffConstantZeroCondition j k i] [h' : AnalyticOnNhdBallMapsToKroneckerData F i R R'] : AnalyticOnNhdBallMapsToKroneckerData F k R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [e.eq, addIdentity_45]; exact monotoneInProof_5 j h'.contDiffAtEqFderiv_2))⟩
instance (priority := 11) AnalyticOnNhdBallMapsToKroneckerData.aevalIdentity_50 [h : matrixInProof_2 F R' c] [h' : AnalyticOnNhdBallMapsToKroneckerData F k R R'] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R c :=
  ⟨h.le.trans (Nat.cast_le.2 (by rw [addEqPow_8]; exact γ.mono h'.contDiffAtEqFderiv_2))⟩
instance (priority := 20) [h : subalgebraInProof R a] : AnalyticOnNhdBallMapsToKroneckerData F k R a := .subringLinearMap (h.le.trans (rBound_3 k R))
instance (priority := high) [e : TwoFamGenSymData (Nat.ble a 4000000000)] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R a := .subringLinearMap (by
  have : 2 ^ 2 ^ 5 ≤ 2 ^ 2 ^ (valuationBound_10 F k R + 5) := by gcongr; omega
  rw [addEqPow_8]; exact le_trans (le_trans (show a ≤ _ by have := Nat.le_of_ble_eq_true e.eq; omega) this) (γ.le _))
section
variable [h : AnalyticOnNhdBallMapsToKroneckerData F k R x] [h' : AnalyticOnNhdBallMapsToKroneckerData F k R y] [u : AnalyticOnNhdBallMapsToKroneckerData F k R a] [v : AnalyticOnNhdBallMapsToKroneckerData F k R b]
instance AnalyticOnNhdBallMapsToKroneckerData.add : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x + y) := .valuationBound_25 ((abs_add_le _ _).trans (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; nlinarith [(valuationBound_10 F k R).cast_nonneg (α := ℝ)]))
instance AnalyticOnNhdBallMapsToKroneckerData.mul : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x * y) := .valuationBound_25 ((abs_mul _ _).trans_le (by
  have : |x| ≤ _ := h.le; have : |y| ≤ _ := h'.le; rw [sq]; gcongr <;> linarith))
instance AnalyticOnNhdBallMapsToKroneckerData.pow : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x ^ a) := .up ((abs_pow _ _).trans_le ((pow_le_pow_left₀ (abs_nonneg _) (h.le.trans (le_add_of_nonneg_right
  zero_le_three)) _).trans (pow_le_pow_right₀ (by linarith [(valuationBound_10 F k R).cast_nonneg (α := ℝ)]) (u.contDiffAtEqFderiv_2.trans le_self_add))))
instance AnalyticOnNhdBallMapsToKroneckerData.ofRealIdentity_3 : AnalyticOnNhdBallMapsToKroneckerData F k R (a : ℝ) := ⟨(Nat.abs_cast a).trans_le u.le⟩
omit u in
theorem AnalyticOnNhdBallMapsToKroneckerData.rowCoordinates (u : AnalyticOnNhdBallMapsToKroneckerData F k R (a : ℝ)) : AnalyticOnNhdBallMapsToKroneckerData F k R a := ⟨(Nat.abs_cast a).ge.trans u.le⟩
instance : AnalyticOnNhdBallMapsToKroneckerData F k R (-x) := ⟨(abs_neg x).trans_le h.le⟩
instance : AnalyticOnNhdBallMapsToKroneckerData F k R |x| := ⟨(abs_abs x).trans_le h.le⟩
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x - y) := sub_eq_add_neg x y ▸ inferInstance
instance : AnalyticOnNhdBallMapsToKroneckerData F k R (max x y) := max_rec' (AnalyticOnNhdBallMapsToKroneckerData F k R) h h'
instance : AnalyticOnNhdBallMapsToKroneckerData F k R ⌈x⌉₊ := .subringLinearMap (Nat.ceil_le.2 ((le_abs_self x).trans h.le))
instance : AnalyticOnNhdBallMapsToKroneckerData F k R ⌊x⌋₊ := .subringLinearMap ((Nat.floor_le_ceil x).trans (AnalyticOnNhdBallMapsToKroneckerData.contDiffAtEqFderiv_2 inferInstance))
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (Real.exp x) := .up ((abs_of_pos (Real.exp_pos x)).trans_le ((Real.exp_le_exp.2 ((le_abs_self x).trans
  (h.le.trans (Nat.cast_le.2 le_self_add)))).trans ((Real.exp_one_pow _).ge.trans (pow_le_pow_left₀ (Real.exp_pos 1).le
    (by linarith [(valuationBound_10 F k R).cast_nonneg (α := ℝ), Real.exp_one_lt_three]) _))))
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (a + b) := .rowCoordinates (Nat.cast_add (R := ℝ) a b ▸ inferInstance)
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (a * b) := .rowCoordinates (Nat.cast_mul (α := ℝ) a b ▸ inferInstance)
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (a ^ b) := .rowCoordinates (Nat.cast_pow (α := ℝ) a b ▸ inferInstance)
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R a.succ := .valuationBound_25 ((Nat.cast_succ a).trans_le (by have : (a : ℝ) ≤ _ := u.le; nlinarith [(valuationBound_10 F k R).cast_nonneg (α := ℝ)]))
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R a.factorial := .subringLinearMap (a.factorial_le_pow.trans (AnalyticOnNhdBallMapsToKroneckerData.contDiffAtEqFderiv_2 inferInstance))
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (a.choose b) := .subringLinearMap ((Nat.choose_le_pow a b).trans (AnalyticOnNhdBallMapsToKroneckerData.contDiffAtEqFderiv_2 inferInstance))
instance : AnalyticOnNhdBallMapsToKroneckerData F k R (max a b) := max_rec' (AnalyticOnNhdBallMapsToKroneckerData F k R) u v
omit v
instance : AnalyticOnNhdBallMapsToKroneckerData F k R (a - b) := .subringLinearMap ((Nat.sub_le a b).trans u.contDiffAtEqFderiv_2)
instance : AnalyticOnNhdBallMapsToKroneckerData F k R (a / b) := .subringLinearMap ((Nat.div_le_self a b).trans u.contDiffAtEqFderiv_2)
end
instance [a.AtLeastTwo] [u : AnalyticOnNhdBallMapsToKroneckerData F k R (OfNat.ofNat a : ℕ)] : AnalyticOnNhdBallMapsToKroneckerData F k R (no_index (OfNat.ofNat a : ℝ)) := AnalyticOnNhdBallMapsToKroneckerData.ofRealIdentity_3 (u := u)
instance : AnalyticOnNhdBallMapsToKroneckerData F k R (0 : ℝ) := ⟨abs_zero.trans_le (Nat.cast_nonneg _)⟩
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (1 : ℝ) := Nat.cast_one (R := ℝ) ▸ inferInstance
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R Real.pi := ⟨(abs_of_pos Real.pi_pos).trans_le (Real.pi_le_four.trans (by
  exact_mod_cast (inferInstance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R 4).contDiffAtEqFderiv_2))⟩
section
variable {z : ℤ} {q : ℚ}
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R x] [AnalyticOnNhdBallMapsToKroneckerData F k R y⁻¹] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x / y) := (div_eq_mul_inv x y).symm ▸ inferInstance
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R x] : AnalyticOnNhdBallMapsToKroneckerData F k R x⁻¹⁻¹ := (inv_inv x).symm ▸ h
instance [AnalyticOnNhdBallMapsToKroneckerData F k R x⁻¹] [AnalyticOnNhdBallMapsToKroneckerData F k R y⁻¹] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x * y)⁻¹ := (mul_inv x y).symm ▸ inferInstance
instance [AnalyticOnNhdBallMapsToKroneckerData F k R x⁻¹] [AnalyticOnNhdBallMapsToKroneckerData F k R y] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x / y)⁻¹ := (inv_div x y).symm ▸ inferInstance
instance [AnalyticOnNhdBallMapsToKroneckerData F k R x⁻¹] [AnalyticOnNhdBallMapsToKroneckerData F k R a] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (x ^ a)⁻¹ := inv_pow x a ▸ inferInstance
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R x⁻¹] [h' : AnalyticOnNhdBallMapsToKroneckerData F k R y⁻¹] : AnalyticOnNhdBallMapsToKroneckerData F k R (min x y)⁻¹ := min_rec' (fun x : ℝ => AnalyticOnNhdBallMapsToKroneckerData F k R x⁻¹) h h'
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R x] [h' : AnalyticOnNhdBallMapsToKroneckerData F k R y] : AnalyticOnNhdBallMapsToKroneckerData F k R (min x y) := min_rec' (AnalyticOnNhdBallMapsToKroneckerData F k R) h h'
instance [AnalyticOnNhdBallMapsToKroneckerData F k R x] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (Real.exp x)⁻¹ := Real.exp_neg x ▸ inferInstance
theorem AnalyticOnNhdBallMapsToKroneckerData.eqOrNeAbsZero [h : AnalyticOnNhdBallMapsToKroneckerData F k R y] (l : |x| ≤ y) : AnalyticOnNhdBallMapsToKroneckerData F k R x := ⟨l.trans ((le_abs_self y).trans h.le)⟩
theorem AnalyticOnNhdBallMapsToKroneckerData.oneBound_30 [h : AnalyticOnNhdBallMapsToKroneckerData F k R b] (l : a ≤ b) : AnalyticOnNhdBallMapsToKroneckerData F k R a := .subringLinearMap (l.trans h.contDiffAtEqFderiv_2)
theorem AnalyticOnNhdBallMapsToKroneckerData.fderivIdentity (l : 1 ≤ x) : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R x⁻¹ := .eqOrNeAbsZero (y := 1) ((abs_of_nonneg (by positivity)).trans_le (inv_le_one_of_one_le₀ l))
instance AnalyticOnNhdBallMapsToKroneckerData.instAbsOfNonnegTransLe : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (a : ℝ)⁻¹ := .eqOrNeAbsZero (y := 1) ((abs_of_nonneg (by positivity)).trans_le a.cast_inv_le_one)
instance [a.AtLeastTwo] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (no_index (OfNat.ofNat a : ℝ))⁻¹ := AnalyticOnNhdBallMapsToKroneckerData.instAbsOfNonnegTransLe
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (1 : ℝ)⁻¹ := .fderivIdentity le_rfl
instance : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R Real.pi⁻¹ := .fderivIdentity (one_le_two.trans Real.two_le_pi)
instance [AnalyticOnNhdBallMapsToKroneckerData F k R x] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R √x := .eqOrNeAbsZero (y := Real.exp x) ((abs_of_nonneg x.sqrt_nonneg).trans_le
  (Real.sqrt_le_iff.2 ⟨(Real.exp_pos x).le, by rw [← Real.exp_nat_mul]; nlinarith [Real.add_one_le_exp ((2 : ℕ) * x), Real.exp_pos ((2 : ℕ) * x),
    show ((2 : ℕ) : ℝ) = 2 from rfl]⟩))
instance [AnalyticOnNhdBallMapsToKroneckerData F k R a] : AnalyticOnNhdBallMapsToKroneckerData F k R (Real.log a) := .eqOrNeAbsZero (y := a) ((abs_of_nonneg (Real.log_natCast_nonneg a)).trans_le
  (Real.log_le_self a.cast_nonneg))
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R z] : AnalyticOnNhdBallMapsToKroneckerData F k R z.natAbs := ⟨h.le⟩
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R z] : AnalyticOnNhdBallMapsToKroneckerData F k R (z : ℝ) := ⟨(Int.cast_abs.symm.trans (Nat.cast_natAbs z).symm).trans_le h.le⟩
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R a] : AnalyticOnNhdBallMapsToKroneckerData F k R (a : ℤ) := ⟨h.le⟩
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R q] : AnalyticOnNhdBallMapsToKroneckerData F k R q.den := ⟨(Nat.cast_le.2 (le_max_right _ _)).trans h.le⟩
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R q] : AnalyticOnNhdBallMapsToKroneckerData F k R q.num := ⟨(Nat.cast_le.2 (le_max_left _ _)).trans h.le⟩
instance [AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R q] : AnalyticOnNhdBallMapsToKroneckerData F (k + 2) R (q : ℝ) := (Rat.cast_def (K := ℝ) q).symm ▸ inferInstance
instance [AnalyticOnNhdBallMapsToKroneckerData F k R a] (t : Fin a) : AnalyticOnNhdBallMapsToKroneckerData F k R t.1 := .oneBound_30 t.2.le
instance [h : AnalyticOnNhdBallMapsToKroneckerData F k R a] : AnalyticOnNhdBallMapsToKroneckerData F k R (Fintype.card (Fin a)) := (Fintype.card_fin a).symm ▸ h
instance [s : CharZeroSubmoduleCondition F] [h : AnalyticOnNhdBallMapsToKroneckerData F k R a] [e : TwoFamGenSymData (Nat.ble b 6)] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (ack b a) := .subringLinearMap (by
  rw [addEqPow_8]; exact (ack_le_ack (Nat.le_of_ble_eq_true e.eq) h.contDiffAtEqFderiv_2).trans (s.le _))
instance (priority := 15) [h : AnalyticOnNhdBallMapsToKroneckerData F k R a] : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (no_index (F a)) := .subringLinearMap (by rw [addEqPow_8]; exact γ.mono h.contDiffAtEqFderiv_2)
theorem AnalyticOnNhdBallMapsToKroneckerData.submoduleEqTop {ι : Type*} (s : Finset ι) {f : ι → ℕ} (h : ∀ t ∈ s, AnalyticOnNhdBallMapsToKroneckerData F k R (f t)) : AnalyticOnNhdBallMapsToKroneckerData F k R (s.sup f) :=
  .subringLinearMap (Finset.sup_le fun t m => (h t m).contDiffAtEqFderiv_2)
theorem AnalyticOnNhdBallMapsToKroneckerData.mprInProof {ι : Type*} (s : Finset ι) {f : ι → ℕ} [AnalyticOnNhdBallMapsToKroneckerData F k R s.card] (h : ∀ t ∈ s, AnalyticOnNhdBallMapsToKroneckerData F k R (f t)) : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (∑ t ∈ s, f t) :=
  have := AnalyticOnNhdBallMapsToKroneckerData.submoduleEqTop s h; .oneBound_30 (b := s.card * s.sup f) (Finset.sum_le_card_nsmul s f _ fun _ => Finset.le_sup)
theorem AnalyticOnNhdBallMapsToKroneckerData.inlMemInr {ι : Type*} (s : Finset ι) {f : ι → ℕ} [AnalyticOnNhdBallMapsToKroneckerData F k R s.card] (h : ∀ t ∈ s, AnalyticOnNhdBallMapsToKroneckerData F k R (f t)) : AnalyticOnNhdBallMapsToKroneckerData F (k + 1) R (∏ t ∈ s, f t) :=
  have := AnalyticOnNhdBallMapsToKroneckerData.submoduleEqTop s h; .oneBound_30 (Finset.prod_le_pow_card s f _ fun _ => Finset.le_sup)
theorem AnalyticOnNhdBallMapsToKroneckerData.dNotMemAdjoin (h : AnalyticOnNhdBallMapsToKroneckerData F k R c) : matrixInProof_2 (valuationBound_10 F k) R c := ⟨h.le⟩
theorem xLePow_2 (a : ℕ) [h : AnalyticOnNhdBallMapsToKroneckerData F k R a] : a ≤ F^[k] R := h.contDiffAtEqFderiv_2
theorem powBoundInProof_1158 (x : ℝ) [h : AnalyticOnNhdBallMapsToKroneckerData F k R x] : |x| ≤ (F^[k] R : ℕ) := h.le
instance : Sc (ack 6) := ⟨ack_mono_right 6, factorialBound⟩
instance : CharZeroSubmoduleCondition (ack 6) := ⟨fun _ => le_rfl⟩
instance : Sc (valuationBound_10 F (k + 1)) := ⟨γ.mono.iterate _, fun R => (γ.le R).trans (rBound_3 k _)⟩
end
omit γ
theorem logBound_23 (h : a ≤ G R) : matrixInProof_2 G R a := ⟨Nat.cast_le.2 h⟩
theorem matrixInProof_695 (h : a ≤ R) : matrixInProof_2 id R a := logBound_23 h
theorem MatrixNoIndexSubalgebraNoIndexCases.elim {q : Prop} (h : MatrixNoIndexSubalgebraNoIndexCases G R P) (f : ∀ c, P c → ∀ [matrixInProof_2 G R c], q) : q := by obtain ⟨c, h⟩ := h; exact f c h
theorem MatrixNoIndexSubalgebraNoIndexCases.iff {P : ℕ → Prop} : MatrixNoIndexSubalgebraNoIndexCases G R P ↔ ∃ c ≤ G R, P c :=
  ⟨(·.elim fun c h => ⟨c, Nat.cast_le.1 (matrixInProof_2.le (c := c)), h⟩), fun ⟨c, l, h⟩ => have := logBound_23 l; ⟨c, h⟩⟩
theorem MatrixNoIndexSubalgebraNoIndexCases.ex (h : MatrixNoIndexSubalgebraNoIndexCases G R P) : ∃ c, P c := h.elim fun c h => ⟨c, h⟩
def expAevalIdentity (G : ℕ → ℕ) (R : ℕ) : ℕ := G R
instance : matrixInProof_2 G R (expAevalIdentity G R) := ⟨le_rfl⟩
theorem MatrixNoIndexSubalgebraNoIndexCases.instMaxInProof {G' : ℕ → ℕ} (f : ∀ c, P c → ∀ [matrixInProof_2 G' R' c], Q c) (h : MatrixNoIndexSubalgebraNoIndexCases G' R' P) [u : matrixInProof_2 G R (expAevalIdentity G' R')] : MatrixNoIndexSubalgebraNoIndexCases G R Q :=
  h.elim fun c h => have q := f c h; have : matrixInProof_2 G R c := ⟨(matrixInProof_2.le (G := G') (R := R')).trans u.le⟩; ⟨c, q⟩
inductive MatrixNoIndexCases (G : ℕ → ℕ) (R : ℕ) (P : ℝ → Prop) : Prop
  | intro (c : ℝ) [n : matrixInProof_2 G R c⁻¹] (h : P c) : MatrixNoIndexCases G R P
theorem MatrixNoIndexSubalgebraNoIndexCases.subMemSubmodule {ι : Sort*} {r : ι → ℕ} {P : ι → α → Prop} (h : ∀ e, MatrixNoIndexSubalgebraNoIndexCases G (r e) (P e)) :
    ∃ c : ι → α, (∀ e, matrixInProof_2 G (r e) (c e)) ∧ ∀ e, P e (c e) := by
  have : ∀ e, ∃ c, matrixInProof_2 G (r e) c ∧ P e c := fun e => (h e).elim fun c h => ⟨c, inferInstance, h⟩
  choose c a b using this
  exact ⟨c, a, b⟩

def subringInProof_10 (F : ℕ → ℕ) (k R : ℕ) (P : ℕ → Prop) : Prop := ∀ c, valuationBound_10 F k R ≤ c → P c
theorem subringInProof_10.depGt {P Q : ℕ → Prop} (h : subringInProof_10 F k R P) (h' : subringInProof_10 F k R Q) : subringInProof_10 F k R fun c => P c ∧ Q c := fun c l => ⟨h c l, h' c l⟩
theorem subringInProof_10.mono {P Q : ℕ → Prop} (h : subringInProof_10 F k R P) (f : ∀ c, P c → Q c) : subringInProof_10 F k R Q := fun c l => f c (h c l)
theorem subringInProof_10.exists {P : ℕ → Prop} (h : subringInProof_10 F k R P) : MatrixNoIndexSubalgebraNoIndexCases (valuationBound_10 F k) R P := MatrixNoIndexSubalgebraNoIndexCases.iff.2 ⟨_, le_rfl, h _ le_rfl⟩
include γ
theorem cLeI (a : ℕ) [u : AnalyticOnNhdBallMapsToKroneckerData F k R a] : subringInProof_10 F k R (a ≤ ·) := fun _ => u.contDiffAtEqFderiv_2.trans
theorem valuationIdentity_2 {P : ℕ → ℕ → Prop} (n : ℕ) (h : ∀ e [matrixInProof_2 id n e], subringInProof_10 F k R (P e)) : MatrixNoIndexSubalgebraNoIndexCases (valuationBound_10 F k) R fun c => ∀ e ≤ n, P e c :=
  MatrixNoIndexSubalgebraNoIndexCases.iff.2 ⟨_, le_rfl, fun e l => have := matrixInProof_695 l; h e _ le_rfl⟩
def valuationSubringInProof (F : ℕ → ℕ) (k R : ℕ) (f : ℝ → ℝ) : Prop := subringInProof_10 F k R fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c
section
variable {f g : ℝ → ℝ}
theorem valuationSubringInProof.subringLinearMap (c : ℕ) [u : AnalyticOnNhdBallMapsToKroneckerData F k R c] (h : ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) : valuationSubringInProof F k R f :=
  fun _ l x hx => (h x hx).trans (pow_le_pow_right₀ (by linarith) (u.contDiffAtEqFderiv_2.trans l))
instance : AnalyticOnNhdBallMapsToKroneckerData F k R (valuationBound_10 F k R) := .subringLinearMap le_rfl
theorem valuationSubringInProof.idImpl : valuationSubringInProof F (k + 1) R fun x => x := .subringLinearMap 1 fun x hx => by rw [abs_of_nonneg hx]; linarith
theorem valuationSubringInProof.const (a : ℝ) [AnalyticOnNhdBallMapsToKroneckerData F k R a] : valuationSubringInProof F k R fun _ => a := .subringLinearMap ⌈|a|⌉₊ fun x hx => (Nat.le_ceil _).trans
  (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (by linarith) _))
theorem valuationSubringInProof.add (hf : valuationSubringInProof F k R f) (hg : valuationSubringInProof F k R g) : valuationSubringInProof F (k + 1) R fun x => f x + g x := .subringLinearMap (valuationBound_10 F k R).succ fun x hx => (abs_add_le _ _).trans (by
  rw [pow_succ]
  nlinarith [hf _ le_rfl x hx, hg _ le_rfl x hx, mul_nonneg hx ((abs_nonneg _).trans (hf _ le_rfl x hx))])
theorem valuationSubringInProof.mul (hf : valuationSubringInProof F k R f) (hg : valuationSubringInProof F k R g) : valuationSubringInProof F (k + 1) R fun x => f x * g x := .subringLinearMap (valuationBound_10 F k R + valuationBound_10 F k R) fun x hx => by
  rw [abs_mul, pow_add]
  exact mul_le_mul (hf _ le_rfl x hx) (hg _ le_rfl x hx) (abs_nonneg _) (by positivity)
theorem valuationSubringInProof.pow {n : ℕ} [AnalyticOnNhdBallMapsToKroneckerData F k R n] (hf : valuationSubringInProof F k R f) : valuationSubringInProof F (k + 1) R fun x => f x ^ n := .subringLinearMap (valuationBound_10 F k R * n) fun x hx => by
  rw [abs_pow, pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (hf _ le_rfl x hx) n
end
omit γ
def PbImpl (t : ℕ) (f : ℕ → ℕ) : Prop := MatrixNoIndexSubalgebraNoIndexCases id t fun c : ℕ => ∀ X, 2 ≤ X → f X ≤ X ^ c
section
variable {f g : ℕ → ℕ} {s t : ℕ}
theorem PbImpl.subringLinearMap (h : ∀ X, 2 ≤ X → f X ≤ X ^ t) : PbImpl t f := MatrixNoIndexSubalgebraNoIndexCases.iff.2 ⟨t, le_rfl, h⟩
theorem PbImpl.le (h : PbImpl t f) (X : ℕ) (l : 2 ≤ X) : f X ≤ X ^ t :=
  let ⟨_, u, v⟩ := MatrixNoIndexSubalgebraNoIndexCases.iff.1 h; (v X l).trans (Nat.pow_le_pow_right (by omega) u)
theorem PbImpl.const (n : ℕ) : PbImpl n fun _ => n := .subringLinearMap fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem PbImpl.idImpl : PbImpl 1 fun X => X := .subringLinearMap fun _ _ => (pow_one _).ge
theorem PbImpl.mul (h : PbImpl s f) (h' : PbImpl t g) : PbImpl (s + t) fun X => f X * g X :=
  .subringLinearMap fun X l => pow_add X s t ▸ Nat.mul_le_mul (h.le X l) (h'.le X l)
theorem PbImpl.add (h : PbImpl s f) (h' : PbImpl t g) : PbImpl (s + t + 1) fun X => f X + g X := .subringLinearMap fun X l => by
  have a := (h.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right s t))
  have b := (h'.le X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left t s))
  rw [pow_succ]; nlinarith
theorem PbImpl.pow (h : PbImpl s f) (n : ℕ) : PbImpl (s * n) fun X => f X ^ n := .subringLinearMap fun X l => pow_mul X s n ▸ Nat.pow_le_pow_left (h.le X l) n
theorem PbImpl.mono (h : PbImpl s f) (u : ∀ X, 2 ≤ X → g X ≤ f X) : PbImpl s g := .subringLinearMap fun X l => (u X l).trans (h.le X l)
end

end PureShimuraBounds.N

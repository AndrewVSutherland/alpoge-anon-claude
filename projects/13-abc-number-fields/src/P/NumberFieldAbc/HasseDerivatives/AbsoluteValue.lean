import P.NumberFieldAbc.HasseDerivatives.ArithmeticOneCondition
import P.NumberFieldAbc.HasseDerivatives.NumberFieldAbsoluteValueCondition

section

noncomputable section
namespace Arithmetic.One
open Polynomial

namespace CharZeroIsAlgClosedCondition_12

variable {L : Type} [Field L] (w : AbsoluteValue L ℝ)

def multisetInProof_2 (b : L) : L[X] := C (b / (b - 1)) + C (-(b - 1)⁻¹) * X

theorem coeffLeMul_3 {P : L[X]} {M : ℝ} (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L}
    (ha : w a ≤ 2)
    (hc : w c ≤ 1) (i : ℕ) : w (((C a + C c * X) * P).coeff i) ≤ 3 * M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ 2 * M := by
    rw [map_mul]; exact mul_le_mul ha (hP i) (w.nonneg _) (by norm_num)
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  calc _ ≤ w (a * P.coeff i) + w (c * (X * P).coeff i) := w.add_le _ _
    _ ≤ 2 * M + M := add_le_add h1 h2
    _ = 3 * M := by ring

theorem coeffLeM (hw : IsNonarchimedean w) {P : L[X]} {M : ℝ}
    (hP : ∀ i, w (P.coeff i) ≤ M) {a c : L} (ha : w a ≤ 1) (hc : w c ≤ 1) (i : ℕ) :
    w (((C a + C c * X) * P).coeff i) ≤ M := by
  have hM : 0 ≤ M := (w.nonneg _).trans (hP 0)
  rw [add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_C_mul]
  have h1 : w (a * P.coeff i) ≤ M := by
    rw [map_mul]
    calc w a * w (P.coeff i) ≤ 1 * M := mul_le_mul ha (hP i) (w.nonneg _) zero_le_one
      _ = M := one_mul M
  have h2 : w (c * (X * P).coeff i) ≤ M := by
    rw [map_mul]
    cases i with
    | zero => simp [hM]
    | succ j =>
      rw [coeff_X_mul]
      calc w c * w (P.coeff j) ≤ 1 * M := mul_le_mul hc (hP j) (w.nonneg _) zero_le_one
        _ = M := one_mul M
  exact (hw _ _).trans (max_le h1 h2)

theorem subLeOne_3 {b : L} (hb : 1 ≤ w (b - 1)) : w (-(b - 1)⁻¹) ≤ 1 := by
  rw [AbsoluteValue.map_neg, map_inv₀]
  exact inv_le_one_of_one_le₀ hb

theorem subNeZero_6 {b : L} (hb : 1 ≤ w (b - 1)) : b - 1 ≠ 0 := by
  intro h
  rw [h, map_zero] at hb
  norm_num at hb

theorem subEqAdd_3 {b : L} (hb : b - 1 ≠ 0) : b / (b - 1) = 1 + (b - 1)⁻¹ := by
  field_simp
  ring

theorem subBound_31 {b : L} (hb : 1 ≤ w (b - 1)) : w (b / (b - 1)) ≤ 2 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  calc _ ≤ w 1 + w (b - 1)⁻¹ := w.add_le _ _
    _ ≤ 1 + 1 := by rw [map_one]; exact add_le_add le_rfl h
    _ = 2 := by norm_num

theorem subLeOne_2 (hw : IsNonarchimedean w) {b : L} (hb : 1 ≤ w (b - 1)) :
    w (b / (b - 1)) ≤ 1 := by
  rw [subEqAdd_3 (subNeZero_6 w hb)]
  have h := subLeOne_3 w hb
  rw [AbsoluteValue.map_neg] at h
  exact (hw _ _).trans (max_le (map_one w).le h)

theorem prodLeMultiset_3 (s : Multiset L) (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetInProof_2).prod.coeff i) ≤ 3 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm _ (3 : ℝ)]
    exact coeffLeMul_3 w ih' (subBound_31 w hb) (subLeOne_3 w hb) i

theorem prodLeOne_3 (hw : IsNonarchimedean w) (s : Multiset L)
    (hs : ∀ b ∈ s, 1 ≤ w (b - 1)) :
    ∀ i, w ((s.map multisetInProof_2).prod.coeff i) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro i
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    intro i
    have hb := hs b (Multiset.mem_cons_self b s)
    have ih' := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact coeffLeM w hw ih' (subLeOne_2 w hw hb)
        (subLeOne_3 w hb) i

theorem subEqMul_3 {b : L} (hb : b - 1 ≠ 0) : X - C b = C (1 - b) * multisetInProof_2 b := by
  have h1 : (1 - b) * (b / (b - 1)) = -b := by field_simp; ring
  have h2 : (1 - b) * (-(b - 1)⁻¹) = 1 := by field_simp; ring
  rw [multisetInProof_2, mul_add, ← mul_assoc, ← C_mul, ← C_mul, h1, h2, C_neg, C_1, one_mul]
  ring

theorem prodIdentity_32 (s : Multiset L) (hs : ∀ b ∈ s, b - 1 ≠ 0) :
    (s.map fun b => X - C b).prod = C ((s.map fun b => 1 - b).prod) *
        (s.map multisetInProof_2).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih fun x hx => hs x (Multiset.mem_cons_of_mem hx),
      subEqMul_3 (hs b (Multiset.mem_cons_self b s)), Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, C_mul]
    ring

theorem evalEqOne_3 {b : L} (hb : b - 1 ≠ 0) : (multisetInProof_2 b).eval 1 = 1 := by
  simp only [multisetInProof_2, eval_add, eval_C, eval_mul, eval_X, mul_one]
  field_simp
  ring

theorem dEqEval [IsAlgClosed L] {D : L[X]} (hD : ∀ b ∈ D.roots, b - 1 ≠ 0) :
    D = C (D.eval 1) * (D.roots.map multisetInProof_2).prod := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := D))
  rw [prodIdentity_32 D.roots hD, ← mul_assoc, ← C_mul] at hsplit
  have honeImpl : ((D.roots.map multisetInProof_2).prod).eval 1 = 1 := by
    rw [eval_multiset_prod, Multiset.map_map]
    have hmapImpl : D.roots.map (eval 1 ∘ multisetInProof_2) = D.roots.map fun _ => (1 : L) :=
      Multiset.map_congr rfl fun b hb => evalEqOne_3 (hD b hb)
    rw [hmapImpl]
    simp
  have heval : D.eval 1 = D.leadingCoeff * (D.roots.map fun b => 1 - b).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, honeImpl, mul_one]
  rw [heval]
  exact hsplit.symm

theorem factorialBound_23 [CharZero L] (hw : ∀ m : ℕ, w (m : L) ≤ 1) {k n : ℕ} (hk : 1 ≤ k)
    (hknImpl : k ≤ n) :
    (w (k : L))⁻¹ ≤ (w (n.factorial : L))⁻¹ := by
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hk hknImpl
  have hk0Impl : 0 < w (k : L) := w.pos (Nat.cast_ne_zero.mpr (by omega))
  apply inv_anti₀ (w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
  rw [hm, Nat.cast_mul, map_mul]
  calc w (k : L) * w (m : L) ≤ w (k : L) * 1 := mul_le_mul_of_nonneg_left (hw m) hk0Impl.le
    _ = w (k : L) := mul_one _

theorem maxBound_19 [CharZero L] {k n : ℕ} (hk : 1 ≤ k) (hknImpl : k ≤ n) :
    (w (k : L))⁻¹ ≤ max 1 (w (n.factorial : L))⁻¹ := by
  by_cases hb : ∀ m : ℕ, w (m : L) ≤ 1
  · exact (factorialBound_23 w hb hk hknImpl).trans (le_max_right _ _)
  · refine le_max_of_le_left (inv_le_one_of_one_le₀ ?_)
    let f : AbsoluteValue ℚ ℝ := w.comp (algebraMap ℚ L).injective
    have hf : ∀ m : ℕ, f m = w (m : L) := fun m => by simp [f]
    have hnb : ¬ ∀ m : ℕ, f m ≤ 1 := by simpa [hf] using hb
    rcases (show k = 1 ∨ 1 < k by omega) with rfl | h1
    · simp
    · rw [← hf]
      exact (Rat.AbsoluteValue.one_lt_of_not_bounded hnb h1).le

theorem powBoundInProof_501 (n : ℕ) : ((n : ℝ) + 1) * 3 ^ n ≤ 4 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h3 : (3 : ℝ) ^ (n + 1) ≤ 4 ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    push_cast
    calc ((n : ℝ) + 1 + 1) * 3 ^ (n + 1) = 3 * (((n : ℝ) + 1) * 3 ^ n) + 3 ^ (n + 1) := by ring
      _ ≤ 3 * 4 ^ (n + 1) + 4 ^ (n + 1) := by gcongr
      _ = 4 ^ (n + 1 + 1) := by ring

theorem powBoundInProof_427 (n : ℕ) : (n : ℝ) * 3 ^ (n - 1) ≤ 4 ^ n := by
  cases n with
  | zero => simp
  | succ n => simpa using powBoundInProof_501 n

theorem powBoundInProof_84 (n : ℕ) : (3 : ℝ) ^ (n - 1) ≤ 4 ^ n :=
  calc (3 : ℝ) ^ (n - 1) ≤ 4 ^ (n - 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 4 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)

theorem coeffEqRange_2 {G : L[X]} {n : ℕ} (hdegImpl : G.natDegree ≤ n) (h1 : G.eval 1 = 0) :
    G.coeff 0 = -∑ i ∈ Finset.range n, G.coeff (i + 1) := by
  rw [eval_eq_sum_range' (n := n + 1) (by omega)] at h1
  simp only [one_pow, mul_one] at h1
  rw [Finset.sum_range_succ'] at h1
  linear_combination h1

theorem coeffEqDerivative_4 [CharZero L] (G : L[X]) (j : ℕ) :
    G.coeff (j + 1) = (derivative G).coeff j * (((j + 1 : ℕ) : L))⁻¹ := by
  have hj : ((j + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  rw [coeff_derivative]
  push_cast at hj ⊢
  field_simp

end CharZeroIsAlgClosedCondition_12

open CharZeroIsAlgClosedCondition_12 in
theorem hcritDerivative : CharZeroIsAlgClosedCondition_12 := by
  intro L _ _ _ w G n k hdegImpl h1 hcrit
  set D := derivative G
  have hD0 : D ≠ 0 := by
    intro h
    have h' := hcrit 1 (by rw [h, eval_zero])
    rw [sub_self, map_zero] at h'
    norm_num at h'
  have hroots : ∀ b ∈ D.roots, 1 ≤ w (b - 1) := fun b hb => hcrit b ((mem_roots hD0).1 hb)
  have hfac := dEqEval (D := D) fun b hb => subNeZero_6 w (hroots b hb)
  have hcard : Multiset.card D.roots ≤ n - 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree]
    exact (natDegree_derivative_le G).trans (Nat.sub_le_sub_right hdegImpl 1)
  set c := w (D.eval 1)
  set B := max 1 (w (n.factorial : L))⁻¹
  have hc0 : 0 ≤ c := w.nonneg _
  have hB0 : 0 ≤ B := le_max_of_le_left zero_le_one
  have hF0 : 0 ≤ (w (n.factorial : L))⁻¹ := inv_nonneg.mpr (w.nonneg _)
  have hDrestrict : ∀ j, w (D.coeff j) ≤ c * 3 ^ (n - 1) := by
    intro j
    rw [hfac, coeff_C_mul, map_mul]
    refine mul_le_mul_of_nonneg_left ((prodLeMultiset_3 w _ hroots j).trans ?_) hc0
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hLamIdentity_13 : IsNonarchimedean w → ∀ j, w (D.coeff j) ≤ c := by
    intro hw j
    rw [hfac, coeff_C_mul, map_mul]
    calc _ ≤ c * 1 := mul_le_mul_of_nonneg_left (prodLeOne_3 w hw _ hroots j) hc0
      _ = c := mul_one c
  have hpos : ∀ j, w (G.coeff (j + 1)) ≤ c * 3 ^ (n - 1) * B := by
    intro j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      exact mul_le_mul (hDrestrict j) (maxBound_19 w (by omega) hj)
          (inv_nonneg.mpr (w.nonneg _))
        (mul_nonneg hc0 (by positivity))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  have injectivePos_2 : IsNonarchimedean w → ∀ j, w (G.coeff (j + 1)) ≤ c * (w (n.factorial : L))⁻¹ := by
    intro hw j
    by_cases hj : j + 1 ≤ n
    · rw [coeffEqDerivative_4, map_mul, map_inv₀]
      have hnatImpl : ∀ m : ℕ, w (m : L) ≤ 1 := fun m => hw.apply_natCast_le_one (by simp) (by simp)
      exact mul_le_mul (hLamIdentity_13 hw j) (factorialBound_23 w hnatImpl (by omega) hj)
          (inv_nonneg.mpr (w.nonneg _)) hc0
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      positivity
  constructor
  · cases k with
    | zero =>
      rw [coeffEqRange_2 hdegImpl h1, AbsoluteValue.map_neg]
      calc _ ≤ ∑ i ∈ Finset.range n, w (G.coeff (i + 1)) := w.sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, c * 3 ^ (n - 1) * B := Finset.sum_le_sum fun i _ => hpos i
        _ = ((n : ℝ) * 3 ^ (n - 1)) * B * c := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundInProof_427 n
    | succ j =>
      calc _ ≤ c * 3 ^ (n - 1) * B := hpos j
        _ = 3 ^ (n - 1) * B * c := by ring
        _ ≤ 4 ^ n * B * c := by gcongr; exact powBoundInProof_84 n
  · intro hw
    cases k with
    | zero =>
      rw [coeffEqRange_2 hdegImpl h1, AbsoluteValue.map_neg, mul_comm]
      refine Finset.sum_induction _ (fun x => w x ≤ c * (w (n.factorial : L))⁻¹) ?_ ?_ ?_
      · exact fun a b ha hb => (hw a b).trans (max_le ha hb)
      · rw [map_zero]; positivity
      · exact fun i _ => injectivePos_2 hw i
    | succ j => rw [mul_comm]; exact injectivePos_2 hw j

end Arithmetic.One

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.SymbolBound

namespace NumberFieldAbsoluteValueCondition_3

open UniformSpace

def absoluteValueInProof_2 {K L : Type*} [NormedField K] [Field L] [Algebra K L]
    (f : MulAlgebraNorm K L) : AbsoluteValue L ℝ where
  toFun := f
  map_mul' := map_mul f
  nonneg' := apply_nonneg f
  eq_zero' _ := map_eq_zero_iff_eq_zero f
  add_le' := map_add_le_add f

theorem isNonarchimedeanAbsoluteValue {L : Type*} [Field L] [DecidableEq L] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue L ℝ) := by
  intro x y
  by_cases hx : x = 0
  · simp [hx]
  · rw [AbsoluteValue.trivial_apply hx]
    by_cases hxy : x + y = 0
    · simp [hxy]
    · rw [AbsoluteValue.trivial_apply hxy]
      exact le_max_left _ _

theorem isNonarchimedeanIdentity_2 {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : ¬ w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  classical
  refine ⟨AlgebraicClosure F, inferInstance,
    (RingHom.charZero_iff (algebraMap F (AlgebraicClosure F)).injective).mp inferInstance,
        inferInstance,
    algebraMap F (AlgebraicClosure F), AbsoluteValue.trivial, isNonarchimedeanAbsoluteValue, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · rw [AbsoluteValue.trivial_apply ((map_ne_zero _).mpr hz),
        AbsoluteValue.not_isNontrivial_apply hw hz]

theorem isUltrametricDistCompletion {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) :
    IsUltrametricDist w.Completion := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a b =>
    rw [← Completion.coe_add, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
    exact hw a.ofAbs b.ofAbs

theorem isNonarchimedeanIdentity {F : Type} [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w)
    (hnt : w.IsNontrivial) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
        (w' : AbsoluteValue L ℝ),
      IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z := by
  have : IsUltrametricDist w.Completion := isUltrametricDistCompletion w hw
  obtain ⟨x, hx⟩ := hnt.exists_abv_gt_one
  have hnorm : ‖((WithAbs.toAbs w x : WithAbs w) : w.Completion)‖ = w x := by
    rw [Completion.norm_coe, WithAbs.norm_toAbs_eq]
  let _ : NontriviallyNormedField w.Completion := NontriviallyNormedField.ofNormNeOne
    ⟨_, norm_ne_zero_iff.mp (by rw [hnorm]; linarith), by rw [hnorm]; exact hx.ne'⟩
  let ι : F →+* AlgebraicClosure w.Completion := (algebraMap w.Completion _).comp
    (Completion.coeRingHom.comp (WithAbs.equiv w).symm.toRingHom)
  refine ⟨AlgebraicClosure w.Completion, inferInstance,
      (RingHom.charZero_iff ι.injective).mp inferInstance,
    inferInstance, ι, absoluteValueInProof_2 (spectralMulAlgNorm w.Completion _),
    isNonarchimedean_spectralNorm, fun z => ?_⟩
  change spectralNorm w.Completion _ (algebraMap w.Completion _ _) = w z
  rw [spectralNorm_extends]
  exact (Completion.norm_coe _).trans (WithAbs.norm_toAbs_eq w z)

end NumberFieldAbsoluteValueCondition_3

open NumberFieldAbsoluteValueCondition_3 in
theorem isNontrivialInProof : NumberFieldAbsoluteValueCondition_3 := by
  intro F _ _ w hw
  by_cases hnt : w.IsNontrivial
  · exact isNonarchimedeanIdentity w hw hnt
  · exact isNonarchimedeanIdentity_2 w hnt

end Arithmetic.Variants.Toolkit.SymbolBound

end

end

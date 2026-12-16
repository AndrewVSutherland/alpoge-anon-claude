import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition2
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.PeriodLattices.IdealCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

open UpperHalfPlane
open scoped MatrixGroups

abbrev AlgebraicNumbersIsCMCondition : Type := Matrix (Fin 2) (Fin 2) ℤ

theorem gcdEq {a b c d a' b' c' d' : ℤ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    (!![a, b; c, d] : AlgebraicNumbersIsCMCondition) = !![a', b'; c', d'] := by rw [h1, h2, h3, h4]

theorem kDvdMul_2 {A : AlgebraicNumbersIsCMCondition} (B : AlgebraicNumbersIsCMCondition) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (B * A) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l j) _

theorem kDvdMul {A : AlgebraicNumbersIsCMCondition} (B : AlgebraicNumbersIsCMCondition) {k : ℤ} (h : ∀ i j, k ∣ A i j) : ∀ i j, k ∣ (A * B) i j :=
  fun i j => by rw [Matrix.mul_apply]; exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_left (h i l) _

theorem subgroupCondition_7 (γ : SL(2, ℤ)) {A : AlgebraicNumbersIsCMCondition} (h : SubgroupCondition A) : SubgroupCondition ((γ : AlgebraicNumbersIsCMCondition) * A) := by
  intro k hk
  refine h k ?_
  have e : ((γ⁻¹ : SL(2, ℤ)) : AlgebraicNumbersIsCMCondition) * ((γ : AlgebraicNumbersIsCMCondition) * A) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  rw [← e]; exact kDvdMul_2 _ hk

theorem subgroupCondition_6 (γ : SL(2, ℤ)) {A : AlgebraicNumbersIsCMCondition} (h : SubgroupCondition A) : SubgroupCondition (A * (γ : AlgebraicNumbersIsCMCondition)) := by
  intro k hk
  refine h k ?_
  have e : (A * (γ : AlgebraicNumbersIsCMCondition)) * ((γ⁻¹ : SL(2, ℤ)) : AlgebraicNumbersIsCMCondition) = A := by
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rw [← e]; exact kDvdMul _ hk

theorem subgroupCondition_5 (N : ℤ) : SubgroupCondition (ringHomEqSupport N) := fun k h => isUnit_of_dvd_one (by simpa [ringHomEqSupport] using h 1 1)

theorem existsIsCoprime (e b d : ℤ) (hd : 0 < d) (he : 0 < e)
    (h : ∀ k : ℤ, k ∣ e → k ∣ b → k ∣ d → IsUnit k) : ∃ x : ℤ, IsCoprime (e * x + b) d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m := ⟨d.toNat, (Int.toNat_of_nonneg hd.le).symm⟩
  have hm : 0 < m := by exact_mod_cast hd
  have : NeZero m := ⟨hm.ne'⟩
  have hn0Impl : 0 < Int.gcd e m := Int.gcd_pos_of_ne_zero_left _ he.ne'
  have : NeZero (Int.gcd e m) := ⟨hn0Impl.ne'⟩
  have hnm : Int.gcd e m ∣ m := by
    have : ((Int.gcd e m : ℕ) : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_right _ _
    exact_mod_cast this
  have hbnImpl : IsCoprime b (Int.gcd e m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hk := h (Int.gcd b (Int.gcd e m)) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
      (Int.gcd_dvd_left _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _))
    rw [Int.isUnit_iff] at hk
    omega
  have hx0 : (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) = b % (Int.gcd e m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hn0Impl.ne'))
  have hCoprimeEqBy_2 : Nat.Coprime (b % (Int.gcd e m : ℤ)).toNat (Int.gcd e m) := by
    rw [← Nat.isCoprime_iff_coprime, hx0, Int.emod_def]
    rw [sub_eq_add_neg, ← mul_neg]
    exact hbnImpl.add_mul_left_left _
  obtain ⟨v, hvImpl⟩ := ZMod.unitsMap_surjective hnm (ZMod.unitOfCoprime _ hCoprimeEqBy_2)
  have hy : Nat.Coprime (v : ZMod m).val m := ZMod.val_coe_unit_coprime v
  have hyx : (((v : ZMod m).val : ℕ) : ZMod (Int.gcd e m)) = (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ZMod (Int.gcd e m)) := by
    have := congrArg Units.val hvImpl
    rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [ZMod.natCast_val]; exact this
  have hRangeNotMem : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - b := by
    have h1 : (Int.gcd e m : ℤ) ∣ ((v : ZMod m).val : ℤ) - (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) := by
      refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ?_
      push_cast; exact hyx.symm
    have h2 : (Int.gcd e m : ℤ) ∣ (((b % (Int.gcd e m : ℤ)).toNat : ℕ) : ℤ) - b :=
      ⟨-(b / (Int.gcd e m : ℤ)), by rw [hx0, Int.emod_def]; ring⟩
    have := dvd_add h1 h2; rwa [sub_add_sub_cancel] at this
  obtain ⟨k, hk⟩ := hRangeNotMem
  refine ⟨Int.gcdA e m * k, ?_⟩
  have hbz := Int.gcd_eq_gcd_ab e m
  have h3 : e * (Int.gcdA e m * k) + b = ((v : ZMod m).val : ℤ) + (m : ℤ) * (-(Int.gcdB e m * k)) := by
    linear_combination (-1 : ℤ) * hk + (-k) * hbz
  rw [h3, IsCoprime.add_mul_left_left_iff]
  exact Nat.isCoprime_iff_coprime.mpr hy

end JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

namespace JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

open UpperHalfPlane
open scoped MatrixGroups

theorem aIdentity_130 (A : AlgebraicNumbersIsCMCondition) (h : A.det = 1) : ∃ γ : SL(2, ℤ), (γ : AlgebraicNumbersIsCMCondition) = A := ⟨⟨A, h⟩, rfl⟩

theorem detIdentity_98 (g : AlgebraicNumbersIsCMCondition) (hg : SubgroupCondition g) (hN : 0 < g.det) :
    ∃ γ γ' : SL(2, ℤ), g = (γ' : AlgebraicNumbersIsCMCondition) * ringHomEqSupport g.det * (γ : AlgebraicNumbersIsCMCondition) := by
  set N := g.det with hXIdentity_2
  have hpr : ¬ (g 0 0 = 0 ∧ g 1 0 = 0) := by
    rintro ⟨h1, h2⟩
    rw [hXIdentity_2, Matrix.det_fin_two, h1, h2] at hN; simp at hN
  have hg0 : 0 < Int.gcd (g 0 0) (g 1 0) := by
    rcases Nat.eq_zero_or_pos (Int.gcd (g 0 0) (g 1 0)) with h | h
    · exact absurd (Int.gcd_eq_zero_iff.mp h) hpr
    · exact h
  set e : ℤ := (Int.gcd (g 0 0) (g 1 0) : ℤ) with he
  have he0 : 0 < e := by rw [he]; exact_mod_cast hg0
  obtain ⟨p', hp⟩ := Int.gcd_dvd_left (g 0 0) (g 1 0)
  obtain ⟨r', hr⟩ := Int.gcd_dvd_right (g 0 0) (g 1 0)
  rw [← he] at hp hr
  have hbz := Int.gcd_eq_gcd_ab (g 0 0) (g 1 0)
  rw [← he] at hbz
  set s := Int.gcdA (g 0 0) (g 1 0)
  set t := Int.gcdB (g 0 0) (g 1 0)
  have hB : s * p' + t * r' = 1 := by
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination (-s) * hp + (-t) * hr - hbz
  obtain ⟨hValuePos_30, hValueNonneg_24⟩ := aIdentity_130 !![s, t; -r', p'] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  obtain ⟨gcdInProof_4, hAIdentityMatrix_2⟩ := aIdentity_130 !![p', -t; r', s] (by rw [Matrix.det_fin_two_of]; linear_combination hB)
  set b := s * g 0 1 + t * g 1 1
  set d := -r' * g 0 1 + p' * g 1 1
  have hA : (hValuePos_30 : AlgebraicNumbersIsCMCondition) * g = !![e, b; 0, d] := by
    conv_lhs => rw [Matrix.eta_fin_two g]
    rw [hValueNonneg_24, Matrix.mul_fin_two]
    exact gcdEq (by linear_combination s * hp + t * hr + e * hB) rfl
      (by linear_combination (-r') * hp + p' * hr) rfl
  have hNdImpl : N = e * d := by
    have h := congrArg Matrix.det hA
    rw [Matrix.det_mul, hValuePos_30.prop, one_mul, Matrix.det_fin_two_of] at h
    rw [hXIdentity_2, h]; ring
  have hd0Impl : 0 < d := by
    rw [hNdImpl] at hN; exact pos_of_mul_pos_right hN he0.le
  have absoluteValueInProof_13 : SubgroupCondition (!![e, b; 0, d] : AlgebraicNumbersIsCMCondition) := hA ▸ subgroupCondition_7 hValuePos_30 hg
  obtain ⟨x, hx⟩ := existsIsCoprime e b d hd0Impl he0 (fun k h1 h2 h3 => absoluteValueInProof_13 k (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]))
  obtain ⟨u, s', hus⟩ := hx
  obtain ⟨gcdInProof_2, hSubMemIdeal_2⟩ := aIdentity_130 !![x, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨gcdInProof_5, hAIdentityMatrix⟩ := aIdentity_130 !![0, 1; -1, x] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨gcdInProof_3, vecMulVecInProof⟩ := aIdentity_130 !![e * x + b, -s'; d, u] (by rw [Matrix.det_fin_two_of]; linear_combination hus)
  obtain ⟨subringInProof_5, hValuationIdentity_2⟩ := aIdentity_130 !![0, -1; 1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨matrixSubmoduleZMod_3, isIntegralInProof_185⟩ := aIdentity_130 !![0, 1; -1, 0] (by rw [Matrix.det_fin_two_of]; ring)
  obtain ⟨T', hT'⟩ := aIdentity_130 !![1, -(u * e); 0, 1] (by rw [Matrix.det_fin_two_of]; ring)
  have h1 : (gcdInProof_4 : AlgebraicNumbersIsCMCondition) * (hValuePos_30 : AlgebraicNumbersIsCMCondition) = 1 := by
    rw [hAIdentityMatrix_2, hValueNonneg_24, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact gcdEq (by linear_combination hB) (by ring) (by ring) (by linear_combination hB)
  have h2 : (gcdInProof_2 : AlgebraicNumbersIsCMCondition) * (gcdInProof_5 : AlgebraicNumbersIsCMCondition) = 1 := by
    rw [hSubMemIdeal_2, hAIdentityMatrix, Matrix.mul_fin_two, Matrix.one_fin_two]
    exact gcdEq (by ring) (by ring) (by ring) (by ring)
  have h3 : (!![e, b; 0, d] : AlgebraicNumbersIsCMCondition) * (gcdInProof_2 : AlgebraicNumbersIsCMCondition) =
      (gcdInProof_3 : AlgebraicNumbersIsCMCondition) * ((subringInProof_5 : AlgebraicNumbersIsCMCondition) * ringHomEqSupport N * (matrixSubmoduleZMod_3 : AlgebraicNumbersIsCMCondition) * (T' : AlgebraicNumbersIsCMCondition)) := by
    rw [hSubMemIdeal_2, vecMulVecInProof, hValuationIdentity_2, isIntegralInProof_185, hT', ringHomEqSupport]
    simp only [Matrix.mul_fin_two]
    exact gcdEq (by ring) (by linear_combination e * hus + s' * hNdImpl) (by ring)
      (by linear_combination (-u) * hNdImpl)
  refine ⟨matrixSubmoduleZMod_3 * T' * gcdInProof_5, gcdInProof_4 * gcdInProof_3 * subringInProof_5, ?_⟩
  calc g = ((gcdInProof_4 : AlgebraicNumbersIsCMCondition) * (hValuePos_30 : AlgebraicNumbersIsCMCondition)) * g * ((gcdInProof_2 : AlgebraicNumbersIsCMCondition) * (gcdInProof_5 : AlgebraicNumbersIsCMCondition)) := by
        rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    _ = (gcdInProof_4 : AlgebraicNumbersIsCMCondition) * (((hValuePos_30 : AlgebraicNumbersIsCMCondition) * g) * (gcdInProof_2 : AlgebraicNumbersIsCMCondition)) * (gcdInProof_5 : AlgebraicNumbersIsCMCondition) := by
        simp only [Matrix.mul_assoc]
    _ = (gcdInProof_4 : AlgebraicNumbersIsCMCondition) * ((gcdInProof_3 : AlgebraicNumbersIsCMCondition) * ((subringInProof_5 : AlgebraicNumbersIsCMCondition) * ringHomEqSupport N * (matrixSubmoduleZMod_3 : AlgebraicNumbersIsCMCondition) * (T' : AlgebraicNumbersIsCMCondition))) * (gcdInProof_5 : AlgebraicNumbersIsCMCondition) := by
        rw [hA, h3]
    _ = _ := by simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

end JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

namespace JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

theorem powNeg {τ : ℂ} (hτ : 0 < τ.im) {a b c : ℤ} (ha : a ≠ 0)
    (hq : (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0) : b ^ 2 - 4 * a * c < 0 := by
  have h1 : ((2 * a : ℂ) * τ + b) ^ 2 = ((b ^ 2 - 4 * a * c : ℤ) : ℂ) := by
    push_cast; linear_combination (4 * (a : ℂ)) * hq
  have himImpl : ((2 * a : ℂ) * τ + b).im = 2 * a * τ.im := by simp [Complex.mul_im]
  have e1 : (((2 * a : ℂ) * τ + b) ^ 2).im = 0 := by rw [h1, Complex.intCast_im]
  have e2 : (((2 * a : ℂ) * τ + b) ^ 2).re = ((b ^ 2 - 4 * a * c : ℤ) : ℝ) := by
    rw [h1, Complex.intCast_re]
  rw [sq, Complex.mul_im] at e1
  rw [sq, Complex.mul_re] at e2
  have hwi : ((2 * a : ℂ) * τ + b).im ≠ 0 := by
    rw [himImpl]; have : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    exact mul_ne_zero (mul_ne_zero two_ne_zero this) hτ.ne'
  have hwr : ((2 * a : ℂ) * τ + b).re = 0 := by
    have : 2 * ((2 * a : ℂ) * τ + b).re * ((2 * a : ℂ) * τ + b).im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hwi
  have : ((b ^ 2 - 4 * a * c : ℤ) : ℝ) < 0 := by
    rw [← e2, hwr]; nlinarith [mul_self_pos.mpr hwi]
  exact_mod_cast this

theorem hprimPowNeg : JInvariantUnlikelyIntersections.J.IsUnitDetConditionCondition := by
  intro τ a b c κ hτ ha hq hprim hk
  have hD := powNeg hτ ha hq
  have hdetImpl := matrixEqAdd_15 a b c κ
  obtain ⟨P, hP⟩ : ∃ P, P = a * c := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = κ * κ := ⟨_, rfl⟩
  have hi : 2 ≤ (matrixInProof_407 a b c κ).det ∧ |b ^ 2 - 4 * a * c| ≤ 4 * (matrixInProof_407 a b c κ).det ∧
      (matrixInProof_407 a b c κ).det ≤ |b ^ 2 - 4 * a * c| := by
    rw [abs_of_neg hD, hdetImpl]
    rcases hk with hk | hk
    · have hb : b = 2 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 4 - 8 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 2 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
    · have hb : b = 3 - 2 * κ := by omega
      have e1 : b ^ 2 - 4 * a * c = 9 - 12 * κ + 4 * Q - 4 * P := by rw [hb, hP, hQ]; ring
      have e2 : κ * (κ + b) + a * c = 3 * κ - Q + P := by rw [hb, hP, hQ]; ring
      rw [e1] at hD ⊢; rw [e2]; omega
  refine ⟨⟨by omega, ?_⟩, ?_, ?_, hi.2.2⟩
  · simp only [matrixInProof_407, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; linear_combination (-1 : ℂ) * hq
  · intro d hd
    have h00Impl := hd 0 0; have h01Impl := hd 0 1; have h10Impl := hd 1 0; have h11Impl := hd 1 1
    simp only [matrixInProof_407, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h00Impl h01Impl h10Impl h11Impl
    refine hprim d h10Impl ?_ (dvd_neg.mp h01Impl)
    have := dvd_sub h11Impl h00Impl; rwa [add_sub_cancel_left] at this
  · rw [max_le_iff]
    constructor
    · exact_mod_cast hi.1
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by linarith [hi.2.1] : |b ^ 2 - 4 * a * c| ≤ (matrixInProof_407 a b c κ).det * 4)

end JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

namespace JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

open UpperHalfPlane
open scoped MatrixGroups

theorem matrixDetMul_2 {g h : AlgebraicNumbersIsCMCondition} {z w u : ℂ} (h1 : DetCondition g z w) (h2 : DetCondition h w u) : DetCondition (h * g) z u := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h2.1 h1.1, ?_⟩
  have e1 := h1.2; have e2 := h2.2
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  linear_combination ((h 0 0 : ℂ) - u * (h 1 0 : ℂ)) * e1 +
    ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) * e2

theorem addNeZero_9 {g : AlgebraicNumbersIsCMCondition} {z : ℂ} (hz : 0 < z.im) (hdetImpl : g.det ≠ 0) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h0
  have i0 := congrArg Complex.im h0
  simp at i0
  have hc : g 1 0 = 0 := by
    rcases i0 with i0 | i0
    · exact_mod_cast i0
    · linarith
  have hd : (g 1 1 : ℂ) = 0 := by rw [hc] at h0; simpa using h0
  have hd' : g 1 1 = 0 := by exact_mod_cast hd
  rw [Matrix.det_fin_two, hc, hd'] at hdetImpl; simp at hdetImpl

theorem denNeZero {g : AlgebraicNumbersIsCMCondition} {z w : ℂ} (hz : 0 < z.im) (h : DetCondition g z w) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := addNeZero_9 hz h.1.ne'

theorem wIdentity_68 {g : AlgebraicNumbersIsCMCondition} {z w w' : ℂ} (hz : 0 < z.im) (h : DetCondition g z w) (h' : DetCondition g z w') :
    w = w' := by
  have hd := denNeZero hz h
  have e : w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) = w' * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) := by
    rw [← h.2, ← h'.2]
  exact mul_right_cancel₀ hd e

theorem propImPos (γ : SL(2, ℤ)) (τ : ℍ) : DetCondition (γ : AlgebraicNumbersIsCMCondition) τ ((γ • τ : ℍ) : ℂ) := by
  refine ⟨by rw [γ.prop]; norm_num, ?_⟩
  have hd : ((γ : AlgebraicNumbersIsCMCondition) 1 0 : ℂ) * τ + ((γ : AlgebraicNumbersIsCMCondition) 1 1 : ℂ) ≠ 0 :=
    addNeZero_9 τ.im_pos (by rw [γ.prop]; norm_num)
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_mul_cancel₀ _ hd]

theorem detCondition_2 (N : ℕ) (hN : 0 < N) (τ : ℂ) : DetCondition (ringHomEqSupport N) τ ((N : ℂ) * τ) := by
  refine ⟨by rw [detEqN]; exact_mod_cast hN, ?_⟩
  simp [ringHomEqSupport]

theorem unfoldUpperHalfPlaneEq_2 {z : ℂ} (hz : z ∈ HsInProof) : upperHalfPlaneOfComplex z = discriminantInProof ⟨z, hz⟩ := by
  unfold upperHalfPlaneOfComplex; rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem discriminantIdentity_10 (γ : SL(2, ℤ)) (τ : ℍ) : discriminantInProof (γ • τ) = discriminantInProof τ := (ContinuousOnDslopeCuspFunctionZeroTheory.discriminantIdentity_3 γ τ).1

theorem oneIdentity_115 {g : AlgebraicNumbersIsCMCondition} (h : SubgroupCondition g) : mvPolynomialEqSubtype g = 1 := by
  have hd : ∀ i j, (mvPolynomialEqSubtype g : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have := Int.isUnit_iff.mp (h _ hd)
  omega

theorem finCasesDvdTrans : JInvariantUnlikelyIntersections.J.MatrixDetConditionCondition := by
  intro g z w hz hM
  set c0 := mvPolynomialEqSubtype g with hc0
  have hd : ∀ i j, (c0 : ℤ) ∣ g i j := by
    intro i j; fin_cases i <;> fin_cases j
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have hExpPosIdentity_3 : 0 < c0 := by
    rcases Nat.eq_zero_or_pos c0 with h | h
    · exfalso
      have h0 : ∀ i j, g i j = 0 := fun i j => by
        have := hd i j; rw [h, Nat.cast_zero, zero_dvd_iff] at this; exact this
      have := hM.1; rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at this; simp at this
    · exact h
  set g0Impl : AlgebraicNumbersIsCMCondition := Matrix.of fun i j => g i j / c0 with hg0
  have hgg : ∀ i j, g i j = c0 * g0Impl i j := fun i j => by
    rw [hg0, Matrix.of_apply, Int.mul_ediv_cancel' (hd i j)]
  have hdetImpl : g.det = (c0 : ℤ) ^ 2 * g0Impl.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1]; ring
  have hNeDistinct_10 : (c0 : ℤ) ≠ 0 := by exact_mod_cast hExpPosIdentity_3.ne'
  have hN : g.det / (c0 : ℤ) ^ 2 = g0Impl.det := by
    rw [hdetImpl, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hNeDistinct_10)]
  have hpos : 0 < g0Impl.det := by
    have := hM.1; rw [hdetImpl] at this; exact pos_of_mul_pos_right this (by positivity)
  have hP0 : SubgroupCondition g0Impl := by
    intro k hk
    have h1 : ∀ i j, (k.natAbs * c0 : ℕ) ∣ (g i j).natAbs := fun i j => by
      rw [hgg i j, Int.natAbs_mul, mul_comm]; exact Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (hk i j))
    have h2 : k.natAbs * c0 ∣ c0 := by
      rw [hc0]; unfold mvPolynomialEqSubtype
      refine Nat.dvd_gcd ?_ ?_ <;> (rw [Int.natAbs_natCast]) <;> refine Nat.dvd_gcd ?_ ?_
      · exact h1 0 0
      · exact h1 0 1
      · exact h1 1 0
      · exact h1 1 1
    have h3 : k.natAbs ∣ 1 := by
      have := Nat.le_of_dvd hExpPosIdentity_3 h2
      have hk0Impl : k.natAbs ≠ 0 := by
        intro h0; rw [h0, zero_mul, zero_dvd_iff] at h2; omega
      have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero hk0Impl]
      rw [this]
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp h3)
  have hM0Impl : DetCondition g0Impl z w := by
    refine ⟨hpos, ?_⟩
    have e := hM.2
    rw [hgg 0 0, hgg 0 1, hgg 1 0, hgg 1 1] at e
    push_cast at e
    have hc : (c0 : ℂ) ≠ 0 := by exact_mod_cast hExpPosIdentity_3.ne'
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  obtain ⟨γ, γ', hγ⟩ := JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory.detIdentity_98 g0Impl hP0 hpos
  rw [hN]
  set τ : ℍ := γ • (⟨z, hz⟩ : ℍ)
  have hn : 0 < g0Impl.det.toNat := by omega
  set τ' : ℍ := ⟨(g0Impl.det.toNat : ℂ) * τ, by
    rw [Complex.mul_im]; simp; exact mul_pos (by exact_mod_cast hn) τ.im_pos⟩
  have h1 : DetCondition (γ : AlgebraicNumbersIsCMCondition) z τ := propImPos γ ⟨z, hz⟩
  have h2 : DetCondition (ringHomEqSupport g0Impl.det) (τ : ℂ) τ' := by
    have := detCondition_2 _ hn τ; rw [Int.toNat_of_nonneg hpos.le] at this; exact this
  have h3 := matrixDetMul_2 (matrixDetMul_2 h1 h2) (propImPos γ' τ')
  rw [← Matrix.mul_assoc, ← hγ] at h3
  have hw := wIdentity_68 hz hM0Impl h3
  refine ⟨τ, τ', rfl, ?_, ?_⟩
  · rw [unfoldUpperHalfPlaneEq_2 hz, discriminantIdentity_10]
  · rw [hw, unfoldUpperHalfPlaneEq, discriminantIdentity_10]

end JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

namespace JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

open UpperHalfPlane
open scoped MatrixGroups

theorem nPos_2 {N : ℕ} {x y : ℂ} (h : DiscriminantCondition N x y) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · exact absurd (h0 ▸ h) (JInvariantUnlikelyIntersections.notImPosUpperHalfPlane x y)
  · exact h0

theorem invSmulSmul (γ : SL(2, ℤ)) (τ : ℍ) : DetCondition ((γ⁻¹ : SL(2, ℤ)) : AlgebraicNumbersIsCMCondition) ((γ • τ : ℍ) : ℂ) τ := by
  have := propImPos γ⁻¹ (γ • τ); rwa [inv_smul_smul] at this

theorem nPos_3 (lamInProof_81 : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2) : JInvariantUnlikelyIntersections.J.MatrixSubgroupConditionCondition := by
  intro N z w hz hw ⟨τ, τ', hτ', hx, hy⟩
  have hN := nPos_2 ⟨τ, τ', hτ', hx, hy⟩
  obtain ⟨gcdInProof_2, h1⟩ := lamInProof_81 τ ⟨z, hz⟩ (by rw [← hx, unfoldUpperHalfPlaneEq_2 hz])
  obtain ⟨gcdInProof_3, h2⟩ := lamInProof_81 τ' ⟨w, hw⟩ (by rw [← hy, unfoldUpperHalfPlaneEq_2 hw])
  refine ⟨(gcdInProof_3 : AlgebraicNumbersIsCMCondition) * (ringHomEqSupport N * ((gcdInProof_2⁻¹ : SL(2, ℤ)) : AlgebraicNumbersIsCMCondition)), ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc]; exact subgroupCondition_6 _ (subgroupCondition_7 _ (subgroupCondition_5 _))
  · rw [Matrix.det_mul, Matrix.det_mul, gcdInProof_3.prop, (gcdInProof_2⁻¹).prop, detEqN]; ring
  · have a1 := invSmulSmul gcdInProof_2 τ
    rw [← h1] at a1
    have a2 := detCondition_2 N hN τ; rw [← hτ'] at a2
    have a3 := propImPos gcdInProof_3 τ'; rw [← h2] at a3
    exact matrixDetMul_2 (matrixDetMul_2 a1 a2) a3

theorem nPosModularGroup : JInvariantUnlikelyIntersections.J.GcdCondition_4 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := nPos_2 ⟨τ, τ', hτ', hx, hy⟩
  refine ⟨ModularGroup.S • τ', ModularGroup.S • τ, ?_, ?_, ?_⟩
  · rw [modular_S_smul, modular_S_smul]
    show (-(τ : ℂ))⁻¹ = (N : ℂ) * (-(τ' : ℂ))⁻¹
    rw [hτ']
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have := τ.ne_zero
    field_simp
  · rw [hy, discriminantIdentity_10]
  · rw [hx, discriminantIdentity_10]

theorem hyNPos_14 (lamInProof_81 : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2) : JInvariantUnlikelyIntersections.J.GcdCondition_7 := by
  intro N M x y w ⟨τ, hOneBound_28, h1, hx, hy⟩ ⟨σ, σ1, h2, hy', hw⟩
  have hN := nPos_2 ⟨τ, hOneBound_28, h1, hx, hy⟩
  have hM := nPos_2 ⟨σ, σ1, h2, hy', hw⟩
  obtain ⟨γ, hγ⟩ := lamInProof_81 hOneBound_28 σ (by rw [← hy, ← hy'])
  have a1 := detCondition_2 N hN τ; rw [← h1] at a1
  have a2 := propImPos γ hOneBound_28; rw [← hγ] at a2
  have a3 := detCondition_2 M hM σ; rw [← h2] at a3
  have := finCasesDvdTrans _ _ _ τ.im_pos (matrixDetMul_2 (matrixDetMul_2 a1 a2) a3)
  rw [unfoldUpperHalfPlaneEq, unfoldUpperHalfPlaneEq, ← hx, ← hw] at this
  exact ⟨_, this⟩

def arithmeticAbelianHeights_3 (τ : ℂ) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

theorem gcdInProof {g : AlgebraicNumbersIsCMCondition} {σ τ : ℂ} (hτ : 0 < τ.im) (h : DetCondition g σ τ) (hq : arithmeticAbelianHeights_3 σ) : arithmeticAbelianHeights_3 τ := by
  obtain ⟨a, b, c, ha, hq⟩ := hq
  set p := g 0 0; set q := g 0 1; set r := g 1 0; set s := g 1 1
  have hσ : (p : ℂ) * σ + q = τ * (r * σ + s) := h.2
  set A := a * s ^ 2 - b * s * r + c * r ^ 2
  set B := -2 * a * s * q + b * (s * p + q * r) - 2 * c * p * r
  set C := a * q ^ 2 - b * q * p + c * p ^ 2
  have hE : (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0 := by
    simp only [A, B, C]; push_cast
    linear_combination (((p : ℂ) - r * τ) ^ 2) * hq +
      (-((a : ℂ) * ((s : ℂ) * τ - q + ((p : ℂ) - r * τ) * σ) + (b : ℂ) * ((p : ℂ) - r * τ))) * hσ
  have hdetImpl : g.det ^ 2 * a = A * p ^ 2 + B * p * r + C * r ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, B, C, p, q, r, s]; ring
  refine ⟨A, B, C, ?_, hE⟩
  intro hA
  rw [hA] at hE; simp at hE
  have i1Impl := congrArg Complex.im hE; simp at i1Impl
  have hB : B = 0 := by
    rcases i1Impl with i1Impl | i1Impl
    · exact_mod_cast i1Impl
    · linarith
  rw [hB] at hE; simp at hE
  have hC : C = 0 := by exact_mod_cast hE
  rw [hA, hB, hC] at hdetImpl
  have h0 : g.det ^ 2 * a = 0 := by simpa using hdetImpl
  rcases mul_eq_zero.mp h0 with h0 | h0
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) h.1.ne'
  · exact ha h0

theorem isCMIff (x : ℂ) : IsCMImpl x ↔ ∃ τ : ℍ, arithmeticAbelianHeights_3 τ ∧ x = discriminantInProof τ :=
  ⟨fun ⟨τ, a, b, c, ha, hq, hx⟩ => ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩,
    fun ⟨τ, ⟨a, b, c, ha, hq⟩, hx⟩ => ⟨τ, a, b, c, ha, hq, hx⟩⟩

theorem imPos_2 (lamInProof_81 : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2) {σ τ : ℍ} (h : discriminantInProof σ = discriminantInProof τ) (hq : arithmeticAbelianHeights_3 σ) : arithmeticAbelianHeights_3 τ := by
  obtain ⟨γ, hγ⟩ := lamInProof_81 σ τ h
  have := propImPos γ σ; rw [← hγ] at this
  exact gcdInProof τ.im_pos this hq

theorem nPosIsCMIff (lamInProof_81 : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2) : JInvariantUnlikelyIntersections.J.IsCMCondition_4 := by
  intro N x y ⟨τ, τ', hτ', hx, hy⟩
  have hN := nPos_2 ⟨τ, τ', hτ', hx, hy⟩
  rw [isCMIff, isCMIff]
  constructor
  · rintro ⟨σ, hq, hσ⟩
    have q1Impl := imPos_2 lamInProof_81 (hσ.symm.trans hx) hq
    have a1 := detCondition_2 N hN τ; rw [← hτ'] at a1
    exact ⟨τ', gcdInProof τ'.im_pos a1 q1Impl, hy⟩
  · rintro ⟨σ, hq, hσ⟩
    have q1Impl := imPos_2 lamInProof_81 (hσ.symm.trans hy) hq
    have a1 : DetCondition (!![1, 0; 0, (N : ℤ)] : AlgebraicNumbersIsCMCondition) τ' τ := by
      refine ⟨by rw [Matrix.det_fin_two_of]; simp; exact hN, ?_⟩
      simp [hτ']; ring
    exact ⟨τ, gcdInProof τ.im_pos a1 q1Impl, hx⟩

end JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

namespace JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

open UpperHalfPlane
open scoped MatrixGroups

theorem isUnitInProof_67 {k : ℤ} {g : ℕ} (hg : 0 < g) (h : k.natAbs * g ∣ g) : IsUnit k := by
  have h1 := Nat.le_of_dvd hg h
  have hk0Impl : k.natAbs ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_dvd_iff] at h; omega
  have : k.natAbs = 1 := by nlinarith [Nat.pos_of_ne_zero hk0Impl]
  exact Int.isUnit_iff_natAbs_eq.mpr this

theorem existsIsUnit_3 {a b c : ℤ} (ha : a ≠ 0) : ∃ a' b' c' k : ℤ, k ≠ 0 ∧ a = k * a' ∧ b = k * b' ∧
    c = k * c' ∧ ∀ d : ℤ, d ∣ a' → d ∣ b' → d ∣ c' → IsUnit d := by
  have hg : 0 < Int.gcd a (Int.gcd b c) := Int.gcd_pos_of_ne_zero_left _ ha
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left a (Int.gcd b c)
  obtain ⟨b', hb'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_left b c)
  obtain ⟨c', hc'⟩ := dvd_trans (Int.gcd_dvd_right a (Int.gcd b c)) (Int.gcd_dvd_right b c)
  refine ⟨a', b', c', _, by exact_mod_cast hg.ne', ha', hb', hc', ?_⟩
  intro d h1 h2 h3
  have k : ∀ {y y' : ℤ}, y = (Int.gcd a (Int.gcd b c) : ℤ) * y' → d ∣ y' →
      ((d.natAbs * Int.gcd a (Int.gcd b c) : ℕ) : ℤ) ∣ y := by
    intro y y' hy hd
    rw [hy, Nat.cast_mul, mul_comm (d.natAbs : ℤ)]
    exact mul_dvd_mul_left _ (Int.natAbs_dvd.mpr hd)
  exact isUnitInProof_67 hg (Int.dvd_gcd (k ha' h1)
    (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd (k hb' h2) (k hc' h3))))

theorem haHq (lamInProof_81 : JInvariantUnlikelyIntersections.P.DiscriminantCondition_2) : JInvariantUnlikelyIntersections.J.IsCMCondition_3 := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨a', b', c', k, hk, rfl, rfl, rfl, hp⟩ := existsIsUnit_3 (b := b) (c := c) ha
    have ha' : a' ≠ 0 := by rintro rfl; simp at ha
    have hq' : (a' : ℂ) * τ ^ 2 + (b' : ℂ) * τ + (c' : ℂ) = 0 := by
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      refine mul_left_cancel₀ hk' ?_
      push_cast at hq; linear_combination hq
    obtain ⟨h1, h2, h3, -⟩ := hprimPowNeg τ a' b' c' ((3 - b') / 2) τ.im_pos ha' hq' hp (by omega)
    have h4 := finCasesDvdTrans _ _ _ τ.im_pos h1
    rw [oneIdentity_115 h2, Nat.cast_one, one_pow, Int.ediv_one, unfoldUpperHalfPlaneEq, ← hx] at h4
    refine ⟨_, ?_, h4⟩
    have h5 : (2 : ℝ) ≤ ((matrixInProof_407 a' b' c' ((3 - b') / 2)).det : ℝ) := le_trans (le_max_left _ _) h3
    have h6Impl : (2 : ℤ) ≤ (matrixInProof_407 a' b' c' ((3 - b') / 2)).det := by exact_mod_cast h5
    omega
  · rintro ⟨N, hN2, τ, τ', hτ', hx, hy⟩
    obtain ⟨γ, hγ⟩ := lamInProof_81 τ' τ (by rw [← hy, ← hx])
    have hN : 0 < N := by omega
    have a1 := detCondition_2 N hN τ; rw [← hτ'] at a1
    have a2 := propImPos γ τ'; rw [← hγ] at a2
    have a3 := matrixDetMul_2 a1 a2
    have hP : SubgroupCondition ((γ : AlgebraicNumbersIsCMCondition) * ringHomEqSupport N) := subgroupCondition_7 _ (subgroupCondition_5 _)
    have hdetImpl : ((γ : AlgebraicNumbersIsCMCondition) * ringHomEqSupport N).det = N := by rw [Matrix.det_mul, γ.prop, detEqN, one_mul]
    set hm := (γ : AlgebraicNumbersIsCMCondition) * ringHomEqSupport N
    have e := a3.2
    rw [isCMIff]
    refine ⟨τ, ?_, hx⟩
    by_cases hc : hm 1 0 = 0
    · exfalso
      have e' : ((hm 1 1 - hm 0 0 : ℤ) : ℂ) * τ = (hm 0 1 : ℂ) := by
        rw [hc] at e; push_cast at e ⊢; linear_combination -e
      have i1Impl := congrArg Complex.im e'
      rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, Complex.intCast_im, zero_mul,
        add_zero] at i1Impl
      have hd : hm 1 1 = hm 0 0 := by
        rcases mul_eq_zero.mp i1Impl with h | h
        · have : hm 1 1 - hm 0 0 = 0 := by exact_mod_cast h
          omega
        · exact absurd h τ.im_pos.ne'
      rw [hd, sub_self, Int.cast_zero, zero_mul] at e'
      have hb : hm 0 1 = 0 := by exact_mod_cast e'.symm
      have hu := hP (hm 0 0) (by
        intro i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, hd])
      rw [Matrix.det_fin_two, hb, hc, hd] at hdetImpl
      rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] at hdetImpl <;> omega
    · exact ⟨hm 1 0, hm 1 1 - hm 0 0, -hm 0 1, hc, by push_cast; linear_combination -e⟩

theorem linearIndependentInProof_39 {τ : ℂ} (hτ : 0 < τ.im) : LinearIndependent ℝ ![(1 : ℂ), τ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have i := congrArg Complex.im hst
  simp at i
  have ht : t = 0 := by
    rcases i with i | i
    · exact i
    · linarith
  subst ht; simp at hst; exact ⟨hst, rfl⟩

theorem unfoldPeriodPairEq_2 {L L' : PeriodPair} (h : L.lattice = L'.lattice) : JInvariantUnlikelyIntersections.P.germInProof L = JInvariantUnlikelyIntersections.P.germInProof L' := by
  have hG : L.G = L'.G := by funext n; unfold PeriodPair.G; rw [h]
  unfold JInvariantUnlikelyIntersections.P.germInProof PeriodPair.g₂ PeriodPair.g₃; rw [hG]

theorem latticeIdentity_2 (L : PeriodPair) :
    ∃ L' : PeriodPair, L'.ω₁ = L.ω₂ ∧ L'.ω₂ = L.ω₁ ∧ L'.lattice = L.lattice := by
  refine ⟨⟨L.ω₂, L.ω₁, ?_⟩, rfl, rfl, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have := LinearIndependent.pair_iff.mp L.indep t s (by rw [add_comm]; exact h)
    exact ⟨this.2, this.1⟩
  · show Submodule.span ℤ {L.ω₂, L.ω₁} = Submodule.span ℤ {L.ω₁, L.ω₂}
    rw [Set.pair_comm]

theorem valueNeZero_87 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0; simpa using this

theorem lamNeZero_4 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h
  have hz : ((L.ω₂ / L.ω₁).re : ℂ) = L.ω₂ / L.ω₁ := Complex.ext (by simp) (by simp [h])
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, hz, div_mul_cancel₀ _ (valueNeZero_87 L)]; simp)
  norm_num at this

theorem periodPairLinearIndependent (h3bImpl : JInvariantUnlikelyIntersections.P.PeriodPairLIdentityCondition) : JInvariantUnlikelyIntersections.J.IsCMPeriodPairCondition := by
  intro x
  constructor
  · rintro ⟨τ, a, b, c, ha, hq, hx⟩
    obtain ⟨L, h1, h2⟩ : ∃ L : PeriodPair, L.ω₁ = 1 ∧ L.ω₂ = τ :=
      ⟨⟨1, τ, linearIndependentInProof_39 τ.im_pos⟩, rfl, rfl⟩
    refine ⟨L, ?_, (a : ℂ) * τ, ?_, ?_⟩
    · rw [h3bImpl.1 L (by rw [h1, h2, div_one]; exact τ.im_pos), h1, h2, div_one, unfoldUpperHalfPlaneEq, hx]
    · rintro ⟨n, hn⟩
      have i1Impl := congrArg Complex.im hn
      rw [Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
        add_zero] at i1Impl
      rcases mul_eq_zero.mp i1Impl.symm with h | h
      · exact ha (by exact_mod_cast h)
      · exact τ.im_pos.ne' h
    · intro ω hω
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
      refine PeriodPair.mem_lattice.mpr ⟨-n * c, a * m - n * b, ?_⟩
      rw [h1, h2]; push_cast; linear_combination (-(n : ℂ)) * hq
  · rintro ⟨L, hL, β, hβ, hmul⟩
    obtain ⟨L', submoduleSpanInProof_52, hj, hpos⟩ : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
        JInvariantUnlikelyIntersections.P.germInProof L' = JInvariantUnlikelyIntersections.P.germInProof L ∧ 0 < (L'.ω₂ / L'.ω₁).im := by
      rcases lt_trichotomy (L.ω₂ / L.ω₁).im 0 with h | h | h
      · obtain ⟨L', e1, e2, e3Impl⟩ := latticeIdentity_2 L
        refine ⟨L', e3Impl, unfoldPeriodPairEq_2 e3Impl, ?_⟩
        rw [e1, e2, ← inv_div, Complex.inv_im]
        have : L.ω₂ / L.ω₁ ≠ 0 := fun h0 => lamNeZero_4 L (by rw [h0]; simp)
        exact div_pos (neg_pos.mpr h) (Complex.normSq_pos.mpr this)
      · exact absurd h (lamNeZero_4 L)
      · exact ⟨L, rfl, rfl, h⟩
    have hω := valueNeZero_87 L'
    have hPowEqMul_2 : L'.ω₂ = L'.ω₂ / L'.ω₁ * L'.ω₁ := by rw [div_mul_cancel₀ _ hω]
    have m1 := hmul _ (submoduleSpanInProof_52 ▸ L'.ω₁_mem_lattice); rw [← submoduleSpanInProof_52] at m1
    have prodEqMul := hmul _ (submoduleSpanInProof_52 ▸ L'.ω₂_mem_lattice); rw [← submoduleSpanInProof_52] at prodEqMul
    obtain ⟨m, n, e1⟩ := PeriodPair.mem_lattice.mp m1
    obtain ⟨p, q, e2⟩ := PeriodPair.mem_lattice.mp prodEqMul
    set τ := L'.ω₂ / L'.ω₁
    rw [hPowEqMul_2] at e1 e2
    have hb1 : β = m + n * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e1)
    have hb2 : β * τ = p + q * τ := mul_right_cancel₀ hω (by linear_combination (-1 : ℂ) * e2)
    have hn : n ≠ 0 := by
      rintro rfl; exact hβ ⟨m, by rw [hb1]; simp⟩
    have hτ : ((UpperHalfPlane.ofComplex τ : ℍ) : ℂ) = τ := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hpos]
    refine ⟨UpperHalfPlane.ofComplex τ, n, m - q, -p, hn, ?_, ?_⟩
    · rw [hτ]; push_cast; linear_combination (-τ) * hb1 + hb2
    · rw [← hL, ← hj, h3bImpl.1 L' hpos]; rfl

end JInvariantUnlikelyIntersections.J.AddMulLeftLeftIffUnitsMapValTheory

namespace JInvariantUnlikelyIntersections.J

theorem detIdentityNPos : MatrixSubgroupConditionCondition_2 := AddMulLeftLeftIffUnitsMapValTheory.detIdentity_98
theorem nPosHyNPos_2 : MatrixDetConditionCondition := AddMulLeftLeftIffUnitsMapValTheory.finCasesDvdTrans
theorem nPosHyNPos : MatrixSubgroupConditionCondition := AddMulLeftLeftIffUnitsMapValTheory.nPos_3 periodPair_11
theorem hyNPosTheo : GcdCondition_5 := ⟨nPosHyNPos_2, nPosHyNPos⟩
theorem hyNPos_2 : GcdCondition_4 := AddMulLeftLeftIffUnitsMapValTheory.nPosModularGroup
theorem hyNPos_7 : GcdCondition_7 := AddMulLeftLeftIffUnitsMapValTheory.hyNPos_14 periodPair_11
theorem hyNPos_4 : IsCMCondition_4 := AddMulLeftLeftIffUnitsMapValTheory.nPosIsCMIff periodPair_11
theorem hyNPos_5 : IsCMConditionCondition := ⟨hyNPos_2, hyNPos_7, hyNPos_4⟩
theorem hyNPos_12 : IsUnitDetConditionCondition := AddMulLeftLeftIffUnitsMapValTheory.hprimPowNeg
theorem hyNPos : IsCMCondition_3 := AddMulLeftLeftIffUnitsMapValTheory.haHq periodPair_11
theorem hyNPos_6 : IsCMPeriodPairCondition := AddMulLeftLeftIffUnitsMapValTheory.periodPairLinearIndependent periodPair_13
theorem hyNPos_8 : IsCMConditionCondition_2 := ⟨hyNPos_12, hyNPos, hyNPos_6⟩
theorem hyNPos_3 : GcdCondition_2 := ⟨detIdentityNPos, hyNPosTheo, hyNPos_5, hyNPos_8⟩

end JInvariantUnlikelyIntersections.J

import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm.OrderLaurentSeriesTheory

private theorem coeffIdentity_177 (f : ℂ⸨X⸩) (n : ℤ) : (aevalEqPolynomial f).coeff n = ((n + 1 : ℤ) : ℂ) * f.coeff (n + 1) := by
  simp [aevalEqPolynomial, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

private theorem hahnSeriesIdentity_13 (F : PowerSeries ℂ) :
    aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ F) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) F) := by
  ext n
  rw [coeffIdentity_177, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with h | h
  · simp only [h, ↓reduceIte]
    by_cases h1 : n + 1 < 0
    · simp only [h1, ↓reduceIte, mul_zero]
    · have : n + 1 = 0 := by omega
      rw [this]; simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      PowerSeries.coeff_derivative]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, Int.natAbs_natCast, mul_comm]
    push_cast; ring

private theorem hahnSeriesEqAlgebraMap (m : ℤ) (h : ℂ⸨X⸩) :
    aevalEqPolynomial (HahnSeries.single m 1 * h) =
      algebraMap ℂ ℂ⸨X⸩ (m : ℂ) * (HahnSeries.single (m - 1) 1 * h) +
        HahnSeries.single m 1 * aevalEqPolynomial h := by
  ext n
  simp only [HahnSeries.coeff_add, coeffIdentity_177, HahnSeries.coeff_single_mul,
    LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    one_mul]
  rw [show n + 1 - m = n - (m - 1) by ring, show n - m + 1 = n - (m - 1) by ring]
  push_cast; ring

private theorem hahnSeriesIdentity (m n : ℤ) :
    (HahnSeries.single (m + n) (1 : ℂ) : ℂ⸨X⸩) = HahnSeries.single m 1 * HahnSeries.single n 1 := by
  rw [HahnSeries.single_mul_single, one_mul]

theorem mulEqAdd_23 (f g : ℂ⸨X⸩) : aevalEqPolynomial (f * g) = aevalEqPolynomial f * g + f * aevalEqPolynomial g := by
  obtain ⟨a, P, rfl⟩ : ∃ a P, f = HahnSeries.single a 1 * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart f).symm⟩
  obtain ⟨b, Q, rfl⟩ : ∃ b Q, g = HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, (LaurentSeries.single_order_mul_powerSeriesPart g).symm⟩
  have hPQ : aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ P) * HahnSeries.ofPowerSeries ℤ ℂ Q +
        HahnSeries.ofPowerSeries ℤ ℂ P * aevalEqPolynomial (HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [← map_mul, hahnSeriesIdentity_13, hahnSeriesIdentity_13, hahnSeriesIdentity_13, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  have e : HahnSeries.single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (HahnSeries.single b 1 * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      HahnSeries.single (a + b) 1 *
        (HahnSeries.ofPowerSeries ℤ ℂ P * HahnSeries.ofPowerSeries ℤ ℂ Q) := by
    rw [hahnSeriesIdentity]; ring
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
  rw [e, hahnSeriesEqAlgebraMap, hahnSeriesEqAlgebraMap, hahnSeriesEqAlgebraMap, hPQ]
  have h1 : (HahnSeries.single (a + 1 + (b + 1)) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 *
        HahnSeries.single 1 1 := by
    simp only [← hahnSeriesIdentity]; ring_nf
  have h2 : (HahnSeries.single (a + 1 + (b + 1) - 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single b 1 * HahnSeries.single 1 1 := by
    simp only [← hahnSeriesIdentity]; ring_nf
  have h3 : (HahnSeries.single (a + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single a 1 * HahnSeries.single 1 1 :=
    hahnSeriesIdentity a 1
  have h4 : (HahnSeries.single (b + 1) (1 : ℂ) : ℂ⸨X⸩) =
      HahnSeries.single b 1 * HahnSeries.single 1 1 :=
    hahnSeriesIdentity b 1
  rw [h1, h2, add_sub_cancel_right, add_sub_cancel_right, h3, h4]
  simp only [Int.cast_add, Int.cast_one, map_add, map_one]
  ring_nf

private theorem algebraMapEqZero_35 (c : ℂ) : aevalEqPolynomial (algebraMap ℂ ℂ⸨X⸩ c) = 0 := by
  ext n
  rw [coeffIdentity_177, LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
    HahnSeries.coeff_zero]
  split_ifs with h
  · rw [h]; simp
  · simp

def derivationAdicCompletion : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := aevalEqPolynomial
  map_add' f g := map_add _ f g
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, mulEqAdd_23, algebraMapEqZero_35, zero_mul, zero_add,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  map_one_eq_zero' := by
    ext n
    change (aevalEqPolynomial 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [← map_one (algebraMap ℂ ℂ⸨X⸩), algebraMapEqZero_35]
  leibniz' f g := by
    change aevalEqPolynomial (f * g) = f • aevalEqPolynomial g + g • aevalEqPolynomial f
    rw [mulEqAdd_23, smul_eq_mul, smul_eq_mul]; ring

theorem fderivIdentity_9 (f : ℂ⸨X⸩) : derivationAdicCompletion f = aevalEqPolynomial f := rfl

theorem aevalEqSum (P : ℂ[X]) (y : ℂ⸨X⸩) : aevalEqPolynomial (aeval y P) = aeval y (derivative P) * aevalEqPolynomial y := by
  rw [← fderivIdentity_9, Derivation.map_aeval, smul_eq_mul, fderivIdentity_9]

theorem valueNeZero_79 {f : ℂ⸨X⸩} (hf : f ≠ 0) (ho : f.order ≠ 0) : aevalEqPolynomial f ≠ 0 := by
  intro h
  have := congrArg (fun g : ℂ⸨X⸩ => g.coeff (f.order - 1)) h
  simp only [coeffIdentity_177, sub_add_cancel, HahnSeries.coeff_zero] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact ho (by exact_mod_cast h1)
  · exact hf (HahnSeries.coeff_order_eq_zero.mp h1)

theorem mvPolynomialNeZero {φ : ℂ⸨X⸩} (hφ : φ.order < 0) {p : ℂ[X]} (hp : p ≠ 0) : aeval φ p ≠ 0 := by
  induction h : p.natDegree generalizing p with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h, aeval_C]
    intro h0
    apply hp
    rw [eq_C_of_natDegree_eq_zero h, C_eq_zero]
    exact (algebraMap ℂ ℂ⸨X⸩).injective (h0.trans (map_zero _).symm)
  | succ n ih =>
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p (by
      rw [degree_eq_natDegree hp, h]; exact_mod_cast Nat.succ_ne_zero n)
    have hq := mul_divByMonic_eq_iff_isRoot.mpr hr
    have hq0Impl : p /ₘ (X - C r) ≠ 0 := by
      intro hq0Impl; rw [hq0Impl, mul_zero] at hq; exact hp hq.symm
    have hdegImpl : (p /ₘ (X - C r)).natDegree = n := by
      have := natDegree_mul (X_sub_C_ne_zero r) hq0Impl
      rw [hq, h, natDegree_X_sub_C] at this; omega
    rw [← hq, map_mul]
    refine mul_ne_zero ?_ (ih hq0Impl hdegImpl)
    rw [map_sub, aeval_X, aeval_C, sub_ne_zero]
    intro he
    rw [he, LaurentSeries.algebraMap_apply, HahnSeries.order_C] at hφ
    exact lt_irrefl _ hφ

end Arithmetic.MilnorWood.FormsL2Norm.OrderLaurentSeriesTheory

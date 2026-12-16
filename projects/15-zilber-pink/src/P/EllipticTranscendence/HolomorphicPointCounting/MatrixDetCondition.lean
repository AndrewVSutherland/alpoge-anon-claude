import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.MulNonnegCastNonneg
import P.EllipticTranscendence.HolomorphicPointCounting.Range
import P.EllipticTranscendence.HolomorphicPointCounting.SubmoduleMemInf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.HdetAbsSubTheory

open Metric

noncomputable section

def aevalIdentity_3 {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (i k : Fin n) (q : ℂ) : ℂ :=
  P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q

def matrixDetCondition {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (i k : Fin n) (C X : ℝ) : Set ℂ :=
  {u | u ∈ JInvariantUnlikelyIntersections.R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
    JInvariantUnlikelyIntersections.DetCondition g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → MatrixScalarCondition g)}

theorem powLeN_3 (c x1 d y1Impl y2 N : ℝ) (hy1 : 0 < y1Impl) (hy2 : 0 ≤ y2)
    (key : y2 * ((c * x1 + d) ^ 2 + (c * y1Impl) ^ 2) = N * y1Impl) : c ^ 2 * y1Impl * y2 ≤ N := by
  have : y2 * (c * y1Impl) ^ 2 ≤ y2 * ((c * x1 + d) ^ 2 + (c * y1Impl) ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hy2
  have h : y1Impl * (c ^ 2 * y1Impl * y2) ≤ y1Impl * N := by
    calc y1Impl * (c ^ 2 * y1Impl * y2) = y2 * (c * y1Impl) ^ 2 := by ring
      _ ≤ y2 * ((c * x1 + d) ^ 2 + (c * y1Impl) ^ 2) := this
      _ = y1Impl * N := by rw [key]; ring
  exact le_of_mul_le_mul_left h hy1

theorem aevalIdentityDistinct {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (i k : Fin n) (u : ℂ)
    (g : Matrix (Fin 2) (Fin 2) ℤ) (X C0 : ℝ) (hcomapImpl : 1 ≤ P.y0Impl * C0) (submoduleMatrix_8 : 2 * |P.B| ≤ C0)
    (hX : 1 ≤ X) (hu : u ∈ JInvariantUnlikelyIntersections.R) (hIm : C0 * X < u.im)
    (hrel : JInvariantUnlikelyIntersections.DetCondition g (P.β u i) (P.β u k)) (hdetImpl : (g.det : ℝ) ≤ X)
    (hpos : 0 < P.e i ∨ 0 < P.e k) (hns : i = k → MatrixScalarCondition g) :
    0 < P.e i ∧ 0 < P.e k ∧ i ≠ k ∧ g 1 1 ≠ 0 ∧ |(g 1 1 : ℝ)| ≤ X ∧
      aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u) = (((g 0 1 : ℝ) / (g 1 1 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨hreImpl, himImpl⟩ := addIdentity_472 hrel
  obtain ⟨hx1, hy1⟩ := normBoundSingleLeSum P hu i
  obtain ⟨hx2, hy2⟩ := normBoundSingleLeSum P hu k
  have hy0 := P.hValuePos_16
  have hHdet_4 : 1 ≤ u.im := hu.2.2
  have hValuationEqZeroLtIff_2 : 0 < u.im := by linarith
  have hMulEqMulNonneg_64 : (0 : ℝ) ≤ (P.e i : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hValuationEqZeroLtIff_2.le
  have hMulEqMulNonneg_9 : (0 : ℝ) ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hValuationEqZeroLtIff_2.le
  have hPeriodicIdentity_3 : 0 < (P.β u i).im := by linarith
  have hHdet_2 : 0 < (P.β u k).im := by linarith
  have hdet' : (g.det : ℝ) = (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  have hN : (0 : ℝ) < g.det := by exact_mod_cast hrel.1
  have key := useIdentity _ _ _ _ _ _ _ _ hreImpl himImpl
  rw [← hdet'] at key
  have hClosedBallMembership : 0 < X := by linarith
  have hCX : X ≤ P.y0Impl * C0 * X := le_mul_of_one_le_left hClosedBallMembership.le hcomapImpl
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hc1 : 1 ≤ |(g 1 0 : ℝ)| := (eqOrNeOneLeAbsLe _).resolve_left (by exact_mod_cast hc)
    have hc2Impl : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
      have := one_le_pow₀ (n := 2) hc1
      rwa [sq_abs] at this
    have hKeyIdentity_8 := powLeN_3 _ _ _ _ _ _ hPeriodicIdentity_3 hHdet_2.le key
    have h1 : (P.β u i).im * (P.β u k).im ≤ (g 1 0 : ℝ) ^ 2 * (P.β u i).im * (P.β u k).im := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hc2Impl
    have h3 : X < (P.β u i).im * (P.β u k).im := by
      rcases hpos with he | he
      · have he1 : (1 : ℝ) ≤ P.e i := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u i).im := by nlinarith
        have h5 : (P.β u i).im * P.y0Impl ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_left (by linarith) hPeriodicIdentity_3.le
        have h6Impl : C0 * X * P.y0Impl < (P.β u i).im * P.y0Impl :=
          mul_lt_mul_of_pos_right (by linarith) hy0
        nlinarith
      · have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast he
        have h4 : u.im ≤ (P.β u k).im := by nlinarith
        have h5 : P.y0Impl * (P.β u k).im ≤ (P.β u i).im * (P.β u k).im :=
          mul_le_mul_of_nonneg_right (by linarith) hHdet_2.le
        have h6Impl : P.y0Impl * (C0 * X) < P.y0Impl * (P.β u k).im :=
          mul_lt_mul_of_pos_left (by linarith) hy0
        nlinarith
    linarith
  have hcR : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
  rw [hcR] at hreImpl himImpl hdet'
  simp only [zero_mul, zero_add, mul_zero, sub_zero, add_zero] at hreImpl himImpl hdet'
  have sumBound : (0 : ℝ) < (g 0 0 : ℝ) * g 1 1 := by rw [← hdet']; exact hN
  have ha0 : g 0 0 ≠ 0 := by
    intro h; rw [show (g 0 0 : ℝ) = 0 by exact_mod_cast h] at sumBound; simp at sumBound
  have hd0Impl : g 1 1 ≠ 0 := by
    intro h; rw [show (g 1 1 : ℝ) = 0 by exact_mod_cast h] at sumBound; simp at sumBound
  have ha1Impl : 1 ≤ |(g 0 0 : ℝ)| := (eqOrNeOneLeAbsLe _).resolve_left (by exact_mod_cast ha0)
  have hd1Impl : 1 ≤ |(g 1 1 : ℝ)| := (eqOrNeOneLeAbsLe _).resolve_left (by exact_mod_cast hd0Impl)
  have hMulEqBy_104 : |(g 0 0 : ℝ)| * |(g 1 1 : ℝ)| ≤ X := by
    rw [← abs_mul, abs_of_pos sumBound, ← hdet']; exact hdetImpl
  have hAStrictBound_2 : |(g 0 0 : ℝ)| ≤ X :=
    (le_mul_of_one_le_right (abs_nonneg _) hd1Impl).trans hMulEqBy_104
  have cardInProof_132 : |(g 1 1 : ℝ)| ≤ X :=
    (le_mul_of_one_le_left (abs_nonneg _) ha1Impl).trans hMulEqBy_104
  have hm : g 0 0 * (P.e i : ℤ) = g 1 1 * (P.e k : ℤ) := by
    by_contra hm
    have hm0 : g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ) ≠ 0 := sub_ne_zero.2 hm
    have hm1 := (eqOrNeOneLeAbsLe (g 0 0 * (P.e i : ℤ) - g 1 1 * (P.e k : ℤ))).resolve_left
      (by exact_mod_cast hm0)
    push_cast at hm1
    rw [ballMembershipMulNonnegLe, ballMembershipMulNonnegLe] at himImpl
    have hsi : |(P.φ i (JInvariantUnlikelyIntersections.eeImpl u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (normBoundInProof_62 P hValuationEqZeroLtIff_2 i)
    have hsk : |(P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).im| ≤ |P.B| :=
      (Complex.abs_im_le_norm _).trans (normBoundInProof_62 P hValuationEqZeroLtIff_2 k)
    have hlinImpl : ((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im =
        (g 1 1 : ℝ) * (P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).im - g 0 0 * (P.φ i (JInvariantUnlikelyIntersections.eeImpl u)).im := by
      linear_combination himImpl
    have hB : |(g 1 1 : ℝ) * (P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).im - g 0 0 * (P.φ i (JInvariantUnlikelyIntersections.eeImpl u)).im| ≤
        2 * |P.B| * X := by
      calc _ ≤ |(g 1 1 : ℝ) * (P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).im| + |(g 0 0 : ℝ) * (P.φ i (JInvariantUnlikelyIntersections.eeImpl u)).im| :=
            abs_sub _ _
        _ = |(g 1 1 : ℝ)| * |(P.φ k (JInvariantUnlikelyIntersections.eeImpl u)).im| + |(g 0 0 : ℝ)| * |(P.φ i (JInvariantUnlikelyIntersections.eeImpl u)).im| := by
            rw [abs_mul, abs_mul]
        _ ≤ X * |P.B| + X * |P.B| := by
            apply add_le_add
            · exact mul_le_mul cardInProof_132 hsk (abs_nonneg _) hClosedBallMembership.le
            · exact mul_le_mul hAStrictBound_2 hsi (abs_nonneg _) hClosedBallMembership.le
        _ = 2 * |P.B| * X := by ring
    have h7 : u.im ≤ |((g 0 0 : ℝ) * P.e i - g 1 1 * P.e k) * u.im| := by
      rw [abs_mul, abs_of_pos hValuationEqZeroLtIff_2]
      exact le_mul_of_one_le_left hValuationEqZeroLtIff_2.le hm1
    rw [hlinImpl] at h7
    have h8Impl : 2 * |P.B| * X ≤ C0 * X := mul_le_mul_of_nonneg_right submoduleMatrix_8 hClosedBallMembership.le
    linarith
  have mvPolynomialOptionEquivPolynomial : 0 < P.e k := by
    by_contra h
    have h0 : P.e k = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, mul_eq_zero, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact ha0 h1
    · rcases hpos with h2 | h2 <;> omega
  have heiImpl : 0 < P.e i := by
    by_contra h
    have h0 : P.e i = 0 := by omega
    rw [h0] at hm
    simp only [Nat.cast_zero, mul_zero, zero_eq_mul, Nat.cast_eq_zero] at hm
    rcases hm with h1 | h1
    · exact hd0Impl h1
    · omega
  have hik : i ≠ k := by
    intro hik
    subst hik
    have hHdet : g 0 0 = g 1 1 := by
      have hpe : (P.e i : ℤ) ≠ 0 := by exact_mod_cast heiImpl.ne'
      exact mul_right_cancel₀ hpe hm
    have hHdet_3 : (g 0 0 : ℝ) = g 1 1 := by exact_mod_cast hHdet
    have hb : (g 0 1 : ℝ) = 0 := by rw [hHdet_3] at hreImpl; linarith
    have hb' : g 0 1 = 0 := by exact_mod_cast hb
    apply hns rfl
    refine ⟨g 0 0, ?_⟩
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply] <;> simp [hc, hb', hHdet]
  refine ⟨heiImpl, mvPolynomialOptionEquivPolynomial, hik, hd0Impl, cardInProof_132, ?_⟩
  have h2 := hrel.2
  have hcCImpl : (g 1 0 : ℂ) = 0 := by exact_mod_cast hc
  rw [hcCImpl, zero_mul, zero_add] at h2
  simp only [JInvariantUnlikelyIntersections.cardCharZero.β] at h2
  have hmC : (g 0 0 : ℂ) * (P.e i : ℂ) = (g 1 1 : ℂ) * (P.e k : ℂ) := by exact_mod_cast hm
  have hNeDistinct_13 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast heiImpl.ne'
  have hMvPolynomialIdentity_5 : (g 1 1 : ℂ) ≠ 0 := by exact_mod_cast hd0Impl
  have hr : (P.e k : ℂ) / (P.e i : ℂ) * (g 1 1 : ℂ) = (g 0 0 : ℂ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hNeDistinct_13]
    linear_combination (-1 : ℂ) * hmC
  unfold aevalIdentity_3
  push_cast
  rw [eq_div_iff hMvPolynomialIdentity_5]
  linear_combination (-1 : ℂ) * h2 + u * hmC - P.φ i (JInvariantUnlikelyIntersections.eeImpl u) * hr


theorem uIdentity_44 {u u' : ℂ} (hu : u ∈ JInvariantUnlikelyIntersections.R) (hu' : u' ∈ JInvariantUnlikelyIntersections.R) (h : JInvariantUnlikelyIntersections.eeImpl u = JInvariantUnlikelyIntersections.eeImpl u')
    (hreImpl : (u.re = 1 ∧ u'.re = 1) ∨ (u.re ≠ 1 ∧ u'.re ≠ 1)) : u = u' := by
  unfold JInvariantUnlikelyIntersections.eeImpl at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hMulNePiNeZero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm' : u = u' + m := by
    apply mul_left_cancel₀ hMulNePiNeZero
    rw [hm]; ring
  have hByIdentity_7 : u.re = u'.re + m := by rw [hm']; simp
  obtain ⟨a0, a1, _⟩ := hu
  obtain ⟨b0Impl, b1Impl, _⟩ := hu'
  have hm0 : m = 0 := by
    rcases hreImpl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (m : ℝ) = 0 := by linarith
      exact_mod_cast this
    · have h1Impl : u.re < 1 := lt_of_le_of_ne a1 h1
      have h2' : u'.re < 1 := lt_of_le_of_ne b1Impl h2
      have hlt : (m : ℝ) < 1 := by linarith
      have hgt : (-1 : ℝ) < m := by linarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have hgtImpl : -1 < m := by exact_mod_cast hgt
      omega
  rw [hm', hm0]; simp

theorem encardBound_17 (Z : Set ℂ) : (JInvariantUnlikelyIntersections.R ∩ JInvariantUnlikelyIntersections.eeImpl ⁻¹' Z).encard ≤ 2 * Z.encard := by
  set T := JInvariantUnlikelyIntersections.R ∩ JInvariantUnlikelyIntersections.eeImpl ⁻¹' Z
  have hsplit : T = (T ∩ {u | u.re = 1}) ∪ (T ∩ {u | u.re ≠ 1}) := by
    ext u; by_cases h : u.re = 1 <;> simp [h]
  have h1 : (T ∩ {u | u.re = 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn JInvariantUnlikelyIntersections.eeImpl (T ∩ {u | u.re = 1}) := by
      intro u hu u' hu' h
      exact uIdentity_44 hu.1.1 hu'.1.1 h (Or.inl ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  have h2 : (T ∩ {u | u.re ≠ 1}).encard ≤ Z.encard := by
    have hinj : Set.InjOn JInvariantUnlikelyIntersections.eeImpl (T ∩ {u | u.re ≠ 1}) := by
      intro u hu u' hu' h
      exact uIdentity_44 hu.1.1 hu'.1.1 h (Or.inr ⟨hu.2, hu'.2⟩)
    rw [← hinj.encard_image]
    apply Set.encard_le_encard
    rintro _ ⟨u, hu, rfl⟩
    exact hu.1.2
  rw [hsplit, two_mul]
  exact (Set.encard_union_le _ _).trans (add_le_add h1 h2)

theorem intermediateFieldIdentity_7 (b d b0Impl d0 : ℤ) (hd : d ≠ 0) (hd0Impl : d0 ≠ 0) (X : ℝ) (cardInProof_132 : |(d : ℝ)| ≤ X)
    (realInProof_171 : |(d0 : ℝ)| ≤ X) (h : |(b : ℝ) / d - b0Impl / d0| < 1 / X ^ 2) :
    (b : ℝ) / d = b0Impl / d0 := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hHdet_5 : (d0 : ℝ) ≠ 0 := by exact_mod_cast hd0Impl
  by_contra hNeInProof
  have heq : (b : ℝ) / d - b0Impl / d0 = ((b * d0 - b0Impl * d : ℤ) : ℝ) / ((d : ℝ) * d0) := by
    push_cast; field_simp
  have hm : b * d0 - b0Impl * d ≠ 0 := by
    intro hm
    apply hNeInProof
    rw [div_eq_div_iff hdR hHdet_5]
    have : ((b * d0 - b0Impl * d : ℤ) : ℝ) = 0 := by exact_mod_cast hm
    push_cast at this
    linarith
  have hm1 := (eqOrNeOneLeAbsLe (b * d0 - b0Impl * d)).resolve_left (by exact_mod_cast hm)
  rw [heq, abs_div, abs_mul] at h
  have hpos : 0 < |(d : ℝ)| * |(d0 : ℝ)| := mul_pos (abs_pos.2 hdR) (abs_pos.2 hHdet_5)
  have hClosedBallMembership : 0 ≤ X := (abs_nonneg _).trans cardInProof_132
  have hle : |(d : ℝ)| * |(d0 : ℝ)| ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul cardInProof_132 realInProof_171 (abs_nonneg _) hClosedBallMembership
  have h3 : 1 / X ^ 2 ≤ 1 / (|(d : ℝ)| * |(d0 : ℝ)|) := one_div_le_one_div_of_le hpos hle
  have h4 : 1 / (|(d : ℝ)| * |(d0 : ℝ)|) ≤ |((b * d0 - b0Impl * d : ℤ) : ℝ)| / (|(d : ℝ)| * |(d0 : ℝ)|) :=
    div_le_div_of_nonneg_right hm1 hpos.le
  linarith

theorem expStrictBound_3 (C X t : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X) (ht : C * X < t) :
    Real.exp (-2 * Real.pi * t) < 1 / C ∧ 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t) < 1 := by
  have hE : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t + -2 * Real.pi * t = 0 by ring, Real.exp_zero]
  have hpi := Real.pi_gt_three
  have hCX : C ≤ C * X := le_mul_of_one_le_right (by linarith) hX
  have ht0Impl : 0 < t := by linarith
  have hep := Real.exp_pos (-2 * Real.pi * t)
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * Real.pi * t) (by positivity)
  constructor
  · have h1 : C < Real.exp (2 * Real.pi * t) := by nlinarith
    rw [lt_div_iff₀ (by linarith)]
    calc Real.exp (-2 * Real.pi * t) * C < Real.exp (-2 * Real.pi * t) * Real.exp (2 * Real.pi * t) :=
          mul_lt_mul_of_pos_left h1 hep
      _ = 1 := by rw [mul_comm, hE]
  · have h2 : (C * X) ^ 2 < t ^ 2 := by
      have : 0 ≤ C * X := by positivity
      nlinarith
    have h3 : C * X ^ 2 ≤ (C * X) ^ 2 := by
      have : C * X ^ 2 ≤ C * (C * X ^ 2) := le_mul_of_one_le_left (by positivity) hC
      nlinarith
    have hPowIdentity_201 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have h4 : 2 * t ^ 2 ≤ (2 * Real.pi * t) ^ 2 / 2 := by
      have : t ^ 2 ≤ Real.pi ^ 2 * t ^ 2 := le_mul_of_one_le_left (sq_nonneg t) hPowIdentity_201
      calc 2 * t ^ 2 ≤ 2 * (Real.pi ^ 2 * t ^ 2) := by linarith
        _ = (2 * Real.pi * t) ^ 2 / 2 := by ring
    have h1 : 2 * C * X ^ 2 < Real.exp (2 * Real.pi * t) := by nlinarith
    calc 2 * C * X ^ 2 * Real.exp (-2 * Real.pi * t)
        < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) := mul_lt_mul_of_pos_right h1 hep
      _ = 1 := hE

theorem differentiableOnAevalIdentity {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (i k : Fin n) :
    DifferentiableOn ℂ (aevalIdentity_3 P i k) (ball 0 1) :=
  (P.diff k).sub ((differentiableOn_const _).mul (P.diff i))

theorem aevalIdentityLeAdd_5 {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖aevalIdentity_3 P i k q‖ ≤ |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by
  have hr0 : (0 : ℝ) ≤ (P.e k : ℝ) / (P.e i : ℝ) := by positivity
  have h1 := (P.bound k q hq).trans (le_abs_self P.B)
  have h2 := (P.bound i q hq).trans (le_abs_self P.B)
  unfold aevalIdentity_3
  calc ‖P.φ k q - (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖
      ≤ ‖P.φ k q‖ + ‖(((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ) * P.φ i q‖ := norm_sub_le _ _
    _ = ‖P.φ k q‖ + (P.e k : ℝ) / (P.e i : ℝ) * ‖P.φ i q‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    _ ≤ |P.B| + (P.e k : ℝ) / (P.e i : ℝ) * |P.B| := by
        apply add_le_add h1
        exact mul_le_mul_of_nonneg_left h2 hr0
    _ = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := by ring

theorem aevalIdentityLeNorm {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (i k : Fin n) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ‖aevalIdentity_3 P i k q - aevalIdentity_3 P i k 0‖ ≤ 2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))) * ‖q‖ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : Set.MapsTo (aevalIdentity_3 P i k) (ball 0 1)
      (closedBall (aevalIdentity_3 P i k 0) (2 * (|P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ))))) := by
    intro z hz
    rw [mem_closedBall]
    calc dist (aevalIdentity_3 P i k z) (aevalIdentity_3 P i k 0) ≤ ‖aevalIdentity_3 P i k z‖ + ‖aevalIdentity_3 P i k 0‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by linarith [aevalIdentityLeAdd_5 P i k z hz, aevalIdentityLeAdd_5 P i k 0 h0]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (differentiableOnAevalIdentity P i k) hmaps hq
  rw [dist_eq_norm, dist_zero_right, div_one] at this
  exact this

theorem aevalIdentityNeV0 {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : JInvariantUnlikelyIntersections.Indep P S₀) (hi : i ∈ S₀) (hk : k ∈ S₀) (hik : i ≠ k) (heiImpl : 0 < P.e i)
    (v0 : ℂ) : ∃ q ∈ ball (0 : ℂ) 1, aevalIdentity_3 P i k q ≠ v0 := by
  by_contra hcon
  simp only [not_exists, not_and, ne_eq, not_not] at hcon
  let r : ℂ := (((P.e k : ℝ) / (P.e i : ℝ) : ℝ) : ℂ)
  let Q : MvPolynomial S₀ ℂ := MvPolynomial.X ⟨k, hk⟩ - MvPolynomial.C r * MvPolynomial.X ⟨i, hi⟩ -
    MvPolynomial.C v0
  have hNeDistinct_13 : (P.e i : ℂ) ≠ 0 := by exact_mod_cast heiImpl.ne'
  have hr : r * (P.e i : ℂ) = (P.e k : ℂ) := by
    simp only [r]; push_cast; field_simp
  have hQ : Q = 0 := by
    apply hind
    intro u hu
    have hq := hcon (JInvariantUnlikelyIntersections.eeImpl u) (ballMembership_2 hu)
    simp only [Q, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, JInvariantUnlikelyIntersections.cardCharZero.β]
    unfold aevalIdentity_3 at hq
    linear_combination hq - u * hr
  have logHeightLeFinrank := congrArg (MvPolynomial.eval (fun s : S₀ => if (s : Fin n) = k then v0 + 1 else 0)) hQ
  simp [Q, hik] at logHeightLeFinrank

end


open JInvariantUnlikelyIntersections.A in
theorem ncardLeC {n : ℕ} (P : JInvariantUnlikelyIntersections.cardCharZero n) (S₀ : Finset (Fin n)) (i k : Fin n)
    (hind : JInvariantUnlikelyIntersections.Indep P S₀) (hi : i ∈ S₀ ∨ P.e i = 0) (hk : k ∈ S₀ ∨ P.e k = 0)
    (hpos : 0 < P.e i ∨ 0 < P.e k) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → (matrixDetCondition P i k C X).Finite ∧ ((matrixDetCondition P i k C X).ncard : ℝ) ≤ C := by
  have hy0 := P.hValuePos_16
  have hB0 := abs_nonneg P.B
  have hOneDivPosIdentity : 0 < 1 / P.y0Impl := one_div_pos.2 hy0
  by_cases hmainImpl : 0 < P.e i ∧ 0 < P.e k ∧ i ≠ k
  swap
  · refine ⟨1 / P.y0Impl + 2 * |P.B|, fun X hX => ?_⟩
    have hcomapImpl : 1 ≤ P.y0Impl * (1 / P.y0Impl + 2 * |P.B|) := by
      rw [mul_add, mul_one_div_cancel hy0.ne']
      have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B|)
      linarith
    have hempty : matrixDetCondition P i k (1 / P.y0Impl + 2 * |P.B|) X = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro u ⟨hu, hIm, g, hrel, hdetImpl, hns⟩
      obtain ⟨h1, h2, h3, -⟩ :=
        aevalIdentityDistinct P i k u g X _ hcomapImpl (by linarith) hX hu hIm hrel hdetImpl hpos hns
      exact hmainImpl ⟨h1, h2, h3⟩
    rw [hempty, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    positivity
  obtain ⟨heiImpl, mvPolynomialOptionEquivPolynomial, hik⟩ := hmainImpl
  have hiS : i ∈ S₀ := hi.resolve_right heiImpl.ne'
  have hkS : k ∈ S₀ := hk.resolve_right mvPolynomialOptionEquivPolynomial.ne'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |P.B| * (1 + (P.e k : ℝ) / (P.e i : ℝ)) := ⟨_, rfl⟩
  have hM0Impl : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨μ, κ, hA⟩ := memBallSelfToFun 2 ![fun _ => (1 : ℂ), aevalIdentity_3 P i k] (ball 0 1) {0} (1 / 4)
    isOpen_ball ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩)
    (by
      intro j
      fin_cases j
      · exact differentiableOn_const _
      · exact differentiableOnAevalIdentity P i k)
    isCompact_singleton (by norm_num) (by norm_num)
    (by
      intro ζ hζ
      rw [Set.mem_singleton_iff.1 hζ]
      exact ball_subset_ball (by norm_num))
  have hsum : ∀ v0 q : ℂ,
      ∑ j, (![-v0, 1] : Fin 2 → ℂ) j * (![fun _ => (1 : ℂ), aevalIdentity_3 P i k] : Fin 2 → ℂ → ℂ) j q =
        aevalIdentity_3 P i k q - v0 := by
    intro v0 q
    simp [Fin.sum_univ_two]
    ring
  have conjInProof_3 : ∀ v0 : ℂ, DifferentiableOnBallCondition_3 μ κ (1 / 4)
      (fun q => ∑ j, (![-v0, 1] : Fin 2 → ℂ) j *
        (![fun _ => (1 : ℂ), aevalIdentity_3 P i k] : Fin 2 → ℂ → ℂ) j q) 0 := by
    intro v0
    obtain ⟨q, hq, hNeInProof⟩ := aevalIdentityNeV0 P S₀ i k hind hiS hkS hik heiImpl v0
    exact hA _ ⟨q, hq, by rw [hsum]; exact sub_ne_zero.2 hNeInProof⟩ 0 (Set.mem_singleton 0)
  have hκ : 1 ≤ κ := (conjInProof_3 0).1
  have hθ : 0 < aevalIdentity_4 μ κ := by
    unfold aevalIdentity_4
    have : 0 < κ := by linarith
    positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 / P.y0Impl + 2 * |P.B| + (2 * M + 1) + 4 / aevalIdentity_4 μ κ + 2 * (μ : ℝ) := ⟨_, rfl⟩
  have hAevalIdentityIdentity_21 : 0 < 4 / aevalIdentity_4 μ κ := by positivity
  have hμ0 : (0 : ℝ) ≤ 2 * (μ : ℝ) := by positivity
  have hLeMaxLeftIdentity_13 : 1 ≤ C := by rw [hC]; linarith
  have hcomapImpl : 1 ≤ P.y0Impl * C := by
    have : P.y0Impl * C = 1 + P.y0Impl * (2 * |P.B| + (2 * M + 1) + 4 / aevalIdentity_4 μ κ + 2 * (μ : ℝ)) := by
      rw [hC]; field_simp; ring
    rw [this]
    have := mul_nonneg hy0.le (by positivity : (0 : ℝ) ≤ 2 * |P.B| + (2 * M + 1) +
      4 / aevalIdentity_4 μ κ + 2 * (μ : ℝ))
    linarith
  have submoduleMatrix_8 : 2 * |P.B| ≤ C := by rw [hC]; linarith
  have hC3 : 2 * M ≤ C := by rw [hC]; linarith
  have submoduleMatrix_21 : 4 / aevalIdentity_4 μ κ ≤ C := by rw [hC]; linarith
  have submoduleMatrix_28 : 2 * (μ : ℝ) ≤ C := by rw [hC]; linarith
  refine ⟨C, fun X hX => ?_⟩
  have hClosedBallMembership : 0 < X := by linarith
  have hptImpl : ∀ u ∈ matrixDetCondition P i k C X, ∃ b d : ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ X ∧
      aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u) = (((b : ℝ) / (d : ℝ) : ℝ) : ℂ) ∧
        ‖JInvariantUnlikelyIntersections.eeImpl u‖ < aevalIdentity_4 μ κ * (1 / 4) ∧
          ‖aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u) - aevalIdentity_3 P i k 0‖ < 1 / (2 * X ^ 2) := by
    rintro u ⟨hu, hIm, g, hrel, hdetImpl, hns⟩
    obtain ⟨-, -, -, hd0Impl, cardInProof_132, hχ⟩ := aevalIdentityDistinct P i k u g X C hcomapImpl submoduleMatrix_8 hX hu hIm hrel hdetImpl hpos hns
    obtain ⟨he1, he2Impl⟩ := expStrictBound_3 C X u.im hLeMaxLeftIdentity_13 hX hIm
    have hnorm : ‖JInvariantUnlikelyIntersections.eeImpl u‖ = Real.exp (-2 * Real.pi * u.im) := JInvariantUnlikelyIntersections.normEqExp u
    refine ⟨g 0 1, g 1 1, hd0Impl, cardInProof_132, hχ, ?_, ?_⟩
    · rw [hnorm]
      have h5 : 1 / C ≤ aevalIdentity_4 μ κ * (1 / 4) := by
        rw [one_div_le (by linarith) (by positivity)]
        calc 1 / (aevalIdentity_4 μ κ * (1 / 4)) = 4 / aevalIdentity_4 μ κ := by field_simp
          _ ≤ C := submoduleMatrix_21
      linarith
    · have hclImpl := aevalIdentityLeNorm P i k (JInvariantUnlikelyIntersections.eeImpl u) (ballMembership_2 (by linarith [hu.2.2]))
      rw [← hM, hnorm] at hclImpl
      have hep := Real.exp_pos (-2 * Real.pi * u.im)
      have h6Impl : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) < 1 := by
        have : 2 * M * Real.exp (-2 * Real.pi * u.im) * (2 * X ^ 2) ≤
            2 * C * X ^ 2 * Real.exp (-2 * Real.pi * u.im) := by
          have h7 : 0 ≤ Real.exp (-2 * Real.pi * u.im) * (X ^ 2) := by positivity
          nlinarith
        linarith
      have h8Impl : 2 * M * Real.exp (-2 * Real.pi * u.im) < 1 / (2 * X ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]; exact h6Impl
      linarith
  by_cases hNeInProof : (matrixDetCondition P i k C X).Nonempty
  · obtain ⟨u0, hu0⟩ := hNeInProof
    obtain ⟨b0Impl, d0, hHdet_7, realInProof_171, hValueEqZero_20, -, hcl0⟩ := hptImpl u0 hu0
    have hZImpl := submoduleMemInf μ κ (1 / 4) _ 0 (by norm_num) (conjInProof_3 (aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u0)))
    have hsub : matrixDetCondition P i k C X ⊆ JInvariantUnlikelyIntersections.R ∩ JInvariantUnlikelyIntersections.eeImpl ⁻¹'
        {z | z ∈ ball (0 : ℂ) (aevalIdentity_4 μ κ * (1 / 4)) ∧
          (fun q => ∑ j, (![-(aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u0)), 1] : Fin 2 → ℂ) j *
            (![fun _ => (1 : ℂ), aevalIdentity_3 P i k] : Fin 2 → ℂ → ℂ) j q) z = 0} := by
      intro u hu
      obtain ⟨b, d, hd0Impl, cardInProof_132, hχ, finsuppSingle_53, hclImpl⟩ := hptImpl u hu
      refine ⟨hu.1, mem_ball_zero_iff.2 finsuppSingle_53, ?_⟩
      show ∑ j, _ = 0
      rw [hsum, sub_eq_zero]
      have aevalInProof_80 : |(b : ℝ) / d - b0Impl / d0| < 1 / X ^ 2 := by
        have h9Impl : ((((b : ℝ) / d - b0Impl / d0 : ℝ)) : ℂ) =
            aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u) - aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u0) := by
          rw [hχ, hValueEqZero_20]; push_cast; ring
        have h10Impl : ‖aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u) - aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u0)‖ ≤
            ‖aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u) - aevalIdentity_3 P i k 0‖ + ‖aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u0) - aevalIdentity_3 P i k 0‖ := by
          have := norm_sub_le (aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u) - aevalIdentity_3 P i k 0)
            (aevalIdentity_3 P i k (JInvariantUnlikelyIntersections.eeImpl u0) - aevalIdentity_3 P i k 0)
          rwa [sub_sub_sub_cancel_right] at this
        have h11Impl : 1 / (2 * X ^ 2) + 1 / (2 * X ^ 2) = 1 / X ^ 2 := by
          field_simp; ring
        rw [← Real.norm_eq_abs, ← Complex.norm_real, h9Impl]
        linarith
      have hRealEqTrue := intermediateFieldIdentity_7 b d b0Impl d0 hd0Impl hHdet_7 X cardInProof_132 realInProof_171 aevalInProof_80
      rw [hχ, hValueEqZero_20, hRealEqTrue]
    have xEmb : (matrixDetCondition P i k C X).encard ≤ ((2 * μ : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard hsub).trans ((encardBound_17 _).trans ?_)
      push_cast
      gcongr
    refine ⟨Set.finite_of_encard_le_coe xEmb, ?_⟩
    have hnc : (matrixDetCondition P i k C X).ncard ≤ 2 * μ := by
      rw [Set.ncard_def]
      exact ENat.toNat_le_of_le_natCast xEmb
    have : ((matrixDetCondition P i k C X).ncard : ℝ) ≤ 2 * (μ : ℝ) := by exact_mod_cast hnc
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.1 hNeInProof, Set.ncard_empty]
    refine ⟨Set.finite_empty, ?_⟩
    push_cast
    linarith

end JInvariantUnlikelyIntersections.H.HdetAbsSubTheory

namespace JInvariantUnlikelyIntersections.H

theorem hdetInProof : IndepMatrixCondition_2 := by
  intro n P S₀ i k hind hi hk hpos
  exact JInvariantUnlikelyIntersections.H.HdetAbsSubTheory.ncardLeC P S₀ i k hind hi hk hpos

end JInvariantUnlikelyIntersections.H

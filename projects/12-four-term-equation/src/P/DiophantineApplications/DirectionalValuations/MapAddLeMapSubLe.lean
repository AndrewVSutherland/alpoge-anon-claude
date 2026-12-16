import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace subringIdentityOneNeZero

def castGt {F : Type} [Field F] (δ Dd : F → F) (g h : F) : F :=
  (δ g * Dd h - δ h * Dd g) / (g * h) / 2

def isHomogeneousIdentity {F : Type} [Field F] (δ q Dd : F → F) (g h : F) : F :=
  castGt δ Dd g h ^ 2 + q g / g ^ 2 * (Dd h / h) ^ 2 + q h / h ^ 2 * (Dd g / g) ^ 2 +
    Dd g / g * (Dd h / h)

lemma evalIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : natDegreeIdentity D δ q g h = isHomogeneousIdentity δ q D g h := rfl

lemma castGtIdentity_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : jjImpl D δ g h = castGt δ D g h := rfl

lemma mvPolynomialEqAeval_4 {F : Type} [Field F] (δ q Dd : F → F) (x0 x1 z : F) (h2 : (2 : F) ≠ 0)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (hz : z ≠ 0) (hs : x0 + x1 + z = 1)
    (hD : Dd z = -(Dd x0 + Dd x1)) (hMaxBound_2 : Dd (-1) = 0) (hq : q (x0 + x1 + z + -1) = 0)
    (hδ : δ (x0 + x1 + z + -1) = 0) :
    x0 ^ 2 * isHomogeneousIdentity δ q Dd x0 z + x1 ^ 2 * isHomogeneousIdentity δ q Dd x1 z -
        x0 * x1 * (Dd z / z) * ((Dd x0 / x0 - Dd x1 / x1) + Dd z / z) =
      -((Dd z / z) ^ 2 * (q (x0 + x1) - q x0 - q x1 - x0 * x1 -
          ((δ (x0 + x1) - δ x0 - δ x1) / 2) ^ 2))
      - (Dd z / z) ^ 2 * (q (x0 + x1 + z) - q (x0 + x1) - q z - (x0 + x1) * z -
          ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2) ^ 2)
      - (Dd z / z) ^ 2 * (q (x0 + x1 + z + -1) - q (x0 + x1 + z) - q (-1) -
          (x0 + x1 + z) * -1 - ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2) ^ 2)
      - (isHomogeneousIdentity δ q Dd (-1) z - (Dd z / z) ^ 2)
      - 2 * (x0 * castGt δ Dd x0 z * (x1 * castGt δ Dd x1 z) + x0 * castGt δ Dd x0 z * (-1 * castGt δ Dd (-1) z)
          + x1 * castGt δ Dd x1 z * (-1 * castGt δ Dd (-1) z)
          - (Dd z / z) ^ 2 * ((δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2)
            + (δ (x0 + x1) - δ x0 - δ x1) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2)
            + (δ (x0 + x1 + z) - δ (x0 + x1) - δ z) / 2 *
              ((δ (x0 + x1 + z + -1) - δ (x0 + x1 + z) - δ (-1)) / 2))
          + q z / z ^ 2 * Dd x0 * Dd x1 + (Dd z / z) ^ 2 * (x0 * x1 + z * (x0 + x1))
          + Dd z / z * x1 * Dd x0) := by
  rw [hq, hδ]
  simp only [isHomogeneousIdentity, castGt, hD, hMaxBound_2]
  obtain rfl : x1 = 1 - x0 - z := by linear_combination hs
  field_simp
  ring

lemma castGtEqAdd {F : Type} [Field F] (δ Dd : F → F) (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hD : Dd c = -(Dd a + Dd b)) :
    b * castGt δ Dd b c + a * castGt δ Dd a c = Dd c / c * ((δ a + δ b + δ c) / 2) := by
  simp only [castGt]
  rw [hD]
  field_simp
  ring

lemma conv {F : Type} [Field F] (δ Dd : F → F) (U a c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hc : c ≠ 0) (hDa : Dd (-a) = -Dd a) (hDrestrict : Dd (-c) = -Dd c) :
    U * (-a * castGt δ Dd (-a) (-c)) = -(U * a * castGt δ Dd a c
      - (δ (-a) + δ a) / 2 * (U * (Dd c / c)) + (δ (-c) + δ c) / 2 / c * (U * a * (Dd a / a))) := by
  simp only [castGt, hDa, hDrestrict]
  field_simp
  ring

lemma castGtEqMul_2 {F : Type} [Field F] (δ Dd : F → F) (U c : F) (h2 : (2 : F) ≠ 0)
    (hc : c ≠ 0) (hMaxBound_2 : Dd (-1) = 0) (hDrestrict : Dd (-c) = -Dd c) :
    U * (-1 * castGt δ Dd (-1) (-c)) = δ (-1) / 2 * (U * (Dd c / c)) := by
  simp only [castGt, hMaxBound_2, hDrestrict]
  field_simp
  ring


section
variable {F : Type} [Field F] (w : Valuation F Γ)

lemma rBound_30 {X Y : F} {r : Γ} (hY : Y ≠ 0) (h : w X ≤ w Y * r) : w (X / Y) ≤ r := by
  have hw : w Y ≠ 0 := (Valuation.ne_zero_iff w).mpr hY
  rw [map_div₀]
  calc w X / w Y = w X * (w Y)⁻¹ := div_eq_mul_inv _ _
    _ ≤ w Y * r * (w Y)⁻¹ := mul_le_mul_left h _
    _ = r := by rw [mul_comm (w Y) r, mul_assoc, mul_inv_cancel₀ hw, mul_one]

lemma aLePow_6 {A B : F} {R : Γ} (hA : w A ≤ 1) (hB : w B ≤ R) : w (A * B) ≤ R := by
  rw [map_mul]
  calc w A * w B ≤ 1 * R := mul_le_mul' hA hB
    _ = R := one_mul R

lemma trdegEqCardinal {P Q C : F} {R : Γ} (hP : w P ≤ R) (hQ : w Q ≤ R) (hC : w C ≤ 1) :
    w (P * Q * C) ≤ R ^ 2 := by
  rw [map_mul, map_mul, sq]
  calc w P * w Q * w C ≤ R * R * 1 := mul_le_mul' (mul_le_mul' hP hQ) hC
    _ = R * R := mul_one _

lemma normLePadicAlgCl_2 (U ω A1 A2 BallEncardCondition E2 y0Impl y1Impl hRLeY e1 e2 e3Impl subringInProof_60 d0 d1 x0 x1 z : F) (R : Γ)
    (hω : w (U * ω) ≤ R) (hy0 : w (U * y0Impl) ≤ R) (hy1 : w (U * y1Impl) ≤ R) (hy3Impl : w (U * hRLeY) ≤ R)
    (hd0Impl : w (U * d0) ≤ R) (hd1Impl : w (U * d1) ≤ R) (he1 : w e1 ≤ 1) (he2Impl : w e2 ≤ 1)
    (hExpIdentity_2 : w e3Impl ≤ 1) (hQ : w subringInProof_60 ≤ 1) (hx0 : w x0 ≤ 1) (hx1 : w x1 ≤ 1) (hz : w z ≤ 1)
    (hA1 : w A1 ≤ w 2) (hA2 : w A2 ≤ w 2) (hA3 : w BallEncardCondition ≤ w 2) (hE : w E2 ≤ w 2 * w ω ^ 2) :
    w (U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * BallEncardCondition - E2 -
      2 * (y0Impl * y1Impl + y0Impl * hRLeY + y1Impl * hRLeY - ω ^ 2 * (e1 * e2 + e1 * e3Impl + e2 * e3Impl) + subringInProof_60 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0))) ≤ w 2 * R ^ 2 := by
  have key : U ^ 2 * (-(ω ^ 2 * A1) - ω ^ 2 * A2 - ω ^ 2 * BallEncardCondition - E2 -
      2 * (y0Impl * y1Impl + y0Impl * hRLeY + y1Impl * hRLeY - ω ^ 2 * (e1 * e2 + e1 * e3Impl + e2 * e3Impl) + subringInProof_60 * d0 * d1 +
        ω ^ 2 * (x0 * x1 + z * (x0 + x1)) + ω * x1 * d0)) =
      -((U * ω) ^ 2 * A1) - (U * ω) ^ 2 * A2 - (U * ω) ^ 2 * BallEncardCondition - U ^ 2 * E2 -
      2 * ((U * y0Impl) * (U * y1Impl) * 1 + (U * y0Impl) * (U * hRLeY) * 1 + (U * y1Impl) * (U * hRLeY) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * e3Impl + e2 * e3Impl) + (U * d0) * (U * d1) * subringInProof_60
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) := by ring
  rw [key]
  have hA : ∀ A : F, w A ≤ w 2 → w ((U * ω) ^ 2 * A) ≤ w 2 * R ^ 2 := fun A h => by
    rw [map_mul, map_pow]
    calc w (U * ω) ^ 2 * w A ≤ R ^ 2 * w 2 := mul_le_mul' (pow_le_pow_left' hω 2) h
      _ = w 2 * R ^ 2 := mul_comm _ _
  have hEImpl : w (U ^ 2 * E2) ≤ w 2 * R ^ 2 := by
    rw [map_mul, map_pow]
    calc w U ^ 2 * w E2 ≤ w U ^ 2 * (w 2 * w ω ^ 2) := mul_le_mul_right hE _
      _ = w 2 * w (U * ω) ^ 2 := by rw [map_mul, mul_pow]; ac_rfl
      _ ≤ w 2 * R ^ 2 := mul_le_mul_right (pow_le_pow_left' hω 2) _
  have h1 : w (1 : F) ≤ 1 := by rw [map_one]
  have hee : w (e1 * e2 + e1 * e3Impl + e2 * e3Impl) ≤ 1 :=
    w.map_add_le (w.map_add_le (aLePow_6 w he1 he2Impl) (aLePow_6 w he1 hExpIdentity_2)) (aLePow_6 w he2Impl hExpIdentity_2)
  have hxx : w (x0 * x1 + z * (x0 + x1)) ≤ 1 :=
    w.map_add_le (aLePow_6 w hx0 hx1) (aLePow_6 w hz (w.map_add_le hx0 hx1))
  have hS : w ((U * y0Impl) * (U * y1Impl) * 1 + (U * y0Impl) * (U * hRLeY) * 1 + (U * y1Impl) * (U * hRLeY) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * e3Impl + e2 * e3Impl) + (U * d0) * (U * d1) * subringInProof_60
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1) ≤ R ^ 2 :=
    w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le
      (trdegEqCardinal w hy0 hy1 h1) (trdegEqCardinal w hy0 hy3Impl h1)) (trdegEqCardinal w hy1 hy3Impl h1)) (trdegEqCardinal w hω hω hee))
      (trdegEqCardinal w hd0Impl hd1Impl hQ)) (trdegEqCardinal w hω hω hxx)) (trdegEqCardinal w hω hd0Impl hx1)
  have hPowEqLeRfl : w (2 * ((U * y0Impl) * (U * y1Impl) * 1 + (U * y0Impl) * (U * hRLeY) * 1 + (U * y1Impl) * (U * hRLeY) * 1
        - (U * ω) * (U * ω) * (e1 * e2 + e1 * e3Impl + e2 * e3Impl) + (U * d0) * (U * d1) * subringInProof_60
        + (U * ω) * (U * ω) * (x0 * x1 + z * (x0 + x1)) + (U * ω) * (U * d0) * x1)) ≤
      w 2 * R ^ 2 := by
    rw [map_mul]; exact mul_le_mul_right hS _
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le
    (by rw [Valuation.map_neg]; exact hA A1 hA1) (hA A2 hA2)) (hA BallEncardCondition hA3)) hEImpl) hPowEqLeRfl

end

end subringIdentityOneNeZero

theorem subringIdentityOneNeZero : CenterInvariantDualCondition := by
  intro hL K F _ _ _ _ _ D u hs w δ q hw2Impl hA hF hmax
  have hL2 : ∀ h : F, h ≠ 0 → w (natDegreeIdentity D δ q (-1) h - subringIdentity D h ^ 2) ≤ w 2 * w (subringIdentity D h) ^ 2 :=
    fun h hh => (hL K F D u hs w δ q hw2Impl hA hF 1 h 1 one_ne_zero hh one_ne_zero).2.1
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hU : u 3 ≠ 0 := hs.ne 3
  have hle : ∀ i, w (u i) ≤ w (u 3) := fun i => by
    rw [hmax]; exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hs.eq
  have hMaxIdentity_25 : ∀ g h : F, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hA.add g h; rwa [Nat.cast_ofNat] at this
  have hMulIdentity_333 : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hA.mul g h; rwa [Nat.cast_ofNat] at this
  have hValueNonneg : δ 0 = 0 := by
    have h := hMulIdentity_333 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h := hMulIdentity_333 1 1
    simp only [map_one, mul_one, one_mul] at h
    have h' : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [h', Valuation.map_neg] at h
  have hInlIdentity_5 : w (δ (-1)) ≤ w 2 := by
    have h := hMaxIdentity_25 1 (-1)
    rw [add_neg_cancel, hValueNonneg, Valuation.map_neg, map_one, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]; exact w.map_sub_le (by rw [Valuation.map_neg]; exact h) hδ1
  have hq0Impl : q 0 = 0 := by
    have h := hF.bound 0
    rw [map_zero, zero_pow two_ne_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hμ : ∀ g, w (δ (-g) + δ g) ≤ w 2 * w g := fun g => by
    have h := hMulIdentity_333 (-1) g
    rw [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]; refine w.map_add_le h ?_
    rw [map_mul]
    calc w g * w (δ (-1)) ≤ w g * w 2 := mul_le_mul_right hInlIdentity_5 _
      _ = w 2 * w g := mul_comm _ _
  have hadd1 : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w (δ (g + h) - δ g - δ h) ≤ w 2 := fun g h hg hh =>
    calc _ ≤ w 2 * max (w g) (w h) := hMaxIdentity_25 g h
      _ ≤ w 2 * 1 := mul_le_mul_right (max_le hg hh) _
      _ = w 2 := mul_one _
  have he : ∀ g h : F, w g ≤ 1 → w h ≤ 1 → w ((δ (g + h) - δ g - δ h) / 2) ≤ 1 :=
    fun g h hg hh => subringIdentityOneNeZero.rBound_30 w h2 (by rw [mul_one]; exact hadd1 g h hg hh)
  have hFa : ∀ g h : F, w g ≤ 1 → w h ≤ 1 →
      w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w 2 :=
    fun g h hg hh => calc _ ≤ w 2 * max (w g) (w h) ^ 2 := hF.add g h
      _ ≤ w 2 * 1 := mul_le_mul_right (pow_le_one' (max_le hg hh) 2) _
      _ = w 2 := mul_one _
  have hMaxBound_2 : D (-1 : F) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hDn : ∀ g : F, D (-g) = -D g := fun g => map_neg D g
  have logHeightInProof_13 : prodMemF D δ q u = natDegreeIdentity D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by simp only [prodMemF, neg_div]
  have s2 : (swap (0 : Fin 4) 1) 2 = 2 := by decide
  have s3Impl : (swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hhs : prodMemF D δ q (u ∘ swap 0 1) = natDegreeIdentity D δ q (-(u 0 / u 3)) (-(u 2 / u 3)) := by
    simp only [prodMemF, Function.comp_apply, swap_apply_right, s2, s3Impl, neg_div]
  have hLtOfLtOfLeIdentity_7 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
  rw [logHeightInProof_13, hhs, show gam D u = subringIdentity D (u 0 / u 1) + subringIdentity D (u 2 / u 3) from rfl, hLtOfLtOfLeIdentity_7]
  have hu0 : u 0 = u 3 * (u 0 / u 3) := by field_simp
  have hu1 : u 1 = u 3 * (u 1 / u 3) := by field_simp
  have hu2 : u 2 = u 3 * (u 2 / u 3) := by field_simp
  have hwa : w (u 0 / u 3) ≤ 1 := subringIdentityOneNeZero.rBound_30 w hU (by rw [mul_one]; exact hle 0)
  have hwb : w (u 1 / u 3) ≤ 1 := subringIdentityOneNeZero.rBound_30 w hU (by rw [mul_one]; exact hle 1)
  have hwc : w (u 2 / u 3) ≤ 1 := subringIdentityOneNeZero.rBound_30 w hU (by rw [mul_one]; exact hle 2)
  have ha : u 0 / u 3 ≠ 0 := div_ne_zero (hs.ne 0) hU
  have hb : u 1 / u 3 ≠ 0 := div_ne_zero (hs.ne 1) hU
  have hc : u 2 / u 3 ≠ 0 := div_ne_zero (hs.ne 2) hU
  generalize u 0 / u 3 = a at hu0 hwa ha ⊢
  generalize u 1 / u 3 = b at hu1 hwb hb ⊢
  generalize u 2 / u 3 = c at hu2 hwc hc ⊢
  have habc : a + b + c = -1 := by
    rw [hu0, hu1, hu2] at hsum
    have h' : u 3 * (a + b + c + 1) = 0 := by linear_combination hsum
    have := (mul_eq_zero.mp h').resolve_left hU
    linear_combination this
  rw [hu0, hu1]
  have hDEqRange : D c = -(D a + D b) := by
    have h := congrArg D habc
    rw [map_add, map_add, hMaxBound_2] at h
    linear_combination h
  have hwn : ∀ g : F, w g ≤ 1 → w (-g) ≤ 1 := fun g hg => by rwa [Valuation.map_neg]
  have hw1 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  have hRLeA : w (u 3 * a * subringIdentityOneNeZero.castGt δ D a c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * subringIdentity D c)) := by
    calc w (u 3 * a * subringIdentityOneNeZero.castGt δ D a c) = w (u 3 * a) * w (jjImpl D δ a c) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hRb : w (u 3 * b * subringIdentityOneNeZero.castGt δ D b c) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * subringIdentity D c)) := by
    calc w (u 3 * b * subringIdentityOneNeZero.castGt δ D b c) = w (u 3 * b) * w (jjImpl D δ b c) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c := mul_le_mul_right (le_max_left _ _) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have hMulLeMax_3 : w (u 3 * a * (D a / a)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * subringIdentity D c)) := by
    calc w (u 3 * a * (D a / a)) = w (u 3 * a) * w (subringIdentity D a) := map_mul _ _ _
      _ ≤ w (u 3 * a) * size D w δ a c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_right _ _)
  have hMulLeMax_2 : w (u 3 * b * (D b / b)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * subringIdentity D c)) := by
    calc w (u 3 * b * (D b / b)) = w (u 3 * b) * w (subringIdentity D b) := map_mul _ _ _
      _ ≤ w (u 3 * b) * size D w δ b c :=
        mul_le_mul_right (le_max_of_le_right (le_max_left _ _)) _
      _ ≤ _ := le_max_of_le_left (le_max_left _ _)
  have hMulLeMax : w (u 3 * (D c / c)) ≤ max (max (w (u 3 * b) * size D w δ b c)
      (w (u 3 * a) * size D w δ a c)) (w (u 3 * subringIdentity D c)) := le_max_right _ _
  have coeffFinsupp_4 : ∀ g, w g ≤ 1 → w ((δ (-g) + δ g) / 2) ≤ 1 := fun g hg =>
    subringIdentityOneNeZero.rBound_30 w h2 (le_trans (hμ g)
      (by rw [mul_one]; exact mul_le_mul_right hg _ |>.trans (le_of_eq (mul_one _))))
  have arithmeticEffectiveForm_60 : ∀ g, g ≠ 0 → w ((δ (-g) + δ g) / 2 / g) ≤ 1 := fun g hg =>
    subringIdentityOneNeZero.rBound_30 w hg (by rw [mul_one]; exact subringIdentityOneNeZero.rBound_30 w h2 (hμ g))
  refine ⟨?_, ?_⟩
  ·
    have k1Impl : u 3 * b * jjImpl D δ b c + u 3 * a * jjImpl D δ a c =
        u 3 * subringIdentity D c * ((δ a + δ b + δ c) / 2) := by
      rw [subringIdentityOneNeZero.castGtIdentity_14, subringIdentityOneNeZero.castGtIdentity_14, mul_assoc, mul_assoc, ← mul_add,
        subringIdentityOneNeZero.castGtEqAdd δ D a b c h2 ha hb hc hDEqRange]
      simp only [subringIdentity]; ring
    have e : δ a + δ b + δ c = -(δ (a + b) - δ a - δ b) - (δ (a + b + c) - δ (a + b) - δ c) +
        δ (-1) := by rw [← habc]; ring
    have hS : w ((δ a + δ b + δ c) / 2) ≤ 1 := by
      refine subringIdentityOneNeZero.rBound_30 w h2 ?_
      rw [mul_one, e]
      refine w.map_add_le (w.map_sub_le ?_ (hadd1 _ _ (w.map_add_le hwa hwb) hwc)) hInlIdentity_5
      rw [Valuation.map_neg]; exact hadd1 _ _ hwa hwb
    rw [k1Impl, map_mul]
    calc w (u 3 * subringIdentity D c) * w ((δ a + δ b + δ c) / 2) ≤ w (u 3 * subringIdentity D c) * 1 :=
        mul_le_mul_right hS _
      _ = w (u 3 * subringIdentity D c) := mul_one _
  ·
    have hSubringIdentityEqSub : subringIdentity D (a / b) = D a / a - D b / b := by
      simp only [subringIdentity]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
    have valuationEqOne_5 : (u 3 * b) ^ 2 * natDegreeIdentity D δ q (-b) (-c) + (u 3 * a) ^ 2 * natDegreeIdentity D δ q (-a) (-c) -
        u 3 * a * (u 3 * b) * subringIdentity D c * (subringIdentity D (a / b) + subringIdentity D c) =
        u 3 ^ 2 * ((-a) ^ 2 * subringIdentityOneNeZero.isHomogeneousIdentity δ q D (-a) (-c) +
          (-b) ^ 2 * subringIdentityOneNeZero.isHomogeneousIdentity δ q D (-b) (-c) -
          -a * -b * (D (-c) / -c) * ((D (-a) / -a - D (-b) / -b) + D (-c) / -c)) := by
      rw [subringIdentityOneNeZero.evalIdentity_11, subringIdentityOneNeZero.evalIdentity_11, hSubringIdentityEqSub]; simp only [subringIdentity, hDn, neg_div_neg_eq]; ring
    have hs' : -a + -b + -c = 1 := by linear_combination -habc
    have hz0Impl : -a + -b + -c + -1 = 0 := by linear_combination -habc
    rw [valuationEqOne_5, subringIdentityOneNeZero.mvPolynomialEqAeval_4 δ q D (-a) (-b) (-c) h2 (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (neg_ne_zero.mpr hc) hs' (by rw [hDn, hDn, hDn, hDEqRange]; ring) hMaxBound_2 (by rw [hz0Impl, hq0Impl])
      (by rw [hz0Impl, hValueNonneg])]
    have hωc : D (-c) / -c = D c / c := by rw [hDn, neg_div_neg_eq]
    refine subringIdentityOneNeZero.normLePadicAlgCl_2 w (u 3) (D (-c) / -c) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by rw [hωc]; exact hMulLeMax) ?_ ?_ ?_ ?_ ?_ (he _ _ (hwn a hwa) (hwn b hwb))
      (he _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (he _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1) ?_
      (hwn a hwa) (hwn b hwb) (hwn c hwc) (hFa _ _ (hwn a hwa) (hwn b hwb))
      (hFa _ _ (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc))
      (hFa _ _ (w.map_add_le (w.map_add_le (hwn a hwa) (hwn b hwb)) (hwn c hwc)) hw1)
      (hL2 (-c) (neg_ne_zero.mpr hc))
    · rw [subringIdentityOneNeZero.conv δ D (u 3) a c h2 ha hc (hDn a) (hDn c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRLeA (subringIdentityOneNeZero.aLePow_6 w (coeffFinsupp_4 a hwa) hMulLeMax))
        (subringIdentityOneNeZero.aLePow_6 w (arithmeticEffectiveForm_60 c hc) hMulLeMax_3)
    · rw [subringIdentityOneNeZero.conv δ D (u 3) b c h2 hb hc (hDn b) (hDn c), Valuation.map_neg]
      exact w.map_add_le (w.map_sub_le hRb (subringIdentityOneNeZero.aLePow_6 w (coeffFinsupp_4 b hwb) hMulLeMax))
        (subringIdentityOneNeZero.aLePow_6 w (arithmeticEffectiveForm_60 c hc) hMulLeMax_2)
    · rw [subringIdentityOneNeZero.castGtEqMul_2 δ D (u 3) c h2 hc hMaxBound_2 (hDn c)]
      exact subringIdentityOneNeZero.aLePow_6 w (subringIdentityOneNeZero.rBound_30 w h2 (by rw [mul_one]; exact hInlIdentity_5)) hMulLeMax
    · have e : u 3 * D (-a) = -(u 3 * a * (D a / a)) := by rw [hDn]; field_simp
      rw [e, Valuation.map_neg]; exact hMulLeMax_3
    · have e : u 3 * D (-b) = -(u 3 * b * (D b / b)) := by rw [hDn]; field_simp
      rw [e, Valuation.map_neg]; exact hMulLeMax_2
    · exact subringIdentityOneNeZero.rBound_30 w (pow_ne_zero 2 (neg_ne_zero.mpr hc))
        (by rw [mul_one, map_pow]; exact hF.bound (-c))

end Arithmetic.LevelSeven

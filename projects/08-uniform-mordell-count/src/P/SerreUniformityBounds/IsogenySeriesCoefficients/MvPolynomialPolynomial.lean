module
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.NatDegreeEqPolynomial
public import P.SerreUniformityBounds.IsogenySeriesCoefficients.Derivative

@[expose] public section

namespace Corollaries

open PowerSeries Corollaries.DegreeOfXPowOfNeDegreeOfEqSupTheory

variable {K : Type} [Field K]

private noncomputable def mvPolynomialInProof_747 (j₀ : K) (ψ : K⟦X⟧) : MvPolynomial (Fin 2) K →ₐ[K] K⟦X⟧ :=
  MvPolynomial.aeval ![C j₀ + X, C j₀ + ψ]

private theorem mvPolynomialEqAdd_9 (j₀ : K) (ψ : K⟦X⟧) :
    mvPolynomialInProof_747 j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by
  simp [mvPolynomialInProof_747]

private theorem mvPolynomialEqAdd_4 (j₀ : K) (ψ : K⟦X⟧) :
    mvPolynomialInProof_747 j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by
  simp [mvPolynomialInProof_747]

private theorem derivativeEqMvPolynomial_10 (j₀ : K) (ψ : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    derivative (mvPolynomialInProof_747 j₀ ψ P) = mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 0 P) +
      mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 P) * derivative ψ := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · simp only [map_add, hp, hq]; ring
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, mvPolynomialEqAdd_9, hp]; ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, mvPolynomialEqAdd_4, hp]; ring

private theorem powDvdMvPolynomial_3 (j₀ : K) {ψ χ : K⟦X⟧} {N : ℕ} (h : (X : K⟦X⟧) ^ N ∣ ψ - χ)
    (P : MvPolynomial (Fin 2) K) : (X : K⟦X⟧) ^ N ∣ mvPolynomialInProof_747 j₀ ψ P - mvPolynomialInProof_747 j₀ χ P := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [map_mul, mvPolynomialEqAdd_9]
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
    · simp only [map_mul, mvPolynomialEqAdd_4]
      have : mvPolynomialInProof_747 j₀ ψ p * (C j₀ + ψ) - mvPolynomialInProof_747 j₀ χ p * (C j₀ + χ) =
          (mvPolynomialInProof_747 j₀ ψ p - mvPolynomialInProof_747 j₀ χ p) * (C j₀ + ψ) + mvPolynomialInProof_747 j₀ χ p * (ψ - χ) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

private theorem powDvdMvPolynomial_5 (j₀ : K) (ψ t : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    t ^ 2 ∣ mvPolynomialInProof_747 j₀ (ψ + t) P - mvPolynomialInProof_747 j₀ ψ P - mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 P) * t := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · have : mvPolynomialInProof_747 j₀ (ψ + t) (p + q) - mvPolynomialInProof_747 j₀ ψ (p + q) -
        mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 (p + q)) * t =
        (mvPolynomialInProof_747 j₀ (ψ + t) p - mvPolynomialInProof_747 j₀ ψ p - mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 p) * t) +
        (mvPolynomialInProof_747 j₀ (ψ + t) q - mvPolynomialInProof_747 j₀ ψ q - mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 q) * t) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  · obtain ⟨r, hr⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨r * (C j₀ + X), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, mvPolynomialEqAdd_9,
        smul_eq_mul]
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, map_zero, mul_zero, zero_add]
      linear_combination (C j₀ + X) * hr
    · refine ⟨mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 p) + r * (C j₀ + ψ + t), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, mvPolynomialEqAdd_4,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      linear_combination (C j₀ + ψ + t) * hr

private noncomputable def mvPolynomialInProof_965 (A P : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 1 A * (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P) -
    (m : MvPolynomial (Fin 2) K) * P * (MvPolynomial.pderiv 1 A *
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A) -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))

private noncomputable def mvPolynomialInProof_917 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.pderiv 0 A

private noncomputable def mvPolynomialInProof_695 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  mvPolynomialInProof_965 A (mvPolynomialInProof_917 A) 1

private noncomputable def mvPolynomialInProof_1005 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  mvPolynomialInProof_965 A (mvPolynomialInProof_695 A) 3

private noncomputable def mvPolynomialInProof_994 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a := MvPolynomial.pderiv 1 A
  (2 * mvPolynomialInProof_917 A * mvPolynomialInProof_1005 A - 3 * mvPolynomialInProof_695 A ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    mvPolynomialInProof_917 A ^ 4 * a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
    mvPolynomialInProof_917 A ^ 2 * a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem powDvdDerivative {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f) :
    (X : K⟦X⟧) ^ (n - 1) ∣ derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

private theorem mvPolynomialIdentity_464 (A P : MvPolynomial (Fin 2) K) (j₀ : K) (ψ d : K⟦X⟧) (m : ℕ) :
    mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 3) * derivative d -
        mvPolynomialInProof_747 j₀ ψ (mvPolynomialInProof_965 A P (m + 1)) =
      mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) ^ 2 *
          derivative (mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvPolynomialInProof_747 j₀ ψ P) +
        mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) * mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 P) *
          derivative (mvPolynomialInProof_747 j₀ ψ A) -
        (m + 1) * (mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) *
            mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A)) -
          mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 0 A) *
            mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))) *
          (mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvPolynomialInProof_747 j₀ ψ P) -
        (m + 1) * mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A)) *
          derivative (mvPolynomialInProof_747 j₀ ψ A) *
          (mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - mvPolynomialInProof_747 j₀ ψ P +
            mvPolynomialInProof_747 j₀ ψ P) := by
  rw [map_sub, Derivation.leibniz, derivative_pow, derivativeEqMvPolynomial_10 j₀ ψ P,
    derivativeEqMvPolynomial_10 j₀ ψ A, derivativeEqMvPolynomial_10 j₀ ψ (MvPolynomial.pderiv 1 A)]
  simp only [mvPolynomialInProof_965, map_sub, map_mul, map_natCast, smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem powDvdMvPolynomial_2 (A : MvPolynomial (Fin 2) K) (j₀ : K) (ψ : K⟦X⟧) {M : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mvPolynomialInProof_747 j₀ ψ A) :
    (X : K⟦X⟧) ^ (M - 3) ∣ mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) ^ 6 * derivativeInProof_14 j₀ ψ -
      mvPolynomialInProof_747 j₀ ψ (mvPolynomialInProof_994 A) := by
  set a := mvPolynomialInProof_747 j₀ ψ (MvPolynomial.pderiv 1 A) with ha
  set p1 := mvPolynomialInProof_747 j₀ ψ (mvPolynomialInProof_917 A) with hp1
  set p2 := mvPolynomialInProof_747 j₀ ψ (mvPolynomialInProof_695 A) with hp2
  set p3Impl := mvPolynomialInProof_747 j₀ ψ (mvPolynomialInProof_1005 A) with hp3
  have hE : (X : K⟦X⟧) ^ (M - 1) ∣ derivative (mvPolynomialInProof_747 j₀ ψ A) := powDvdDerivative hM
  have he1 : a ^ (0 + 1) * derivative ψ - p1 = derivative (mvPolynomialInProof_747 j₀ ψ A) := by
    rw [derivativeEqMvPolynomial_10, hp1, mvPolynomialInProof_917, map_neg, ha]; ring
  have h1 : (X : K⟦X⟧) ^ (M - 1) ∣ a ^ (0 + 1) * derivative ψ - p1 := he1 ▸ hE
  have h2 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 := by
    have hs := mvPolynomialIdentity_464 A (mvPolynomialInProof_917 A) j₀ ψ (derivative ψ) 0
    rw [← ha, ← hp1] at hs
    rw [hp2, mvPolynomialInProof_695, show (2 + 1 : ℕ) = 0 + 3 from rfl, hs]
    have hd := powDvdDerivative h1
    have hEImpl : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (mvPolynomialInProof_747 j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h1Impl : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
      (pow_dvd_pow _ (by omega)).trans h1
    have hd' : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (a ^ (0 + 1) * derivative ψ - p1) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hEImpl _))
      (dvd_mul_of_dvd_right h1Impl _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hEImpl _) _)
  have h3 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (4 + 1) * derivative (derivative (derivative ψ)) - p3Impl := by
    have hs := mvPolynomialIdentity_464 A (mvPolynomialInProof_695 A) j₀ ψ (derivative (derivative ψ)) 2
    rw [← ha, ← hp2] at hs
    rw [hp3, mvPolynomialInProof_1005, show (4 + 1 : ℕ) = 2 + 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, hs]
    have hd := powDvdDerivative h2
    have hEImpl : (X : K⟦X⟧) ^ (M - 3) ∣ derivative (mvPolynomialInProof_747 j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h2' : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
      (pow_dvd_pow _ (by omega)).trans h2
    have hd' : (X : K⟦X⟧) ^ (M - 3) ∣
        derivative (a ^ (2 + 1) * derivative (derivative ψ) - p2) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hEImpl _))
      (dvd_mul_of_dvd_right h2' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hEImpl _) _)
  have hSubMembershipEqNNReal : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
    (pow_dvd_pow _ (by omega)).trans h1
  have hPowEqH2 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
    (pow_dvd_pow _ (by omega)).trans h2
  set e1 := a ^ (0 + 1) * derivative ψ - p1 with derivativeInProof_35
  set e2 := a ^ (2 + 1) * derivative (derivative ψ) - p2 with derivativeInProof_37
  set e3Impl := a ^ (4 + 1) * derivative (derivative (derivative ψ)) - p3Impl with derivativeInProof_36
  have hx : mvPolynomialInProof_747 j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by simp [mvPolynomialInProof_747]
  have hy : mvPolynomialInProof_747 j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by simp [mvPolynomialInProof_747]
  set x := C j₀ + (X : K⟦X⟧) with hxd
  set y := C j₀ + ψ with distInProof_13
  have key : a ^ 6 * derivativeInProof_14 j₀ ψ - mvPolynomialInProof_747 j₀ ψ (mvPolynomialInProof_994 A) =
      e1 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (2 * p3Impl + 2 * e3Impl) +
          (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) * a ^ 2 *
            (4 * p1 ^ 3 + 6 * p1 ^ 2 * e1 + 4 * p1 * e1 ^ 2 + e1 ^ 3) -
          (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) * a ^ 4 * (2 * p1 + e1)) +
        e2 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (-3) * (2 * p2 + e2)) +
        e3Impl * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * 2 * p1) := by
    simp only [mvPolynomialInProof_994, derivativeInProof_14, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy,
      ← ha, ← hp1, ← hp2, ← hp3, derivativeInProof_35, derivativeInProof_37, derivativeInProof_36]
    ring
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left hSubMembershipEqNNReal _) (dvd_mul_of_dvd_left hPowEqH2 _))
    (dvd_mul_of_dvd_left h3 _)

private theorem ofNatEqZero (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem mvPolynomialEqZero_127 (i : Fin 2) (n : ℕ) :
    (n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem mvPolynomialIdentity_573 (i k : Fin 2) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).degreeOf i ≤ if i = k then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private theorem mvPolynomialIdentity_323 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 * (MvPolynomial.X k - 1728) ^ 2).degreeOf i ≤
      if i = k then 4 else 0 := by
  have h1 := mvPolynomialIdentity_573 (K := K) i k
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 2) K) - 1728).degreeOf i ≤
      if i = k then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [ofNatEqZero]; omega))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h2)
  split_ifs at h3 h4 ⊢ <;> omega

private theorem mvPolynomialIdentity_566 (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 - 1968 * MvPolynomial.X k +
      2654208).degreeOf i ≤ if i = k then 2 else 0 := by
  have h1 := mvPolynomialIdentity_573 (K := K) i k
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_mul_le i (1968 : MvPolynomial (Fin 2) K)
    (MvPolynomial.X k)).trans (Nat.add_le_add_left h1 _)
  rw [ofNatEqZero] at h4
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [ofNatEqZero]; omega))
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    split_ifs at h3 h4 ⊢ <;> omega

private theorem mvPolynomialLeAdd_19 {A P : MvPolynomial (Fin 2) K} {δ d : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) (hP : P.degreeOf i ≤ d) (m : ℕ) :
    (mvPolynomialInProof_965 A P m).degreeOf i ≤ 2 * δ + d := by
  have ha := (mvPolynomialLeDegreeOf_2 i 1 A).trans (hA i)
  have hx := (mvPolynomialLeDegreeOf_2 i 0 A).trans (hA i)
  have hax := ((mvPolynomialLeDegreeOf_2 i 0 _).trans (mvPolynomialLeDegreeOf_2 i 1 A)).trans (hA i)
  have hay := ((mvPolynomialLeDegreeOf_2 i 1 _).trans (mvPolynomialLeDegreeOf_2 i 1 A)).trans (hA i)
  have hpx := (mvPolynomialLeDegreeOf_2 i 0 P).trans hP
  have hpy := (mvPolynomialLeDegreeOf_2 i 1 P).trans hP
  unfold mvPolynomialInProof_965
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have := (MvPolynomial.degreeOf_sub_le i (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P)
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P)).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hpx))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hpy)))
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (m : MvPolynomial (Fin 2) K) P).trans
      (Nat.add_le_add_right (le_of_eq (mvPolynomialEqZero_127 i m)) _)
    have h2 := (MvPolynomial.degreeOf_sub_le i
      (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A))
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hax))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hay)))
    omega

private theorem mvPolynomialLeAdd_12 {A : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) : (mvPolynomialInProof_994 A).degreeOf i ≤ 6 * δ + 4 := by
  have ha := (mvPolynomialLeDegreeOf_2 i 1 A).trans (hA i)
  have h1 : (mvPolynomialInProof_917 A).degreeOf i ≤ δ := by
    unfold mvPolynomialInProof_917
    rw [MvPolynomial.degreeOf_neg]
    exact (mvPolynomialLeDegreeOf_2 i 0 A).trans (hA i)
  have h2 : (mvPolynomialInProof_695 A).degreeOf i ≤ 2 * δ + δ := mvPolynomialLeAdd_19 hA i h1 1
  have h3 : (mvPolynomialInProof_1005 A).degreeOf i ≤ 2 * δ + (2 * δ + δ) := mvPolynomialLeAdd_19 hA i h2 3
  have qx := mvPolynomialIdentity_323 (K := K) i 0
  have qy := mvPolynomialIdentity_323 (K := K) i 1
  have mvPolynomialBound_2 := mvPolynomialIdentity_566 (K := K) i 0
  have subIsSymm := mvPolynomialIdentity_566 (K := K) i 1
  have hxy : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  unfold mvPolynomialInProof_994
  simp only
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have u1 : (2 * mvPolynomialInProof_917 A * mvPolynomialInProof_1005 A).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i (2 * mvPolynomialInProof_917 A) (mvPolynomialInProof_1005 A)).trans
          (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le i 2 (mvPolynomialInProof_917 A)).trans
            (Nat.add_le_add (le_of_eq (ofNatEqZero i 2)) h1)) h3)
        omega
      have primrecGtUnpair : (3 * mvPolynomialInProof_695 A ^ 2).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i 3 (mvPolynomialInProof_695 A ^ 2)).trans
          (Nat.add_le_add (le_of_eq (ofNatEqZero i 3))
            ((MvPolynomial.degreeOf_pow_le i (mvPolynomialInProof_695 A) 2).trans (Nat.mul_le_mul_left 2 h2)))
        omega
      have t1 := (MvPolynomial.degreeOf_sub_le i (2 * mvPolynomialInProof_917 A * mvPolynomialInProof_1005 A)
        (3 * mvPolynomialInProof_695 A ^ 2)).trans (max_le u1 primrecGtUnpair)
      have t2 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add qx qy)
      rcases hxy with rfl | rfl <;> simp at t2 <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
          ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 h1))
          ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 ha)))) subIsSymm)
      rcases hxy with rfl | rfl <;> simp at t1 qx <;> omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h1))
        ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 ha)))) mvPolynomialBound_2)
    rcases hxy with rfl | rfl <;> simp at t1 qy <;> omega

private theorem xLeEval (j₀ : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) {M k : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ mvPolynomialInProof_747 j₀ φ A) (hk : k ≤ M) {w : K⟦X⟧} (hw : IsUnit w)
    (ha : mvPolynomialInProof_747 j₀ φ (MvPolynomial.pderiv 1 A) = X ^ k * w) :
    ∃ ψ : K⟦X⟧, (X : K⟦X⟧) ^ (M - k) ∣ ψ - φ ∧ (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mvPolynomialInProof_747 j₀ ψ A := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨r, hr⟩ := powDvdMvPolynomial_5 j₀ φ (-(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧))) A
  refine ⟨φ + -(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧)), ⟨-(e * (↑(v⁻¹) : K⟦X⟧)), by ring⟩,
    ⟨(e * (↑(v⁻¹) : K⟦X⟧)) ^ 2 * r, ?_⟩⟩
  have hXLePow : (X : K⟦X⟧) ^ M = X ^ k * X ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have hvImpl : (↑v : K⟦X⟧) * (↑(v⁻¹) : K⟦X⟧) = 1 := Units.mul_inv v
  rw [he, ha, hXLePow] at hr
  have h2 : (X : K⟦X⟧) ^ (2 * (M - k)) = (X ^ (M - k)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2]
  linear_combination hr - X ^ k * X ^ (M - k) * e * hvImpl

theorem mvPolynomialPolynomial_13 : CharZeroMvPolynomialCondition_37 := by
  intro K _ _ j₀ u φ A δ hMulLeAdd hu hφ hA hdegImpl hdvd
  change (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ mvPolynomialInProof_747 (j₀ : K) φ A at hdvd
  change mvPolynomialInProof_747 (j₀ : K) φ A = 0
  have mvPowerSeriesPderiv := derivativeEqZero_3 hφ
  have hRingHomIdentity_8 : ∀ (ψ : K⟦X⟧) (R : Polynomial K), mvPolynomialInProof_747 (j₀ : K) ψ
      (Polynomial.aeval (MvPolynomial.X 0) R) = Polynomial.aeval (C (j₀ : K) + X) R := by
    intro ψ R
    rw [← Polynomial.aeval_algHom_apply]
    simp [mvPolynomialInProof_747]
  have helim : ∀ {B : MvPolynomial (Fin 2) K} {b N : ℕ}, 0 < A.degreeOf 1 → ¬ A ∣ B →
      (∀ i, B.degreeOf i ≤ b) → (X : K⟦X⟧) ^ N ∣ mvPolynomialInProof_747 (j₀ : K) φ A →
      (X : K⟦X⟧) ^ N ∣ mvPolynomialInProof_747 (j₀ : K) φ B → N ≤ 2 * δ * b := by
    intro B b N hpos hAB hb hNoetherian hNB
    obtain ⟨R, hR0Impl, hInsertNotMem, U, V, hUV⟩ := evalIdentity_82 hA hpos hAB hdegImpl hb
    have hN : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C (j₀ : K) + X) R := by
      rw [← hRingHomIdentity_8 φ R, hUV, map_add, map_mul, map_mul]
      exact dvd_add (dvd_mul_of_dvd_right hNoetherian _) (dvd_mul_of_dvd_right hNB _)
    exact (nLeNatDegree _ hR0Impl hN).trans hInsertNotMem
  by_cases h1 : A.degreeOf 1 = 0
  · exfalso
    obtain ⟨R, hDegreeLeMul, rfl⟩ := natDegreeEqPolynomial_8 h1
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hA
    rw [hRingHomIdentity_8] at hdvd
    have := nLeNatDegree _ hR hdvd
    have := hdegImpl 0
    nlinarith
  have hpos : 0 < A.degreeOf 1 := Nat.pos_of_ne_zero h1
  have hδ : 1 ≤ δ := hpos.trans_le (hdegImpl 1)
  have hAy : ¬ (X : K⟦X⟧) ^ (2 * δ * δ + 1) ∣
      mvPolynomialInProof_747 (j₀ : K) φ (MvPolynomial.pderiv 1 A) := by
    intro h
    have := helim hpos (mvPolynomialDivisibility_4 hA hpos)
      (fun i => (mvPolynomialLeDegreeOf_2 i 1 A).trans (hdegImpl i))
      ((pow_dvd_pow _ (by nlinarith)).trans hdvd) h
    omega
  obtain ⟨k, hk, w, hw, ha⟩ := isUnitEqPow_2 hAy
  by_cases hB : A ∣ mvPolynomialInProof_994 A
  · have step : ∀ M, 60 * δ ^ 2 + 1 ≤ M → (X : K⟦X⟧) ^ M ∣ mvPolynomialInProof_747 (j₀ : K) φ A →
        (X : K⟦X⟧) ^ (M + 1) ∣ mvPolynomialInProof_747 (j₀ : K) φ A := by
      intro M hM hCoeffEqMulPos
      have hKLtM : 8 * k + 5 ≤ M := by nlinarith
      obtain ⟨ψ, hψφ, hpEq⟩ := xLeEval (j₀ : K) φ A hCoeffEqMulPos (by omega) hw ha
      obtain ⟨w', hw', ha'⟩ : ∃ w' : K⟦X⟧, IsUnit w' ∧
          mvPolynomialInProof_747 (j₀ : K) ψ (MvPolynomial.pderiv 1 A) = X ^ k * w' := by
        obtain ⟨r, hr⟩ := powDvdMvPolynomial_3 (j₀ : K) hψφ (MvPolynomial.pderiv 1 A)
        refine ⟨w + X ^ (M - k - k) * r, ?_, ?_⟩
        · rw [PowerSeries.isUnit_iff_constantCoeff] at hw ⊢
          have : M - k - k ≠ 0 := by omega
          simpa [map_add, map_mul, map_pow, constantCoeff_X, zero_pow this] using hw
        · have e : (X : K⟦X⟧) ^ (M - k) = X ^ k * X ^ (M - k - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hr
          linear_combination hr + ha
      have happ := powDvdMvPolynomial_2 A (j₀ : K) ψ hpEq
      obtain ⟨PosLinMonLinData, hValueNonneg_47⟩ := hB
      have hMvPolynomialEqBy_28 : (X : K⟦X⟧) ^ (2 * (M - k)) ∣ mvPolynomialInProof_747 (j₀ : K) ψ (mvPolynomialInProof_994 A) := by
        rw [hValueNonneg_47, map_mul]
        exact dvd_mul_of_dvd_left hpEq _
      have h6Impl : (X : K⟦X⟧) ^ (2 * (M - k) - 3) ∣ (X ^ k * w') ^ 6 * derivativeInProof_14 (j₀ : K) ψ := by
        rw [← ha']
        have := dvd_add happ ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hMvPolynomialEqBy_28)
        simpa using this
      have hDerivativeEqBy_6 : (X : K⟦X⟧) ^ (2 * (M - k) - 3 - 6 * k) ∣ derivativeInProof_14 (j₀ : K) ψ := by
        have e1 : 2 * (M - k) - 3 = 6 * k + (2 * (M - k) - 3 - 6 * k) := by omega
        rw [e1, pow_add, mul_pow, ← pow_mul, mul_comm k 6, mul_assoc] at h6Impl
        have hMulLeOne_2 := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp h6Impl
        exact ((hw'.pow 6).dvd_mul_left).mp hMulLeOne_2
      have hc := PowerSeries.X_pow_dvd_iff.mp hψφ
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      simp only [map_sub, sub_eq_zero] at h0 h1
      have finsuppSingle_54 : constantCoeff ψ = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hφ.1]
      have hCoeffEqU : coeff 1 ψ = u := by rw [h1, hφ.2.1]
      have huniq := powDvdSub_3 hMulLeAdd hu hφ.1 hφ.2.1 finsuppSingle_54 hCoeffEqU mvPowerSeriesPderiv hDerivativeEqBy_6
      have hdiff := powDvdMvPolynomial_3 (j₀ : K) huniq A
      have hfin : (X : K⟦X⟧) ^ (M + 1) ∣
          mvPolynomialInProof_747 (j₀ : K) ψ A - (mvPolynomialInProof_747 (j₀ : K) ψ A - mvPolynomialInProof_747 (j₀ : K) φ A) :=
        dvd_sub ((pow_dvd_pow X (by omega)).trans hpEq) ((pow_dvd_pow X (by omega)).trans hdiff)
      simpa using hfin
    have hallImpl : ∀ n, (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1 + n) ∣ mvPolynomialInProof_747 (j₀ : K) φ A := by
      intro n
      induction n with
      | zero => simpa using hdvd
      | succ n ih => simpa [add_assoc] using step _ (by omega) ih
    ext n
    have := PowerSeries.X_pow_dvd_iff.mp (hallImpl n)
    simpa using this n (by omega)
  · have hres := powDvdMvPolynomial_2 A (j₀ : K) φ hdvd
    rw [mvPowerSeriesPderiv, mul_zero, zero_sub, dvd_neg] at hres
    have := helim hpos hB (mvPolynomialLeAdd_12 hdegImpl)
      ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hdvd) hres
    have h3 : 3 ≤ 60 * δ ^ 2 + 1 := by nlinarith
    zify [h3] at this
    nlinarith

end Corollaries

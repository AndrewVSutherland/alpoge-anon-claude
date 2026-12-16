module
public import P.SzpiroConjecture.TamagawaNumbers.CorollariesCondition2

@[expose] public section

namespace Corollaries

open ConductorCount WeierstrassCurve

section dvdMulOfDvdRight_2

variable {R : Type*} [CommRing R] {q x y c : R} {i j k l m : ℕ}

private lemma powDvdMul (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add q m l ▸ mul_dvd_mul hx hy)

private lemma powDivisibility_8 (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma powDvdAdd (hk : m < k) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ (m + 1) ∣ y) : ¬ q ^ k ∣ x + y :=
  fun h ↦ (powDivisibility_8 hx hy).2 ((pow_dvd_pow q hk).trans h)

private lemma powIff_25 (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma powIff_13 :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable (W : WeierstrassCurve R)

private lemma powDivisibility_24 (h₁ : q ^ i ∣ W.a₁) (h₂ : q ^ j ∣ W.a₂) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₂ := by
  rw [b₂, sq]
  exact dvd_add (powDvdMul hi h₁ h₁) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₂) 4)

private lemma powDivisibility_19 (h₁ : q ^ i ∣ W.a₁) (h₃ : q ^ j ∣ W.a₃) (h₄ : q ^ l ∣ W.a₄)
    (hij : k ≤ i + j) (hl : k ≤ l) : q ^ k ∣ W.b₄ :=
  dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow q hl).trans h₄) 2) (powDvdMul hij h₁ h₃)

private lemma powDivisibility_20 (h₃ : q ^ i ∣ W.a₃) (h₆ : q ^ j ∣ W.a₆) (hi : k ≤ i + i) (hj : k ≤ j) :
    q ^ k ∣ W.b₆ := by
  rw [b₆, sq]
  exact dvd_add (powDvdMul hi h₃ h₃) (dvd_mul_of_dvd_right ((pow_dvd_pow q hj).trans h₆) 4)

private lemma powDivisibility_18 (hu : IsUnit (4 : R)) (h₂ : q ^ i ∣ W.b₂) (h₆ : q ^ j ∣ W.b₆)
    (h₄ : q ^ l ∣ W.b₄) (hij : k ≤ i + j) (hl : k ≤ l + l) : q ^ k ∣ W.b₈ := by
  rw [← hu.dvd_mul_left, b_relation, sq]
  exact dvd_sub (powDvdMul hij h₂ h₆) (powDvdMul hl h₄ h₄)

private lemma powDivisibility_78 (hu : IsUnit (4 : R))
    (h : q ^ k ∣ W.b₂ * W.b₆ - W.b₄ ^ 2 ∧ ¬ q ^ (k + 1) ∣ W.b₂ * W.b₆ - W.b₄ ^ 2) :
    q ^ k ∣ W.b₈ ∧ ¬ q ^ (k + 1) ∣ W.b₈ := by
  rwa [← b_relation, powIff_25 hu] at h

variable [IsDomain R]

private lemma powIff_2 (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma powDivisibility_5 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, hvImpl⟩ := hy
  rw [powIff_2 hq] at hu hvImpl
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    powIff_2 hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu hvImpl⟩

private lemma powDivisibility_64 (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) :
    q ^ (m + (m + m)) ∣ x * (x * x) ∧ ¬ q ^ (m + (m + m) + 1) ∣ x * (x * x) :=
  powDivisibility_5 hq hx (powDivisibility_5 hq hx hx)

end dvdMulOfDvdRight_2

private lemma primeInProof_14 : Prime ((3 : ℕ) : ℤ_[3]) := PadicInt.prime_p

private lemma isUnitInProof_5 : IsUnit (2 : ℤ_[3]) := by
  have h : ¬ ((3 : ℕ) : ℤ) ∣ 2 := by norm_num
  have hu := PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one ((2 : ℤ) : ℤ_[3]))
    (not_lt.1 fun h' ↦ h ((PadicInt.norm_int_lt_one_iff_dvd 2).1 h'))
  simpa using hu

private lemma isUnitInProof_116 : IsUnit (4 : ℤ_[3]) := by
  simpa [show (4 : ℤ_[3]) = 2 ^ 2 by norm_num] using isUnitInProof_5.pow 2

private lemma isUnitInProof_90 : IsUnit (8 : ℤ_[3]) := by
  simpa [show (8 : ℤ_[3]) = 2 ^ 3 by norm_num] using isUnitInProof_5.pow 3

private lemma powDivisibility_50 : ((3 : ℕ) : ℤ_[3]) ^ 2 ∣ 9 := ⟨1, by norm_num⟩

private lemma powDivisibility_28 :
    ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ 27 ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ 27 := by
  rw [show (27 : ℤ_[3]) = ((3 : ℕ) : ℤ_[3]) ^ 3 * 1 by norm_num,
    powIff_2 primeInProof_14]
  exact ⟨dvd_mul_right _ _, primeInProof_14.not_dvd_one⟩

private lemma powDivisibility_37 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m)) ∣ -(27 * (x * x)) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + (m + m) + 1) ∣ -(27 * (x * x)) :=
  powIff_13.2 <|
    powDivisibility_5 primeInProof_14 powDivisibility_28 (powDivisibility_5 primeInProof_14 hx hx)

private lemma powDivisibility_35 {x : ℤ_[3]} {m : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m)) ∣ -(8 * (x * (x * x))) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + (m + m) + 1) ∣ -(8 * (x * (x * x))) :=
  powIff_13.2 <|
    (powIff_25 isUnitInProof_90).2 (powDivisibility_64 primeInProof_14 hx)

private lemma powDivisibility_101 {x y : ℤ_[3]} {m n : ℕ}
    (hx : ((3 : ℕ) : ℤ_[3]) ^ m ∣ x ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + 1) ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ n ∣ y ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (n + 1) ∣ y) :
    ((3 : ℕ) : ℤ_[3]) ^ (m + m + n) ∣ -(x * x * y) ∧
      ¬ ((3 : ℕ) : ℤ_[3]) ^ (m + m + n + 1) ∣ -(x * x * y) :=
  powIff_13.2 <|
    powDivisibility_5 primeInProof_14 (powDivisibility_5 primeInProof_14 hx hx) hy

private lemma powDvdMul_6 {x y z : ℤ_[3]} {i j l k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hz : ((3 : ℕ) : ℤ_[3]) ^ l ∣ z) (hk : k ≤ 2 + (i + j + l)) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ 9 * (x * y * z) :=
  powDvdMul hk powDivisibility_50
    (powDvdMul le_rfl (powDvdMul le_rfl hx hy) hz)

private lemma powDvdMul_11 {x y : ℤ_[3]} {i j k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hy : ((3 : ℕ) : ℤ_[3]) ^ j ∣ y) (hk : k ≤ i + i + j) :
    ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(x * x * y) :=
  dvd_neg.2 (powDvdMul hk (powDvdMul le_rfl hx hx) hy)

private lemma powDvdMul_12 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ i + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(8 * (x * (x * x))) :=
  dvd_neg.2 (dvd_mul_of_dvd_right (powDvdMul hk hx (powDvdMul le_rfl hx hx)) 8)

private lemma powDvdMul_9 {x : ℤ_[3]} {i k : ℕ} (hx : ((3 : ℕ) : ℤ_[3]) ^ i ∣ x)
    (hk : k ≤ 3 + (i + i)) : ((3 : ℕ) : ℤ_[3]) ^ k ∣ -(27 * (x * x)) :=
  dvd_neg.2 (powDvdMul hk powDivisibility_28.1 (powDvdMul le_rfl hx hx))

section Discriminant

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

private lemma addIdentity_1276 : W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
    (-(8 * (W.b₄ * (W.b₄ * W.b₄))) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma addIdentity_1124 : W.Δ = -(8 * (W.b₄ * (W.b₄ * W.b₄))) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(27 * (W.b₆ * W.b₆)) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

private lemma addIdentity_734 : W.Δ = -(27 * (W.b₆ * W.b₆)) +
    (-(W.b₂ * W.b₂ * W.b₈) + -(8 * (W.b₄ * (W.b₄ * W.b₄))) + 9 * (W.b₂ * W.b₄ * W.b₆)) := by
  rw [Δ]
  ring

end Discriminant

private lemma typeIVStarInProof_2 : WeierstrassCurveIsTateFormCondition 3 .typeIVStar 12 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hPowDivisibility_2⟩
  have hb₂ := powDivisibility_24 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have hNormLtOne := powDivisibility_19 W (k := 3) h₁ h₃ h₄ (by norm_num) le_rfl
  have hNormLtOne_2 : ((3 : ℕ) : ℤ_[3]) ^ 4 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₆ :=
    ⟨powDivisibility_20 W h₃ h₆ (by norm_num) le_rfl, hPowDivisibility_2⟩
  by_cases hPowDvdAdd : ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄
  · by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
    · have hNormLtOne_3 := powDivisibility_18 W (k := 7) isUnitInProof_116 h₂' hNormLtOne_2.1 hPowDvdAdd (by norm_num) (by norm_num)
      rw [addIdentity_734]
      refine powDvdAdd (by norm_num) (powDivisibility_37 hNormLtOne_2)
        (dvd_add (dvd_add (powDvdMul_11 h₂' hNormLtOne_3 ?_) (powDvdMul_12 hPowDvdAdd ?_))
          (powDvdMul_6 h₂' hPowDvdAdd hNormLtOne_2.1 ?_)) <;> norm_num
    · have hNormLtOne_3 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 4) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 4 + 1) ∣ W.b₈ := by
        refine powDivisibility_78 W isUnitInProof_116 ?_
        rw [sub_eq_add_neg, sq]
        exact powDivisibility_8 (powDivisibility_5 primeInProof_14 ⟨hb₂, h₂'⟩ hNormLtOne_2)
          (dvd_neg.2 (powDvdMul (by norm_num) hPowDvdAdd hPowDvdAdd))
      rw [addIdentity_1276]
      refine powDvdAdd (by norm_num) (powDivisibility_101 ⟨hb₂, h₂'⟩ hNormLtOne_3)
        (dvd_add (dvd_add (powDvdMul_12 hPowDvdAdd ?_) (powDvdMul_9 hNormLtOne_2.1 ?_))
          (powDvdMul_6 hb₂ hPowDvdAdd hNormLtOne_2.1 ?_)) <;> norm_num
  · have hNormLtOne_3 := powDivisibility_18 W (k := 6) isUnitInProof_116 hb₂ hNormLtOne_2.1 hNormLtOne (by norm_num) (by norm_num)
    rw [addIdentity_1124]
    refine powDvdAdd (by norm_num) (powDivisibility_35 ⟨hNormLtOne, hPowDvdAdd⟩)
      (dvd_add (dvd_add (powDvdMul_11 hb₂ hNormLtOne_3 ?_) (powDvdMul_9 hNormLtOne_2.1 ?_))
        (powDvdMul_6 hb₂ hNormLtOne hNormLtOne_2.1 ?_)) <;> norm_num

private lemma typeIIIStarInProof : WeierstrassCurveIsTateFormCondition 3 .typeIIIStar 13 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hPowDvdAdd⟩
  have hb₂ := powDivisibility_24 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have hNormLtOne : ((3 : ℕ) : ℤ_[3]) ^ 3 ∣ W.b₄ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (3 + 1) ∣ W.b₄ := by
    rw [b₄]
    exact powDivisibility_8 ((powIff_25 isUnitInProof_5).2 ⟨h₄, hPowDvdAdd⟩)
      (powDvdMul (by norm_num) h₁ h₃)
  have hNormLtOne_2 := powDivisibility_20 W (k := 5) h₃ h₆ (by norm_num) le_rfl
  have hNormLtOne_3 := powDivisibility_18 W (k := 6) isUnitInProof_116 hb₂ hNormLtOne_2 hNormLtOne.1 (by norm_num) (by norm_num)
  rw [addIdentity_1124]
  refine powDvdAdd (by norm_num) (powDivisibility_35 hNormLtOne)
    (dvd_add (dvd_add (powDvdMul_11 hb₂ hNormLtOne_3 ?_) (powDvdMul_9 hNormLtOne_2 ?_))
      (powDvdMul_6 hb₂ hNormLtOne.1 hNormLtOne_2 ?_)) <;> norm_num

private lemma typeIIStarInProof : WeierstrassCurveIsTateFormCondition 3 .typeIIStar 14 := by
  rintro W ⟨⟨h₁, h₂, h₃, h₄, h₆⟩, hPowDivisibility_2⟩
  have hb₂ := powDivisibility_24 W (k := 2) h₁ h₂ (by norm_num) le_rfl
  have hNormLtOne := powDivisibility_19 W (k := 4) h₁ h₃ h₄ (by norm_num) le_rfl
  have hNormLtOne_2 : ((3 : ℕ) : ℤ_[3]) ^ 5 ∣ W.b₆ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (5 + 1) ∣ W.b₆ := by
    rw [b₆, add_comm, sq]
    exact powDivisibility_8 ((powIff_25 isUnitInProof_116).2 ⟨h₆, hPowDivisibility_2⟩)
      (powDvdMul (by norm_num) h₃ h₃)
  by_cases h₂' : ((3 : ℕ) : ℤ_[3]) ^ (2 + 1) ∣ W.b₂
  · have hNormLtOne_3 := powDivisibility_18 W (k := 8) isUnitInProof_116 h₂' hNormLtOne_2.1 hNormLtOne (by norm_num) (by norm_num)
    by_cases hPowDvdAdd : ((3 : ℕ) : ℤ_[3]) ^ (4 + 1) ∣ W.b₄
    · rw [addIdentity_734]
      refine powDvdAdd (by norm_num) (powDivisibility_37 hNormLtOne_2)
        (dvd_add (dvd_add (powDvdMul_11 h₂' hNormLtOne_3 ?_) (powDvdMul_12 hPowDvdAdd ?_))
          (powDvdMul_6 h₂' hPowDvdAdd hNormLtOne_2.1 ?_)) <;> norm_num
    · rw [addIdentity_1124]
      refine powDvdAdd (by norm_num) (powDivisibility_35 ⟨hNormLtOne, hPowDvdAdd⟩)
        (dvd_add (dvd_add (powDvdMul_11 h₂' hNormLtOne_3 ?_) (powDvdMul_9 hNormLtOne_2.1 ?_))
          (powDvdMul_6 h₂' hNormLtOne hNormLtOne_2.1 ?_)) <;> norm_num
  · have hNormLtOne_3 : ((3 : ℕ) : ℤ_[3]) ^ (2 + 5) ∣ W.b₈ ∧ ¬ ((3 : ℕ) : ℤ_[3]) ^ (2 + 5 + 1) ∣ W.b₈ := by
      refine powDivisibility_78 W isUnitInProof_116 ?_
      rw [sub_eq_add_neg, sq]
      exact powDivisibility_8 (powDivisibility_5 primeInProof_14 ⟨hb₂, h₂'⟩ hNormLtOne_2)
        (dvd_neg.2 (powDvdMul (by norm_num) hNormLtOne hNormLtOne))
    rw [addIdentity_1276]
    refine powDvdAdd (by norm_num) (powDivisibility_101 ⟨hb₂, h₂'⟩ hNormLtOne_3)
      (dvd_add (dvd_add (powDvdMul_12 hNormLtOne ?_) (powDvdMul_9 hNormLtOne_2.1 ?_))
        (powDvdMul_6 hb₂ hNormLtOne hNormLtOne_2.1 ?_)) <;> norm_num

theorem typeIVStarTypeIIIStar : TypeIVStarTypeIIIStarCondition :=
  ⟨typeIVStarInProof_2, typeIIIStarInProof, typeIIStarInProof⟩

end Corollaries

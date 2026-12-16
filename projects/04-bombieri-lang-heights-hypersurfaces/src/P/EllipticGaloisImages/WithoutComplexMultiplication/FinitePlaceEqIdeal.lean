module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.HeightOneSpectrumAsIdeal

@[expose] public section

namespace NumberFieldWeierstrassCurveCondition

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

variable (v : HeightOneSpectrum (𝓞 F))

theorem vAddEqZero_6 : vAdd v (0 : F) = 0 := by
  simp [vAdd]

theorem vAddIffValuation_6 {x : F} (hx : x ≠ 0) : vAdd v x ≠ 0 ↔ v.valuation F x ≠ 1 := by
  have hvImpl : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold vAdd
  rw [ne_eq, neg_eq_zero, not_iff_not]
  constructor
  · intro h
    rw [← WithZero.exp_log hvImpl, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

theorem vAddIdentity_2 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    vAdd v (x * y) = vAdd v x + vAdd v y := by
  unfold vAdd
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

theorem vAddEqZero {n m k : ℕ} (hn : (n : 𝓞 F) ∉ v.asIdeal) (hm : m ∣ n ^ k) :
    vAdd v (m : F) = 0 := by
  have hm' : (m : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hdvd : (m : 𝓞 F) ∣ (n : 𝓞 F) ^ k := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast hm
    exact hn (v.isPrime.mem_of_pow_mem k (Ideal.mem_of_dvd _ hdvd h))
  unfold vAdd
  rw [← map_natCast (algebraMap (𝓞 F) F) m, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hm', WithZero.log_one, neg_zero]

theorem oneLeVAdd {n : ℕ} (hn0Impl : n ≠ 0) (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ vAdd v (n : F) := by
  have hCoeffNeMapZero : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hn0Impl
  have hlt : v.intValuation (n : 𝓞 F) < 1 := (v.intValuation_lt_one_iff_mem _).2 hn
  have hNeInProof : v.intValuation (n : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ hCoeffNeMapZero
  have differentiableOnEqExp : WithZero.log (v.intValuation (n : 𝓞 F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp hNeInProof).2 (by rwa [WithZero.exp_zero])
  unfold vAdd
  rw [← map_natCast (algebraMap (𝓞 F) F) n, HeightOneSpectrum.valuation_of_algebraMap]
  omega

theorem vAddIdentity_45 {x : F} (hx : vAdd v x < 0) : vAdd v (x - 1) = vAdd v x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [vAdd] at hx
  have hvImpl : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hgt : 1 < v.valuation F x := by
    have h0 : (0 : ℤ) < WithZero.log (v.valuation F x) := by
      unfold vAdd at hx
      omega
    simpa using (WithZero.lt_log_iff_exp_lt hvImpl).1 h0
  unfold vAdd
  rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]

theorem vAddEqZero_12 {x : F} (hx : 0 < vAdd v x) : vAdd v (x - 1) = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [vAdd] at hx
  have hvImpl : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hlt : v.valuation F x < 1 := by
    have h0 : WithZero.log (v.valuation F x) < (0 : ℤ) := by
      unfold vAdd at hx
      omega
    simpa using (WithZero.log_lt_iff_lt_exp hvImpl).1 h0
  unfold vAdd
  rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one, WithZero.log_one,
    neg_zero]

theorem vAddNonneg_8 {x : F} (hx : 0 ≤ vAdd v x) : 0 ≤ vAdd v (x - 1) := by
  have hle : v.valuation F x ≤ 1 := by
    have h0 : WithZero.log (v.valuation F x) ≤ (0 : ℤ) := by
      unfold vAdd at hx
      omega
    simpa using WithZero.le_exp_of_log_le h0
  have hle' : v.valuation F (x - 1) ≤ 1 :=
    Valuation.map_sub_le _ hle (by rw [map_one])
  unfold vAdd
  rw [Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (v.valuation F (x - 1)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using hle')

theorem finitePlaceEqIdeal {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-vAdd v x) := by
  have hvImpl : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hvImpl,
    WithZero.toAdd_unzero_eq_log hvImpl]
  simp [vAdd]

end NumberFieldWeierstrassCurveCondition

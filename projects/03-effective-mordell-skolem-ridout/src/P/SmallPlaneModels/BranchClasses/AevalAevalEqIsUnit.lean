module
public import P.SmallPlaneModels.BranchClasses.ForallIrred

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {σ : DepTauCardDepData} {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : σ.Γ → R[X][Y]}
  {N : σ.mvPowerSeries_2 → R[X][Y]} {c : σ.Γ} {X₀ Y₀ u v : S}

namespace DepTauCardDepData

private theorem aevalAevalEqZero_8 {A B : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B) :
    aevalAeval X₀ Y₀ B = 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [map_mul, h0, zero_mul]

private theorem aevalAevalIdentity_27 {A B B' : R[X][Y]} (h0 : aevalAeval X₀ Y₀ A = 0) (h : A ∣ B - B') :
    aevalAeval X₀ Y₀ B = aevalAeval X₀ Y₀ B' :=
  sub_eq_zero.mp (by rw [← map_sub]; exact aevalAevalEqZero_8 h0 h)

theorem aevalAevalIdentity_4 (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (hvImpl : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2))) {d : ℕ} {q : R[X][Y]}
    (hq : CoeffCondition_5 d q) :
    aevalAeval X₀ Y₀ (σ.irredInProof_2 N c d q) = aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ d * aevalAeval u v q := by
  rw [irredInProof_2, mapSumMapMulEq, ← hu, ← hvImpl, hq.arithmeticEqAevalAeval]

theorem aevalAevalIdentity_20 (h0 : aevalAeval X₀ Y₀ (G σ.chartSize) = 0)
    (hu : u * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 1)))
    (hvImpl : v * aevalAeval X₀ Y₀ (N (σ.s c 0)) = aevalAeval X₀ Y₀ (N (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)))) (hp : IsUnit (aevalAeval X₀ Y₀ (σ.derivativeInProof_3 G N c))) :
    ∃ κ : S, κ * (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.irredInProof + 2) *
          aevalAeval X₀ Y₀ (σ.derivativeInProof_3 G N c) ^ σ.irredInProof) =
        aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.irredInProof ^ 2 * (aevalAeval X₀ Y₀ (σ.arithmeticGtChartSize G N c) *
          aevalAeval X₀ Y₀ (derivative (G σ.chartSize)) ^ (σ.irredInProof - 1)) ∧
      ∀ (k : ℕ) (q q' : R[X][Y]), CoeffCondition_5 (k * σ.irredInProof ^ 2) q' → σ.ModelDerivationCondition G N c k q q' →
        aevalAeval X₀ Y₀ q = aevalAeval u v q' * κ ^ k := by
  have hD : IsUnit (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.irredInProof + 2) *
      aevalAeval X₀ Y₀ (σ.derivativeInProof_3 G N c) ^ σ.irredInProof) := (hd.pow _).mul (hp.pow _)
  refine ⟨aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ σ.irredInProof ^ 2 * (aevalAeval X₀ Y₀ (σ.arithmeticGtChartSize G N c) *
      aevalAeval X₀ Y₀ (derivative (G σ.chartSize)) ^ (σ.irredInProof - 1)) * Ring.inverse
      (aevalAeval X₀ Y₀ (N (σ.s c 0)) ^ (σ.irredInProof + 2) * aevalAeval X₀ Y₀ (σ.derivativeInProof_3 G N c) ^ σ.irredInProof),
    by rw [mul_assoc, Ring.inverse_mul_cancel _ hD, mul_one], fun k q q' hq' hT => ?_⟩
  have h := aevalAevalIdentity_27 h0 hT
  simp only [map_mul, map_pow] at h
  rw [aevalAevalIdentity_4 hu hvImpl hq'] at h
  refine (hD.pow k).mul_right_cancel ?_
  rw [h, mul_assoc (aevalAeval u v q'), ← mul_pow, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ hD,
    mul_one]
  ring

theorem Core.aevalAevalEqIsUnit {x : σ.EqnNumUnitIrredCases → R} (h : Core x) (h0 : aevalAeval X₀ Y₀ (polynomialMvPolynomial_12 x) = 0)
    (hu : u * aevalAeval X₀ Y₀ (chartSize_2 x (σ.s c 0)) = aevalAeval X₀ Y₀ (chartSize_2 x (σ.s c 1)))
    (hvImpl : v * aevalAeval X₀ Y₀ (chartSize_2 x (σ.s c 0)) = aevalAeval X₀ Y₀ (chartSize_2 x (σ.s c 2)))
    (hd : IsUnit (aevalAeval X₀ Y₀ (chartSize_2 x (σ.s c 0))))
    (hp : IsUnit (aevalAeval X₀ Y₀ (σ.derivativeInProof_3 (kerEqIdeal x) (chartSize_2 x) c))) :
    aevalAeval u v (kerEqIdeal x c) = 0 ∧ IsUnit (aevalAeval u v (derivative (kerEqIdeal x c))) ∧
      aevalAeval u v (polynomialMvPolynomial_4 x c (σ.s c 0)) * aevalAeval u v (arithmeticGtUnit x c) =
        aevalAeval u v (derivative (kerEqIdeal x c)) ^ (4 * σ.irredInProof + 1) ∧
      ∃ κ : S, IsUnit κ ∧ ∀ s, aevalAeval X₀ Y₀ (chartSize_2 x s) = aevalAeval u v (polynomialMvPolynomial_4 x c s) * κ ^ σ.wt s := by
  have hq := (coeffCondition_13 x c).derivPowerSeries
  have heq : aevalAeval u v (kerEqIdeal x c) = 0 := by
    have h1 := aevalAevalEqZero_8 h0 (h.eqn c)
    rw [aevalAevalIdentity_4 hu hvImpl (coeffCondition_13 x c)] at h1
    exact (hd.pow _).mul_left_cancel (h1.trans (mul_zero _).symm)
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [derivativeInProof_3, aevalAevalIdentity_4 hu hvImpl hq] at hp
    exact isUnit_of_mul_isUnit_right hp
  · have h1 := aevalAevalIdentity_27 (X₀ := u) (Y₀ := v) heq (h.unit c)
    simpa only [map_mul, map_pow] using h1
  · obtain ⟨κ, -, hκ⟩ := aevalAevalIdentity_20 (G := kerEqIdeal x) (N := chartSize_2 x) h0 hu hvImpl hd hp
    have ht := fun s => hκ (σ.wt s) (chartSize_2 x s) (polynomialMvPolynomial_4 x c s) (coeffCondition_12 x c s) (h.transition c s)
    refine ⟨κ, ?_, ht⟩
    have h1 := ht (σ.s c 0)
    rw [h1, σ.hEqInProof_3 c 0] at hd
    exact (isUnit_pow_iff (by norm_num)).mp (isUnit_of_mul_isUnit_right hd)

end DepTauCardDepData

end Arithmetic.CurveReduction

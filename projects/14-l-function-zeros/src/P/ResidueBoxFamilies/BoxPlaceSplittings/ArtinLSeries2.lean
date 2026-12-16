module

public import P.ResidueBoxFamilies.BoxPlaceSplittings.ArtinLSeries

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.BoxStTheory.LtEdivAddOneMulSelfEdivMulLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory

variable {σ Pl rInProof_4 : Type} (e : InjectiveElimCondition Pl rInProof_4 σ)
  {Q' : σ → ℕ}

theorem mvPolynomialEqZMod (c : Pl → ℤ) (b : Box Q') (π : Pl) :
    mvPolynomialInProof_92 e 0 c b (e.up π) = b (e.up π) + ((c π : ℤ) : ZMod (Q' (e.up π))) := by
  simp [mvPolynomialInProof_92, InjectiveElimCondition.up]

theorem mvPolynomialEqZMod_2 (c : Pl → ℤ) (b : Box Q') (π : Pl) : mvPolynomialInProof_92 e 0 c b (e.lo π) = b (e.lo π) := by
  simp [mvPolynomialInProof_92, InjectiveElimCondition.lo]

theorem mvPolynomialEqInr_2 (c : Pl → ℤ) (b : Box Q') (i : rInProof_4) :
    mvPolynomialInProof_92 e 0 c b (e (Sum.inr i)) = b (e (Sum.inr i)) := by
  simp [mvPolynomialInProof_92]

theorem mvPolynomialIdentity_52 (c c' : Pl → ℤ) (b : Box Q') :
    mvPolynomialInProof_92 e 0 c (mvPolynomialInProof_92 e 0 c' b) = mvPolynomialInProof_92 e 0 (c + c') b := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, j⟩ | i
  · fin_cases j
    · show mvPolynomialInProof_92 e 0 c (mvPolynomialInProof_92 e 0 c' b) (e.up π) = mvPolynomialInProof_92 e 0 (c + c') b (e.up π)
      rw [mvPolynomialEqZMod, mvPolynomialEqZMod, mvPolynomialEqZMod, Pi.add_apply, Int.cast_add]
      abel
    · show mvPolynomialInProof_92 e 0 c (mvPolynomialInProof_92 e 0 c' b) (e.lo π) = mvPolynomialInProof_92 e 0 (c + c') b (e.lo π)
      rw [mvPolynomialEqZMod_2, mvPolynomialEqZMod_2, mvPolynomialEqZMod_2]
  · rw [mvPolynomialEqInr_2, mvPolynomialEqInr_2, mvPolynomialEqInr_2]

theorem bIdentity_3 (b : Box Q') : mvPolynomialInProof_92 e 0 (0 : Pl → ℤ) b = b := by
  funext α
  simp only [mvPolynomialInProof_92]
  split <;> simp

theorem bijectiveMvPolynomial (c : Pl → ℤ) : Function.Bijective (mvPolynomialInProof_92 (Q' := Q') e 0 c) := by
  refine Function.bijective_iff_has_inverse.2 ⟨mvPolynomialInProof_92 e 0 (-c), fun b => ?_, fun b => ?_⟩
  · rw [mvPolynomialIdentity_52, neg_add_cancel, bIdentity_3]
  · rw [mvPolynomialIdentity_52, add_neg_cancel, bIdentity_3]

theorem zModIdentity_248 {M a : ℕ} [NeZero M] (hM : a ∣ M) (x : ZMod M) {k : ℤ} (hk : (a : ℤ) ∣ k) :
    (x + (k : ZMod M)).val % a = x.val % a := by
  have h1 : (((x + (k : ZMod M)).val : ℕ) : ZMod a) = ((x.val : ℕ) : ZMod a) := by
    rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_add hM, ZMod.cast_intCast hM,
      (ZMod.intCast_zmod_eq_zero_iff_dvd k a).2 hk, add_zero]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1

section MvPolynomialEvalCondition_18
variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : InjectiveElimCondition Pl rInProof_4 σ)

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem matrixEqMul_19 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrixInProof_10 a q (e.up π) = a * q (e.up π) := by
  simp [InjectiveElimCondition.matrixInProof_10, InjectiveElimCondition.up]

theorem mvPolynomialIdentity_309 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (c : Pl → ℤ) (hc : ∀ π, (a : ℤ) ∣ c π)
    (b : Box (e.matrixInProof_10 a Q)) (π : Pl) : e.boxInProof_2 a (mvPolynomialInProof_92 e 0 c b) π = e.boxInProof_2 a b π := by
  unfold InjectiveElimCondition.boxInProof_2
  rw [mvPolynomialEqZMod_2, mvPolynomialEqZMod, zModIdentity_248 ⟨Q (e.up π), matrixEqMul_19 e a Q π⟩ _ (hc π)]

def artinLSeries_59 : Fin 3 → ℤ := ![0, 1, -1]

theorem unfoldZModLe_2 {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha1Impl : 1 ≤ a)
    (ha2Impl : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn)
    (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J) (c : Box (e.matrixInProof_10 a q)) (π : Pl) :
    -1 ≤ e.boxInProof_9 a wi c π ∧ e.boxInProof_9 a wi c π ≤ 1 := by
  unfold InjectiveElimCondition.boxInProof_9
  set Y : ℤ := ((e.ex a wi c (e.up π)).val : ℤ) with differentiableOnBall_3
  set X : ℤ := ((e.ex a wi c (e.lo π)).val : ℤ) with hDerivativeIdentity_3
  set L : ℤ := ((c (e.up π)).val : ℤ) with hDifferentiableOnStrictBound
  have hY : Y < q (e.up π) := by rw [differentiableOnBall_3]; exact_mod_cast ZMod.val_lt _
  have hX : X < q (e.lo π) := by rw [hDerivativeIdentity_3]; exact_mod_cast ZMod.val_lt _
  have hL : L < (a : ℤ) * q (e.up π) := by
    have h1 := lt_of_lt_of_eq (ZMod.val_lt (c (e.up π))) (matrixEqMul_19 e a q π)
    rw [hDifferentiableOnStrictBound]; exact_mod_cast h1
  have hY0Impl : 0 ≤ Y := by rw [differentiableOnBall_3]; positivity
  have hClosedBallMembership : 0 ≤ X := by rw [hDerivativeIdentity_3]; positivity
  have hL0Impl : 0 ≤ L := by rw [hDifferentiableOnStrictBound]; positivity
  have hLogBound_46 : (1 : ℤ) ≤ q (e.up π) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hRealEqTrue : ((a : ℝ) * wi + 1) * X < (a : ℝ) * q (e.up π) := by
    have hAlgebraMapIdentity_10 : (X : ℝ) ≤ q (e.lo π) := by exact_mod_cast hX.le
    have hBox_15 : (0 : ℝ) ≤ X := by exact_mod_cast hClosedBallMembership
    have hBox_19 : (a : ℝ) ≤ 2 := by exact_mod_cast ha2Impl
    have hBox_22 : (1 : ℝ) ≤ a := by exact_mod_cast ha1Impl
    have hBox_6 : (0 : ℝ) ≤ wi := by exact_mod_cast hw
    have hBox_21 : (1 : ℝ) ≤ q (e.up π) := by exact_mod_cast hLogBound_46
    have hBox_12 : (0 : ℝ) ≤ q (e.lo π) := by positivity
    have h1 : (a : ℝ) * wi + 1 ≤ 3 * Hn := by nlinarith
    have h2 : ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * q (e.lo π) := by
      calc ((a : ℝ) * wi + 1) * X ≤ 3 * Hn * X := by nlinarith
        _ ≤ 3 * Hn * q (e.lo π) := by nlinarith
    have h3 : 4 * (Hn * q (e.lo π)) ≤ q (e.up π) := by
      have := hMatrixBound π
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Hn) hBox_12]
    nlinarith
  have hint : ((a : ℤ) * wi + 1) * X < (a : ℤ) * q (e.up π) := by exact_mod_cast hRealEqTrue
  have hD : (0 : ℤ) < (a : ℤ) * q (e.up π) := by
    have : (1 : ℤ) ≤ a := by exact_mod_cast ha1Impl
    nlinarith
  set D : ℤ := (a : ℤ) * q (e.up π) with hDd
  set N : ℤ := (a : ℤ) * (Y + wi * X) + X - L with hNdImpl
  have hN1 : N < 2 * D := by
    have : (a : ℤ) * Y < D := by
      rw [hDd]; exact mul_lt_mul_of_pos_left hY (by exact_mod_cast ha1Impl)
    rw [hNdImpl]; nlinarith
  have hN2 : -D < N := by
    have : 0 ≤ (a : ℤ) * (Y + wi * X) + X := by positivity
    rw [hNdImpl]; linarith
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  constructor
  · by_contra hc
    push_neg at hc
    have : N / D + 1 ≤ -1 := by omega
    nlinarith
  · by_contra hc
    push_neg at hc
    have : 2 ≤ N / D := by omega
    nlinarith

theorem unfoldH1Eq {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha1Impl : 1 ≤ a)
    (ha2Impl : a ≤ 2) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi) (hwH : (wi : ℝ) ≤ Hn) (hHn : 1 ≤ Hn)
    (hMatrixBound : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hJImpl : 4 ≤ J) (c : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.boxInProof_9 a wi c π = artinLSeries_59 (e.boxInProof_6 a wi c π) := by
  obtain ⟨h1, h2⟩ := unfoldZModLe_2 e ha1Impl ha2Impl hw hwH hHn hMatrixBound hJImpl c π
  unfold InjectiveElimCondition.boxInProof_6
  split_ifs with h0 h1Impl
  · simp [artinLSeries_59, h0]
  · simp [artinLSeries_59, h1Impl]
  · simp [artinLSeries_59]; omega

end MvPolynomialEvalCondition_18

end ArtinLSeries.BoxShearEstimates.BoxStTheory.LtEdivAddOneMulSelfEdivMulLeTheory

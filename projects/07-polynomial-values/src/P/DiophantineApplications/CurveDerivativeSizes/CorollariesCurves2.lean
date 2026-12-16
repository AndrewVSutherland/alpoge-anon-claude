module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition5
public import P.DiophantineApplications.FunctionSizeBounds.LogHeightFamily

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

namespace SignTrichotomySignMulNatAbsTheory

section wittVector_124
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem dualNumberEqDerivative_2 (p : F[X]) : dualNumber_13 (C p) = C (derivative p) := by
  ext1 i; rw [dualNumberEqDerivative, coeff_C, coeff_C]; split_ifs <;> simp

theorem dualNumberEqMonomial (n : ℕ) (a : F[X]) : dualNumber_13 (monomial n a) = monomial n (derivative a) := by
  ext1 i; rw [dualNumberEqDerivative, coeff_monomial, coeff_monomial]; split_ifs <;> simp

def dualNumberDerivative (B R : F[X]) (E : F[X][X]) (m : ℕ) (A : F[X][X]) : F[X][X] :=
  dualNumber_13 A * (C B * C R) + derivative A * (E * C B) -
    A * (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))

def polynomialInProof_50 (B R : F[X]) (E A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | m + 1 => dualNumberDerivative B R E m (polynomialInProof_50 B R E A m)

variable {t y : K} {D : Derivation F K K}

theorem aevalIdentity_42 (hD : D t = 1) (p : F[X]) : D (aeval t p) = aeval t (derivative p) := by
  rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]

theorem evalEqDualNumber (hD : D t = 1) (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) = (dualNumber_13 A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, dualNumberIdentity, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [dualNumberEqMonomial, derivative_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, map_natCast,
      aevalIdentity_42 hD, nsmul_eq_mul]
    ring

theorem derivativeIdentity_57 (B R : F[X]) (m : ℕ) :
    B * R * derivative (B ^ (m + 1) * R ^ m) =
      (((m : F[X]) + 1) * (derivative B * R) + m * (B * derivative R)) * (B ^ (m + 1) * R ^ m) := by
  rcases m with _ | m
  · simp; ring
  · simp only [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring

theorem aevalEqPolynomial_28 (hD : D t = 1) {B R : F[X]} {E A : F[X][X]} {f : K}
    (hR : aeval t R * D y = E.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)
    (hf : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) (m : ℕ) :
    aeval t (B ^ (m + 1) * R ^ m) * D^[m] f = (polynomialInProof_50 B R E A m).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  induction m with
  | zero => simpa [polynomialInProof_50] using hf
  | succ m ih =>
    have h2 := congrArg D ih
    rw [Derivation.leibniz, evalEqDualNumber hD, aevalIdentity_42 hD, smul_eq_mul, smul_eq_mul] at h2
    have h4 := congrArg (aeval t) (derivativeIdentity_57 B R m)
    simp only [map_mul, map_add, map_natCast, map_one] at h4
    rw [Function.iterate_succ_apply', polynomialInProof_50, dualNumberDerivative]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_natCast, eval₂_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h2 ih hR ⊢
    simp only [map_mul, map_pow] at h2 ih h4 ⊢
    linear_combination (aeval t B * aeval t R) * h2 + (aeval t B * eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y (derivative (polynomialInProof_50 B R E A m))) * hR -
      (D^[m] f) * h4 - (((m : K) + 1) * (aeval t (derivative B) * aeval t R) + m * (aeval t B * aeval t (derivative R))) * ih
end wittVector_124

section Step
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]


theorem evalPolynomialIdentity {B R : F[X]} {E A : F[X][X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : CoeffCondition_21 z 1 (C B)) (hR : CoeffCondition_21 z 1 (C R)) (hE : CoeffCondition_21 z 1 E)
    (dBImpl : DegreeLe (C B) s) (inrGt : DegreeLe (C R) s) (contDiffAtInProof : DegreeLe E s)
    (hA : CoeffCondition_21 x N A) (dA : DegreeLe A d) :
    DegreeLe (dualNumberDerivative B R E m A) (d + (s + s)) ∧
    CoeffCondition_21 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (dualNumberDerivative B R E m A) := by
  set L := d + (s + s) + 1 with hL
  have hDegreeLeIdentity_2 : DegreeLe (C (derivative B)) s := by rw [← dualNumberEqDerivative_2]; exact degreeLeDualNumber dBImpl
  have hDegreeLeEqInrGt : DegreeLe (C (derivative R)) s := by rw [← dualNumberEqDerivative_2]; exact degreeLeDualNumber inrGt
  have hB' : CoeffCondition_21 z (s * 1) (C (derivative B)) := by rw [← dualNumberEqDerivative_2]; exact hB.dualNumber_13 dBImpl
  have hR' : CoeffCondition_21 z (s * 1) (C (derivative R)) := by rw [← dualNumberEqDerivative_2]; exact hR.dualNumber_13 inrGt
  have matrixInProof_35 : DegreeLe (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))
      (0 + (s + s)) := by
    rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
    exact degreeLe_9 (degreeLe_2 (degreeLe_7 _) (degreeLe_2 hDegreeLeIdentity_2 inrGt))
      (degreeLe_2 (degreeLe_7 _) (degreeLe_2 dBImpl hDegreeLeEqInrGt))
  refine ⟨?_, ?_⟩
  · unfold dualNumberDerivative
    refine degreeLe_8 (degreeLe_9 (degreeLe_2 (degreeLeDualNumber dA) (degreeLe_2 dBImpl inrGt))
      (degreeLe_2 (degreeLeEqCoeff dA) (degreeLe_2 contDiffAtInProof dBImpl))) (degreeLe (degreeLe_2 dA matrixInProof_35) (by omega))
  · have t1 := (hA.dualNumber_13 dA).mul (hB.mul hR dBImpl inrGt) (degreeLeDualNumber dA) (degreeLe_2 dBImpl inrGt)
    have t2 := (hA.derivPowerSeries dA).mul (hE.mul hB contDiffAtInProof dBImpl) (degreeLeEqCoeff dA) (degreeLe_2 contDiffAtInProof dBImpl)
    have hM : CoeffCondition_21 (fun p : κ × κ => z p.1 * z p.2) ((2 * m + 1) * L ^ 3)
        (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R))) := by
      rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
      refine (((hB'.mul hR hDegreeLeIdentity_2 inrGt).valuationLeSize (m + 1)).add ((hB.mul hR' dBImpl hDegreeLeEqInrGt).valuationLeSize m)).mono ?_
      calc (m + 1) * ((s + s + 1) * ((s + s + 1) * (s * 1 * 1))) + m * ((s + s + 1) * ((s + s + 1) * (1 * (s * 1))))
          ≤ (m + 1) * (L * (L * L)) + m * (L * (L * L)) := by gcongr <;> omega
        _ = (2 * m + 1) * L ^ 3 := by ring
    have t3Impl := hA.mul hM dA matrixInProof_35
    unfold dualNumberDerivative
    refine ((t1.add t2).intermediateFieldGt t3Impl).mono ?_
    calc (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (0 + (s + s)) + 1) * ((d + (0 + (s + s)) + 1) * (N * ((2 * m + 1) * L ^ 3)))
        ≤ L * (L * (L * N * (L * (L * 1)))) + L * (L * (L * N * (L * (L * 1)))) +
          L * (L * (N * ((2 * m + 1) * L ^ 3))) := by gcongr <;> omega
      _ = (2 * m + 3) * L ^ 5 * N := by ring
end Step

section Iterate
variable {F : Type} [Field F] [NumberField F]
open Height

def iterateInProof_2 (g s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * iterateInProof_2 g s m

omit [NumberField F] in
theorem degreeLeGtPow {ι κ : Type} [Fintype ι] [Fintype κ] {B R : F[X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : CoeffCondition_21 z 1 (C B)) (hR : CoeffCondition_21 z 1 (C R)) (dBImpl : DegreeLe (C B) s) (inrGt : DegreeLe (C R) s)
    (hQ : CoeffCondition_21 x N (C (B ^ (m + 1) * R ^ m))) (matrixLog_2 : DegreeLe (C (B ^ (m + 1) * R ^ m)) d) :
    DegreeLe (C (B ^ (m + 1 + 1) * R ^ (m + 1))) (d + (s + s)) ∧
    CoeffCondition_21 (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (C (B ^ (m + 1 + 1) * R ^ (m + 1))) := by
  have e : C (B ^ (m + 1 + 1) * R ^ (m + 1)) = C (B ^ (m + 1) * R ^ m) * (C B * C R) := by
    rw [← map_mul, ← map_mul]; ring_nf
  rw [e]
  refine ⟨degreeLe_2 matrixLog_2 (degreeLe_2 dBImpl inrGt), (hQ.mul (hB.mul hR dBImpl inrGt) matrixLog_2 (degreeLe_2 dBImpl inrGt)).mono ?_⟩
  set L := d + (s + s) + 1 with hL
  have hL1Impl : 1 ≤ L := by omega
  calc L * (L * (N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) ≤ L * (L * (N * (L * (L * (1 * 1))))) := by
        gcongr <;> omega
    _ = L ^ 4 * N := by ring
    _ ≤ L ^ 5 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hL1Impl (by norm_num))
    _ ≤ (2 * m + 3) * L ^ 5 * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem cardIdentity_70 {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] {B R : F[X]} {E A : F[X][X]} {g s : ℕ}
    {x₀ : ι₀ → F} {z : κ → F} (hB : CoeffCondition_21 z 1 (C B)) (hR : CoeffCondition_21 z 1 (C R)) (hE : CoeffCondition_21 z 1 E)
    (dBImpl : DegreeLe (C B) s) (inrGt : DegreeLe (C R) s) (contDiffAtInProof : DegreeLe E s) (hA : CoeffCondition_21 x₀ 1 A) (dA : DegreeLe A g)
    (hB₀ : CoeffCondition_21 x₀ 1 (C B)) (degreeLe_16 : DegreeLe (C B) g) (hx₀ : ∃ k, x₀ k = 1) (hz : ∃ k, z k = 1) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F),
      Fintype.card ι = Fintype.card ι₀ * (Fintype.card κ * Fintype.card κ) ^ m ∧
      logHeight x = logHeight x₀ + m * (2 * logHeight z) ∧ (∃ k, x k = 1) ∧
      DegreeLe (polynomialInProof_50 B R E A m) (g + m * (s + s)) ∧ CoeffCondition_21 x (iterateInProof_2 g s m) (polynomialInProof_50 B R E A m) ∧
      DegreeLe (C (B ^ (m + 1) * R ^ m)) (g + m * (s + s)) ∧
      CoeffCondition_21 x (iterateInProof_2 g s m) (C (B ^ (m + 1) * R ^ m)) := by
  induction m with
  | zero => exact ⟨ι₀, inferInstance, x₀, by simp, by simp, hx₀, by simpa [polynomialInProof_50] using dA,
      by simpa [polynomialInProof_50, iterateInProof_2] using hA, by simpa using degreeLe_16, by simpa [iterateInProof_2] using hB₀⟩
  | succ m ih =>
    obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, hHcardMatrixLog, isCoprimeAlgebraMap_2, matrixLog_2, hQ⟩ := ih
    obtain ⟨mulLeCast, hLogLeZ_2⟩ := hz
    have st := evalPolynomialIdentity (m := m) hB hR hE dBImpl inrGt contDiffAtInProof isCoprimeAlgebraMap_2 hHcardMatrixLog
    have sq := degreeLeGtPow hB hR dBImpl inrGt hQ matrixLog_2
    refine ⟨ι × (κ × κ), inferInstance, fun p => x p.1 * (z p.2.1 * z p.2.2), ?_, ?_,
      ⟨(k, (mulLeCast, mulLeCast)), by simp [hk, hLogLeZ_2]⟩, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, hcard, pow_succ]; ring
    · have hx0 : x ≠ 0 := fun h => by simp [h] at hk
      have hz0Impl : z ≠ 0 := fun h => by simp [h] at hLogLeZ_2
      have hw0 : (fun q : κ × κ => z q.1 * z q.2) ≠ 0 := fun h => by
        have := congrFun h (mulLeCast, mulLeCast); simp [hLogLeZ_2] at this
      rw [logHeight_fun_mul_eq hx0 hw0, logHeight_fun_mul_eq hz0Impl hz0Impl, hh]; push_cast; ring
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact st.1
    · simpa [polynomialInProof_50, iterateInProof_2, show g + m * (s + s) + (s + s) + 1 = g + m * (s + s) + (s + s) + 1 from rfl,
        mul_assoc] using st.2
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact sq.1
    · simpa [iterateInProof_2, mul_assoc] using sq.2
end Iterate
theorem powBoundInProof_1271 (g s : ℕ) (m : ℕ) : iterateInProof_2 g s m ≤ (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
  induction m with
  | zero => simp [iterateInProof_2]
  | succ m ih =>
    simp only [iterateInProof_2]
    have hf : (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by
      calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ (3 * (m + 2)) * ((m + 2) * (g + 2 * s + 1)) ^ 5 := by
            gcongr
            · omega
            · nlinarith
        _ = 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by ring
    have hm : (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
      gcongr; omega
    calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * iterateInProof_2 g s m
        ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) * (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m :=
          Nat.mul_le_mul hf (ih.trans hm)
      _ = _ := by ring

theorem oneBound_382 (g s : ℕ) : ∀ m, 1 ≤ iterateInProof_2 g s m
  | 0 => le_rfl
  | m + 1 => by
    simp only [iterateInProof_2]; have := oneBound_382 g s m
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end SignTrichotomySignMulNatAbsTheory

open SignTrichotomySignMulNatAbsTheory

def corollariesCurves_10 (g c : ℕ) : ℕ := 100 * (g + c + 1) ^ 5

private lemma valueEqZero_357 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma coeffLeB_2 {F : Type} [Field F] [NumberField F] (p : F[X]) {b : ℝ} (h0 : 0 ≤ b)
    (hp : ∀ j, ht (p.coeff j) ≤ b) (i j : ℕ) : ht (((C p).coeff i).coeff j) ≤ b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [coeff_C_zero]; exact hp j
  · rw [coeff_C_of_ne_zero hi]; simpa [valueEqZero_357] using h0

private lemma finrankPos (g c m : ℕ) : g + m * ((g + c) + (g + c)) ≤ corollariesCurves_10 g c * (m + 1) := by
  unfold corollariesCurves_10
  have h : g + c + 1 ≤ (g + c + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  nlinarith [Nat.mul_le_mul_right (m + 1) h]

private lemma logBound_55 {SubmoduleSystemMatrixCondition H L m c1 c2 c3Impl : ℝ} (hS1 : 1 ≤ SubmoduleSystemMatrixCondition) (hH : 0 ≤ H) (hL0Impl : 0 ≤ L) (hm0 : 0 ≤ m)
    (h1 : c1 ≤ 3 * SubmoduleSystemMatrixCondition ^ 2 + m * (16 * SubmoduleSystemMatrixCondition ^ 4)) (h2 : c2 ≤ m * (3 + 6 * L + 15 * SubmoduleSystemMatrixCondition))
    (h3 : c3Impl ≤ 2 * SubmoduleSystemMatrixCondition ^ 2 * H + m * (6 * SubmoduleSystemMatrixCondition ^ 3 * (1 + H))) :
    c1 + c2 + c3Impl ≤ 100 * SubmoduleSystemMatrixCondition ^ 5 * (m + 1) * (1 + H + L) := by
  have p2 : SubmoduleSystemMatrixCondition ^ 2 ≤ SubmoduleSystemMatrixCondition ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p3Impl : SubmoduleSystemMatrixCondition ^ 3 ≤ SubmoduleSystemMatrixCondition ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have primrecGtPair : SubmoduleSystemMatrixCondition ^ 4 ≤ SubmoduleSystemMatrixCondition ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p1 : SubmoduleSystemMatrixCondition ≤ SubmoduleSystemMatrixCondition ^ 5 := by simpa using pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 5)
  have p0 : 1 ≤ SubmoduleSystemMatrixCondition ^ 5 := one_le_pow₀ hS1
  have q1Impl : m * SubmoduleSystemMatrixCondition ^ 4 ≤ m * SubmoduleSystemMatrixCondition ^ 5 := mul_le_mul_of_nonneg_left primrecGtPair hm0
  have q2Impl : m * SubmoduleSystemMatrixCondition ≤ m * SubmoduleSystemMatrixCondition ^ 5 := mul_le_mul_of_nonneg_left p1 hm0
  have q3Impl : m * SubmoduleSystemMatrixCondition ^ 3 ≤ m * SubmoduleSystemMatrixCondition ^ 5 := mul_le_mul_of_nonneg_left p3Impl hm0
  have q4Impl : m * 1 ≤ m * SubmoduleSystemMatrixCondition ^ 5 := mul_le_mul_of_nonneg_left p0 hm0
  have q5 : (m * L) * 1 ≤ (m * L) * SubmoduleSystemMatrixCondition ^ 5 := mul_le_mul_of_nonneg_left p0 (mul_nonneg hm0 hL0Impl)
  have q6 : SubmoduleSystemMatrixCondition ^ 2 * H ≤ SubmoduleSystemMatrixCondition ^ 5 * H := mul_le_mul_of_nonneg_right p2 hH
  have hSubmoduleIdentity_4 : (m * H) * SubmoduleSystemMatrixCondition ^ 3 ≤ (m * H) * SubmoduleSystemMatrixCondition ^ 5 := mul_le_mul_of_nonneg_left p3Impl (mul_nonneg hm0 hH)
  have r1 : 0 ≤ SubmoduleSystemMatrixCondition ^ 5 * L := by positivity
  have r2 : 0 ≤ m * H * SubmoduleSystemMatrixCondition ^ 5 := by positivity
  have addBound : 0 ≤ SubmoduleSystemMatrixCondition ^ 5 * H := by positivity
  have zMod_4 : 0 ≤ m * SubmoduleSystemMatrixCondition ^ 5 := by positivity
  have hboundaryEq : 0 ≤ m * L * SubmoduleSystemMatrixCondition ^ 5 := by positivity
  have hideal : 0 ≤ SubmoduleSystemMatrixCondition ^ 5 := by positivity
  linarith

theorem inlConditionLog {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {D : Derivation F K K} (hD : D t = 1) {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hf : InlCondition F t y g H f)
    (hy : InlCondition F t y c (c * (1 + H)) (D y)) (m : ℕ) :
    InlCondition F t y (corollariesCurves_10 g c * (m + 1)) (corollariesCurves_10 g c * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f) := by
  classical
  obtain ⟨A, B, hB0, dA, dBImpl, coeffInProof_56, coeffInProof_57, hfe⟩ := hf
  obtain ⟨E, R, hR0Impl, contDiffAtInProof, inrGt, idealSpan_49, hRh, hyeImpl⟩ := hy
  set s := g + c with hs
  have hDegreeLeIdentity_3 : DegreeLe (C B) g := degreeLe_4 dBImpl
  have hDegreeLeEqFinCases : ∀ k, DegreeLe (![A, C B] k) g := by intro k; fin_cases k <;> simpa
  have distMvPolynomial : ∀ k, DegreeLe (![E, C B, C R] k) s := by
    intro k; fin_cases k
    · exact degreeLe contDiffAtInProof (by omega)
    · exact degreeLe hDegreeLeIdentity_3 (by omega)
    · exact degreeLe (degreeLe_4 inrGt) (by omega)
  have hA := coeffConditionCoeff ![A, C B] hDegreeLeEqFinCases 0
  have hB₀ := coeffConditionCoeff ![A, C B] hDegreeLeEqFinCases 1
  have hE := coeffConditionCoeff ![E, C B, C R] distMvPolynomial 0
  have hB := coeffConditionCoeff ![E, C B, C R] distMvPolynomial 1
  have hR := coeffConditionCoeff ![E, C B, C R] distMvPolynomial 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA hB₀ hE hB hR
  obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, hHcardMatrixLog, isCoprimeAlgebraMap_2, matrixLog_2, hQ⟩ := cardIdentity_70 hB hR hE (distMvPolynomial 1) (distMvPolynomial 2) (distMvPolynomial 0) hA dA
    hB₀ hDegreeLeIdentity_3 ⟨none, rfl⟩ ⟨none, rfl⟩ m
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set SubmoduleSystemMatrixCondition : ℝ := (s : ℝ) + 1 with hMatrixZModEqZMod
  have hS1 : 1 ≤ SubmoduleSystemMatrixCondition := by simp [hMatrixZModEqZMod]
  set L := Real.log ((m : ℝ) + 1) with hLdef
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : (g : ℝ) + 1 ≤ SubmoduleSystemMatrixCondition := by simp [hMatrixZModEqZMod, hs]
  have hc : (c : ℝ) + 1 ≤ SubmoduleSystemMatrixCondition := by simp [hMatrixZModEqZMod, hs]
  have hc1 : Real.log (Fintype.card ι) ≤ 3 * SubmoduleSystemMatrixCondition ^ 2 + m * (16 * SubmoduleSystemMatrixCondition ^ 4) := by
    rw [hcard]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (0 : ℝ) < 2 * ((g + 1) * (g + 1)) + 1 := by positivity
    have h2 : (0 : ℝ) < (3 * ((s + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) := by positivity
    rw [Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow]
    have e1 := Real.log_le_self h1.le
    have e2 := Real.log_le_self h2.le
    have e3Impl : 2 * (((g : ℝ) + 1) * (g + 1)) + 1 ≤ 3 * SubmoduleSystemMatrixCondition ^ 2 := by nlinarith
    have e4 : (3 * (((s : ℝ) + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) ≤ 16 * SubmoduleSystemMatrixCondition ^ 4 := by
      rw [← hMatrixZModEqZMod]; nlinarith [pow_le_pow_left₀ zero_le_one hS1 2]
    nlinarith
  have hc2Impl : Real.log (iterateInProof_2 g s m) ≤ m * (3 + 6 * L + 15 * SubmoduleSystemMatrixCondition) := by
    have hb := powBoundInProof_1271 g s m
    have hb1 := oneBound_382 g s m
    have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5 := by positivity
    calc Real.log (iterateInProof_2 g s m) ≤ Real.log ((3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5) ^ m) := by
          apply Real.log_le_log (by exact_mod_cast hb1)
          exact_mod_cast hb
      _ = m * (Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1)) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ m * (3 + 6 * L + 15 * SubmoduleSystemMatrixCondition) := by
          have e1 : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans le_rfl
          have e2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (g : ℝ) + 2 * s + 1)
          have e3Impl : (g : ℝ) + 2 * s + 1 ≤ 3 * SubmoduleSystemMatrixCondition := by simp [hMatrixZModEqZMod, hs]; nlinarith
          have : Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1) ≤ 3 + 6 * L + 15 * SubmoduleSystemMatrixCondition := by linarith
          exact mul_le_mul_of_nonneg_left this hm0
  have hdata : ∀ k i j, ht (((![E, C B, C R] k).coeff i).coeff j) ≤ (c + 1) * (1 + H) := by
    intro k i j
    have hCLeH : (c : ℝ) * (1 + H) ≤ (c + 1) * (1 + H) := by nlinarith
    have hHImpl : H ≤ (c + 1) * (1 + H) := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have h0 : (0 : ℝ) ≤ (c + 1) * (1 + H) := by positivity
    fin_cases k
    · exact (idealSpan_49 i j).trans hCLeH
    · exact coeffLeB_2 B h0 (fun j => (coeffInProof_57 j).trans hHImpl) i j
    · exact coeffLeB_2 R h0 (fun j => (hRh j).trans hCLeH) i j
  have hx0 : ∀ k i j, ht (((![A, C B] k).coeff i).coeff j) ≤ H := by
    intro k i j
    fin_cases k
    · exact coeffInProof_56 i j
    · exact coeffLeB_2 B hH coeffInProof_57 i j
  have hc3 : Height.logHeight x / finrank ℚ F ≤ 2 * SubmoduleSystemMatrixCondition ^ 2 * H + m * (6 * SubmoduleSystemMatrixCondition ^ 3 * (1 + H)) := by
    have a1 := logHeightLePow_2 ![A, C B] g hx0
    have a2 := logHeightLePow_2 ![E, C B, C R] s hdata
    rw [hh, add_div, mul_div_assoc, mul_div_assoc]
    push_cast at a1 a2
    have b1Impl : 2 * ((g : ℝ) + 1) ^ 2 * H ≤ 2 * SubmoduleSystemMatrixCondition ^ 2 * H := by gcongr
    have b2Impl : 2 * (3 * ((s : ℝ) + 1) ^ 2 * ((c + 1) * (1 + H))) ≤ 6 * SubmoduleSystemMatrixCondition ^ 3 * (1 + H) := by
      rw [← hMatrixZModEqZMod]
      have : SubmoduleSystemMatrixCondition ^ 2 * ((c + 1) * (1 + H)) ≤ SubmoduleSystemMatrixCondition ^ 2 * (SubmoduleSystemMatrixCondition * (1 + H)) := by gcongr
      nlinarith
    have b3Impl : 2 * (Height.logHeight (coeffInProof_10 ![E, C B, C R] s) / finrank ℚ F) ≤ 6 * SubmoduleSystemMatrixCondition ^ 3 * (1 + H) := by linarith
    have b4Impl := mul_le_mul_of_nonneg_left b3Impl hm0
    linarith
  have hbound : ∀ u, CoeffConditionCondition_4 x (iterateInProof_2 g s m) u →
      ht u ≤ (corollariesCurves_10 g c : ℝ) * ((m : ℝ) + 1) * (1 + H + L) := by
    intro u hu
    refine (logBound_279 (oneBound_382 g s m) hk hu).trans ?_
    have hP : (corollariesCurves_10 g c : ℝ) = 100 * SubmoduleSystemMatrixCondition ^ 5 := by simp [corollariesCurves_10, hMatrixZModEqZMod, hs]
    rw [hP]
    exact logBound_55 hS1 hH hL0Impl hm0 hc1 hc2Impl hc3
  refine ⟨polynomialInProof_50 B R E A m, B ^ (m + 1) * R ^ m, mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hR0Impl), ?_, ?_,
    fun i j => ?_, fun j => ?_, aevalEqPolynomial_28 hD hyeImpl hfe m⟩
  · exact degreeLe hHcardMatrixLog (finrankPos g c m)
  · have := matrixLog_2.2 0
    rw [coeff_C_zero] at this
    exact this.trans (finrankPos g c m)
  · exact hbound _ (isCoprimeAlgebraMap_2 i j)
  · have := hQ 0 j
    rw [coeff_C_zero] at this
    exact hbound _ this

end Corollaries.Curves

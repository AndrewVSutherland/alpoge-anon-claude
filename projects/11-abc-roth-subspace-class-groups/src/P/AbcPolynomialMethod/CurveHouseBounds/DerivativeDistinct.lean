import P.AbcPolynomialMethod.CurveHouseBounds.EvalRingHom
import P.AbcPolynomialMethod.CurveHouseBounds.RangeCoeff
import P.AbcPolynomialMethod.CurveHouseBounds.FinProdFinEquivAddCases

noncomputable section

namespace ExplicitBounds.CurvesImpl

open Polynomial

private theorem coeffInProof_38 {K : Type} [Field K] {a A n : ℕ} {u : K[X][X]} (hw : ArithmeticDeductionCondition a n u)
    (hA : u.natDegree ≤ A) : NatDegreeCoeffCondition_5 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · simp [h]
  · have := hw i h
    have : (0 : ℤ) ≤ a * i := by positivity
    omega

private theorem derivativeInProof_27 {K : Type} [Field K] {A T : ℕ} {u : K[X][X]}
    (h : NatDegreeCoeffCondition_5 A T u) : NatDegreeCoeffCondition_5 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right h.1 1), h.derivPowerSeries.2⟩

theorem xIdentity_95 :
    ∀ (L : Type) [Field L] [CharZero L] (N : ℕ) (G : L[X][X]), G.Monic → G.natDegree = N → 1 ≤ N →
      Irreducible (G.map (mapRingHom (algebraMap L (AlgebraicClosure L)))) →
      (∀ u w : L[X][X], u.natDegree ≤ N - 1 → DerivativeCondition_3 G u w →
        w = 0 ∧ ∃ c : L, u = C (C c) * derivative G) ∧
      (∀ x y : L[X][X], y.natDegree < N → x * G + y * derivative G = 0 → x = 0 ∧ y = 0) := by
  intro L _ _ N G hmonImpl hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  set φ : L[X][X] →+* (AlgebraicClosure L)[X][X] := mapRingHom (mapRingHom ι)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective φ :=
    map_injective _ (map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := hmonImpl.map _
  have hMulIdentityEqSqrt : (G.map (mapRingHom ι)).natDegree = N := by rw [hmonImpl.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivativeNeZero_3 hmb (by omega) (by rw [hMulIdentityEqSqrt]; exact_mod_cast (by omega : N ≠ 0))
  have torsionPoints : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [hMulIdentityEqSqrt])
  constructor
  · intro u w hu hR
    have hRb := derivativeConditionMapRingHom ι hR
    obtain ⟨cbImpl, hcb⟩ := irreducibleDvdDerivative (AlgebraicClosure L) _
      (u.map (mapRingHom ι)) hmb hirr ⟨w.map (mapRingHom ι), hRb⟩
    have hzeroImpl : u.map (mapRingHom ι) = C (C cbImpl) * derivative (G.map (mapRingHom ι)) := by
      refine sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hcb ?_)
      rw [hMulIdentityEqSqrt]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hu)
        ((natDegree_C_mul_le _ _).trans torsionPoints))) (by omega)
    have hGLeSize : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, hmonImpl.coeff_natDegree,
        one_mul]
    have hcoImpl := congrArg (fun q => (q.coeff (N - 1)).coeff 0) hzeroImpl
    simp only [coeff_map, coe_mapRingHom, coeff_C_mul, derivative_map, hGLeSize, Polynomial.map_natCast,
      natCast_coeff_zero] at hcoImpl
    have inlInr : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have hCoeffDistinct_2 : cbImpl = ι c := by
      rw [map_div₀, hcoImpl, map_natCast, mul_div_cancel_right₀ cbImpl (by exact_mod_cast inlInr)]
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      simp only [φ, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, ← hCoeffDistinct_2, ← derivative_map]
      exact hzeroImpl
    refine ⟨?_, c, hu'⟩
    have h0 : G * w = 0 := by
      rw [DerivativeCondition_3, derivativeInProof_4, hu', mulIdentity_780] at hR
      rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left hmonImpl.ne_zero
  · intro x y hy hxy
    have hMapRingHom_3 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero]
        using congrArg (Polynomial.map (mapRingHom ι)) hxy
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination hMapRingHom_3⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y = 0 := hinj <| by
        simpa [φ] using eq_zero_of_dvd_of_natDegree_lt h
          (by rw [hMulIdentityEqSqrt]; exact natDegree_map_le.trans_lt hy)
      rw [hy0, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right hmonImpl.ne_zero, hy0⟩
    · have := natDegree_le_of_dvd h hgb
      omega

theorem derivativeDistinct :
    ∀ (K : Type) [Field K] (p : ℕ) [CharP K p] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
      G₁.Monic → G₂.Monic → 1 ≤ G₁.natDegree → 1 ≤ G₂.natDegree → G.natDegree = N → N < p →
      ArithmeticDeductionCondition a (a * N : ℕ) G →
      derivative G ≠ 0 ∧
      ((∃ u w : K[X][X], NatDegreeCoeffCondition_5 (N - 1) (a * N) u ∧ NatDegreeCoeffCondition_5 (2 * N) (2 * a * N) w ∧
        DerivativeCondition_3 G u w ∧ (w ≠ 0 ∨ ∀ c : K, u ≠ C (C c) * derivative G)) ∨
        (∃ x y : K[X][X], NatDegreeCoeffCondition_5 (N - 1) (a * N) x ∧ NatDegreeCoeffCondition_5 (N - 1) (a * N) y ∧
          x * G + y * derivative G = 0 ∧ (x ≠ 0 ∨ y ≠ 0))) := by
  intro K _ p _ a N G G₁ G₂ hG h1 h2 hk1Impl hk2Impl hN hNLeP hwt
  have hdegImpl : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff K p k).mp h) hkp
    omega
  obtain ⟨w1Impl, w2Impl⟩ := natDegreeNatDegreeMul K a N G G₁ G₂ hG h1 h2 hN hwt
  have b1Impl : NatDegreeCoeffCondition_5 G₁.natDegree (a * G₁.natDegree) G₁ := coeffInProof_38 w1Impl le_rfl
  have b2Impl : NatDegreeCoeffCondition_5 G₂.natDegree (a * G₂.natDegree) G₂ := coeffInProof_38 w2Impl le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, hdegImpl]
  have hg : derivative G ≠ 0 :=
    derivativeNeZero_3 (hG ▸ h1.mul h2) (by omega)
      (by rw [hN]; exact hcast N (by omega) hNLeP)
  refine ⟨hg, ?_⟩
  have bG : NatDegreeCoeffCondition_5 N (a * N) G := by rw [hG, ← hdegImpl, mul_add]; exact b1Impl.mul b2Impl
  have evalGt_4 := derivativeInProof_27 b1Impl
  have evalGt_3 := derivativeInProof_27 b2Impl
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, evalGt_3.existsCharZeroIsAlgClosed.mono (by omega) (by omega),
      (b2Impl.polynomialNatAbs _).mono (by omega) (by omega), ?_,
      Or.inl (neg_ne_zero.mpr (derivativeNeZero_3 h2 hk2Impl (hcast _ hk2Impl (by omega))))⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    have hR := derivativeConditionDerivative G₁ G₂
    rw [← hG] at hR
    refine Or.inl ⟨_, _, (evalGt_4.mul b2Impl).mono (by omega) (by omega), ?_, hR, Or.inr hex⟩
    have factorialBoundIdentity := bG.derivPowerSeries
    have hMapRingHom_4 := bG.supportMonomial_13
    have discriminantDeriv : NatDegreeCoeffCondition_5 N (a * N) (derivative G₂ * supportMonomial_13 G₁ -
        supportMonomial_13 G₂ * derivative G₁) :=
      ((b2Impl.derivPowerSeries.mul b1Impl.supportMonomial_13).mono (by omega) (by omega)).intermediateFieldGt
        ((b2Impl.supportMonomial_13.mul b1Impl.derivPowerSeries).mono (by omega) (by omega))
    have powBoundInProof_293 : ∀ {A T : ℕ} {v : K[X][X]}, NatDegreeCoeffCondition_5 A T v →
        NatDegreeCoeffCondition_5 (N + A) (a * N + T) (derivationMvPolynomial_2 G v) := fun hvImpl =>
      (factorialBoundIdentity.mul hvImpl.supportMonomial_13).intermediateFieldGt (hMapRingHom_4.mul hvImpl.derivPowerSeries)
    have hMulEqAdd_7 : 2 * a * N = a * N + a * N := by ring
    have t1 := ((b1Impl.derivPowerSeries.mul b2Impl.derivPowerSeries).mul discriminantDeriv).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t2 := (b2Impl.derivPowerSeries.mul (powBoundInProof_293 b1Impl.derivPowerSeries)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t3Impl := (b1Impl.derivPowerSeries.mul (powBoundInProof_293 b2Impl.derivPowerSeries)).mono (A' := 2 * N) (T' := 2 * a * N)
      (by omega) (by omega)
    have t11 := t1.add t1
    rw [← two_mul] at t11
    exact (t11.existsCharZeroIsAlgClosed.add t2).intermediateFieldGt t3Impl

end ExplicitBounds.CurvesImpl

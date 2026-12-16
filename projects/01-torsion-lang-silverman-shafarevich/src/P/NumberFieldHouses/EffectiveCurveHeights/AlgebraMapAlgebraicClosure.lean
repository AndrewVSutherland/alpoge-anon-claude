import P.NumberFieldHouses.EffectiveCurveHeights.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.D
open Polynomial

section Deriv
variable {K : Type} [Field K]

private theorem coeffEqDerivative_7 (u : K[X][X]) (i : ℕ) : (natDegreeLeIffCoeffEqZeroCoeffEq u).coeff i = derivative (u.coeff i) := by
  unfold natDegreeLeIffCoeffEqZeroCoeffEq
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem addIdentity_352 (u v : K[X][X]) : natDegreeLeIffCoeffEqZeroCoeffEq (u + v) = natDegreeLeIffCoeffEqZeroCoeffEq u + natDegreeLeIffCoeffEqZeroCoeffEq v := by
  ext1 i; simp only [coeffEqDerivative_7, coeff_add, derivative_add]

private theorem mulEqAdd_33 (u v : K[X][X]) : natDegreeLeIffCoeffEqZeroCoeffEq (u * v) = natDegreeLeIffCoeffEqZeroCoeffEq u * v + u * natDegreeLeIffCoeffEqZeroCoeffEq v := by
  ext1 i
  simp only [coeffEqDerivative_7, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem valueEqZero_1101 (c : K) : natDegreeLeIffCoeffEqZeroCoeffEq (C (C c) : K[X][X]) = 0 := by
  ext1 i; simp only [coeffEqDerivative_7, coeff_C, coeff_zero]; split_ifs <;> simp

theorem mapRingHomIdentity_32 {L : Type} [Field L] (f : K →+* L) (u : K[X][X]) :
    (natDegreeLeIffCoeffEqZeroCoeffEq u).map (mapRingHom f) = natDegreeLeIffCoeffEqZeroCoeffEq (u.map (mapRingHom f)) := by
  ext1 i; simp only [coeff_map, coeffEqDerivative_7, coe_mapRingHom, derivative_map]

private theorem mulEqAdd_65 (G u v : K[X][X]) : submoduleEqZero_4 G (u * v) = submoduleEqZero_4 G u * v + u * submoduleEqZero_4 G v := by
  simp only [submoduleEqZero_4, mulEqAdd_33, derivative_mul]; ring

theorem mulIdentity_967 (G u : K[X][X]) (c : K) : submoduleEqZero_4 G (C (C c) * u) = C (C c) * submoduleEqZero_4 G u := by
  rw [mulEqAdd_65]; simp only [submoduleEqZero_4, valueEqZero_1101, derivative_C, mul_zero, sub_zero, zero_mul, zero_add]

theorem mapRingHomIdentity_36 {L : Type} [Field L] (f : K →+* L) (G u : K[X][X]) :
    (submoduleEqZero_4 G u).map (mapRingHom f) = submoduleEqZero_4 (G.map (mapRingHom f)) (u.map (mapRingHom f)) := by
  simp only [submoduleEqZero_4, Polynomial.map_sub, Polynomial.map_mul, mapRingHomIdentity_32, derivative_map]

theorem mapRingHomInProof_3 {L : Type} [Field L] (f : K →+* L) {G u w : K[X][X]} (h : DerivativeCondition_2 G u w) :
    DerivativeCondition_2 (G.map (mapRingHom f)) (u.map (mapRingHom f)) (w.map (mapRingHom f)) := by
  unfold DerivativeCondition_2 at h ⊢
  rw [derivative_map, ← mapRingHomIdentity_36, ← mapRingHomIdentity_36, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← Polynomial.map_mul, h]

theorem derivativeInProof_25 (G₁ G₂ : K[X][X]) :
    DerivativeCondition_2 (G₁ * G₂) (derivative G₁ * G₂)
      (-(2 * (derivative G₁ * derivative G₂ * (derivative G₂ * natDegreeLeIffCoeffEqZeroCoeffEq G₁ - natDegreeLeIffCoeffEqZeroCoeffEq G₂ * derivative G₁))) +
        derivative G₂ * submoduleEqZero_4 (G₁ * G₂) (derivative G₁) - derivative G₁ * submoduleEqZero_4 (G₁ * G₂) (derivative G₂)) := by
  unfold DerivativeCondition_2
  simp only [submoduleEqZero_4, mulEqAdd_33, addIdentity_352, derivative_mul, derivative_add]
  ring

end Deriv

section Box
variable {K : Type} [Field K]

private theorem NatDegreeCoeffCondition_4.mono {A A' T T' : ℕ} {u : K[X][X]} (h : NatDegreeCoeffCondition_4 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    NatDegreeCoeffCondition_4 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

private theorem NatDegreeCoeffCondition_4.mul {A₁ A₂ T₁ T₂ : ℕ} {u v : K[X][X]} (hu : NatDegreeCoeffCondition_4 A₁ T₁ u) (hvImpl : NatDegreeCoeffCondition_4 A₂ T₂ v) :
    NatDegreeCoeffCondition_4 (A₁ + A₂) (T₁ + T₂) (u * v) :=
  ⟨natDegree_mul_le.trans (add_le_add hu.1 hvImpl.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hu.2 _) (hvImpl.2 _))⟩

private theorem NatDegreeCoeffCondition_4.add {A T : ℕ} {u v : K[X][X]} (hu : NatDegreeCoeffCondition_4 A T u) (hvImpl : NatDegreeCoeffCondition_4 A T v) : NatDegreeCoeffCondition_4 A T (u + v) :=
  ⟨(natDegree_add_le _ _).trans (max_le hu.1 hvImpl.1), fun i => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hu.2 i) (hvImpl.2 i))⟩

private theorem NatDegreeCoeffCondition_4.existsCharZeroIsAlgClosed {A T : ℕ} {u : K[X][X]} (hu : NatDegreeCoeffCondition_4 A T u) : NatDegreeCoeffCondition_4 A T (-u) :=
  ⟨by rw [natDegree_neg]; exact hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

private theorem NatDegreeCoeffCondition_4.intermediateFieldGt {A T : ℕ} {u v : K[X][X]} (hu : NatDegreeCoeffCondition_4 A T u) (hvImpl : NatDegreeCoeffCondition_4 A T v) : NatDegreeCoeffCondition_4 A T (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hvImpl.existsCharZeroIsAlgClosed

theorem NatDegreeCoeffCondition_4.natDegreeCMulLeCoeffCMul_2 {A T : ℕ} {u : K[X][X]} (c : K) (hu : NatDegreeCoeffCondition_4 A T u) : NatDegreeCoeffCondition_4 A T (C (C c) * u) :=
  ⟨(natDegree_C_mul_le _ _).trans hu.1, fun i => by rw [coeff_C_mul]; exact (natDegree_C_mul_le _ _).trans (hu.2 i)⟩

private theorem NatDegreeCoeffCondition_4.derivPowerSeries {A T : ℕ} {u : K[X][X]} (hu : NatDegreeCoeffCondition_4 A T u) : NatDegreeCoeffCondition_4 (A - 1) T (derivative u) :=
  ⟨(natDegree_derivative_le u).trans (Nat.sub_le_sub_right hu.1 1), fun i => by
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hu.2 _⟩

theorem NatDegreeCoeffCondition_4.natDegreeLeIffCoeffEqZeroCoeffEq {A T : ℕ} {u : K[X][X]} (hu : NatDegreeCoeffCondition_4 A T u) : NatDegreeCoeffCondition_4 A T (natDegreeLeIffCoeffEqZeroCoeffEq u) :=
  ⟨natDegree_le_iff_coeff_eq_zero.mpr fun n hn => by
      rw [coeffEqDerivative_7, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu.1 hn), derivative_zero],
    fun i => by rw [coeffEqDerivative_7]; exact (natDegree_derivative_le _).trans ((Nat.sub_le _ 1).trans (hu.2 i))⟩

theorem coeffNatDegreeZero {a A n : ℕ} {u : K[X][X]} (hw : submoduleInProof_3 a (n : ℕ) u) (hA : u.natDegree ≤ A) : NatDegreeCoeffCondition_4 A n u := by
  refine ⟨hA, fun i => ?_⟩
  by_cases h : u.coeff i = 0
  · rw [h, natDegree_zero]; exact Nat.zero_le _
  · have := hw i h
    have : (0 : ℤ) ≤ (a : ℤ) * i := by positivity
    omega

end Box

section CharP

theorem derivativeNeZero_3 {K : Type} [Field K] {P : K[X][X]} (hP : P.Monic) (hk : 1 ≤ P.natDegree)
    (hc : (P.natDegree : K) ≠ 0) : derivative P ≠ 0 := by
  intro h
  have h1 := congrArg (fun q => (q.coeff (P.natDegree - 1)).coeff 0) h
  simp only [coeff_derivative, Nat.sub_add_cancel hk, hP.coeff_natDegree, one_mul, coeff_zero] at h1
  apply hc
  rw [← Nat.cast_add_one, Nat.sub_add_cancel hk] at h1
  simpa using h1

theorem natDegreeNatDegreeMul_2 : CharPMonicCondition := by
  intro hw K _ p _ a N G G₁ G₂ hG h1 h2 hk1Impl hk2Impl hN hNLeP hwt
  have hdegImpl : G₁.natDegree + G₂.natDegree = N := by rw [← hN, hG, h1.natDegree_mul h2]
  have hcast : ∀ k : ℕ, 1 ≤ k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    rw [CharP.cast_eq_zero_iff K p] at h
    have := Nat.eq_zero_of_dvd_of_lt h hkp; omega
  obtain ⟨w1Impl, w2Impl⟩ := hw K a N G G₁ G₂ hG h1 h2 hN hwt
  have b1Impl : NatDegreeCoeffCondition_4 G₁.natDegree (a * G₁.natDegree) G₁ := coeffNatDegreeZero w1Impl le_rfl
  have b2Impl : NatDegreeCoeffCondition_4 G₂.natDegree (a * G₂.natDegree) G₂ := coeffNatDegreeZero w2Impl le_rfl
  have haN : a * G₁.natDegree + a * G₂.natDegree = a * N := by rw [← mul_add, hdegImpl]
  have hg : derivative G ≠ 0 :=
    derivativeNeZero_3 (hG ▸ h1.mul h2) (by omega) (by rw [hN]; exact hcast N (by omega) hNLeP)
  refine ⟨hg, ?_⟩
  have hd2Impl : derivative G₂ ≠ 0 := derivativeNeZero_3 h2 hk2Impl (hcast _ hk2Impl (by omega))
  have bG : NatDegreeCoeffCondition_4 N (a * N) G := by rw [hG, ← hdegImpl, mul_add]; exact b1Impl.mul b2Impl
  have factorialBoundIdentity := bG.derivPowerSeries
  have hMapRingHom_4 := bG.natDegreeLeIffCoeffEqZeroCoeffEq
  have evalGt_4 := b1Impl.derivPowerSeries
  have evalGt_3 := b2Impl.derivPowerSeries
  have bu : NatDegreeCoeffCondition_4 (N - 1) (a * N) (derivative G₁ * G₂) := (evalGt_4.mul b2Impl).mono (by omega) (by omega)
  have discriminantDeriv : NatDegreeCoeffCondition_4 N (a * N) (derivative G₂ * natDegreeLeIffCoeffEqZeroCoeffEq G₁ - natDegreeLeIffCoeffEqZeroCoeffEq G₂ * derivative G₁) :=
    ((evalGt_3.mul b1Impl.natDegreeLeIffCoeffEqZeroCoeffEq).mono (by omega) (by omega)).intermediateFieldGt ((b2Impl.natDegreeLeIffCoeffEqZeroCoeffEq.mul evalGt_4).mono (by omega) (by omega))
  have hNatDegreeIdentity_52 : NatDegreeCoeffCondition_4 (N + G₁.natDegree) (a * N + a * G₁.natDegree) (submoduleEqZero_4 G (derivative G₁)) :=
    ((factorialBoundIdentity.mul evalGt_4.natDegreeLeIffCoeffEqZeroCoeffEq).mono (by omega) (by omega)).intermediateFieldGt ((hMapRingHom_4.mul evalGt_4.derivPowerSeries).mono (by omega) (by omega))
  have hNatDegreeIdentity_47 : NatDegreeCoeffCondition_4 (N + G₂.natDegree) (a * N + a * G₂.natDegree) (submoduleEqZero_4 G (derivative G₂)) :=
    ((factorialBoundIdentity.mul evalGt_3.natDegreeLeIffCoeffEqZeroCoeffEq).mono (by omega) (by omega)).intermediateFieldGt ((hMapRingHom_4.mul evalGt_3.derivPowerSeries).mono (by omega) (by omega))
  have hMulEqAdd_7 : 2 * a * N = a * N + a * N := by ring
  have t1 : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) (derivative G₁ * derivative G₂ *
      (derivative G₂ * natDegreeLeIffCoeffEqZeroCoeffEq G₁ - natDegreeLeIffCoeffEqZeroCoeffEq G₂ * derivative G₁)) := ((evalGt_4.mul evalGt_3).mul discriminantDeriv).mono (by omega) (by omega)
  have t2 : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) (derivative G₂ * submoduleEqZero_4 G (derivative G₁)) :=
    (evalGt_3.mul hNatDegreeIdentity_52).mono (by omega) (by omega)
  have t3Impl : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) (derivative G₁ * submoduleEqZero_4 G (derivative G₂)) :=
    (evalGt_4.mul hNatDegreeIdentity_47).mono (by omega) (by omega)
  have logMax_2 : NatDegreeCoeffCondition_4 (2 * N) (2 * a * N) (-(2 * (derivative G₁ * derivative G₂ *
      (derivative G₂ * natDegreeLeIffCoeffEqZeroCoeffEq G₁ - natDegreeLeIffCoeffEqZeroCoeffEq G₂ * derivative G₁))) + derivative G₂ * submoduleEqZero_4 G (derivative G₁) -
        derivative G₁ * submoduleEqZero_4 G (derivative G₂)) := by
    have hBLeMax := t1.add t1
    rw [← two_mul] at hBLeMax
    exact (hBLeMax.existsCharZeroIsAlgClosed.add t2).intermediateFieldGt t3Impl
  have hR := derivativeInProof_25 G₁ G₂
  rw [← hG] at hR
  by_cases hex : ∃ c : K, derivative G₁ * G₂ = C (C c) * derivative G
  · obtain ⟨c, hc⟩ := hex
    right
    refine ⟨-derivative G₂, C (C (1 - c)) * G₂, evalGt_3.existsCharZeroIsAlgClosed.mono (by omega) (by omega),
      (b2Impl.natDegreeCMulLeCoeffCMul_2 _).mono (by omega) (by omega), ?_, Or.inl (neg_ne_zero.mpr hd2Impl)⟩
    rw [hG, derivative_mul] at hc ⊢
    simp only [map_sub, map_one]
    linear_combination G₂ * hc
  · push Not at hex
    exact Or.inl ⟨_, _, bu, logMax_2, hR, Or.inr hex⟩

end CharP

section CharZero

theorem algebraMapAlgebraicClosure_2 : CharZeroMonicCondition_2 := by
  intro hk L _ _ N G hmonImpl hN hN1 hirr
  set ι := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap ι.injective
  have hinj : Function.Injective (fun u : L[X][X] => u.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ ι.injective)
  have hmb : (G.map (mapRingHom ι)).Monic := hmonImpl.map _
  have hMulIdentityEqSqrt : (G.map (mapRingHom ι)).natDegree = N := by rw [hmonImpl.natDegree_map, hN]
  have hgb : derivative (G.map (mapRingHom ι)) ≠ 0 :=
    derivativeNeZero_3 hmb (by omega) (by rw [hMulIdentityEqSqrt]; exact_mod_cast (by omega : N ≠ 0))
  have torsionPoints : (derivative (G.map (mapRingHom ι))).natDegree ≤ N - 1 :=
    (natDegree_derivative_le _).trans (by rw [hMulIdentityEqSqrt])
  constructor
  · intro u w hu hR
    have hRb := mapRingHomInProof_3 ι hR
    obtain ⟨cbImpl, hcb⟩ := hk (AlgebraicClosure L) (G.map (mapRingHom ι)) (u.map (mapRingHom ι)) hmb hirr
      ⟨w.map (mapRingHom ι), hRb⟩
    have hzeroImpl : u.map (mapRingHom ι) - C (C cbImpl) * derivative (G.map (mapRingHom ι)) = 0 := by
      refine eq_zero_of_dvd_of_natDegree_lt hcb ?_
      rw [hMulIdentityEqSqrt]
      refine lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le ((natDegree_map_le).trans hu)
        ((natDegree_C_mul_le _ _).trans torsionPoints))) (by omega)
    have hGLeSize : (derivative G).coeff (N - 1) = (N : L[X]) := by
      rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hN1, ← hN, hmonImpl.coeff_natDegree, one_mul]
    have hcoImpl := congrArg (fun q => (q.coeff (N - 1)).coeff 0) (sub_eq_zero.mp hzeroImpl)
    rw [coeff_map, coe_mapRingHom, coeff_map, coeff_C_mul, derivative_map, coeff_map, hGLeSize, coe_mapRingHom,
      Polynomial.map_natCast, coeff_C_mul, natCast_coeff_zero] at hcoImpl
    have inlInr : (N : L) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    set c : L := (u.coeff (N - 1)).coeff 0 / N
    have hCoeffDistinct_2 : cbImpl = ι c := by
      rw [map_div₀, hcoImpl, map_natCast]
      exact (mul_div_cancel_right₀ cbImpl (by exact_mod_cast (by omega : N ≠ 0))).symm
    have hu' : u = C (C c) * derivative G := by
      apply hinj
      show u.map (mapRingHom ι) = (C (C c) * derivative G).map (mapRingHom ι)
      rw [Polynomial.map_mul, Polynomial.map_C, coe_mapRingHom, Polynomial.map_C, ← hCoeffDistinct_2, ← derivative_map]
      exact sub_eq_zero.mp hzeroImpl
    refine ⟨?_, c, hu'⟩
    unfold DerivativeCondition_2 at hR
    rw [hu', mulIdentity_967] at hR
    have h0 : G * w = 0 := by rw [← hR]; ring
    exact (mul_eq_zero.mp h0).resolve_left hmonImpl.ne_zero
  · intro x y hy hxy
    have hMapRingHom_3 : x.map (mapRingHom ι) * G.map (mapRingHom ι) +
        y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) = 0 := by
      have := congrArg (Polynomial.map (mapRingHom ι)) hxy
      simpa only [Polynomial.map_add, Polynomial.map_mul, derivative_map, Polynomial.map_zero] using this
    have hdvd : G.map (mapRingHom ι) ∣ y.map (mapRingHom ι) * derivative (G.map (mapRingHom ι)) :=
      ⟨-x.map (mapRingHom ι), by linear_combination hMapRingHom_3⟩
    rcases hirr.prime.dvd_or_dvd hdvd with h | h
    · have hy0 : y.map (mapRingHom ι) = 0 :=
        eq_zero_of_dvd_of_natDegree_lt h (by rw [hMulIdentityEqSqrt]; exact lt_of_le_of_lt natDegree_map_le hy)
      have hSubtypeDistinct_2 : y = 0 := hinj (by simpa using hy0)
      rw [hSubtypeDistinct_2, zero_mul, add_zero] at hxy
      exact ⟨(mul_eq_zero.mp hxy).resolve_right hmonImpl.ne_zero, hSubtypeDistinct_2⟩
    · exfalso
      have := natDegree_le_of_dvd h hgb
      omega

end CharZero

end Arithmetic.D

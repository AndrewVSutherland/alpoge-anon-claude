import P.SpecialClosureComplexity.AlgebraicDependenceBounds.LamCondition
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.MulNonsingInvCastDet
import P.SpecialClosureComplexity.AlgebraicDependenceBounds.LamDvdS
set_option autoImplicit false
noncomputable section
namespace PureShimura.AlgebraicCoordinates.H.ValuationMapSumLtTheory
open Matrix W

section
variable {A A' κ κ' : Type} {X : Set A} {Y : Set A'} {π : A' → A}
theorem gcongrMapsToIdGt [Fintype κ] {B B' : ℝ} {k : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {a' : A' → ℂ} (h : SubmoduleMvPolynomialCondition X B k a b) (l : B ≤ B')
    (m : Set.MapsTo π Y X) (e : ∀ y ∈ Y, a' y = a (π y)) : SubmoduleMvPolynomialCondition Y B' k a' fun y => b (π y) :=
  let ⟨P, p, q, r, s⟩ := h
  ⟨P, p, q, fun y u => e y u ▸ r _ (m u), fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem mapsToIdMapsTo [Fintype κ] {B B' : ℝ} {k : ℕ} {a a' : A → ℂ} {b : A → κ → ℂ} (h : SubmoduleMvPolynomialCondition X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : SubmoduleMvPolynomialCondition X B' k a' b := gcongrMapsToIdGt (π := id) h l (Set.mapsTo_id _) e
theorem submoduleSpanMonoGt {a : A → κ → ℂ} {b : A → κ' → ℂ} {ν : ℕ} (h : EvalDistinctExpSymCondition X a b ν) (m : Set.MapsTo π Y X) (s : Set.SurjOn π Y X) :
    EvalDistinctExpSymCondition Y (fun y => a (π y)) (fun y => b (π y)) ν := by
  refine ⟨fun k P u v => Submodule.span_mono (fun Q w => ?_) (h.1 k P u fun x z => ?_), fun y u v => h.2 _ (m u) fun x z => ⟨z, ?_⟩⟩
  · exact ⟨w.1, w.2.1, fun y z => w.2.2 _ (m z)⟩
  · obtain ⟨y, u, rfl⟩ := s z
    exact v y u
  · obtain ⟨x, t, rfl⟩ := s z
    rintro _ ⟨k, P, c, d, rfl⟩
    exact (v t).2 _ ⟨k, P, c, d, rfl⟩
end
theorem aevalIffEqY {m n : ℕ} {α : Matrix (Fin m) (Fin n) ℚ} {α' : Matrix (Fin n) (Fin m) ℚ} (h : α * α' = 1) (y : MatrixMvPolynomialCondition m ℝ) :
    aevalIff_2 α (aevalIff_2 α' y) = y := by
  rw [aevalIff_2, aevalIff_2, mulVec_mulVec, show α.map Rat.cast * α'.map Rat.cast = (α * α').map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom ℝ)).symm, h, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem existsSubringAevalIff (jac : CharZeroMvPolynomialCondition_3) {D D' : Dt} {α N β β'} (h : D'.subsemiringDep D α) (d : ∀ i k, (α i k).den ∣ N) (inlInr_2 : 0 < N) (b : BsImpl D β) (b' : BsImpl D' β') :
    ∃ J, subringInProof_7 D D' β β' (aevalIff_2 α) J (N ^ 2 * (isKillingDistinct D'.L ℤ).det.natAbs) := by
  obtain ⟨s, e, J, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := jac D D' α N β β' h d inlInr_2 b b'
  refine ⟨fun y => (J y).det, ⟨h.2.2.2, s⟩, ⟨j1Impl, j2Impl, fun f u => (hValuationSubringGtPowerSeries f u).1⟩, ⟨e, fun s u y m => ?_⟩, fun M k f u => mul_assoc M _ _ ▸ hPowerSeriesGt M k f u⟩
  refine .trans ?_ (consCast e (s (aevalIff_2 α y)) (fun j i => pderivEqTotalDegree D (β i) (s · j) (aevalIff_2 α y)) (J y))
  simp only [pderivDivisibility, fun j => (hValuationSubringGtPowerSeries _ (u j)).2 y m]

theorem valuationEqOne_15 {D D' : Dt} {β β' π π' J J' L L' r M w Δ} {z' : _ → Fin r → ℂ} (t : subringInProof_7 D D' β β' π J L) (t' : subringInProof_7 D' D β' β π' J' L')
    (i : ∀ y, π' (π y) = y) (e' : RankMatrixCondition D' M w z' Δ) (b : BsImpl D' β') : ∀ y ∈ D'.X, J y * J' (π y) = 1 := fun y u => by
  obtain ⟨I, n⟩ := e'.imm β' b y u
  obtain ⟨g, w1Impl⟩ := t.wr
  obtain ⟨g', w2Impl⟩ := t'.wr
  have := (w1Impl _ (fun j => t'.differentiableAtGtTop.2.2 _ (e'.isHomogeneousIdentity (I (j.cast (congrArg (· + 1) g')))).1.1) y u).trans (congrArg (J y * ·)
    (w2Impl (fun x => z' x ∘ I) (fun j => (e'.isHomogeneousIdentity (I j)).1.1) _ (t.on.1 u)))
  simp only [i] at this
  exact mul_right_cancel₀ n (by rw [one_mul, mul_assoc]; exact this.symm)
theorem subsemiringDepEqMul {D D' : Dt} {α N} (i : D'.subsemiringDep D α) (d : ∀ i k, (α i k).den ∣ N) (p : 0 < N ^ 2 * (isKillingDistinct D'.L ℤ).det.natAbs) :
    ∃ α', D.subsemiringDep D' α' ∧ (∀ i k, (α' i k).den ∣ N ^ 2 * (isKillingDistinct D'.L ℤ).det.natAbs) ∧ α * α' = 1 ∧ α' * α = 1 := by
  obtain ⟨α', ⟨-, hm⟩, ⟨i1Impl, i2Impl⟩, x, x', _, A', -, u, v⟩ := SubmoduleMatrixCondition.existsDetNatAbs_3 i d
  refine ⟨α', ⟨le_antisymm (rank_le_width _) (by simpa [i1Impl] using rank_mul_le_right α α'), i.2.1.symm, hm⟩,
    fun i k => lamDvdS (congrFun (congrFun u i) k) p ?_, i1Impl, i2Impl⟩
  rw [v]
  exact dvd_mul_left _ _
theorem mulGtPow {A κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Set A} {B B₁ B₂ : ℝ} {w w' : ℕ} {d d' l l' ρ : ℂ} {J J' : A → ℂ}
    {a : A → κ → ℂ} {b : A → κ' → ℂ} (h : ∀ j, SubmoduleMvPolynomialCondition Y B₁ w (fun y => d * (l' ^ w / l ^ w' * (J y ^ w * a y j) ^ w')) b)
    (h' : ∀ j, SubmoduleMvPolynomialCondition Y B₂ w' (fun y => d' * (l ^ w' / l' ^ w * (J' y ^ w' * b y j) ^ w)) a) (hd : PowLePowRightOneLeTwoCondition B₁ d) (hd' : PowLePowRightOneLeTwoCondition B₂ d')
    (le : B₁ + B₂ ≤ B) (analyticAtInProof : l ≠ 0) (hValueNeZero_32 : l' ≠ 0) (hρ : ρ ^ w' = l' ^ w / l ^ w') (one : ∀ y ∈ Y, J y * J' y = 1) :
    KeepKeepData Y B (d * d') w' w (fun y => (ρ * J y ^ w) • a y) b := by
  refine ⟨fun j => mapsToIdMapsTo (K.addGtMul_4 (h j) hd') le fun y _ => ?_,
    fun j => mapsToIdMapsTo ((BaseChangeLmulCharpolyBaseChangeTheory.mvPolynomialLin _ _ _ Y _ 0 w' 1 _ a b one_pos (K.addGtMul_4 (h' j) hd)).2.2.2.2 fun y => ρ * J y ^ w)
      ((add_comm B₂ B₁).trans_le le) fun y u => ?_⟩
  · simp only [← hρ, Pi.smul_apply, smul_eq_mul]
    ring
  · have := left_ne_zero_of_mul_eq_one (one y u)
    simp only [mul_pow, hρ, eq_inv_of_mul_eq_one_right (one y u), ← pow_mul, mul_comm w w', inv_pow]
    field_simp
theorem monoLeRfl_2 {B B₁ B₂ : ℝ} {d d' : ℂ} (hd : PowLePowRightOneLeTwoCondition B₁ d) (hd' : PowLePowRightOneLeTwoCondition B₂ d') (le : B₁ + B₂ ≤ B) : PowLePowRightOneLeTwoCondition B (d * d') := ⟨hd.1.mul hd'.1, fun σ => by
  rw [map_mul, norm_mul]
  exact (mul_le_mul (hd.2 σ) (hd'.2 σ) (norm_nonneg _) (Real.exp_nonneg _)).trans ((Real.exp_add _ _).ge.trans (Real.exp_le_exp.2 le))⟩
theorem logBound_20 {Δ N ν k k' : ℕ} (c : ℕ) {B : ℝ} (b : 0 ≤ B) (inlInr_2 : 0 < N) (hValuePos_28 : 0 < ν) (mvPolynomialInProof : 0 < k) (hValuePos_43 : 0 < k') (q : k ≤ Δ) (q' : k' ≤ Δ) :
    (Δ + B + Real.log ((N ^ 2 * k' : ℕ) * ν) + 2) ^ c + (Δ + B + Real.log (((N ^ 2 * k') ^ 2 * k : ℕ) * ν) + 2) ^ c ≤
      (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have n1 := ackBound (c := c) b inlInr_2 hValuePos_28 (mul_pos (pow_pos inlInr_2 2) hValuePos_43) (Nat.mul_le_mul (Nat.pow_le_pow_right inlInr_2 (by norm_num))
    (q'.trans (Nat.le_self_pow three_ne_zero _)))
  have n2Impl := ackBound (c := c) (Δ := Δ) b inlInr_2 hValuePos_28 (mul_pos (pow_pos (mul_pos (pow_pos inlInr_2 2) hValuePos_43) 2) mvPolynomialInProof)
    ((Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ q') 2) q).trans_eq (by ring))
  linarith

theorem algebraicIndependentAlgebraic : LamCondition_17 := by
  intro _ jac mulMemOfReal n
  obtain ⟨c, H⟩ := mulMemOfReal n
  refine ⟨3 * c + 1, fun D D' r r' M M' w w' z z' Δ β β' lam mvPolynomialInProof_1020 B N ν l m m' k k' b inlInr_2 hValuePos_28 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have mvPolynomialInProof : ∀ D : Dt, 0 < (isKillingDistinct D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.detNeZero (R := ℚ) D.mem)))
  have finsuppAntidiagIffDegree : ∀ {D : Dt} {r M w} {z : _ → Fin r → ℂ} {β lam}, submoduleRatFunc D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      submoduleRatFunc D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos inlInr_2 2) (mvPolynomialInProof D')
  have le := logBound_20 c b inlInr_2 hValuePos_28 (mvPolynomialInProof D) (mvPolynomialInProof D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam mvPolynomialInProof_1020 B _ ν l l' m m' b L1 hValuePos_28 e e' (finsuppAntidiagIffDegree a) (finsuppAntidiagIffDegree a')
  obtain ⟨d', hslInProof, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β mvPolynomialInProof_1020 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (mvPolynomialInProof D)) hValuePos_28 e' e
    (finsuppAntidiagIffDegree a') (finsuppAntidiagIffDegree a)
  refine ⟨d * d', mul_ne_zero d0 hslInProof, monoLeRfl_2 hd hd' le, fun α i totalDegreeIffEval c1 c2 => ?_⟩
  obtain ⟨α', i', hAddEqCastLe, i1Impl, i2Impl⟩ := subsemiringDepEqMul i totalDegreeIffEval L1
  obtain ⟨J, t⟩ := existsSubringAevalIff jac i totalDegreeIffEval inlInr_2 a.1 a'.1
  obtain ⟨J', t'⟩ := existsSubringAevalIff jac i' hAddEqCastLe L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (mvPolynomialInProof_1020 ^ w / lam ^ w') e'.pos.2.2.2.1
  have c3Impl := submoduleSpanMonoGt c2 t'.on.1 t'.on.2
  simp only [aevalIffEqY i1Impl] at c3Impl
  obtain ⟨φ, f, g⟩ := t.differentiableAtGtTop.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    mulGtPow (J' := fun y => J' (aevalIff_2 α y)) (h _ J t c1) (fun j => gcongrMapsToIdGt (h' _ J' t' c3Impl j) le_rfl t.on.1 fun y _ => by rw [aevalIffEqY i2Impl])
      hd hd' le a.2.1 a'.2.1 hρ (valuationEqOne_15 t t' (aevalIffEqY i2Impl) e' a'.1)⟩

end PureShimura.AlgebraicCoordinates.H.ValuationMapSumLtTheory

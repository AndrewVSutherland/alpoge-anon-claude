import P.NumberFieldHouses.EffectiveCurveHeights.MapRingHomIrreducible
import P.NumberFieldHouses.EffectiveCurveHeights.Arithmetic3
import P.NumberFieldHouses.EffectiveCurveHeights.AntidiagonalHouse
import P.NumberFieldHouses.EffectiveCurveHeights.NatAdd
import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity

noncomputable section
namespace Arithmetic.IntegralPoints.ArithmeticIntegralPointsCondition
open NumberField Polynomial ArithmeticProofFramework
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)
open Arithmetic.modularFormCard (varLocalHeight)

section Ring
variable {R : Type} [CommRing R]

def derivativeInProof_11 (l : ℕ) (G : R[X][X]) : R[X][X] := (l : R[X][X]) * derivative G - D.valueNonnegUnfold_3 G

theorem mapRingHomIdentity_26 {S : Type} [CommRing S] (f : R →+* S) {G : R[X][X]} (hG : G.Monic) (H : R[X][X]) :
    (idealEqLog G H).map f = idealEqLog (G.map (mapRingHom f)) (H.map (mapRingHom f)) := by
  have h := D.normIdentity_4 (mapRingHom f) hG H
  rw [coe_mapRingHom] at h
  exact h

theorem mapRingHomInProof {S : Type} [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : DepTauCardDepData a N G) : DepTauCardDepData a N (G.map (mapRingHom f)) :=
  ⟨hG.monic.map _, by rw [hG.monic.natDegree_map, hG.deg], fun i => by
    rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)⟩

theorem mapRingHomIdentity_22 {S T : Type} [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T) (G : R[X][X]) :
    (G.map (mapRingHom f)).map (mapRingHom g) = G.map (mapRingHom (g.comp f)) := by
  rw [Polynomial.map_map, mapRingHom_comp]

theorem derivativeIdentity_16 {S : Type} [CommRing S] (f : R →+* S) (l : ℕ) (G : R[X][X]) :
    (derivativeInProof_11 l G).map (mapRingHom f) =
      (l : S[X][X]) * derivative (G.map (mapRingHom f)) - D.valueNonnegUnfold_3 (G.map (mapRingHom f)) := by
  rw [derivativeInProof_11, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, derivative_map, D.mapRingHomIdentity_19]

theorem derivativeLeM {a N : ℕ} {G : R[X][X]} (hG : DepTauCardDepData a N G) (i : ℕ) :
    ((derivative G).coeff i).natDegree ≤ a * (N - i) := by
  rw [coeff_derivative]
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [hc]
  exact (natDegree_mul_C_le _ _).trans ((hG.wt (i + 1)).trans (Nat.mul_le_mul_left a (by omega)))

theorem coeffLeMul_14 {a N : ℕ} {G : R[X][X]} (hG : DepTauCardDepData a N G) (i : ℕ) :
    ((D.valueNonnegUnfold_3 G).coeff i).natDegree ≤ a * (N - i) := by
  rw [D.coeffEqDerivative_3]
  exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hG.wt i))

theorem derivativeLeMul {a N : ℕ} {G : R[X][X]} (hG : DepTauCardDepData a N G) (l i : ℕ) :
    ((derivativeInProof_11 l G).coeff i).natDegree ≤ a * (N - i) := by
  rw [derivativeInProof_11, coeff_sub, ← map_natCast (C : R[X] →+* R[X][X]) l, coeff_C_mul]
  refine (natDegree_sub_le _ _).trans (max_le ?_ (coeffLeMul_14 hG i))
  rw [← map_natCast (C : R →+* R[X]) l]
  exact (natDegree_C_mul_le _ _).trans (derivativeLeM hG i)

theorem derivativeLeN {a N : ℕ} {G : R[X][X]} (hG : DepTauCardDepData a N G) (l : ℕ) :
    (derivativeInProof_11 l G).natDegree ≤ N := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [← map_natCast (C : R[X] →+* R[X][X]) l]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_derivative_le _).trans (by rw [hG.deg]; omega))
  · exact (D.NatDegreeCoeffCondition_4.valueNonnegUnfold_3 (A := N) (T := a * N) ⟨hG.deg.le, fun i => (hG.wt i).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩).1

theorem rangeEqEval_2 {K : Type} [Field K] (ψ : R →+* K) (P : R[X]) {n : ℕ} (hP : P.natDegree ≤ n) (m : ℕ)
    (x w : R) (hw : ψ w ≠ 0) :
    ψ (∑ j ∈ Finset.range (n + 1), P.coeff j * x ^ j * w ^ (m * (n - j))) =
      ψ w ^ (m * n) * (P.map ψ).eval (ψ x / ψ w ^ m) := by
  rw [eval_eq_sum_range' (n := n + 1) (lt_of_le_of_lt (natDegree_map_le.trans hP) (Nat.lt_succ_self n)),
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [coeff_map, map_mul, map_mul, map_pow, map_pow, div_pow, ← pow_mul]
  have hsplit : ψ w ^ (m * n) = ψ w ^ (m * (n - j)) * ψ w ^ (m * j) := by
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hj']
  rw [hsplit]
  have hwmImpl : ψ w ^ (m * j) ≠ 0 := pow_ne_zero _ hw
  field_simp

theorem mvPolynomialIdentity_173 {S σ : Type} [CommRing S] (φ : R →+* S) (g : σ → R) (P : MvPolynomial σ R) :
    φ (MvPolynomial.eval g P) = MvPolynomial.eval (φ ∘ g) (MvPolynomial.map φ P) := by
  rw [MvPolynomial.eval_map]
  show φ (MvPolynomial.eval₂ (RingHom.id R) g P) = _
  rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]

end Ring

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F]

theorem houseLeExp_3 {v : 𝓞 F} {b : ℝ} (h : varLocalHeight v ≤ b) : house (v : F) ≤ Real.exp b := by
  calc house (v : F) ≤ max 1 (house (v : F)) := le_max_right _ _
    _ = Real.exp (varLocalHeight v) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem logBound_21 {v : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (h : house (v : F) ≤ Real.exp b) : varLocalHeight v ≤ b := by
  unfold modularFormCard.varLocalHeight
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hb) h

theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := D.logBound_140 x y

theorem endInProof_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  unfold modularFormCard.varLocalHeight
  have h : ((1 : 𝓞 F) : F) = ((1 : ℤ) : F) := by simp
  rw [h, house_intCast]
  simp

theorem powLeMul (x : 𝓞 F) (k : ℕ) : varLocalHeight (x ^ k) ≤ k * varLocalHeight x := by
  induction k with
  | zero => rw [pow_zero, endInProof_5]; simp
  | succ k ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 (x ^ k) x]

theorem expInProof_105 {G : (𝓞 F)[X][X]} {Λ : ℝ} (h : Bd G Λ) : D.HouseFilterRangeCondition G (Real.exp Λ) :=
  fun e => houseLeExp_3 (h e.1 e.2)

theorem logBound_700 {G : (𝓞 F)[X][X]} {Λ : ℝ} (hΛ : 0 ≤ Λ) (h : D.HouseFilterRangeCondition G (Real.exp Λ)) : Bd G Λ :=
  fun i j => logBound_21 hΛ (h (i, j))

theorem filterRangeUnfold {P : (𝓞 F)[X][X]} {B : ℝ} (n : ℕ) (hP : D.HouseFilterRangeCondition P B) :
    D.HouseFilterRangeCondition ((n : (𝓞 F)[X][X]) * P) (n * B) := by
  rintro ⟨i, j⟩
  have hc : D.filterRange ((n : (𝓞 F)[X][X]) * P) (i, j) = (n : 𝓞 F) * D.filterRange P (i, j) := by
    unfold D.filterRange
    rw [← map_natCast (C : (𝓞 F)[X] →+* (𝓞 F)[X][X]) n, coeff_C_mul, ← map_natCast (C : 𝓞 F →+* (𝓞 F)[X]) n,
      coeff_C_mul]
  rw [hc]
  have h1 : (((n : 𝓞 F) * D.filterRange P (i, j) : 𝓞 F) : F) = ((n : ℤ) : F) * ((D.filterRange P (i, j) : 𝓞 F) : F) := by
    push_cast; rfl
  rw [h1]
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, show ((|(n : ℤ)| : ℤ) : ℝ) = (n : ℝ) by simp]
  exact mul_le_mul_of_nonneg_left (hP (i, j)) (Nat.cast_nonneg n)

theorem derivativeInProof_12 {a N l : ℕ} {G : (𝓞 F)[X][X]} {Λ : ℝ} (hG : DepTauCardDepData a N G) (hB : Bd G Λ)
    (hl : Real.log (l + 1) ≤ Λ) (ha : 1 ≤ a) (hN : 2 ≤ N) :
    Bd (derivativeInProof_11 l G) (2 * Λ + algebraMapIdentity a N 1) ∧ Bd (derivative G) (2 * Λ + algebraMapIdentity a N 1) ∧
      Bd G (2 * Λ + algebraMapIdentity a N 1) := by
  have hΛ : 0 ≤ Λ := (Real.log_nonneg (by have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l); linarith)).trans hl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : algebraMapIdentity a N 1 = 30 * a * N ^ 2 := by simp [algebraMapIdentity]
  have hMulIdentityEqSqrt : (N : ℝ) ≤ algebraMapIdentity a N 1 := by rw [hb]; nlinarith
  have hMulIdentity_534 : ((a * N : ℕ) : ℝ) ≤ algebraMapIdentity a N 1 := by push_cast; rw [hb]; nlinarith
  have hb0Impl : 0 ≤ algebraMapIdentity a N 1 := by rw [hb]; positivity
  have hbe : algebraMapIdentity a N 1 ≤ Real.exp (algebraMapIdentity a N 1) := by linarith [Real.add_one_le_exp (algebraMapIdentity a N 1)]
  have hE1 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ
  have hLENeZero : (l : ℝ) + 1 ≤ Real.exp Λ := by
    have := Real.exp_le_exp.2 hl
    rwa [Real.exp_log (by positivity)] at this
  have hexpImpl : Real.exp (2 * Λ + algebraMapIdentity a N 1) = Real.exp Λ * Real.exp Λ * Real.exp (algebraMapIdentity a N 1) := by
    rw [two_mul, Real.exp_add, Real.exp_add]
  have hValueNonneg_27 : 0 ≤ 2 * Λ + algebraMapIdentity a N 1 := by linarith
  have hC := expInProof_105 hB
  have prodMulDistribHprod : D.NatDegreeCoeffCondition_4 N (a * N) G :=
    ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))⟩
  have ofSymmApply := D.HouseFilterRangeCondition.derivPowerSeries prodMulDistribHprod hC
  have hdT := D.HouseFilterRangeCondition.valueNonnegUnfold_3 prodMulDistribHprod hC
  have hH := (filterRangeUnfold l ofSymmApply).intermediateFieldGt hdT
  have hEb : 1 ≤ Real.exp (algebraMapIdentity a N 1) := Real.one_le_exp hb0Impl
  have hE0 : 0 ≤ Real.exp Λ := (Real.exp_pos Λ).le
  refine ⟨logBound_700 hValueNonneg_27 (hH.mono ?_), logBound_700 hValueNonneg_27 (ofSymmApply.mono ?_), logBound_700 hValueNonneg_27 (hC.mono ?_)⟩
  · rw [hexpImpl]
    have h1 : (l : ℝ) * (N * Real.exp Λ) + ((a * N : ℕ) : ℝ) * Real.exp Λ ≤ ((l : ℝ) + 1) * algebraMapIdentity a N 1 * Real.exp Λ := by
      have hAlgebraMapNeZero : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      nlinarith [mul_le_mul_of_nonneg_left hMulIdentityEqSqrt hAlgebraMapNeZero]
    have h2 : ((l : ℝ) + 1) * algebraMapIdentity a N 1 * Real.exp Λ ≤ Real.exp Λ * Real.exp (algebraMapIdentity a N 1) * Real.exp Λ := by
      gcongr
    linarith
  · rw [hexpImpl]
    have : (N : ℝ) ≤ Real.exp Λ * Real.exp (algebraMapIdentity a N 1) := by nlinarith
    nlinarith
  · rw [hexpImpl]
    nlinarith

end PairFilterLogUpdateCommData

section Reduction
variable {F : Type} [Field F] [NumberField F]

theorem valueNeZero_161 {p : ℕ} [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (PrimeFieldClosure p)) (u : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ u) : D.isReducedIdeal (σ u) ≠ 0 := by
  intro h0
  apply hp
  obtain ⟨v, hvImpl⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {u}))
  have h1 : (((Ideal.absNorm (Ideal.span {u}) : ℕ)) : PrimeFieldClosure p) = 0 := by
    have := congrArg (D.isReducedIdeal.comp σ) hvImpl
    rw [map_mul, map_natCast] at this
    rw [← this]
    simp [h0]
  rw [Ideal.absNorm_span_singleton, CharP.cast_eq_zero_iff (PrimeFieldClosure p) p] at h1
  exact Int.natCast_dvd.2 h1

end Reduction

theorem expBound_8 {c e Λ L CardDetCondition : ℝ} (hc : 4 ≤ c) (he : 1 ≤ e) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L)
    (locInProof_63 : CardDetCondition = (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c))) :
    50 * e * (c + 1) ^ 2 * (1 + CardDetCondition) + (30 * c * e) ^ 10 * (1 + Λ) + e * L + e * L + e * Λ +
      e * (CardDetCondition + c * L + (c + 1)) ≤ (30 * c * e) ^ 12 * (1 + Λ) + 30 * c * e * L := by
  have hb1 : 30 * c ≤ 30 * c * e := by nlinarith
  have getDInProof_2 : e ≤ 30 * c * e := by nlinarith
  have hc1 : c + 1 ≤ 30 * c * e := by nlinarith
  have hMulIdentity_258 : 120 ≤ 30 * c * e := by nlinarith
  have hMulNonnegIdentity_21 : 0 ≤ CardDetCondition := by rw [locInProof_63]; exact mul_nonneg (by positivity) (by linarith)
  have hEvalEqBy : e * L + e * L + e * (c * L) ≤ 30 * c * e * L := by
    have : 0 ≤ e * L := mul_nonneg (by linarith) hL
    nlinarith
  set b := 30 * c * e with hb
  set T := 1 + Λ with hT
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hb0Impl : 0 < b := by linarith
  have h4 : (30 * c) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by linarith) hb1 4
  have hinImpl : 1 + (2 * Λ + 30 * c) ≤ 3 * b * T := by nlinarith
  have hPowEqBy_532 : CardDetCondition ≤ 3 * b ^ 5 * T := by
    rw [locInProof_63]
    calc (30 * c) ^ 4 * (1 + (2 * Λ + 30 * c)) ≤ b ^ 4 * (3 * b * T) :=
          mul_le_mul h4 hinImpl (by linarith) (by positivity)
      _ = 3 * b ^ 5 * T := by ring
  have hBernoulliEqBernoulli'EqZeroOfOdd : 1 ≤ b ^ 5 := one_le_pow₀ (by linarith)
  have hPowEqBy_389 : b ≤ b ^ 5 * T := by
    have : b ≤ b ^ 5 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 5 by norm_num)
    nlinarith
  have hPBound_5 : 0 < b ^ 8 := pow_pos hb0Impl 8
  have hMulDivisibility : 0 < b ^ 6 := pow_pos hb0Impl 6
  have powBoundInProof_23 : b ^ 8 * 200 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 8 * b ^ 2 := by ring
    rw [this]
    have hb2 : 200 ≤ b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hb2 hPBound_5.le
  have mulVecAddMulVecSmul : b ^ 6 * 4 ≤ b ^ 10 := by
    have : b ^ 10 = b ^ 6 * b ^ 4 := by ring
    rw [this]
    have h2 : (2 : ℝ) ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ b by linarith) 4
    have : (4 : ℝ) ≤ b ^ 4 := by norm_num at h2; linarith
    exact mul_le_mul_of_nonneg_left this hMulDivisibility.le
  have p1 : b ≤ b ^ 10 := by simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ b) (show 1 ≤ 10 by norm_num)
  have t1 : 50 * e * (c + 1) ^ 2 * (1 + CardDetCondition) ≤ b ^ 10 * T := by
    have h1 : 1 + CardDetCondition ≤ 4 * b ^ 5 * T := by nlinarith
    have h2 : e * (c + 1) ^ 2 ≤ b ^ 3 := by
      have : (c + 1) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hc1 2
      calc e * (c + 1) ^ 2 ≤ b * b ^ 2 := mul_le_mul getDInProof_2 this (by positivity) hb0Impl.le
        _ = b ^ 3 := by ring
    calc 50 * e * (c + 1) ^ 2 * (1 + CardDetCondition) = 50 * (e * (c + 1) ^ 2) * (1 + CardDetCondition) := by ring
      _ ≤ 50 * b ^ 3 * (4 * b ^ 5 * T) := by
          apply mul_le_mul (by linarith) h1 (by linarith) (by positivity)
      _ = (b ^ 8 * 200) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right powBoundInProof_23 (by linarith)
  have t3Impl : e * Λ ≤ b ^ 10 * T := by nlinarith
  have univPiFinset : e * (CardDetCondition + (c + 1)) ≤ b ^ 10 * T := by
    have h1 : CardDetCondition + (c + 1) ≤ 4 * b ^ 5 * T := by nlinarith
    calc e * (CardDetCondition + (c + 1)) ≤ b * (4 * b ^ 5 * T) := mul_le_mul getDInProof_2 h1 (by linarith) hb0Impl.le
      _ = (b ^ 6 * 4) * T := by ring
      _ ≤ b ^ 10 * T := mul_le_mul_of_nonneg_right mulVecAddMulVecSmul (by linarith)
  have fin : 4 * (b ^ 10 * T) ≤ b ^ 12 * T := by
    have : b ^ 12 = b ^ 10 * b ^ 2 := by ring
    rw [this]
    have h0 : 0 ≤ b ^ 10 * T := by positivity
    have hb2 : 4 ≤ b ^ 2 := by nlinarith
    calc 4 * (b ^ 10 * T) ≤ b ^ 2 * (b ^ 10 * T) := mul_le_mul_of_nonneg_right hb2 h0
      _ = b ^ 10 * b ^ 2 * T := by ring
  have split : e * (CardDetCondition + c * L + (c + 1)) = e * (CardDetCondition + (c + 1)) + e * (c * L) := by ring
  rw [split]
  linarith

end Arithmetic.IntegralPoints.ArithmeticIntegralPointsCondition

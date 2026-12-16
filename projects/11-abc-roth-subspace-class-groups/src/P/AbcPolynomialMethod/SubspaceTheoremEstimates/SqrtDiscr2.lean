import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.FinrankPosMax
import P.AbcPolynomialMethod.SubspaceTheoremEstimates.SqrtDiscr
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Arithmetic


private theorem expBound_15 {a b : ℝ} (h : b ≤ a) : Real.exp a + Real.exp b ≤ Real.exp (a +
    1) := by
  have h1 : Real.exp b ≤ Real.exp a := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos a]

private theorem expBound_77 {a b : ℝ} (h : b ≤ a - 1) :
    Real.exp (a - 1) ≤ Real.exp a - Real.exp b := by
  have h1 : Real.exp b ≤ Real.exp (a - 1) := Real.exp_le_exp.mpr h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h3 : Real.exp a = Real.exp (a - 1) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  nlinarith [Real.exp_pos (a - 1)]

section primeAlgebraicNumbers
variable {F : Type} [Field F] [NumberField F]

private theorem logBound_74 {x : 𝓞 F} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp R) : modularFormCard.varLocalHeight x ≤ R := by
  have hh : house (x : F) ≤ Real.exp R := by
    show ‖canonicalEmbedding F (x : F)‖ ≤ Real.exp R
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact h _
  show Real.log (max 1 (house (x : F))) ≤ R
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hR) hh

omit [NumberField F] in
private theorem mulIdentity_223 (v : InfinitePlace F) (a b : 𝓞 F) :
    v ((a * b : 𝓞 F) : F) = v (a : F) * v (b : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]

omit [NumberField F] in
private theorem subLeAdd_7 (v : InfinitePlace F) (a b : F) : v a - v b ≤ v (a + b) := by
  have h : v (a + b + -b) ≤ v (a + b) + v (-b) := v.1.add_le _ _
  have hn : v (-b) = v b := v.1.map_neg b
  rw [add_neg_cancel_right, hn] at h
  linarith

private theorem houseLeMaxHouse {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q)
    (i j : Fin N) : house ((B f i j : 𝓞 F) : F) ≤ maxHouse B :=
  le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) f
    (le_ciSup_of_le (Finite.bddAbove_range _) i
      (le_ciSup (f := fun j => house ((B f i j : 𝓞 F) : F)) (Finite.bddAbove_range _) j)))

omit [NumberField F] in
private theorem detLeFactorial_2 {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞 F)) {H :
    ℝ}
    (hM : ∀ i j, w (M i j : F) ≤ H) : w (M.det : F) ≤ (N.factorial : ℝ) * H ^ N := by
  have h := Matrix.det_le (abv := w.1) (A := (algebraMap (𝓞 F) F).mapMatrix M) (x := H)
    (fun i j => hM i j)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

omit [NumberField F] in
private theorem adjugateLeFactorial {N : ℕ} (w : InfinitePlace F) (M : Matrix (Fin N) (Fin N) (𝓞
    F)) {H : ℝ}
    (hH : 1 ≤ H) (hM : ∀ i j, w (M i j : F) ≤ H) (i j : Fin N) :
    w (M.adjugate i j : F) ≤ (N.factorial : ℝ) * H ^ N := by
  rw [Matrix.adjugate_apply]
  refine detLeFactorial_2 w _ (fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using hH
    · simpa using (zero_le_one.trans hH)
  · exact hM k l

omit [NumberField F] in
private theorem expBound_82 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin
    q) (i : Fin N)
    (v : InfinitePlace F) (x : Fin N → 𝓞 F) {H R : ℝ} (hH : 0 ≤ H) (hB : ∀ j, v (B f i j : F) ≤ H)
    (hx : ∀ j, v (x j : F) ≤ Real.exp R) :
    v (arithmeticRoth_3 B f i fun j => (x j : F)) ≤ N * H * Real.exp R := by
  unfold arithmeticRoth_3
  calc v (∑ j : Fin N, ((B f i j : 𝓞 F) : F) * (x j : F))
      ≤ ∑ j : Fin N, v (((B f i j : 𝓞 F) : F) * (x j : F)) := v.1.sum_le _ _
    _ ≤ ∑ _j : Fin N, H * Real.exp R := Finset.sum_le_sum fun j _ => by
        rw [map_mul]
        exact mul_le_mul (hB j) (hx j) (apply_nonneg _ _) hH
    _ = N * H * Real.exp R := by simp [mul_assoc]

private theorem expBound_80 {d N : ℕ} (hd : Module.finrank ℚ F = d) (w : InfinitePlace F)
    (M : Matrix (Fin N) (Fin N) (𝓞 F)) (hM : M.det ≠ 0) {H : ℝ} (hH : 1 ≤ H)
    (infinitePlaceInProof_45 : ∀ (v : InfinitePlace F) i j, v (M i j : F) ≤ H) (x : Fin N → 𝓞 F) {R : ℝ}
    (hx : ∀ i, w ((∑ k, M i k * x k : 𝓞 F) : F) ≤ Real.exp R) (j : Fin N) :
    w (x j : F) ≤
      Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log ((N.factorial : ℝ) * H ^ N)) := by
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * H ^ N := ⟨_, rfl⟩
  rw [← hPdef]
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hN : 0 < N := Fin.pos j
  have realInProof_33 : (0 : ℝ) < N := by exact_mod_cast hN
  have hP1 : 1 ≤ P := hPdef ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ hH)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hdetImpl : ∀ v : InfinitePlace F, v (M.det : F) ≤ Real.exp (Real.log P) := fun v => by
    rw [Real.exp_log hP0, hPdef]
    exact detLeFactorial_2 v M (infinitePlaceInProof_45 v)
  have hlh : modularFormCard.varLocalHeight M.det ≤ Real.log P := logBound_74 (Real.log_nonneg hP1) hdetImpl
  have hlowImpl := (finrankPosMax d F hd M.det).2 hM w
  have hdet0 : 0 < w (M.det : F) := by
    rw [InfinitePlace.pos_iff]
    exact_mod_cast hM
  have hExpEqBy_32 : Real.exp (-((d : ℝ) * Real.log P)) ≤ w (M.det : F) := by
    rw [← Real.exp_log hdet0, Real.exp_le_exp]
    have h1 : ((d : ℝ) - 1) * modularFormCard.varLocalHeight M.det ≤ ((d : ℝ) - 1) * Real.log P :=
      mul_le_mul_of_nonneg_left hlh (by linarith)
    nlinarith [Real.log_nonneg hP1]
  have hidImpl : M.det * x j = ∑ i, M.adjugate j i * ∑ k, M i k * x k := by
    have h : M.adjugate.mulVec (M.mulVec x) = M.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2 := congrFun h j
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have hupImpl : w (M.det : F) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) := by
    rw [← mulIdentity_223, hidImpl]
    calc w ((∑ i, M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)
        = w (∑ i, ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F)) := by
          simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]
      _ ≤ ∑ i, w ((M.adjugate j i * ∑ k, M i k * x k : 𝓞 F) : F) := w.1.sum_le _ _
      _ ≤ ∑ _i : Fin N, P * Real.exp R := Finset.sum_le_sum fun i _ => by
          rw [mulIdentity_223, hPdef]
          exact mul_le_mul (adjugateLeFactorial w M hH (infinitePlaceInProof_45 w) j i) (hx i) (apply_nonneg _ _)
            (by rw [← hPdef]; exact hP0.le)
      _ = (N : ℝ) * (P * Real.exp R) := by simp
  have h1 : Real.exp (-((d : ℝ) * Real.log P)) * w (x j : F) ≤ (N : ℝ) * (P * Real.exp R) :=
    (mul_le_mul_of_nonneg_right hExpEqBy_32 (apply_nonneg _ _)).trans hupImpl
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
  calc w (x j : F) ≤ Real.exp ((d : ℝ) * Real.log P) * ((N : ℝ) * (P * Real.exp R)) := h1
    _ = Real.exp (R + Real.log N + ((d : ℝ) + 1) * Real.log P) := by
      rw [show ((d : ℝ) + 1) * Real.log P = (d : ℝ) * Real.log P + Real.log P by ring]
      rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hP0, Real.exp_log realInProof_33]
      ring

omit [NumberField F] in
private theorem powIdentity_173 (v : InfinitePlace F) (S θ : 𝓞 F) (k : ℕ) :
    v ((S ^ k * θ : 𝓞 F) : F) = v (S : F) ^ k * v (θ : F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow]

omit [NumberField F] in
private theorem sumIdentity_188 {d : ℕ} (s : Fin d → 𝓞 F) : ((∑ ρ, s ρ : 𝓞 F) : F) = ∑ ρ, (s ρ :
    F) := by
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum]

end primeAlgebraicNumbers

set_option maxHeartbeats 1000000 in
theorem finrankPosHNpos (hC : NumberFieldFinrankCondition_139) : NumberFieldFinrankCondition_125 kappa25 := by
  intro N q d t u hN F _ _ hd B hB infinitePlaceInProof_42 y _hy c J hc1 hc2Impl hL hJImpl
  classical
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have realInProof_33 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have expInProof_149 : 1 ≤ maxHouse B := le_max_left _ _
  have hH0 : 0 < maxHouse B := lt_of_lt_of_le one_pos expInProof_149
  have hdisc : 1 ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hLogEqLogNonneg_3 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hdisc
  have logInProof_157 : 0 ≤ Real.log (maxHouse B) := Real.log_nonneg expInProof_149
  have permInProof_12 : logDiscr_3 B = 1 + Real.log |(discr F : ℝ)| + Real.log (maxHouse B) := rfl
  have hh1Impl : 1 ≤ logDiscr_3 B := by linarith
  have toNatInProof_17 : logDiscr_4 F d = 16 * ((d : ℝ) + 1) ^ 2 * (1 + Real.log |(discr F : ℝ)|) := by
    simp [logDiscr_4, kappa3]
  have sumInProof : logDiscr_4 F d ≤ 16 * ((d : ℝ) + 1) ^ 2 * logDiscr_3 B := by
    rw [toNatInProof_17]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hLogDiscrIdentity_3 : 0 ≤ logDiscr_4 F d := by rw [toNatInProof_17]; positivity
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = (N.factorial : ℝ) * maxHouse B ^ N := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := hPdef ▸ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)) (one_le_pow₀ expInProof_149)
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  have hLogDiscrEqLeMulOfOneLeRight_2 : (N : ℝ) ≤ N * logDiscr_3 B := le_mul_of_one_le_right hNpos.le hh1Impl
  have hLogDiscrEqLeMulOfOneLeRight : (d : ℝ) ≤ d * logDiscr_3 B := le_mul_of_one_le_right (by linarith) hh1Impl
  have filterIdentity : Real.log N ≤ N * logDiscr_3 B := by
    have := Real.log_le_sub_one_of_pos hNpos
    linarith
  have powerSeriesCoeff_14 : Real.log (maxHouse B) ≤ logDiscr_3 B := by linarith
  have pd : Real.log d ≤ d * logDiscr_3 B := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    linarith
  have hLogLeS : Real.log P ≤ ((N : ℝ) ^ 2 + N) * logDiscr_3 B := by
    have hPle : P ≤ ((N : ℝ) * maxHouse B) ^ N := by
      rw [hPdef, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (pow_nonneg
          hH0.le N)
    have h1 : Real.log P ≤ N * (Real.log N + Real.log (maxHouse B)) := by
      calc Real.log P ≤ Real.log (((N : ℝ) * maxHouse B) ^ N) := Real.log_le_log hP0 hPle
        _ = N * (Real.log N + Real.log (maxHouse B)) := by
          rw [Real.log_pow, Real.log_mul hNpos.ne' hH0.ne']
    have h2 : Real.log N + Real.log (maxHouse B) ≤ N * logDiscr_3 B + logDiscr_3 B := by linarith
    calc Real.log P ≤ N * (Real.log N + Real.log (maxHouse B)) := h1
      _ ≤ N * (N * logDiscr_3 B + logDiscr_3 B) := mul_le_mul_of_nonneg_left h2 hNpos.le
      _ = ((N : ℝ) ^ 2 + N) * logDiscr_3 B := by ring
  have hLogEqLogNonneg_15 : 0 ≤ Real.log P := Real.log_nonneg hP1
  have hLogEqLogNonneg_10 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hLogEqLogNonneg_19 : 0 ≤ Real.log d := Real.log_nonneg hdR
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : ℝ, Y = Real.log N + ((d : ℝ) + 1) * Real.log P := ⟨_, rfl⟩
  have hY0Impl : 0 ≤ Y := by rw [hAlgebraMapEqAeval]; positivity
  have pYImpl : Y ≤ (N + ((d : ℝ) + 1) * ((N : ℝ) ^ 2 + N)) * logDiscr_3 B := by
    have := mul_le_mul_of_nonneg_left hLogLeS (by positivity : (0 : ℝ) ≤ (d : ℝ) + 1)
    rw [hAlgebraMapEqAeval]
    linarith
  obtain ⟨Z, spaceInProof_38⟩ : ∃ Z : ℝ, Z = (kappa24 N d : ℝ) * logDiscr_3 B := ⟨_, rfl⟩
  have hsum : logDiscr_4 F d + Y + Real.log N + Real.log (maxHouse B) + Real.log d + 2 ≤ Z := by
    have hW : (kappa24 N d : ℝ) = 16 * ((d : ℝ) + 1) ^ 2 + ((d : ℝ) + 1) * N ^ 2 + ((d : ℝ) +
        1) * N +
        2 * N + d + 3 := by simp [kappa24]
    rw [spaceInProof_38, hW]
    linarith
  have hZ2 : 2 ≤ Z := by linarith
  set e : ℝ := (kappa13 N q d t : ℝ) with he
  have he1 : 1 ≤ e := by
    have : 1 ≤ kappa13 N q d t := by
      unfold kappa13
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero _))
    rw [he]
    exact_mod_cast this
  have iooCarrier_6 : 8 * ((N : ℝ) + 1) * (e + 1) * Z ≤ J := by
    have hc : (kappa25 N q d t u : ℝ) = 8 * ((N : ℝ) + 1) * (e + 1) * (kappa24 N d : ℝ) := by
      simp [kappa25, he]
    rw [hc] at hJImpl
    rw [spaceInProof_38]
    linarith
  have hMulEqMulNonneg_28 : 0 ≤ (N : ℝ) * e * Z := mul_nonneg (mul_nonneg hNpos.le (by linarith)) (by linarith)
  have hMulEqMulNonneg_6 : 0 ≤ e * Z := mul_nonneg (by linarith) (by linarith)
  have hNZ : 0 ≤ (N : ℝ) * Z := mul_nonneg hNpos.le (by linarith)
  have hMulIdentity_76 : 8 * (N : ℝ) * Z ≤ J := by linarith
  have hMulIdentity_99 : 2 * e * Z ≤ J := by linarith
  have hCoeEqAlgebraMap : Z ≤ J := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have hδ : Z ≤ 1 / (2 * e) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  have hValueNonneg : 0 ≤ 1 / (2 * e) := div_nonneg zero_le_one (by linarith)
  have hMulEqBy_40 : Y ≤ 1 / (8 * (N : ℝ)) * J := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show Y ≤ Z by linarith) (by linarith : (0 : ℝ) ≤ 8 * N)
    linarith

  set l : ℝ := (kappa9 N q t : ℝ) with hl
  set s : ℝ := (kappa8 N q : ℝ) with hs
  set A : ℝ := (kappa11 N q d t : ℝ) with hA
  have hMvPolynomialIdentity_6 : A = 2 * d * N ^ 2 * (l + s) + 1 := by simp [hA, hl, hs, kappa11]
  have hAlgebraMapNeZero : 0 ≤ l := Nat.cast_nonneg _
  have hByIdentity_90 : 4 ≤ s := by
    have : (4 : ℝ) ≤ (kappa8 N q : ℝ) := by
      unfold kappa8; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (kappa6 N q), Nat.cast_nonneg (α := ℝ) (kappa7 N q)]
    linarith
  have hg : ∀ w, arithmeticRoth_37 q t (c w) = l * ∑ i, c w i + N * s := fun w => rfl
  have hSLeMul : ∀ w, ∑ i, c w i ≤ N := fun w => by
    calc ∑ i, c w i ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hc1 w i
      _ = N := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hSge : ∀ w, -(2 * (d : ℝ) * N * N) ≤ ∑ i, c w i := fun w => by
    calc -(2 * (d : ℝ) * N * N) = ∑ _i : Fin N, -(2 * (d : ℝ) * N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i, c w i := Finset.sum_le_sum fun i _ => hc2Impl w i
  have fN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hPowEqLeMulOfOneLeLeft_5 : (N : ℝ) ^ 2 ≤ d * (N : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hdR
  have hN2 : (N : ℝ) ≤ 2 * d * N ^ 2 := by linarith
  have hPowIdentity_170 : 0 ≤ (d : ℝ) * N ^ 2 := by positivity
  have hPowEqMulLeMulOfNonnegRight_5 : (N : ℝ) * (l + s) ≤ 2 * d * N ^ 2 * (l + s) := mul_le_mul_of_nonneg_right hN2 (by
      linarith)
  have hGLeLamIdentity : l * N ≤ l * (2 * d * N ^ 2) := mul_le_mul_of_nonneg_left hN2 hAlgebraMapNeZero
  have hPowEqBy_119 : 4 * ((d : ℝ) * N ^ 2) ≤ (d : ℝ) * N ^ 2 * s := by
    have := mul_le_mul_of_nonneg_left hByIdentity_90 hPowIdentity_170
    linarith
  have hPowEqMulNonneg_6 : 0 ≤ (d : ℝ) * N ^ 2 * l := mul_nonneg hPowIdentity_170 hAlgebraMapNeZero
  have hPowEqMulLeMulOfNonnegLeft_4 : (d : ℝ) * N ≤ d * N ^ 2 := mul_le_mul_of_nonneg_left fN (by linarith)
  have hNsImpl : 0 ≤ (N : ℝ) * s := mul_nonneg hNpos.le (by linarith)
  have hA1 : 1 ≤ A := by rw [hMvPolynomialIdentity_6]; linarith
  have submonoidInProof : ∀ w, 1 ≤ A - arithmeticRoth_37 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hSLeMul w) hAlgebraMapNeZero
    rw [hg, hMvPolynomialIdentity_6]
    linarith
  have G2 : ∀ w, 1 ≤ A + arithmeticRoth_37 q t (c w) := fun w => by
    have := mul_le_mul_of_nonneg_left (hSge w) hAlgebraMapNeZero
    rw [hg, hMvPolynomialIdentity_6]
    linarith
  have MvPolynomialIdealCondition : ∀ w v, arithmeticRoth_37 q t (c w) - arithmeticRoth_37 q t (c v) ≤ 2 * A - 1 := fun w v => by
    have h1 := mul_le_mul_of_nonneg_left (hSLeMul w) hAlgebraMapNeZero
    have h2 := mul_le_mul_of_nonneg_left (hSge v) hAlgebraMapNeZero
    rw [hg, hg, hMvPolynomialIdentity_6]
    linarith
  have subgroupInProof_6 : ∀ w i, 2 ≤ 2 * A + c w i := fun w i => by
    have := hc2Impl w i
    rw [hMvPolynomialIdentity_6]
    linarith
  have hMulIdentity_102 : ∀ w, J ≤ (A - arithmeticRoth_37 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (submonoidInProof w)) hJ0Impl
    linarith
  have hAddIdentity_81 : ∀ w, J ≤ (A + arithmeticRoth_37 q t (c w)) * J := fun w => by
    have := mul_nonneg (sub_nonneg.mpr (G2 w)) hJ0Impl
    linarith
  have hMulIdentity_115 : ∀ w v, (arithmeticRoth_37 q t (c w) - arithmeticRoth_37 q t (c v)) * J ≤ (2 * A - 1) * J :=
    fun w v => mul_le_mul_of_nonneg_right (MvPolynomialIdealCondition w v) hJ0Impl
  have hAddEqMulLeMulOfNonnegRight_2 : ∀ w i, 2 * J ≤ (2 * A + c w i) * J := fun w i => mul_le_mul_of_nonneg_right (subgroupInProof_6 w
      i) hJ0Impl
  have dependsOnInProof_17 : J ≤ A * J := le_mul_of_one_le_left hJ0Impl hA1

  have hcard : Fintype.card (InfinitePlace F) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin, ← hd, ← InfinitePlace.sum_mult_eq, ← Finset.card_univ,
        Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  obtain ⟨num⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨θ, hIcoMembership⟩ := hC d F hd (fun w => Real.exp ((A - arithmeticRoth_37 q t (c w)) * J))
    (fun w => (Real.exp_pos _).le)
  have hθ : ∀ v : InfinitePlace F, |v (θ : F) - Real.exp ((A - arithmeticRoth_37 q t (c v)) * J)| ≤
      Real.exp (logDiscr_4 F d) := fun v => hIcoMembership v
  have hInfinitePlace : ∀ ρ : Fin d, ∃ x : 𝓞 F, ∀ w : InfinitePlace F,
      |w (x : F) - (if num w = ρ then Real.exp (2 * A * J) else 0)| ≤ Real.exp (logDiscr_4 F d) :=
    fun ρ => hC d F hd _ (fun w => by split_ifs <;> positivity)
  choose hCenEqLinearMap hInfinitePlace using hInfinitePlace
  obtain ⟨ε, univErase_21⟩ : ∃ ε : Fin d → 𝓞 F, ε = fun ρ => if ρ ∈ Set.range num then hCenEqLinearMap ρ else 0 :=
    ⟨_, rfl⟩
  have hIfNegIdentity : ∀ ρ, ρ ∉ Set.range num → ε ρ = 0 := fun ρ h => by rw [univErase_21]; simp only [if_neg h]
  have hSubMemPow : ∀ v : InfinitePlace F, |v (ε (num v) : F) - Real.exp (2 * A * J)| ≤ Real.exp (logDiscr_4 F
      d) := fun v => by
    have h := hInfinitePlace (num v) v
    rw [if_pos rfl] at h
    rw [univErase_21]
    simp only [if_pos (Set.mem_range_self v)]
    exact h
  have hε0 : ∀ ρ (v : InfinitePlace F), num v ≠ ρ → v (ε ρ : F) ≤ Real.exp (logDiscr_4 F
      d) := fun ρ v h => by
    rw [univErase_21]
    by_cases hρ : ρ ∈ Set.range num
    · simp only [if_pos hρ]
      have h2 := hInfinitePlace ρ v
      rw [if_neg h, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at h2
      exact h2
    · simp only [if_neg hρ, RingOfIntegers.coe_eq_algebraMap, map_zero]
      exact (Real.exp_pos _).le
  have hLogDiscrIdentity_4 : logDiscr_4 F d + Real.log d + 2 ≤ 2 * A * J := by linarith
  have hNumIdentity_2 : ∀ v : InfinitePlace F, v (ε (num v) : F) ≤ Real.exp (2 * A * J + 1) := fun v => by
    have h := (abs_sub_le_iff.mp (hSubMemPow v)).1
    exact (by linarith : v (ε (num v) : F) ≤ Real.exp (2 * A * J) + Real.exp (logDiscr_4 F d)).trans
      (expBound_15 (by linarith))
  have hExpIdentity_39 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 1) ≤ v (ε (num v) : F) := fun v => by
    have h := (abs_sub_le_iff.mp (hSubMemPow v)).2
    exact (expBound_77 (b := logDiscr_4 F d) (by linarith)).trans (by linarith)
  have hExpIdentity_46 : ∀ ρ (v : InfinitePlace F), v (ε ρ : F) ≤ Real.exp (2 * A * J + 1) := fun ρ v => by
    by_cases h : num v = ρ
    · rw [← h]; exact hNumIdentity_2 v
    · exact (hε0 ρ v h).trans (Real.exp_le_exp.mpr (by linarith))
  have hExpIdentity_49 : ∀ v : InfinitePlace F, v (θ : F) ≤ Real.exp ((A - arithmeticRoth_37 q t (c v)) * J +
      1) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).1
    exact (by
        linarith : v (θ : F) ≤ Real.exp ((A - arithmeticRoth_37 q t (c v)) * J) + Real.exp (logDiscr_4 F d)).trans
      (expBound_15 (by linarith [hMulIdentity_102 v]))
  have hExpIdentity_48 : ∀ v : InfinitePlace F, Real.exp ((A - arithmeticRoth_37 q t (c v)) * J - 1) ≤ v (θ :
      F) := fun v => by
    have h := (abs_sub_le_iff.mp (hθ v)).2
    exact (expBound_77 (b := logDiscr_4 F d) (by linarith [hMulIdentity_102 v])).trans (by linarith)
  have hCoeffBound : ∀ (v : InfinitePlace F) f i j, v (B f i j : F) ≤ maxHouse B :=
    fun v f i j => (houseBound_2 _ v).trans (houseLeMaxHouse B f i j)
  have mulLeAdd : ∀ f i b, ((∑ k, B f i k * y b k : 𝓞 F) : F) = arithmeticRoth_3 B f i (fun j => ((y b j : 𝓞 F)
      : F)) := by
    intro f i b
    simp only [arithmeticRoth_3, RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul]
  have hyv : ∀ (v : InfinitePlace F) b j, v (y b j : F) ≤ Real.exp (J + Y) := fun v b j => by
    have h := expBound_80 hd v (B (infinitePlaceInProof_42 v)) (hB (infinitePlaceInProof_42 v)) expInProof_149 (fun v' => hCoeffBound v' (infinitePlaceInProof_42 v)) (y b)
      (R := J) (fun i => by
        rw [mulLeAdd]
        have := mul_le_mul_of_nonneg_right (hc1 v i) hJ0Impl
        exact (hL v i b).trans (Real.exp_le_exp.mpr (by linarith))) j
    rw [← hPdef] at h
    exact h.trans (Real.exp_le_exp.mpr (by rw [hAlgebraMapEqAeval]; linarith))
  have hExpIdentity_47 : ∀ v : InfinitePlace F, v ((∑ ρ, ε ρ : 𝓞 F) : F) ≤ Real.exp (2 * A * J + 1 +
      Real.log d) := fun v => by
    rw [sumIdentity_188]
    calc v (∑ ρ, (ε ρ : F)) ≤ ∑ ρ, v (ε ρ : F) := v.1.sum_le _ _
      _ ≤ ∑ eqZeroOrEqSucc_2 : Fin d, Real.exp (2 * A * J + 1) := Finset.sum_le_sum fun ρ _ => hExpIdentity_46 ρ v
      _ = Real.exp (2 * A * J + 1 + Real.log d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.exp_add (2 *
            A * J + 1),
          Real.exp_log (by linarith)]
        ring
  have hExpIdentity_34 : ∀ v : InfinitePlace F, Real.exp (2 * A * J - 2) ≤ v ((∑ ρ, ε ρ : 𝓞 F) :
      F) := fun v => by
    rw [sumIdentity_188, ← Finset.add_sum_erase _ _ (Finset.mem_univ (num v))]
    have hrestImpl : v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F)) ≤ Real.exp (logDiscr_4 F d + Real.log
        d) := by
      calc v (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
          ≤ ∑ ρ ∈ Finset.univ.erase (num v), v (ε ρ : F) := v.1.sum_le _ _
        _ ≤ ∑ eqZeroOrEqSucc_2 ∈ Finset.univ.erase (num v), Real.exp (logDiscr_4 F d) :=
            Finset.sum_le_sum fun ρ hρ => hε0 ρ v (Finset.ne_of_mem_erase hρ).symm
        _ ≤ d * Real.exp (logDiscr_4 F d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin d))) (a := num v)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
        _ = Real.exp (logDiscr_4 F d + Real.log d) := by
            rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    have h3 := subLeAdd_7 v (ε (num v) : F) (∑ ρ ∈ Finset.univ.erase (num v), (ε ρ : F))
    have h4 := expBound_77 (a := 2 * A * J - 1) (b := logDiscr_4 F d + Real.log d) (by
        linarith)
    rw [show 2 * A * J - 1 - 1 = 2 * A * J - 2 by ring] at h4
    linarith [hExpIdentity_39 v]

  have incInProof_2 : ∀ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F) =
      v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ kappa13 N q d t * v (θ : F) := fun v => powIdentity_173 v _ _ _
  have hSumIdentity_10 : ∀ v : InfinitePlace F, 0 < v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) :
      F) := fun v => by
    rw [incInProof_2]
    exact mul_pos (pow_pos ((Real.exp_pos _).trans_le (hExpIdentity_34 v)) _)
      ((Real.exp_pos _).trans_le (hExpIdentity_48 v))
  refine ⟨num, ε, θ, ⟨num.injective, hIfNegIdentity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    intro b i
    refine logBound_74 (mul_nonneg (by positivity) hJ0Impl) fun v => (hyv v b i).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    intro ρ
    refine logBound_74 (mul_nonneg (by linarith) hJ0Impl) fun v => (hExpIdentity_46 ρ v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith)
  ·
    refine logBound_74 (mul_nonneg (by linarith) hJ0Impl) fun v => (hExpIdentity_49 v).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [hAddIdentity_81 v])
  ·
    intro w i b
    refine logBound_74 (mul_nonneg (by linarith [subgroupInProof_6 w i]) hJ0Impl) fun v => ?_
    rw [mulIdentity_223, mulLeAdd]
    by_cases hvImpl : v = w
    · subst hvImpl
      calc v (ε (num v) : F) * v (arithmeticRoth_3 B (infinitePlaceInProof_42 v) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (2 * A * J + 1) * Real.exp (c v i * J) :=
            mul_le_mul (hNumIdentity_2 v) (hL v i b) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hNeInProof : num v ≠ num w := fun h => hvImpl (num.injective h)
      calc v (ε (num w) : F) * v (arithmeticRoth_3 B (infinitePlaceInProof_42 w) i fun j => ((y b j : 𝓞 F) : F))
          ≤ Real.exp (logDiscr_4 F d) * ((N : ℝ) * maxHouse B * Real.exp (J + Y)) :=
            mul_le_mul (hε0 _ v hNeInProof)
              (expBound_82 B (infinitePlaceInProof_42 w) i v (y b) hH0.le (fun j => hCoeffBound v _ i j) (fun j => hyv v b
                  j))
              (apply_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (logDiscr_4 F d + Real.log N + Real.log (maxHouse B) + (J + Y)) := by
            simp only [Real.exp_add, Real.exp_log hNpos, Real.exp_log hH0]; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hAddEqMulLeMulOfNonnegRight_2 w i])
  ·
    intro w
    refine logBound_74 (mul_nonneg (by linarith [submonoidInProof w]) hJ0Impl) fun v => ?_
    rw [mulIdentity_223]
    by_cases hvImpl : v = w
    · subst hvImpl
      calc v (ε (num v) : F) * v (θ : F)
          ≤ Real.exp (2 * A * J + 1) * Real.exp ((A - arithmeticRoth_37 q t (c v)) * J + 1) :=
            mul_le_mul (hNumIdentity_2 v) (hExpIdentity_49 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    · have hNeInProof : num v ≠ num w := fun h => hvImpl (num.injective h)
      calc v (ε (num w) : F) * v (θ : F)
          ≤ Real.exp (logDiscr_4 F d) * Real.exp ((A - arithmeticRoth_37 q t (c v)) * J + 1) :=
            mul_le_mul (hε0 _ v hNeInProof) (hExpIdentity_49 v) (apply_nonneg _ _) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith [hMulIdentity_115 w v]
  ·
    have hee : 1 / (2 * e) * e = 1 / 2 := by field_simp
    have hMulIdentity_84 : 1 / (2 * e) * e * J = J / 2 := by rw [hee]; ring
    have hLogEqBy : e * (1 + Real.log d) ≤ e * Z := mul_le_mul_of_nonneg_left (by linarith) (by
        linarith)
    refine logBound_74 (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) (by
        linarith))
      hJ0Impl) fun v => ?_
    rw [incInProof_2]
    have hIsNonarchimedeanBound : v (θ : F) ≤ Real.exp (2 * A * J) :=
      (hExpIdentity_49 v).trans (Real.exp_le_exp.mpr (by linarith [hAddIdentity_81 v]))
    calc v ((∑ ρ, ε ρ : 𝓞 F) : F) ^ kappa13 N q d t * v (θ : F)
        ≤ Real.exp (2 * A * J + 1 + Real.log d) ^ kappa13 N q d t * Real.exp (2 * A * J) :=
          mul_le_mul (pow_le_pow_left₀ (apply_nonneg _ _) (hExpIdentity_47 v) _) hIsNonarchimedeanBound (apply_nonneg _ _)
            (by positivity)
      _ = Real.exp (e * (2 * A * J + 1 + Real.log d) + 2 * A * J) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  ·
    intro h0
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hpos := hSumIdentity_10 v
    rw [h0] at hpos
    simp at hpos

  ·
    have hnorm : |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)| =
        ∏ v : InfinitePlace F, v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F) ^ v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int, Rat.cast_abs, Rat.cast_intCast]
    have hLogEqLogNatCastNonneg : ∀ v : InfinitePlace F, (2 * A * J - 2) * e + ((A - arithmeticRoth_37 q t (c v)) * J - 1) ≤
        Real.log (v (((∑ ρ, ε ρ) ^ kappa13 N q d t * θ : 𝓞 F) : F)) := fun v => by
      have hs0 := (Real.exp_pos _).trans_le (hExpIdentity_34 v)
      have hValuePos_26 := (Real.exp_pos _).trans_le (hExpIdentity_48 v)
      rw [incInProof_2, Real.log_mul (pow_pos hs0 _).ne' hValuePos_26.ne', Real.log_pow, ← he]
      have h1 : 2 * A * J - 2 ≤ Real.log (v ((∑ ρ, ε ρ : 𝓞 F) : F)) :=
        (Real.le_log_iff_exp_le hs0).mpr (hExpIdentity_34 v)
      have h2 : (A - arithmeticRoth_37 q t (c v)) * J - 1 ≤ Real.log (v (θ : F)) :=
        (Real.le_log_iff_exp_le hValuePos_26).mpr (hExpIdentity_48 v)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ e)
      linarith
    have hmult : (∑ v : InfinitePlace F, (v.mult : ℝ)) = d := by
      rw [← hd]
      exact_mod_cast InfinitePlace.sum_mult_eq
    have hsplit : ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - arithmeticRoth_37 q t (c
        v)) * J - 1))
        = ((2 * A * J - 2) * e + A * J - 1 - N * s * J) * ∑ v : InfinitePlace F, (v.mult : ℝ)
          - l * J * ∑ v : InfinitePlace F, ∑ i, (v.mult : ℝ) * c v i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.mul_sum, hg]
      ring
    have hMvPolynomialEqCoeff : 2 * e + 1 ≤ J := by
      have := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ 2 * e)
      linarith
    have hDMemJ : (d : ℝ) * (2 * e + 1) ≤ d * J := mul_le_mul_of_nonneg_left hMvPolynomialEqCoeff (by linarith)
    rw [hnorm, Real.log_prod (fun v _ => (pow_pos (hSumIdentity_10 v) _).ne')]
    simp only [Real.log_pow]
    calc _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * ((2 * A * J - 2) * e + ((A - arithmeticRoth_37 q t (c v))
           * J - 1)) := by
          rw [hsplit, hmult]; linarith
      _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hLogEqLogNatCastNonneg v) (Nat.cast_nonneg _)

theorem sqrtDiscr_2 : NumberFieldFinrankCondition_125 kappa25 :=
  finrankPosHNpos sqrtDiscr

end ExplicitBounds.SubspaceTheorem

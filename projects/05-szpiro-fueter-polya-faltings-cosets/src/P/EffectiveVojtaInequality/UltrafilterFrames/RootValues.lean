module
public import P.EffectiveVojtaInequality.UltrafilterFrames.TowerConstants
public import P.EffectiveVojtaInequality.ModelProximityRelations.FinrankFinrankPos
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.DualConditionLiftConditionCondition_6
open NumberField Module AbcStatement Filter Height Polynomial

theorem numBoundInProof_2 (rootInProof : ContinuousDifferentiableAtCondition.NumberFieldAlgebraMapCondition) {K : Type} [Field K] [NumberField K] (q : ℚ) :
    ht (q : K) ≤ 2 * ht q := by
  obtain ⟨h0, -, bGt⟩ := rootInProof.1 K
  have hq : ht q = Real.log (max q.num.natAbs q.den : ℕ) := by
    unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
  by_cases hq0Impl : q = 0
  · rw [hq0Impl, Rat.cast_zero, h0]
    exact mul_nonneg zero_le_two ((rootInProof.1 ℚ).2.2 0 0).1
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg q.num
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hq0Impl
    rcases hm with h | h <;> simpa using h
  have habs : q.num.natAbs = m := by rcases hm with h | h <;> rw [h] <;> simp
  have hnum : ht ((q.num : ℤ) : K) ≤ Real.log m := by
    rcases hm with h | h <;> rw [h] <;> push_cast
    · exact (Arithmetic.V.FinitePlaceCoreTheory.finrankFinrankPos_6 K m hm0).1
    · rw [(bGt _ 0).2.2.2.1]; exact (Arithmetic.V.FinitePlaceCoreTheory.finrankFinrankPos_6 K m hm0).1
  have hden : ht ((q.den : K))⁻¹ ≤ Real.log q.den := (Arithmetic.V.FinitePlaceCoreTheory.finrankFinrankPos_6 K q.den q.den_nz).2
  have hmul := (bGt (q.num : K) ((q.den : K))⁻¹).2.2.1
  have hl1Impl : Real.log m ≤ Real.log (max m q.den : ℕ) :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast le_max_left _ _)
  have hl2Impl : Real.log q.den ≤ Real.log (max m q.den : ℕ) :=
    Real.log_le_log (by exact_mod_cast q.pos) (by exact_mod_cast le_max_right _ _)
  rw [Rat.cast_def, div_eq_mul_inv, hq, habs]
  linarith

theorem abcStatementLeLog {n : ℤ} {M : ℝ} (hM : 1 ≤ M) (hn : |(n : ℝ)| ≤ M) : ht (n : ℚ) ≤ Real.log M := by
  unfold ht
  rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
  exact max_le hn hM

theorem aevalEqCoeff_18 {K : Type} [Field K] [CharZero K] {p : ℚ[X]} {d : ℕ} (hp : p.Monic) (hd : p.natDegree = d) (w : K) :
    aeval w p = w ^ d + ∑ k : Fin d, (p.coeff k : K) * w ^ (k : ℕ) := by
  conv_lhs => rw [hp.as_sum]
  rw [hd, Fin.sum_univ_eq_sum_range (fun k => (p.coeff k : K) * w ^ k) d]
  simp [map_sum]

theorem expBound_164 {K : Type} [Field K] [NumberField K] (v : InfinitePlace K) (x : K) :
    v x ≤ Real.exp (logHeight₁ x) := by
  classical
  have differentiableOnEqExp : Real.log (v x) ≤ logHeight₁ x := by
    rw [NumberField.logHeight₁_eq]
    have h0 : Real.log (v x) ≤ Real.posLog (v x) := by
      rw [Real.posLog_apply]; exact le_max_right _ _
    have h1 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
      le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
    have h2 : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ v' : InfinitePlace K, v'.mult * Real.posLog (v' x) :=
      Finset.single_le_sum (f := fun v' : InfinitePlace K => (v'.mult : ℝ) * Real.posLog (v' x))
        (fun v' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
    have h3 : 0 ≤ ∑ᶠ w : FinitePlace K, Real.posLog (w x) := finsum_nonneg fun _ => Real.posLog_nonneg
    linarith
  rcases (apply_nonneg v x).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc v x = Real.exp (Real.log (v x)) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.mpr differentiableOnEqExp

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

theorem existsBoundedComplete (rootInProof : ContinuousDifferentiableAtCondition.NumberFieldAlgebraMapCondition) (values : ContinuousDifferentiableAtCondition.DerivationValuationCondition) (rationalInProof_8 : UltrafilterNumberFieldFieldCharData U J fun _ => ℚ)
    (𝔸 : UltrafilterNumberFieldFieldCharData U J F) : ∃ j : rationalInProof_8.L →+* 𝔸.L, ∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (rationalInProof_8.val i y : ℚ) := by
  have hex : ∀ y : rationalInProof_8.L, ∃ x : 𝔸.L, ∀ᶠ i in U, 𝔸.val i x = (rationalInProof_8.val i y : ℚ) := fun y => by
    obtain ⟨c, hc⟩ := rationalInProof_8.bounded y
    refine 𝔸.complete (fun i => ((rationalInProof_8.val i y : ℚ) : F i)) (2 * c) ?_
    filter_upwards [hc] with i hi
    have := numBoundInProof_2 rootInProof (K := F i) (rationalInProof_8.val i y)
    nlinarith
  choose f hf using hex
  have hvImpl := values U J F 𝔸
  have hv₀ := values U J (fun _ => ℚ) rationalInProof_8
  have inj := hvImpl.2.2.2.2.1
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · apply inj
    filter_upwards [hf 1, rationalInProof_8.val_one, 𝔸.val_one] with i h1 h2 h3
    simp [h1, h2, h3]
  · intro a b
    apply inj
    filter_upwards [hf (a * b), hf a, hf b, rationalInProof_8.val_mul a b, 𝔸.val_mul (f a) (f b)] with i h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]
  · apply inj
    filter_upwards [hf 0, hv₀.1 0, hvImpl.1 0] with i h1 h2 h3
    simp only [Rat.cast_zero] at h2 h3
    simp [h1, h2, h3]
  · intro a b
    apply inj
    filter_upwards [hf (a + b), hf a, hf b, rationalInProof_8.val_add a b, 𝔸.val_add (f a) (f b)] with i h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem monicEqZero_23 (values : ContinuousDifferentiableAtCondition.DerivationValuationCondition) (rationalInProof_8 : UltrafilterNumberFieldFieldCharData U J fun _ => ℚ) (𝔸 : UltrafilterNumberFieldFieldCharData U J F)
    (j : rationalInProof_8.L →+* 𝔸.L) (hj : ∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (rationalInProof_8.val i y : ℚ)) (d : ℕ) (z : 𝔸.L)
    (p : ∀ _ : ℕ, ℚ[X]) (hp : ∀ᶠ i in U, (p i).Monic ∧ (p i).natDegree = d ∧ aeval (𝔸.val i z) (p i) = 0)
    (c : ℝ) (hc : ∀ k, ∀ᶠ i in U, ht ((p i).coeff k) ≤ c * J i) :
    ∃ g : Polynomial rationalInProof_8.L, g.Monic ∧ g.eval₂ j z = 0 := by
  have hy : ∀ k : Fin d, ∃ y : rationalInProof_8.L, ∀ᶠ i in U, rationalInProof_8.val i y = (p i).coeff k := fun k =>
    rationalInProof_8.complete (fun i => (p i).coeff k) c (hc k)
  choose y hy using hy
  refine ⟨X ^ d + ∑ k : Fin d, C (y k) * X ^ (k : ℕ), monic_X_pow_add (degree_sum_fin_lt y), ?_⟩
  have hvImpl := values U J F 𝔸
  let v : Option (Fin d) → 𝔸.L := fun o => o.elim z fun k => j (y k)
  let f : MvPolynomial (Option (Fin d)) ℤ :=
    MvPolynomial.X none ^ d + ∑ k : Fin d, MvPolynomial.X (some k) * MvPolynomial.X none ^ (k : ℕ)
  have hf : eval₂ j z (X ^ d + ∑ k : Fin d, C (y k) * X ^ (k : ℕ)) = MvPolynomial.aeval v f := by
    simp [f, v, eval₂_finsetSum]
  have hyk : ∀ᶠ i in U, ∀ k : Fin d, 𝔸.val i (j (y k)) = ((p i).coeff k : F i) := by
    rw [Filter.eventually_all]
    intro k
    filter_upwards [hj (y k), hy k] with i h1 h2
    rw [h1, h2]
  rw [hf]
  apply hvImpl.2.2.2.2.1
  filter_upwards [hvImpl.2.2.2.2.2.2.1 _ v f, hyk, hp, hvImpl.1 0] with i h1 h2 h3 h4
  obtain ⟨hmonImpl, hdegImpl, oneLeExpExp⟩ := h3
  simp only [Rat.cast_zero] at h4
  rw [h1, h4, ← oneLeExpExp, aevalEqCoeff_18 hmonImpl hdegImpl]
  simp [f, v, h2]

theorem monicEqZero_3 (rootInProof : ContinuousDifferentiableAtCondition.NumberFieldAlgebraMapCondition) (values : ContinuousDifferentiableAtCondition.DerivationValuationCondition) (rationalInProof_8 : UltrafilterNumberFieldFieldCharData U J fun _ => ℚ)
    (𝔸 : UltrafilterNumberFieldFieldCharData U J F) (d : ℕ) (hJImpl : Tendsto J U atTop) (hd : ∀ i, finrank ℚ (F i) = d) (j : rationalInProof_8.L →+* 𝔸.L)
    (hj : ∀ y, ∀ᶠ i in U, 𝔸.val i (j y) = (rationalInProof_8.val i y : ℚ)) (x : 𝔸.L) :
    ∃ g : Polynomial rationalInProof_8.L, g.Monic ∧ g.eval₂ j x = 0 := by
  have hv₀ := values U J (fun _ => ℚ) rationalInProof_8
  choose N inlInr hNle hENNRealEqBy_2 using fun i => NumberField.exists_nat_le_mulHeight₁ (𝔸.val i x)
  obtain ⟨c, hc⟩ := 𝔸.bounded x
  obtain ⟨c', hc'⟩ : ∃ c', c' = max c 0 := ⟨_, rfl⟩
  have hValueNonneg_36 : 0 ≤ c' := hc' ▸ le_max_right _ _
  have hJ1 : ∀ᶠ i in U, 1 ≤ J i := hJImpl.eventually_ge_atTop 1
  have differentiableOnEqExp : ∀ i, logHeight₁ (𝔸.val i x) = d * ht (𝔸.val i x) := fun i => by
    have : (0 : ℝ) < d := by rw [← hd i]; exact_mod_cast Module.finrank_pos
    unfold ht; rw [hd i]; field_simp
  have hFinrankIdentity : ∀ᶠ i in U, d * ht (𝔸.val i x) ≤ d * c' * J i := by
    filter_upwards [hc, hJ1] with i h1 h2
    have h3 : c * J i ≤ c' * J i := mul_le_mul_of_nonneg_right (hc' ▸ le_max_left _ _) (by linarith)
    have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  obtain ⟨ν, hν⟩ := rationalInProof_8.complete (fun i => (N i : ℚ)) (d * c') (by
    filter_upwards [hFinrankIdentity] with i hi
    have : NeZero (N i) := ⟨inlInr i⟩
    have h1 : ht ((N i : ℕ) : ℚ) = Real.log (N i) := by
      unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_natCast]
    have h2 : Real.log (N i) ≤ logHeight₁ (𝔸.val i x) := by
      rw [logHeight₁_eq_log_mulHeight₁]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (inlInr i)) (hNle i)
    rw [differentiableOnEqExp] at h2
    show ht ((N i : ℕ) : ℚ) ≤ d * c' * J i
    rw [h1]; linarith)
  obtain ⟨z, ratFunc_83⟩ : ∃ z, z = j ν * x := ⟨_, rfl⟩
  have hz : ∀ᶠ i in U, 𝔸.val i z = (N i : F i) * 𝔸.val i x := by
    filter_upwards [𝔸.val_mul (j ν) x, hj ν, hν] with i h1 h2 h3
    rw [ratFunc_83, h1, h2, h3]
    simp
  let w : ∀ i, F i := fun i => (N i : F i) * 𝔸.val i x
  have hSubalgebraEqLog : ∀ i, IsIntegral ℚ (w i) := fun i => .of_finite ℚ _
  let p : ℕ → ℚ[X] := fun i => minpoly ℚ (w i) * X ^ (d - (minpoly ℚ (w i)).natDegree)
  have hpmImpl : ∀ i, (p i).Monic := fun i => (minpoly.monic (hSubalgebraEqLog i)).mul (monic_X_pow _)
  have hpd : ∀ i, (p i).natDegree = d := fun i => by
    have hle := minpoly.natDegree_le (A := ℚ) (w i)
    rw [hd i] at hle
    simp only [p]
    rw [(minpoly.monic (hSubalgebraEqLog i)).natDegree_mul (monic_X_pow _), natDegree_X_pow]
    omega
  have hch : (1 : ℝ) ≤ d.choose (d / 2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  let M : ℕ → ℝ := fun i => Real.exp (2 * (d * c' * J i)) ^ d * (d.choose (d / 2) : ℝ)
  have hcoefImpl : ∀ᶠ i in U, ∀ n, ht ((minpoly ℚ (w i)).coeff n) ≤ Real.log (M i) := by
    filter_upwards [hFinrankIdentity, hJ1] with i hi hJi
    intro n
    have heq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (hENNRealEqBy_2 i)
    have hpos : 0 ≤ d * c' * J i := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hValueNonneg_36) (by linarith)
    have hB : ∀ φ : F i →+* ℂ, ‖φ (w i)‖ ≤ Real.exp (2 * (d * c' * J i)) := by
      intro φ
      have h1 : ‖φ (𝔸.val i x)‖ ≤ Real.exp (d * ht (𝔸.val i x)) := by
        have := expBound_164 (InfinitePlace.mk φ) (𝔸.val i x)
        rwa [InfinitePlace.apply, differentiableOnEqExp i] at this
      have h2 : (N i : ℝ) ≤ Real.exp (d * ht (𝔸.val i x)) := by
        rw [← differentiableOnEqExp i, logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos _)]
        exact hNle i
      have h3 : Real.exp (d * ht (𝔸.val i x)) ≤ Real.exp (d * c' * J i) := Real.exp_le_exp.mpr hi
      simp only [w, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      calc (N i : ℝ) * ‖φ (𝔸.val i x)‖ ≤ Real.exp (d * c' * J i) * Real.exp (d * c' * J i) :=
            mul_le_mul (h2.trans h3) (h1.trans h3) (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (2 * (d * c' * J i)) := by rw [← Real.exp_add]; ring_nf
    have hbdImpl := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) hB n
    have hmax : max (Real.exp (2 * (d * c' * J i))) 1 = Real.exp (2 * (d * c' * J i)) :=
      max_eq_left (Real.one_le_exp (by linarith))
    rw [hmax, hd i, heq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs] at hbdImpl
    rw [heq, coeff_map, eq_intCast]
    refine abcStatementLeLog ?_ hbdImpl
    have : 1 ≤ Real.exp (2 * (d * c' * J i)) ^ d := one_le_pow₀ (Real.one_le_exp (by linarith))
    show 1 ≤ Real.exp (2 * (d * c' * J i)) ^ d * (d.choose (d / 2) : ℝ)
    nlinarith
  have hl : 0 ≤ Real.log (d.choose (d / 2) : ℝ) := Real.log_nonneg hch
  have hcp : ∀ k, ∀ᶠ i in U, ht ((p i).coeff k) ≤ (2 * d * (d * c') + Real.log (d.choose (d / 2))) * J i := by
    intro k
    filter_upwards [hcoefImpl, hJ1] with i hi hJi
    have hM : Real.log (M i) = d * (2 * (d * c' * J i)) + Real.log (d.choose (d / 2)) := by
      simp only [M]
      rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_exp]
    have h5 := mul_le_mul_of_nonneg_left hJi hl
    have hbound : Real.log (M i) ≤ (2 * d * (d * c') + Real.log (d.choose (d / 2))) * J i := by
      rw [hM]; nlinarith
    simp only [p]
    rw [coeff_mul_X_pow']
    split_ifs
    · exact (hi _).trans hbound
    · rw [(rootInProof.1 ℚ).1]
      refine mul_nonneg (add_nonneg ?_ hl) (by linarith)
      exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) hValueNonneg_36)
  obtain ⟨g, hg, hgzImpl⟩ := monicEqZero_23 values rationalInProof_8 𝔸 j hj d z p (by
      filter_upwards [hz] with i hi
      refine ⟨hpmImpl i, hpd i, ?_⟩
      rw [hi]
      simp [p, w, minpoly.aeval]) _ hcp
  have realInProof_32 : ν ≠ 0 := by
    rintro rfl
    obtain ⟨i, h1, h2⟩ := (hν.and (hv₀.1 0)).exists
    simp only [Rat.cast_zero] at h2
    rw [h2] at h1
    exact inlInr i (by exact_mod_cast h1.symm)
  let : Algebra rationalInProof_8.L 𝔸.L := j.toAlgebra
  have hzi : IsIntegral rationalInProof_8.L z := ⟨g, hg, hgzImpl⟩
  have hx : x = algebraMap rationalInProof_8.L 𝔸.L ν⁻¹ * z := by
    rw [RingHom.algebraMap_toAlgebra, ratFunc_83, ← mul_assoc, ← map_mul, inv_mul_cancel₀ realInProof_32, map_one, one_mul]
  have hxi : IsIntegral rationalInProof_8.L x := by
    rw [hx]
    exact isIntegral_algebraMap.mul hzi
  obtain ⟨g', hg', hHg_7⟩ := hxi
  exact ⟨g', hg', hHg_7⟩

end Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.DualConditionLiftConditionCondition_6

namespace Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
open DualConditionLiftConditionCondition_6

theorem rootValues : DualConditionLiftConditionCondition_6 := by
  intro rootInProof values U J F _ _ d rationalInProof_8 𝔸 hJImpl hd
  obtain ⟨j, hj⟩ := existsBoundedComplete rootInProof values rationalInProof_8 𝔸
  exact ⟨j, hj, monicEqZero_3 rootInProof values rationalInProof_8 𝔸 d hJImpl hd j hj⟩

end Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix

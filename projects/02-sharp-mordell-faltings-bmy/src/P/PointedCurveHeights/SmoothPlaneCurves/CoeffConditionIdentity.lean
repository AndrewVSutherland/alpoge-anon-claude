import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.LaurentSeriesIdentity2
import P.PointedCurveHeights.SmoothPlaneCurves.AlgebraMapIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.Subalgebra2
import P.PointedCurveHeights.SmoothPlaneCurves.CoeffEqAeval

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)


namespace Arithmetic.MilnorWood.PlaneCurves.ParamCrossApplyTheory
open GenusImpl RangeSToSubsemiringTheory

variable {R : Type} [CommRing R]

private lemma laurentSeriesEqCoeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma laurentSeriesMembership_4 {f : R⸨X⸩} (hf : f ∈ subalgebraInProof_108 R) :
    LaurentSeries.derivative R f ∈ subalgebraInProof_108 R := by
  rw [subalgebraIffCoeff] at hf ⊢
  intro n hn
  rw [laurentSeriesEqCoeff]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, mul_zero]
  · rw [h, Int.cast_zero, zero_mul]

private lemma powerSeriesIdentity_3 {a b : R⸨X⸩} (ha : a ∈ subalgebraInProof_108 R) (hb : b ∈ subalgebraInProof_108 R) :
    (a * b).coeff 1 = a.coeff 1 * b.coeff 0 + a.coeff 0 * b.coeff 1 := by
  have h := congrArg (fun f : R⸨X⸩ => f.coeff 0)
    (StepProofs.IsHomogeneousEvalCondition_3.CoeffSingleMulChooseOneRightTheory.laurentSeriesIdentity a b)
  simp only [HahnSeries.coeff_add] at h
  rw [coeffIdentity_92 (laurentSeriesMembership_4 ha) hb, coeffIdentity_92 ha (laurentSeriesMembership_4 hb),
    laurentSeriesEqCoeff, laurentSeriesEqCoeff, laurentSeriesEqCoeff] at h
  simpa using h

private lemma addIdentity_719 {A : Type} [CommRing A] (a b : Fin 3 → A) (l : Fin 3) :
    (a ⨯₃ b) l = a (l + 1) * b (l + 2) - a (l + 2) * b (l + 1) := by
  fin_cases l <;> simp [cross_apply]

private lemma aevalEqAlgebraMap_3 {A : Type} [CommRing A] [Algebra R A] {σ : Type}
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) (u : A) (v : σ → A) :
    aeval (fun j => u * v j) P = u ^ n * aeval v P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ j ∈ d.support, d j = n := by
    rw [← hdegImpl, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [this]
  ring

private lemma coeffIdentity_249 {G : SubfieldWittVectorCondition R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : AevalCoeffCondition G x X ρ) (l : Fin 3) :
    x (l + 1) * (X (l + 2)).coeff 1 - x (l + 2) * (X (l + 1)).coeff 1 =
      ρ.coeff 0 * aeval x (pderiv l G) := by
  have hX : ∀ j, X j ∈ subalgebraInProof_108 R := fun j => subalgebraIffCoeff.2 (h.2.1 j).2
  have hρ : ρ ∈ subalgebraInProof_108 R := subalgebraIffCoeff.2 h.2.2.1
  have h1 := congrArg (fun f : R⸨X⸩ => f.coeff 0) (congrFun h.2.2.2.2 l)
  simp only [addIdentity_719, Pi.smul_apply, smul_eq_mul, evalLeUniv, HahnSeries.coeff_sub] at h1
  rw [coeffIdentity_92 (hX _) (laurentSeriesMembership_4 (hX _)),
    coeffIdentity_92 (hX _) (laurentSeriesMembership_4 (hX _)),
    coeffIdentity_92 hρ (aevalMemSubalgebra _ _ hX), aevalEqEval_28 _ _ hX,
    laurentSeriesEqCoeff, laurentSeriesEqCoeff] at h1
  have hx : (fun j => (X j).coeff 0) = x := funext fun j => (h.2.1 j).1
  rw [hx, (h.2.1 _).1, (h.2.1 _).1] at h1
  rw [show aeval x (pderiv l G) = eval x (pderiv l G) from rfl]
  simpa using h1

private lemma coeffEqAlgebraMap_3 (hR : IsField R) {δ : ℕ} {G : SubfieldWittVectorCondition R} (hG : G.IsHomogeneous δ)
    {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : AevalCoeffCondition G x X ρ) (i : Fin 3) (hi : x i ≠ 0) :
    ∃ Y : Fin 3 → R⸨X⸩, (∀ j, Y j ∈ subalgebraInProof_108 R ∧ (Y j).coeff 0 = x j) ∧
      Y i = algebraMap R R⸨X⸩ (x i) ∧ aeval Y G = 0 ∧ funcGtCardIdentity Y = funcGtCardIdentity X ∧
      ∀ l, x (l + 1) * (Y (l + 2)).coeff 1 - x (l + 2) * (Y (l + 1)).coeff 1 =
        ρ.coeff 0 * aeval x (pderiv l G) := by
  let _ : Field R := hR.toField
  have hX : ∀ j, X j ∈ subalgebraInProof_108 R := fun j => subalgebraIffCoeff.2 (h.2.1 j).2
  obtain ⟨z, hz, hValueEqZero_22⟩ := mulEqOne_51 (hX i)
    (by rw [(h.2.1 i).1]; exact isUnit_iff_ne_zero.2 hi)
  have hc : ∀ a : R, (algebraMap R R⸨X⸩ a).coeff 0 = a := fun a => by
    rw [algebraMapEqHahnSeries]; simp
  have hxz : x i * z.coeff 0 = 1 := by
    have := congrArg (fun f : R⸨X⸩ => f.coeff 0) hValueEqZero_22
    simp only [coeffIdentity_92 (hX i) hz, (h.2.1 i).1] at this
    simpa using this
  set u := algebraMap R R⸨X⸩ (x i) * z with starProjectionInProof
  have hu : u ∈ subalgebraInProof_108 R := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hz
  have hu0 : u.coeff 0 = 1 := by
    rw [starProjectionInProof, coeffIdentity_92 (Subalgebra.algebraMap_mem _ _) hz, hc, hxz]
  have huX : ∀ j, (u * X j).coeff 0 = (X j).coeff 0 := fun j => by
    rw [coeffIdentity_92 hu (hX j), hu0, one_mul]
  have hunit : IsUnit u := by
    refine IsUnit.of_mul_eq_one (X i * algebraMap R R⸨X⸩ (x i)⁻¹) ?_
    calc u * (X i * algebraMap R R⸨X⸩ (x i)⁻¹)
        = algebraMap R R⸨X⸩ (x i * (x i)⁻¹) * (X i * z) := by rw [starProjectionInProof, map_mul]; ring
      _ = 1 := by rw [mul_inv_cancel₀ hi, map_one, hValueEqZero_22, one_mul]
  refine ⟨fun j => u * X j, fun j => ⟨Subalgebra.mul_mem _ hu (hX j), by rw [huX, (h.2.1 j).1]⟩,
    ?_, ?_, SingleZeroMulEqSmulAdjoinEqTheory.mulIdentity_546 X u hunit huX, fun l => ?_⟩
  · simp only [starProjectionInProof]
    rw [mul_assoc, mul_comm z, hValueEqZero_22, mul_one]
  · rw [aevalEqAlgebraMap_3 hG, h.1, mul_zero]
  · simp only
    rw [powerSeriesIdentity_3 hu (hX _), powerSeriesIdentity_3 hu (hX _), hu0, (h.2.1 _).1, (h.2.1 _).1,
      ← coeffIdentity_249 h l]
    ring

private lemma coeffConditionIdentity_6 (cells : GenusImpl.NormalForms.TopIntSmulSubData) {G : SubfieldWittVectorCondition R} {x : Fin 3 → R}
    {Y Y' : Fin 3 → R⸨X⸩} {i j k : Fin 3} (hl : ∀ l, l = i ∨ l = j ∨ l = k) (hjk : j ≠ k)
    (hik : i ≠ k) (hY : ∀ l, Y l ∈ subalgebraInProof_108 R ∧ (Y l).coeff 0 = x l)
    (hY' : ∀ l, Y' l ∈ subalgebraInProof_108 R ∧ (Y' l).coeff 0 = x l)
    (hBallMembership_6 : Y i = algebraMap R R⸨X⸩ (x i)) (hAlgebraMapIdentity_103 : Y' i = algebraMap R R⸨X⸩ (x i))
    (hAevalEqZero_6 : aeval Y G = 0) (hAevalEqZero_8 : aeval Y' G = 0) (hj : IsUnit ((Y j).coeff 1))
    (hj' : IsUnit ((Y' j).coeff 1)) (hk : IsUnit (aeval x (pderiv k G))) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), CoeffCondition_4 μ Φ ∧ (fun l => Φ (Y l)) = Y' := by
  have hc : ∀ (a : R) (n : ℤ), (algebraMap R R⸨X⸩ a).coeff n = if n = 0 then a else 0 := by
    intro a n
    rw [algebraMapEqHahnSeries, HahnSeries.coeff_single]
    split_ifs <;> simp_all
  have param : ∀ Z : Fin 3 → R⸨X⸩, (∀ l, Z l ∈ subalgebraInProof_108 R ∧ (Z l).coeff 0 = x l) →
      IsUnit ((Z j).coeff 1) → ∃ (μ : Rˣ) (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), CoeffCondition_4 μ Ψ ∧
        Ψ (single 1 1) = Z j - algebraMap R R⸨X⸩ (x j) := by
    intro Z hZImpl hInlIdentity_24
    obtain ⟨Ψ, ⟨hΨ, hImageEqBy⟩, -⟩ := cells.rootIff.extensionsInProof_5 R hInlIdentity_24.unit (Z j - algebraMap R R⸨X⸩ (x j))
      (by rw [HahnSeries.coeff_sub, hc]; simp) (fun n hn => by
        rw [HahnSeries.coeff_sub, hc]
        rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h | rfl
        · rw [subalgebraIffCoeff.1 (hZImpl j).1 n h]; simp [h.ne]
        · rw [(hZImpl j).2]; simp)
    exact ⟨_, Ψ, hΨ, hImageEqBy⟩
  obtain ⟨μ, Ψ, hΨ, hImageEqBy⟩ := param Y hY hj
  obtain ⟨μ', toAffinePoint_50, hMulLeLam, hParamHY⟩ := param Y' hY' hj'
  have bGt := cells.rootIff.genusInProof_2 R
  have hsymm := ((bGt.2 μ).2 Ψ hΨ).1
  have hΦ := ((bGt.2 μ⁻¹).2 Ψ.symm hsymm).2.1 μ' toAffinePoint_50 hMulLeLam
  set Φ := Ψ.symm.trans toAffinePoint_50 with cellsInProof_29
  have hAlgebraMapIdentity_23 : ∀ a : R, Φ (algebraMap R R⸨X⸩ a) = algebraMap R R⸨X⸩ a := fun a => Φ.commutes a
  have hCells_8 : Φ (Y j) = Y' j := by
    have e : Y j = (Y j - algebraMap R R⸨X⸩ (x j)) + algebraMap R R⸨X⸩ (x j) := by ring
    rw [e, map_add, hAlgebraMapIdentity_23, ← hImageEqBy, cellsInProof_29, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, hParamHY]
    ring
  have hAevalEqChart : Φ (Y i) = Y' i := by rw [hBallMembership_6, hAlgebraMapIdentity_23, hAlgebraMapIdentity_103]
  have hSingleIdentity_2 : ∀ l, Φ (Y l) ∈ subalgebraInProof_108 R ∧ (Φ (Y l)).coeff 0 = x l := fun l => by
    have := hΦ 0 (Y l) (subalgebraIffCoeff.1 (hY l).1)
    refine ⟨subalgebraIffCoeff.2 this.1, ?_⟩
    rw [this.2, zpow_zero, Units.val_one, one_mul, (hY l).2]
  refine ⟨_, Φ, hΦ, ESuccOfPowerSeriesApplyCoeffTheory.vEqW_3 G _ Y' k (fun l => (hSingleIdentity_2 l).1)
    (fun l => (hY' l).1) (fun l hl' => ?_) (by rw [(hSingleIdentity_2 k).2, (hY' k).2]) ?_ hAevalEqZero_8 ?_⟩
  · rcases hl l with rfl | rfl | rfl
    · exact hAevalEqChart
    · exact hCells_8
    · exact absurd rfl hl'
  · have := comp_aeval_apply (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (f := Y) G
    rw [hAevalEqZero_6, map_zero] at this
    exact this.symm
  · rw [aevalEqEval_28 _ _ (fun l => (hSingleIdentity_2 l).1)]
    have : (fun l => (Φ (Y l)).coeff 0) = x := funext fun l => (hSingleIdentity_2 l).2
    rw [this]
    exact hk

private lemma addIdentity_1145 (i : Fin 3) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  fin_cases i <;> decide

private lemma addDistinct_16 (i : Fin 3) :
    (∀ l, l = i ∨ l = i + 1 ∨ l = i + 2) ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 ∧ i ≠ i + 1 := by
  fin_cases i <;> decide

theorem coeffConditionIdentity_5 (cells : GenusImpl.NormalForms.TopIntSmulSubData) (hR : IsField R) {δ : ℕ} {G : SubfieldWittVectorCondition R}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → R} {X X' : Fin 3 → R⸨X⸩} {ρ ρ' : R⸨X⸩}
    (hX : AevalCoeffCondition G x X ρ) (hX' : AevalCoeffCondition G x X' ρ') (hx : x ≠ 0) (hg : evalLeUniv G x ≠ 0) :
    ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), CoeffCondition_4 μ Φ ∧
      (funcGtCardIdentity X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = funcGtCardIdentity X' := by
  let _ : Field R := hR.toField
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨Y, hY, hBallMembership_6, hAevalEqZero_6, hInvZpow_7, hLocGt⟩ := coeffEqAlgebraMap_3 hR hG hX i hi
  obtain ⟨Y', hY', hAlgebraMapIdentity_103, hAevalEqZero_8, hHYHX_2, hHYHX⟩ := coeffEqAlgebraMap_3 hR hG hX' i hi
  obtain ⟨e1, e2, e3Impl, e4⟩ := addIdentity_1145 i
  obtain ⟨hl, h12, hAddSubgroupBound, h01Impl⟩ := addDistinct_16 i
  suffices ∃ (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), CoeffCondition_4 μ Φ ∧ (fun l => Φ (Y l)) = Y' by
    obtain ⟨μ, Φ, hΦ, hCells_22⟩ := this
    have hmapImpl := SingleZeroMulEqSmulAdjoinEqTheory.subalgebraMemMapEq Y Φ (fun l => by
      have := hΦ 0 (Y l) (subalgebraIffCoeff.1 (hY l).1)
      rw [this.2, zpow_zero, Units.val_one, one_mul])
    refine ⟨μ, Φ, hΦ, ?_⟩
    rw [← hInvZpow_7, hmapImpl, ← hHYHX_2]
    exact congrArg funcGtCardIdentity hCells_22
  have rel : ∀ (Z : Fin 3 → R⸨X⸩) (r : R), Z i = algebraMap R R⸨X⸩ (x i) →
      (∀ l, x (l + 1) * (Z (l + 2)).coeff 1 - x (l + 2) * (Z (l + 1)).coeff 1 =
        r * aeval x (pderiv l G)) →
      -(x i * (Z (i + 2)).coeff 1) = r * aeval x (pderiv (i + 1) G) ∧
        x i * (Z (i + 1)).coeff 1 = r * aeval x (pderiv (i + 2) G) ∧
        r * (x i * aeval x (pderiv i G) + x (i + 1) * aeval x (pderiv (i + 1) G) +
          x (i + 2) * aeval x (pderiv (i + 2) G)) = 0 := by
    intro Z r hZImpl hZc
    have hci : (Z i).coeff 1 = 0 := by rw [hZImpl, algebraMapEqHahnSeries]; simp
    have a := hZc (i + 1)
    have b := hZc (i + 2)
    have c := hZc i
    rw [e1, e2, hci] at a
    rw [e3Impl, e4, hci] at b
    refine ⟨by linear_combination a, by linear_combination b, ?_⟩
    linear_combination (-x i) * c + (-x (i + 1)) * a + (-x (i + 2)) * b
  have kInProof : ρ.coeff 0 ≠ 0 := hX.2.2.2.1.ne_zero
  have hCoeffNeHX : ρ'.coeff 0 ≠ 0 := hX'.2.2.2.1.ne_zero
  obtain ⟨a, b, d⟩ := rel Y _ hBallMembership_6 hLocGt
  obtain ⟨a', b', -⟩ := rel Y' _ hAlgebraMapIdentity_103 hHYHX
  have hElim := (mul_eq_zero.1 d).resolve_left kInProof
  by_cases h2 : aeval x (pderiv (i + 2) G) = 0
  · have h1 : aeval x (pderiv (i + 1) G) ≠ 0 := by
      intro h1
      apply hg
      have h0 : aeval x (pderiv i G) = 0 := by
        rw [h1, h2, mul_zero, mul_zero, add_zero, add_zero] at hElim
        exact (mul_eq_zero.1 hElim).resolve_left hi
      funext l
      rcases hl l with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    refine coeffConditionIdentity_6 cells (i := i) (j := i + 2) (k := i + 1)
      (fun l => by rcases hl l with h | h | h <;> simp [h]) h12.symm h01Impl hY hY' hBallMembership_6 hAlgebraMapIdentity_103 hAevalEqZero_6 hAevalEqZero_8
      (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 h1)
    · rw [hc, mul_zero, neg_zero] at a
      exact mul_ne_zero kInProof h1 a.symm
    · rw [hc, mul_zero, neg_zero] at a'
      exact mul_ne_zero hCoeffNeHX h1 a'.symm
  · refine coeffConditionIdentity_6 cells (i := i) (j := i + 1) (k := i + 2) hl h12 hAddSubgroupBound hY hY' hBallMembership_6 hAlgebraMapIdentity_103
      hAevalEqZero_6 hAevalEqZero_8 (isUnit_iff_ne_zero.2 fun hc => ?_) (isUnit_iff_ne_zero.2 fun hc => ?_)
      (isUnit_iff_ne_zero.2 h2)
    · rw [hc, mul_zero] at b
      exact mul_ne_zero kInProof h2 b.symm
    · rw [hc, mul_zero] at b'
      exact mul_ne_zero hCoeffNeHX h2 b'.symm

end Arithmetic.MilnorWood.PlaneCurves.ParamCrossApplyTheory

module
public import P.SmallPlaneModels.AdmissibleFamilies.OriginValueCondition
public import P.SmallPlaneModels.SectionLatticeNorms.OneBound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {hT : LogConditionLeafData} {s : BasisBranchData} {d : ℕ} {Ω : Type}

theorem LamLogCardBoundAdmissibleData.sizeGt_2 (V : LamLogCardBoundAdmissibleData hT s d Ω) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R A : ℕ, ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∃ U q : ℕ, (V.C o).LamHmarkedLePowBoundRaiseData (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with denInProof_13
  have hPowEqMulLeMulOfNonnegLeft : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast hPowEqMulLeMulOfNonnegLeft
  let x : Fin s.β.r × Fin s.β.r → V.SubringCarrier := fun p =>
    ⟨_, V.isRightMembership p.2⟩ - ⟨_, V.isRightMembership p.1⟩
  obtain ⟨C₁, hTransLeIdentity, hC₁⟩ := subringInProof_31.ptsLeEval x
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, discrInProof_5⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [discrInProof_5]; positivity
  obtain ⟨K, derivInProof_4⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C₁) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [derivInProof_4]; positivity
  obtain ⟨R, maxInProof_118⟩ : ∃ R : ℕ, R = ⌈K / D⌉₊ + 1 := ⟨_, rfl⟩
  have hR : (0 : ℝ) < R := by rw [maxInProof_118]; positivity
  have hMulDistinct_2 : K ≤ R * D := by
    have h1 : K / D < R := by
      rw [maxInProof_118]; push_cast; linarith [Nat.le_ceil (K / D)]
    rw [div_lt_iff₀ hD] at h1
    linarith
  obtain ⟨M, infinitePlaceMult_12⟩ : ∃ M : ℝ, M = max V.cardBound 0 := ⟨_, rfl⟩
  obtain ⟨A, toFinsetInProof_2⟩ : ∃ A : ℕ, A = ⌈16 * n * M / δ⌉₊ := ⟨_, rfl⟩
  refine ⟨R, A, D / (d + 2), by positivity, fun o hsize => ?_⟩
  have hJ1 : 1 ≤ V.J o := V.logBound_2 o
  have hlam := V.logLeT o
  generalize idealSpan_50 : V.J o = J at *
  have hAckBoundEqMulLeOfLeOneLeft : 1 ≤ D / (d + 2) * J := (V.X o).oneLeMax.trans hsize
  have hd : (0 : ℝ) < d := by
    have := finrankStrictBound_5 (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C₁ * J := by
    intro m
    have h := hC₁ m.1 o
    rw [idealSpan_50, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C₁ * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with imageFinitePlace
  obtain ⟨U, hU0Impl, -, hUS, hFinrankEq, hLogBound_59⟩ :=
    hT.leafInProof_2 (V.X o).F μ y S' (d * C₁) J R 1 (by exact_mod_cast hR) one_pos hy0 hyh
  have hsum : ∑ w ∈ S', Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ d * (D / (d + 2)) * J := by
    refine (Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _).trans ?_
    simp only [FinitePlace.maximalIdeal_mk]
    have hdisc : 0 ≤ Real.log |(discr (V.X o).F : ℝ)| := by
      apply Real.log_nonneg
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero (V.X o).F)
    have heightLeFinrank := hsize
    simp only [BaseRedAlgebraMapOnFunData.size, conductorSize, (V.X o).finrank_eq] at heightLeFinrank
    have hS : (∑ l ∈ (V.X o).S, Real.log (Ideal.absNorm l.asIdeal)) / d ≤ D / (d + 2) * J := by
      linarith
    rw [div_le_iff₀ hd] at hS
    linarith
  have hLogEqFilter : Real.log U ≤ δ * J / (64 * n) := by
    have h1 : 2 * Fintype.card μ * (d * C₁) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR]
      nlinarith
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h3 : Real.log 3 ≤ D * J := by
      have h3Impl : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have : 2 * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [discrInProof_5]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at hLogBound_59
    linarith
  have hcondImpl : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have hl2Impl : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have comapInProof_11 : 2 ≤ D * J := by
      have : 2 * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    have hFinrankEqBy_9 : δ * J = 192 * n * (D * J) := by
      rw [discrInProof_5]; field_simp
    push_cast
    rw [hFinrankEqBy_9]
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  obtain ⟨q, hq2Impl, hExpEqBy_20, hPowEqPowLeOfLeOne_3, -⟩ := hT.arithmeticCondition_27.2 (4 * n) δ J (by omega) hcondImpl
  have logInProof_150 : δ * J / (16 * n) ≤ Real.log q := by
    have := Real.log_le_log (Real.exp_pos _) hExpEqBy_20
    rw [Real.log_exp] at this
    convert this using 2
    push_cast; ring
  refine ⟨U, q, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (V.X o).F))
  refine
    { hmarkedLe := ?_
      powBoundInProof_21 := hq2Impl
      small := fun l hl => ?_
      largeImpl := fun w i j hij => ?_
      pow_le := ?_
      lamLeExp := fun i => ?_
      mvPolynomialInProof_4 := ?_ }
  · have h := (hFinrankEq v).1
    rw [InfinitePlace.map_natCast] at h
    have : 1 < U := by exact_mod_cast h
    omega
  · obtain ⟨h1, h2⟩ := hUS _ (Finset.mem_image_of_mem _ hl)
    exact ⟨h1, fun i j hij => h2 ⟨(i, j), hij⟩⟩
  · have h := (hFinrankEq w).2 ⟨(i, j), hij⟩
    rwa [InfinitePlace.map_natCast] at h
  · have h : 2 * (4 * n) = 8 * (8 * s.σ.g - 8) := by omega
    rw [← h]
    exact hPowEqPowLeOfLeOne_3
  · have hl := V.lamStrictBound o i
    have hq0Impl : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [← Real.exp_log hl, ← Real.exp_log (pow_pos hq0Impl A), Real.log_pow, Real.exp_le_exp]
    have h1 : Real.log (V.lam o i) ≤ M * J :=
      (le_abs_self _).trans ((hlam i).trans
        (mul_le_mul_of_nonneg_right (infinitePlaceMult_12 ▸ le_max_left _ _) (by linarith)))
    have h2 : 16 * n * M / δ ≤ A := toFinsetInProof_2 ▸ Nat.le_ceil _
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    have hM0Impl : 0 ≤ M := infinitePlaceMult_12 ▸ le_max_right _ _
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul h2 logInProof_150 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem addGt_74 (hT : LogConditionLeafData) {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) {u : F} (hu0 : u ≠ 0)
    (hu : w u < 1) {a : ι → F} (ha : Function.Injective a) {R : ℕ}
    (h : ∀ i j, i ≠ j → |Real.log (w (a j - a i))| ≤ R * |Real.log (w u)|) :
    ∃ m n : ι → ι → Fin (R + 1), RaiseCondition w u a (fun i j => m i j) fun i j => n i j := by
  have hs : 0 < w u := w.pos hu0
  have key : ∀ i j, ∃ e : ℤ, |e| ≤ R ∧ (i ≠ j →
      w u ≤ w (a j - a i) * w u ^ (-e) ∧ w (a j - a i) * w u ^ (-e) ≤ 1) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, by simp, fun h => (h hij).elim⟩
    · have hx : 0 < w (a j - a i) := w.pos (sub_ne_zero.mpr (ha.ne (Ne.symm hij)))
      obtain ⟨e, he, h1, h2⟩ := hT.logCondition_12 (w u) (w (a j - a i)) R hs hu hx (h i j hij)
      exact ⟨e, he, fun _ => ⟨h1, h2⟩⟩
  choose e he hsplit using key
  have hb : ∀ i j, -(R : ℤ) ≤ e i j ∧ e i j ≤ R := fun i j => abs_le.mp (he i j)
  refine ⟨fun i j => ⟨(-e i j).toNat, by have := hb i j; omega⟩,
    fun i j => ⟨(e i j).toNat, by have := hb i j; omega⟩, fun i j hij => ?_⟩
  obtain ⟨h1, h2⟩ := hsplit i j hij
  have hx : 0 < w (a j - a i) := w.pos (sub_ne_zero.mpr (ha.ne (Ne.symm hij)))
  have hw : w (raiseInProof (a j - a i) u (-e i j).toNat (e i j).toNat) =
      w (a j - a i) * w u ^ (-e i j) := by
    simp only [raiseInProof, map_div₀, map_mul, map_pow]
    rw [mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hs.ne']
    congr 2
    omega
  refine ⟨hw ▸ h2, ?_⟩
  rw [map_div₀, hw, div_le_one (by positivity)]
  exact h1

end Arithmetic.CurveReduction

module
public import P.SmallPlaneModels.AdmissibleFamilies.AevalAevalPoly
public import P.SmallPlaneModels.AdmissibleFamilies.BranchValues
public import P.SmallPlaneModels.AdmissibleFamilies.ComputableArithmetic
public import P.SmallPlaneModels.AdmissibleFamilies.AddGt

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {G : ℕ → ℕ} {hT : LogConditionLeafData} {s : BasisBranchData} {d b : ℕ} {Ω : Type}

private theorem existsLam_7 (V : LamLogCardBoundAdmissibleData hT s d Ω) {δ M : ℝ} {C R A : ℕ} (hδ : 0 < δ)
    (hC : ∀ o (i j : Fin s.β.r), (sizeMax (V.X o).F (V.J o)).size ((V.C o).a j - (V.C o).a i) ≤ C)
    (hM : V.cardBound ≤ M) (hR0Impl : 0 < R)
    (hMulDistinct_2 : 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) ≤ R * δ)
    (hA : 16 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * M / δ ≤ A) (o : Ω)
    (hsize : (V.X o).size ≤ δ / (192 * ((8 * s.σ.g - 8 : ℕ) : ℝ)) / (d + 2) * V.J o) :
    ∃ U q : ℕ, (V.C o).LamHmarkedLePowBoundRaiseData (V.lam o) (δ * V.J o) R A U q := by
  classical
  set n : ℕ := 8 * s.σ.g - 8 with denInProof_13
  have hPowEqMulLeMulOfNonnegLeft : (8 : ℝ) ≤ n := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 8 ≤ n)
  have hn : (0 : ℝ) < n := by linarith
  have hnN : 8 ≤ n := by exact_mod_cast hPowEqMulLeMulOfNonnegLeft
  let μ := {p : Fin s.β.r × Fin s.β.r // p.1 ≠ p.2}
  obtain ⟨D, discrInProof_5⟩ : ∃ D : ℝ, D = δ / (192 * n) := ⟨_, rfl⟩
  have hD : 0 < D := by rw [discrInProof_5]; positivity
  rw [← discrInProof_5] at hsize
  obtain ⟨K, derivInProof_4⟩ : ∃ K : ℝ, K = 2 * Fintype.card μ * (d * C) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [derivInProof_4]; positivity
  have hR : (0 : ℝ) < R := by exact_mod_cast hR0Impl
  have hMulDistinct_2 : K ≤ R * D := by
    have hμ : (Fintype.card μ : ℝ) ≤ ((s.β.r * s.β.r : ℕ) : ℝ) := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)
    rw [derivInProof_4, discrInProof_5, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Fintype.card μ : ℝ) * (d * C) * (192 * n)
        ≤ 2 * ((s.β.r * s.β.r : ℕ) : ℝ) * (d * C) * (192 * n) := by gcongr
      _ ≤ R * δ := hMulDistinct_2
  have hJ1 : 1 ≤ V.J o := V.logBound_2 o
  have hlam := V.logLeT o
  generalize idealSpan_50 : V.J o = J at *
  have hAckBoundEqMulLeOfLeOneLeft : 1 ≤ D / (d + 2) * J := (V.X o).oneLeMax.trans hsize
  have hd : (0 : ℝ) < d := by
    have := finrankStrictBound_5 (F := (V.X o).F)
    rwa [(V.X o).finrank_eq] at this
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have h2D : 2 * (D / (d + 2)) ≤ D := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hd.le hD.le]
  let y : μ → (V.X o).F := fun m => (V.C o).a m.1.2 - (V.C o).a m.1.1
  have hy0 : ∀ m, y m ≠ 0 := fun m => sub_ne_zero.mpr ((V.C o).injective.ne (Ne.symm m.2))
  have hyh : ∀ m, Height.logHeight₁ (y m) ≤ d * C * J := by
    intro m
    have h := sizeMaxIffMax.mp (hC o m.1.1 m.1.2)
    rw [idealSpan_50, max_eq_right hJ1] at h
    change Height.logHeight₁ (y m) / (Module.finrank ℚ (V.X o).F : ℝ) ≤ C * J at h
    rw [(V.X o).finrank_eq, div_le_iff₀ hd] at h
    linarith
  set S' := (V.X o).S.image FinitePlace.mk with imageFinitePlace
  obtain ⟨U, hU0Impl, -, hUS, hFinrankEq, hLogBound_59⟩ :=
    hT.leafInProof_2 (V.X o).F μ y S' (d * (C : ℝ)) J R 1 hR0Impl one_pos hy0 hyh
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
    have h1 : 2 * Fintype.card μ * (d * (C : ℝ)) * J / R ≤ D * J := by
      rw [div_le_iff₀ hR, ← derivInProof_4]
      linarith [mul_le_mul_of_nonneg_right hMulDistinct_2 hJ0Impl]
    have h2 : d * (D / (d + 2)) * J ≤ D * J := by
      have : d * (D / (d + 2)) ≤ D := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith
      exact mul_le_mul_of_nonneg_right this hJ0Impl
    have h3 : Real.log 3 ≤ D * J := by
      have h3Impl : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [mul_le_mul_of_nonneg_right h2D hJ0Impl]
    have h4 : δ * J / (64 * n) = 3 * (D * J) := by
      rw [discrInProof_5]; field_simp; ring
    simp only [Nat.cast_one, Real.log_one] at hLogBound_59
    linarith
  have hcondImpl : 4 * ((4 * n : ℕ) : ℝ) * Real.log 2 ≤ δ * J := by
    have hl2Impl : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have comapInProof_11 : 2 ≤ D * J := by
      linarith [mul_le_mul_of_nonneg_right h2D hJ0Impl]
    have hFinrankEqBy_9 : δ * J = 192 * n * (D * J) := by
      rw [discrInProof_5]; field_simp
    push_cast
    rw [hFinrankEqBy_9]
    linarith [mul_le_mul_of_nonneg_left hl2Impl hn.le, mul_le_mul_of_nonneg_left comapInProof_11 hn.le]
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
      (le_abs_self _).trans ((hlam i).trans (mul_le_mul_of_nonneg_right hM (by linarith)))
    have h3 : 0 ≤ δ * J / (16 * n) := by positivity
    have h4 : M * J = 16 * n * M / δ * (δ * J / (16 * n)) := by
      field_simp
    calc Real.log (V.lam o i) ≤ M * J := h1
      _ = 16 * n * M / δ * (δ * J / (16 * n)) := h4
      _ ≤ A * Real.log q := mul_le_mul hA logInProof_150 h3 (by positivity)
  · have h : δ * J / (32 * n) = δ * J / (16 * n) - 2 * (δ * J / (64 * n)) := by
      field_simp; ring
    linarith

theorem LamLogCardBoundAdmissibleData.SizePolyCentreClassesData.sizeGt_2 (hG : ValuationCondition G) (hs : s.SizePolyCentreClassesData b) (hd : d ≤ b)
    {V : LamLogCardBoundAdmissibleData hT s d Ω} (hV : V.SizePolyCentreClassesData b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b) :
    ∃ R A : ℕ, R ≤ jump G b ∧ A ≤ jump G b ∧ ∀ o, (jump G b : ℕ) * (V.X o).size ≤ V.J o →
      ∃ U q : ℕ, (V.C o).LamHmarkedLePowBoundRaiseData (V.lam o) ((m : ℝ)⁻¹ * V.J o) R A U q := by
  set n : ℕ := 8 * s.σ.g - 8 with denInProof_13
  set r : ℕ := s.β.r with aevalCoeff_6
  have hg2 := s.σ.two_le
  have hgb := hs.model.genusImpl
  have depGt_2 : r ≤ b := hs.branch.values
  have hb2 : b + 2 ≤ G^[2] b := hG.succLeCastSucc (hG.succLeCastSucc (hG.lamInProof_2 0 le_rfl))
  set c : ℕ := G^[3] b with submoduleInProof_696
  have hc : 1000 * (b + 2) ≤ c := hG.mulLeMax (hG.powBoundInProof_7 b) hb2
  have h4 : c ^ 4 ≤ G^[4] b := hG.derivIdealSheafIterate_pow_le le_rfl (by omega)
  obtain ⟨R, maxInProof_118⟩ : ∃ R : ℕ, R = 384 * (r * r) * d * (2 * b + 1) * n * m + 1 := ⟨_, rfl⟩
  obtain ⟨A, toFinsetInProof_2⟩ : ∃ A : ℕ, A = 16 * n * b * m := ⟨_, rfl⟩
  have factorialInProof_189 : R ≤ jump G b := by
    have h7 : c ^ 7 ≤ G^[4] b := hG.derivIdealSheafIterate_pow_le le_rfl (by omega)
    refine hG.xLeEffectiveForm (n := 5) (by norm_num) (maxInProof_118 ▸ hG.succLeCastSucc (h7.trans' ?_))
    calc 384 * (r * r) * d * (2 * b + 1) * n * m ≤ c * (c * c) * c * c * c * c := by
          gcongr <;> omega
      _ = c ^ 7 := by ring
  have hAle : A ≤ jump G b := by
    refine hG.xLeEffectiveForm (n := 4) (by norm_num) (toFinsetInProof_2 ▸ h4.trans' ?_)
    calc 16 * n * b * m ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  have hNle : 192 * n * m * (d + 2) ≤ jump G b := by
    refine hG.xLeEffectiveForm (n := 4) (by norm_num) (h4.trans' ?_)
    calc 192 * n * m * (d + 2) ≤ c * c * c * c := by gcongr <;> omega
      _ = c ^ 4 := by ring
  refine ⟨R, A, factorialInProof_189, hAle, fun o ho => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0Impl : 0 < n := by omega
  refine existsLam_7 V (C := b + b + 1) (M := b) (inv_pos.mpr hm0)
    (fun o i j => ((sizeMax _ _).sizeIdentity_3 _ _).trans
      (by have := hV.aevalAevalInProof.value o i; have := hV.aevalAevalInProof.value o j; omega))
    hV.cardBound (by omega) ?_ ?_ o ?_
  · rw [le_mul_inv_iff₀ hm0, maxInProof_118]
    push_cast
    linarith
  · rw [div_inv_eq_mul, toFinsetInProof_2]
    push_cast
    exact le_of_eq (by ring)
  · have hs0 : 0 ≤ (V.X o).size := zero_le_one.trans (V.X o).oneLeMax
    have hNpos : 0 < 192 * n * m * (d + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hn0Impl) hm) (by omega)
    have hN : ((192 * n * m * (d + 2) : ℕ) : ℝ) ≤ (jump G b : ℕ) := by exact_mod_cast hNle
    have e : (m : ℝ)⁻¹ / (192 * n) / (d + 2) * V.J o = V.J o / ((192 * n * m * (d + 2) : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, le_div_iff₀ (by exact_mod_cast hNpos)]
    linarith [mul_le_mul_of_nonneg_right hN hs0]

end Arithmetic.CurveReduction

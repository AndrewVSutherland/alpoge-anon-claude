import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition
import P.AbcRelativeForms.TowerExponentBounds.MLePow

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)

namespace NumberFieldFinrankCondition_24

theorem valueNonneg_2 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem oneLeHeight {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) : 1 ≤ heightImpl c := by
  unfold heightImpl
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valueNonneg_2 (c k)]

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Arithmetic.V.EffectiveForm.Bounded g P) (hg : g ≤ g') :
    Arithmetic.V.EffectiveForm.Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem sizeBound_2 {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {g g' : ℕ} (h : 𝓛.CardNatAbsCondition g)
    (hg : g ≤ g') : 𝓛.CardNatAbsCondition g' :=
  ⟨h.1.trans hg, fun i => boundedDegree (h.2.1 i) hg, fun i => boundedDegree (h.2.2 i) hg⟩

theorem arithmeticOne {σ K : Type} [Field K] [NumberField K] {e e' : ℕ} {r r' : ℝ} {t : σ → K}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolynomialAevalCondition_2 e' r' t := by
  obtain ⟨H, hH, hdegImpl, hc, logHeightLeFinrank⟩ := h
  exact ⟨H, hH, hdegImpl.trans he, fun α => (hc α).trans hr, logHeightLeFinrank⟩

theorem xNeZeroTotalDegreeX {K : Type} [Field K] [NumberField K] {s e : ℕ} {r : ℝ} {t : Fin s → K} (i : Fin s)
    (hi : t i = 0) (he : 1 ≤ e) (hr : 0 ≤ r) : MvPolynomialAevalCondition_2 e r t := by
  classical
  refine ⟨X i, X_ne_zero i, by rw [totalDegree_X]; exact he, fun α => ?_, by simp [hi]⟩
  rw [coeff_X]
  split_ifs <;> simp [AbcStatement.ht, Height.logHeight₁_one, Height.logHeight₁_zero, hr]

theorem linearIndependentRow {k : Type} [Field k] {d : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0} {c : 𝓛.γ → k}
    {a : Fin d → k} {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvImpl : UnivDerivationCondition 𝓛 c a v) : LinearIndependent k v.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h0 := congrFun hg (𝓛.e j)
  simp only [Matrix.row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hvImpl.1, Pi.zero_apply] at h0
  simpa using h0

theorem subBound_2 {J A C : ℝ} {n s : ℕ} (hs : 0 < s) (hJ0Impl : 0 ≤ J) (hvImpl : J / (n + 2) ≤ A)
    (hC : 2 * (n + 2) * C ≤ J) : J / ((2 * (n + 2) : ℕ) : ℝ) ≤ s * A - C := by
  have hA0Impl : 0 ≤ A := le_trans (div_nonneg hJ0Impl (by positivity)) hvImpl
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsA : A ≤ s * A := le_mul_of_one_le_left hA0Impl hs1
  have hExpBound_9 : J / (n + 2) = J / (2 * (n + 2)) + J / (2 * (n + 2)) := by
    field_simp; ring
  have hCLeSetoidSmul : C ≤ J / (2 * (n + 2)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  push_cast
  linarith

theorem sumLePow_15 {ι : Type} [Fintype ι] (h : ι → ℝ) {C d : ℕ} {J : ℝ}
    (htermImpl : ∀ i, h i ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) (hcard : Fintype.card ι ≤ 2 * C) (hC : 6 ≤ C)
    (hD : 16 * d ^ 2 ≤ C) (hJImpl : 1 ≤ J) : ∑ i, h i ≤ ((C ^ 3 : ℕ) : ℝ) * J := by
  have hC' : (6 : ℝ) ≤ C := by exact_mod_cast hC
  have hD' : 16 * (d : ℝ) ^ 2 ≤ C := by exact_mod_cast hD
  have hcardImpl : (Fintype.card ι : ℝ) ≤ 2 * C := by exact_mod_cast hcard
  have hM0Impl : 0 ≤ (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C := by
    have : (0 : ℝ) ≤ J + 1 := by linarith
    positivity
  have h1 : (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * C * J / 8 :=
    calc (C : ℝ) * (d : ℝ) ^ 2 * (J + 1) ≤ C * (C / 16) * (2 * J) := by
          gcongr
          · linarith
          · linarith
      _ = C * C * J / 8 := by ring
  have h2 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 * J := by
    have hC3 : 6 * (C : ℝ) ^ 2 ≤ (C : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ (C : ℝ) ^ 2 := by positivity
      nlinarith
    nlinarith
  have h3 : 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1)) ≤ 2 * C * (C * C * J / 8) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  push_cast
  calc ∑ i, h i ≤ ∑ _i : ι, ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := Finset.sum_le_sum fun i _ => htermImpl i
    _ = (Fintype.card ι : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ 2 * (C : ℝ) * ((C : ℝ) * (d : ℝ) ^ 2 * (J + 1) + C) := mul_le_mul_of_nonneg_right hcardImpl hM0Impl
    _ ≤ (C : ℝ) ^ 3 * J := by nlinarith

theorem mulLeAdd_46 {G Q M : ℕ} {H S J : ℝ} (hG : G ≤ 2 ^ 2 ^ M) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hJImpl : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (G : ℝ) * H ≤ J / (Q + 1) := by
  have h1 : (((Q + 1) * G : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast addLePow_22 hG
  push_cast at h1 hJImpl
  rw [le_div_iff₀ (by positivity)]
  calc (G : ℝ) * H * (Q + 1) = ((Q : ℝ) + 1) * G * H := by ring
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * H := mul_le_mul_of_nonneg_right h1 hH
    _ ≤ ((Q : ℝ) + 2) ^ 2 ^ 2 ^ M * (H + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ J := hJImpl

theorem oneLePowLeMulOfOneLeRightLe {Q M : ℕ} {H S J : ℝ} (hH : 1 ≤ H) (hS : 0 ≤ S)
    (hJImpl : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) * (H + S) ≤ J) : (M : ℝ) ≤ J ∧ 1 ≤ J := by
  have hP : (M : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast mLePow Q M
  have hP1 : (1 : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hle : (((Q + 2) ^ 2 ^ 2 ^ M : ℕ) : ℝ) ≤ ((Q + 2) ^ 2 ^ 2 ^ M : ℕ) * (H + S) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  exact ⟨by linarith, by linarith⟩

end NumberFieldFinrankCondition_24

theorem hsizePowBound : AbcRelativeFixedDegreeCondition_2 := by
  intro hSLImpl hSubmoduleLeM hTB supportCoeff_37 factorialInProof_190 hCLeH_2 hGLeMul withTopInProof_4 htraceInProof k F _ _ _ _ _ d n L Q x₀ 𝓛 c hd hx0 hx1 hsize ofPowerSeriesInProof hs hL hContradiction
    hJImpl
  have toAffineInProof_5 : 6 ≤ factorialInProof_3 d := NumberFieldFinrankCondition_24.unfoldFactorialLe d
  have carrierInProof_16 : 16 * d ^ 2 ≤ factorialInProof_3 d := NumberFieldFinrankCondition_24.powBoundInProof_191 d
  have hMC : 4 * (n + 2) * factorialInProof_3 d ≤ factorialInProof_18 d n L := (NumberFieldFinrankCondition_24.addBound_61 d n L).2
  have hS0 : 0 ≤ logFinrank (2 ^ 2 ^ factorialInProof_18 d n L) k := le_trans zero_le_one ((hSLImpl k).2 _).1
  obtain ⟨argumentInProof_8, hJ1⟩ := NumberFieldFinrankCondition_24.oneLePowLeMulOfOneLeRightLe (NumberFieldFinrankCondition_24.oneLeHeight c) hS0 hJImpl
  have hJ0Impl : 0 ≤ ht x₀ := by linarith
  by_cases hz : ∃ i, lmulCharpoly k d x₀ (𝓛.e i) = 0
  · obtain ⟨i, hi⟩ := hz
    exact NumberFieldFinrankCondition_24.xNeZeroTotalDegreeX (t := lmulCharpoly k d x₀ ∘ 𝓛.e) i hi Nat.one_le_two_pow
      (div_nonneg hJ0Impl (by positivity))
  simp only [not_exists] at hz
  obtain ⟨v, hvImpl⟩ := hTB k d 𝓛 c _ ofPowerSeriesInProof
  obtain ⟨N, ξ, hN, hξ, hSphereMembership⟩ := withTopInProof_4 d
  have hg1 : 2 ^ 2 ^ L ≤ max (2 ^ 2 ^ L) (factorialInProof_3 d) := le_max_left _ _
  have hg2 : factorialInProof_3 d ≤ max (2 ^ 2 ^ L) (factorialInProof_3 d) := le_max_right _ _
  have hsize' := NumberFieldFinrankCondition_24.sizeBound_2 hsize hg1
  rcases supportCoeff_37 d k d _ N 𝓛 c _ v ξ le_rfl hsize' ofPowerSeriesInProof hvImpl fun i => NumberFieldFinrankCondition_24.boundedDegree (hξ i) hg2 with
    hrel | hHeightOneSpectrumAsIdeal
  ·
    have hlev := NumberFieldFinrankCondition_24.maxLePow_8 hSubmoduleLeM d n L
    exact NumberFieldFinrankCondition_24.arithmeticOne hrel hlev
      (NumberFieldFinrankCondition_24.mulLeAdd_46 hlev (by linarith [NumberFieldFinrankCondition_24.oneLeHeight c]) hS0 hJImpl)
  have hG := hSphereMembership k F x₀ 𝓛.s v hd hx0 hx1 (NumberFieldFinrankCondition_24.linearIndependentRow hvImpl) hHeightOneSpectrumAsIdeal
  obtain ⟨r, renameInProof_8, c', x, V, A, f, hr, hsr, hHc_3, hHc_2, hc', isIntegralInProof_181, hHr_2, hxf, hxP⟩ :=
    factorialInProof_190 k d _ (factorialInProof_3 d) N 𝓛 c _ v ξ (by omega) hg2 hsize' ofPowerSeriesInProof hvImpl hξ hz
  have hMulEqMulLeMulOfNonnegRight : 2 * ((n : ℝ) + 2) * (factorialInProof_3 d : ℝ) ≤ ht x₀ := by
    have h4 : ((4 * (n + 2) * factorialInProof_3 d : ℕ) : ℝ) ≤ (factorialInProof_18 d n L : ℝ) := by exact_mod_cast hMC
    push_cast at h4
    have : 0 ≤ ((n : ℝ) + 2) * (factorialInProof_3 d : ℝ) := by positivity
    nlinarith
  have hle : ht x₀ / ((2 * (n + 2) : ℕ) : ℝ) ≤ 𝓛.s * integralIdentityCoeffIdentity x₀ - factorialInProof_3 d :=
    NumberFieldFinrankCondition_24.subBound_2 hs hJ0Impl hContradiction hMulEqMulLeMulOfNonnegRight
  have hG' : FinitePlaceInfinitePlaceCondition x V (ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)) := by
    refine hGLeMul k (Fin 𝓛.s) _ _ f x V _ _ hle ?_
    have e1 : x ∘ f = fun i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0} => aeval (lmulCharpoly k d x₀) (ξ i) :=
      funext fun i => (hxf i).1
    have e2 : V.submatrix id f = Matrix.of fun b (i : {i // aeval (lmulCharpoly k d x₀) (ξ i) ≠ 0}) =>
        ∑ l, aeval (lmulCharpoly k d x₀) (pderiv l (ξ i)) * v b l := by
      ext b i
      simp [Matrix.submatrix_apply, (hxf i).2 b]
    rw [e1, e2]
    exact hG
  have htermImpl : ∀ l, ht (x l) ≤ (factorialInProof_3 d : ℝ) * (d : ℝ) ^ 2 * (ht x₀ + 1) + factorialInProof_3 d := by
    intro l
    obtain ⟨P, hP, hPx⟩ := hxP l
    rw [hPx]
    exact (hCLeH_2 k F d x₀ hd).2 _ P hP
  have hdd : d ≤ d ^ 2 := Nat.le_self_pow two_ne_zero d
  have hcard : Fintype.card (Fin 𝓛.s ⊕ Fin r) ≤ 2 * factorialInProof_3 d := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hsum := NumberFieldFinrankCondition_24.sumLePow_15 _ htermImpl hcard toAffineInProof_5 carrierInProof_16 hJ1
  have hC3 : 2 * factorialInProof_3 d ≤ factorialInProof_3 d ^ 3 := by
    have e : factorialInProof_3 d ^ 3 = factorialInProof_3 d * factorialInProof_3 d * factorialInProof_3 d := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.mul_le_mul toAffineInProof_5 toAffineInProof_5))
  have hrel := htraceInProof k (factorialInProof_3 d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) Q 𝓛.s r renameInProof_8 c' x V A (ht x₀) (by omega)
    (NumberFieldFinrankCondition_24.mulLePow_11 d n L hL) hs hr (by omega) hHc_3
    (NumberFieldFinrankCondition_24.sizeBound_2 hHc_2 (NumberFieldFinrankCondition_24.maxLePow_6 d L)) isIntegralInProof_181 (by rw [hc']; exact hJImpl) hsum hG'
  rw [hHr_2] at hrel
  exact hrel

end Arithmetic.RelativeForm

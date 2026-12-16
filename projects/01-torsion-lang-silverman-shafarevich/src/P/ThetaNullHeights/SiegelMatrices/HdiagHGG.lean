module
public import P.ThetaNullHeights.SiegelMatrices.Positivity
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module SizedThetaPresentations

namespace LiftSizedConditionCondition

private theorem boundedDegree {σ : Type} {s s' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded s P) (hs : s ≤ s') :
    Bounded s' P :=
  ⟨h.1.trans hs, h.2.trans (Nat.pow_le_pow_right (by norm_num) hs)⟩

private theorem hspanDiteTrue {σ : Type} {s s' : ℕ} {I : Ideal (MvPolynomial σ ℤ)} (h : EffectiveAlgebra.MvPolynomialTermMonomialIhaCases s I)
    (hs : s ≤ s') : EffectiveAlgebra.MvPolynomialTermMonomialIhaCases s' I := by
  obtain ⟨f, hf, hspanImpl⟩ := h
  refine ⟨fun j => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0, fun j => ?_, fun F hF => ?_⟩
  · by_cases hj : (j : ℕ) < s
    · simp only [hj, dite_true]
      exact ⟨(hf _).1, boundedDegree (hf _).2 hs⟩
    · simp only [hj, dite_false]
      exact ⟨I.zero_mem, by simp [Bounded]⟩
  · obtain ⟨a, ha⟩ := hspanImpl F hF
    obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hs
    have hsub : Ideal.span (Set.range f) ≤
        Ideal.span (Set.range fun j : Fin s' => if hj : (j : ℕ) < s then f ⟨j, hj⟩ else 0) := by
      apply Ideal.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨j, lt_of_lt_of_le j.2 hs⟩, by simp [j.2]⟩
    refine ⟨a, ?_⟩
    rw [hk, mul_pow, mul_comm, ← smul_smul]
    exact nsmul_mem (hsub ha) _

private theorem sizedInProof {𝒞 : Cone} {g : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g} {s s' : ℕ} (h : 𝓗.SizedImpl s) (hs : s ≤ s') :
    𝓗.SizedImpl s' where
  addLtCard := h.addLtCard.trans hs
  formsImpl := ⟨fun f => boundedDegree (h.formsImpl.1 f) hs, fun E => boundedDegree (h.formsImpl.2.1 E) hs,
    fun a e e' c => boundedDegree (h.formsImpl.2.2.1 a e e' c) hs, fun α => boundedDegree (h.formsImpl.2.2.2 α) hs⟩
  generated := hspanDiteTrue h.generated hs
  integral y := by
    obtain ⟨q, hq, hb, hI⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hs, fun k => boundedDegree (hb.2 k) hs⟩, hI⟩

private theorem valuationCondition_6 {𝒞 : Cone} {g : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g} {N s s' : ℕ} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {y : 𝒞.θ → L} {x : 𝒞.θ ⊕ 𝒞.η → L'} {a₀ : 𝒞.θ}
    {E₀ : Fin g → 𝓗.E} (h : 𝓗.ValuationCondition N s y x a₀ E₀) (hs : s ≤ s') : 𝓗.ValuationCondition N s' y x a₀ E₀ := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast hs
  have hr : (s : ℝ) * finrank ℚ L' ≤ s' * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg _)
  have hy : 0 ≤ Real.log |(discr L : ℝ)| + logHeight y + 1 := by
    have := logNonneg L
    have := logHeight_nonneg y
    linarith
  exact ⟨h.degree.trans hs, h.base, h.one, h.isOpen, h.ne_zero, h.injective, h.frames.trans (by linarith),
    h.submoduleInProof_202.trans (by linarith), fun D hD Ψ hΨ hh => le_trans (by linarith) (h.positive D hD Ψ hΨ hh),
    h.crossProductInProof.trans (by linarith), h.discriminant.trans (mul_le_mul_of_nonneg_right hs' hy)⟩

private theorem logBound_5 {G : ℕ → ℕ} (hG : V.EffectiveForm.ValuationCondition G) {g n M d s : ℕ} (hs : s ≤ G (g + M + G (g + M))) :
    G (G (s + powLeAdd g n + d) + G s + n) ≤ G^[11] (g + n + M + d) := by
  have hB : g + n + M + d + 2 ≤ G^[1] (g + n + M + d) := by
    rw [Function.iterate_one]; exact hG.addBound_4 _
  have h0 : g + M ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hd : d ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hn : n ≤ G^[0] (g + n + M + d) := by simp only [Function.iterate_zero, id]; omega
  have hg1 : g + 1 ≤ G^[1] (g + n + M + d) := by omega
  have hn1 : n + 1 ≤ G^[1] (g + n + M + d) := by omega
  have h1 : G (g + M) ≤ G^[1] (g + n + M + d) := hG.powBoundInProof_4 h0
  have h2 : g + M + G (g + M) ≤ G^[2] (g + n + M + d) := hG.add_memInProof (hG.up h0 (by norm_num)) h1
  have h3 : s ≤ G^[3] (g + n + M + d) := hs.trans (hG.powBoundInProof_4 h2)
  have hmarkedImpl : 100 ≤ G^[3] (g + n + M + d) := hG.up ((by norm_num : 100 ≤ 1000).trans (hG.powBoundInProof_7 _)) (by norm_num)
  have hsq : (g + 1) ^ 2 ≤ G^[3] (g + n + M + d) := by
    rw [sq]; exact hG.mulLeMax (i := 2) (hG.up hg1 (by norm_num)) (hG.up hg1 (by norm_num))
  have h4 : 100 * (g + 1) ^ 2 ≤ G^[4] (g + n + M + d) := hG.mulLeMax (i := 3) hmarkedImpl hsq
  have hN : powLeAdd g n ≤ G^[5] (g + n + M + d) := hG.mulLeMax (i := 4) h4 (hG.up hn1 (by norm_num))
  have h6Impl : s + powLeAdd g n ≤ G^[6] (g + n + M + d) := hG.add_memInProof (i := 5) (hG.up h3 (by norm_num)) hN
  have h7 : s + powLeAdd g n + d ≤ G^[7] (g + n + M + d) := hG.add_memInProof (i := 6) h6Impl (hG.up hd (by norm_num))
  have h8Impl : G (s + powLeAdd g n + d) ≤ G^[8] (g + n + M + d) := hG.powBoundInProof_4 h7
  have h4Impl : G s ≤ G^[4] (g + n + M + d) := hG.powBoundInProof_4 h3
  have h9Impl : G (s + powLeAdd g n + d) + G s ≤ G^[9] (g + n + M + d) := hG.add_memInProof (i := 8) h8Impl (hG.up h4Impl (by norm_num))
  have h10Impl : G (s + powLeAdd g n + d) + G s + n ≤ G^[10] (g + n + M + d) :=
    hG.add_memInProof (i := 9) h9Impl (hG.up hn (by norm_num))
  exact hG.powBoundInProof_4 h10Impl

private theorem logHeightLeLog (hL : ModelConditionCondition) {M₁ : ℕ → ℕ} {M₂ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : V.EffectiveForm.ValuationCondition G)
    (hC : ArithmeticAbelianHeightsCondition_130 G M₁) (hR : ArithmeticAbelianHeightsCondition_321 G) (hS : SizedCondition G) (hbelowInProof : ArithmeticAbelianHeightsCondition_381 G)
    (hP : SpaceBallCondition M₂ G) (hA : BelowCondition G) {g n M : ℕ} (hg : 2 ≤ g) (hM : 0 < M)
    (hdvd : M₁ g * M₂ g (powLeAdd g n) ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : CharZeroDerivationRankGermData g M → L}
    (hy : ArithmeticAbelianHeightsCondition i (expInProof M τ) y) :
    2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
      (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
  have hD := logNonneg L
  have hK : (0 : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
  by_cases hy0 : y = 0
  · rw [hy0, logHeight_zero]
    have : (0 : ℝ) ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    push_neg at h
    exact hy0 (funext h)
  set y₁ : CharZeroDerivationRankGermData g M → L := (y c₀)⁻¹ • y with hy₁
  have hh₁ : logHeight y₁ = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hc₀)
  have hp₁ : ArithmeticAbelianHeightsCondition i (expInProof M τ) y₁ := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ * i (y c₀), funext fun c => ?_⟩
    rw [hκ]
    simp only [hy₁, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [mul_assoc, mul_inv_cancel_left₀ ((map_ne_zero i).mpr hc₀)]
  have honeImpl : y₁ c₀ = 1 := by simp [hy₁, hc₀]
  have hM₁ : M₁ g ∣ M := (Dvd.intro _ rfl).trans hdvd
  have hM₂ : M₂ g (powLeAdd g n) ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  obtain ⟨hlev, hcone⟩ := (hC g hg).2 M hM hM₁
  obtain ⟨s, hs₀, hsle, T, hT⟩ := hcone (G (g + M))
  obtain ⟨R, primeCondition_23⟩ := hR g M hM (dvd_trans (by norm_num) hlev.2.2.1)
  have hRs : BoundedDegreeIsWeightedHomogeneous s R := fun a e e' =>
    ⟨fun c => ⟨boundedDegree ((primeCondition_23 a e e').1 c).1 hs₀, ((primeCondition_23 a e e').1 c).2⟩, (primeCondition_23 a e e').2⟩
  obtain ⟨f, -, -, -, hα⟩ := hT.valuationConditionIff
  choose instIsUltrametricDistMatrix U hU using fun α => (hα α).2
  have hUs : ∀ α, Bounded s (U α) ∧ ∃ n a : ℕ, n ∣ s.factorial ^ a ∧ T.cone.Δ α = n • U α := fun α =>
    ⟨(hU α).2.2.1, instIsUltrametricDistMatrix α, (hU α).1.choose, (hU α).1.choose_spec, (hU α).2.1⟩
  have hLogLeZ : (coneInProof_16 T R U).SizedImpl (G s) := hS g M s T R U hlev hT hRs hUs
  have primeFactorsInProof_7 : (coneInProof_16 T R U).ModelCondition := hL g M s T R U hlev hT hRs hUs
  obtain ⟨b, hb, hcol⟩ := hbelowInProof g M s T R U hlev hT hRs hUs
  obtain ⟨L', _, _, _, x, E₀, hgood⟩ := hP g M s T R U hlev hT hRs hUs (powLeAdd g n) hM₂ τ hτ L i y₁
    (T.hConeEquiv.symm c₀) hp₁ (by simpa using honeImpl)
  have hConeEqBy : (coneInProof_16 T R U).PrimeSubfieldCondition b (G (s + powLeAdd g n + finrank ℚ L) + G s + n) := by
    intro p _ hp
    exact hcol p (by omega)
  have hbelow := hA _ g n b T.cone (coneInProof_16 T R U) L L' (y₁ ∘ T.hConeEquiv) x (T.hConeEquiv.symm c₀) E₀
    (sizedInProof hLogLeZ (by omega)) primeFactorsInProof_7 (by omega) hConeEqBy (valuationCondition_6 hgood (by omega))
  beta_reduce at hbelow
  unfold BelowInProof at hbelow
  rw [logHeight_comp_equiv, hh₁] at hbelow
  have hc : (G (G (s + powLeAdd g n + finrank ℚ L) + G s + n) : ℝ) ≤ (G^[11] (g + n + M + finrank ℚ L) : ℕ) := by
    exact_mod_cast logBound_5 hG hsle
  linarith

end LiftSizedConditionCondition

open LiftSizedConditionCondition in
public theorem hdiagHGG : LiftSizedConditionCondition := by
  intro hdiag hL M₁ M₂ G G' hGG' hM₂ hC hR hS hbelowInProof hP hA g n
  have hG := hGG'.1
  rcases Nat.lt_or_ge g 2 with hg | hg
  · have hpos : 0 < M₁ 2 * M₂ 2 (powLeAdd 2 n) := Nat.mul_pos (hC 2 le_rfl).1 (hM₂ 2 (powLeAdd 2 n) le_rfl)
    interval_cases g
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have hD := logNonneg L
      have : (0 : ℝ) ≤ (((0 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| := by positivity
      have : (0 : ℝ) ≤ (G' (0 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      linarith
    · refine ⟨hpos, fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
      change M₁ 2 * M₂ 2 (powLeAdd 2 n) ∣ M at hdvd
      have hD := logNonneg L
      have he : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by positivity
      have hK0 : (0 : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        push_cast
        linarith
      obtain ⟨hs, hprodImpl⟩ := hdiag M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : CharZeroDerivationRankGermData 2 M → L :=
        (fun q : CharZeroDerivationRankGermData 1 M × CharZeroDerivationRankGermData 1 M => y q.1 * y q.2) ∘ toFunInvFun_7 M with hY
      have hY' : ArithmeticAbelianHeightsCondition i (expInProof M (matrixInProof_377 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [hprodImpl c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := logHeightLeLog hL hG hC hR hS hbelowInProof hP hA le_rfl hM hdvd hs hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have h1 : 2 + n + M + finrank ℚ L ≤ G^[1] (1 + n + M + finrank ℚ L) := by
        rw [Function.iterate_one]
        have := hG.addBound_4 (1 + n + M + finrank ℚ L)
        omega
      have hc : (G^[11] (2 + n + M + finrank ℚ L) : ℝ) ≤ (G' (1 + n + M + finrank ℚ L) : ℕ) := by
        exact_mod_cast hGG'.le (hG.powBoundInProof_32 11 h1) (by norm_num)
      have hk : (((2 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      have hk' : (((1 : ℕ) : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| =
          Real.log |(discr L : ℝ)| / 2 + 1 / (n + 1 : ℝ) * Real.log |(discr L : ℝ)| := by push_cast; ring
      rw [hk] at hb
      rw [hk']
      have h0 := logHeight_nonneg y
      linarith
  · simp only [max_eq_left hg]
    refine ⟨Nat.mul_pos (hC g hg).1 (hM₂ g _ hg), fun M hM hdvd τ hτ L _ _ i y hy => ?_⟩
    have hb := logHeightLeLog hL hG hC hR hS hbelowInProof hP hA hg hM hdvd hτ hy
    have hc : ((G^[11] (g + n + M + finrank ℚ L) : ℕ) : ℝ) ≤ (G' (g + n + M + finrank ℚ L) : ℕ) := by
      exact_mod_cast hGG'.le le_rfl (by norm_num)
    linarith

end Arithmetic.AbelianHeights.ThetaNullHeight

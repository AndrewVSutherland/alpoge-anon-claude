module
public import P.EffectiveHeightBounds.LinearRecurrences.PositivityFiniteWith

public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

theorem torsionBoundIdentity (C : ℕ → ℕ → ℕ) (hCF : IsSimpleRecurrenceNumberField) (zeroRe : NumberFieldTorsionBoundCondition)
    (hRS : NumberFieldInjectiveCondition_10) (hC : ComputableCondition_8 C) {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hu : IsSimpleRecurrence k H a u) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K) (L : ℕ),
      (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧ Module.finrank ℚ K ≤ k.factorial ∧ 0 < L ∧
      L ≤ torsionBound (Module.finrank ℚ K) ∧
      Real.log |(discr K : ℝ)| ≤ ((C k (Module.finrank ℚ K) * (1 + k * H) : ℕ) : ℝ) ∧
      ∀ r < L, ∃ (n : ℕ) (α e : Fin n → K), n ≤ k ∧ ArithmeticRothCondition α ∧
        (∀ s, e s ≠ 0) ∧ (∀ s, formHeightInProof (α s) ≤ torsionBoundInProof k H (Module.finrank ℚ K)) ∧
        (∀ s, formHeightInProof (e s) ≤ torsionBoundInProof k H (Module.finrank ℚ K)) ∧
        ∀ m, ((u (L * m + r) : ℤ) : ℂ) = arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m := by
  obtain ⟨K, fractionRingMvPolynomial_13, iN, σ, τ, β, γ, hdegImpl, hτ, hinj, hNeInProof, hadj, formHeightInProof_10, hform, formHeightInProof_12, hcf⟩ :=
    hCF k H a u hu
  obtain ⟨L, hL0Impl, hLbImpl, hBlockTriangularEqBy⟩ := zeroRe K
  refine ⟨K, fractionRingMvPolynomial_13, iN, σ, τ, L, hτ, hdegImpl, hL0Impl, hLbImpl, ?_, ?_⟩
  · refine (hC k (Module.finrank ℚ K) K rfl β hadj).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ C k (Module.finrank ℚ K) := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) h0
  · intro r hr
    obtain ⟨n, α, e, hnk, hnd, he, logHeightInProof_15, formHeightInProof_11, hidImpl⟩ :=
      hRS K k L H (arithmeticRoth_44 k H) β γ hinj hNeInProof hL0Impl hBlockTriangularEqBy formHeightInProof_10 formHeightInProof_12 r hr
    refine ⟨n, α, e, hnk, hnd, he, fun s => ?_, fun s => ?_, fun m => ?_⟩
    · have hk : 1 ≤ k := by have := s.isLt; omega
      have hN : L * H ≤ torsionBoundInProof k H (Module.finrank ℚ K) := by
        unfold torsionBoundInProof
        calc L * H ≤ torsionBound (Module.finrank ℚ K) * H := Nat.mul_le_mul_right _ hLbImpl
          _ ≤ arithmeticRoth_44        k H + torsionBound (Module.finrank ℚ K) * H + 1 := by omega
          _ ≤ k * (arithmeticRoth_44   k H + torsionBound (Module.finrank ℚ K) * H + 1) :=
            Nat.le_mul_of_pos_left _ hk
      refine (logHeightInProof_15 s).trans ?_
      exact_mod_cast hN
    · have hN : k * (arithmeticRoth_44 k H + L * H + 1) ≤ torsionBoundInProof k H (Module.finrank ℚ K) := by
        unfold torsionBoundInProof
        exact Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_right H hLbImpl; omega)
      refine (formHeightInProof_11 s).trans ?_
      exact_mod_cast hN
    · calc ((u (L * m + r) : ℤ) : ℂ) = σ ((u (L * m + r) : ℤ) : K) := (map_intCast σ _).symm
        _ = σ (∑ j, γ j * β j ^ (L * m + r)) := by rw [hcf]
        _ = σ (∑ s, e s * α s ^ m) := by rw [hidImpl m]
        _ = arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m := by
          simp [arithmeticRoth_38, map_sum, map_mul, map_pow]

theorem injectiveGt_29 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ)
    {α : Fin n → K} (hα : ArithmeticRothCondition α) : Function.Injective fun s => σ (α s) := by
  intro i j hij
  have h : α i = α j := σ.injective hij
  by_contra hNeInProof
  exact hα.2 i j hNeInProof 1 one_pos (by rw [h, div_self (hα.1 j), one_pow])

theorem normLeR_9 {K : Type} [Field K] {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (hn : 0 < n) :
    ∃ R : ℝ, (∃ s, ‖σ (α s)‖ = R) ∧ ∀ s, ‖σ (α s)‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun s => ‖σ (α s)‖)
  exact ⟨_, ⟨s, hs.symm⟩, fun t => Finset.le_sup' (fun s => ‖σ (α s)‖) (Finset.mem_univ t)⟩

theorem positivityThresholdWithRange_2 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : IsSimpleRecurrenceNumberField) (zeroRe : NumberFieldTorsionBoundCondition) (hRS : NumberFieldInjectiveCondition_10) (hRMembership : InjectiveUnivFilterCondition)
    (hCS : NumberFieldStarRingEndCondition_5 A) (realInProof_33 : UnivFilterCondition_8) (hC : ComputableCondition_8 C) :
    PositivityThresholdWith (rangeFactorial_5 A C) := by
  intro k H a u hu logHeightLeFinrank m₀ hm₀
  obtain ⟨K, fractionRingMvPolynomial_13, iN, σ, τ, L, hτ, hdegImpl, hL0Impl, hLbImpl, hD, hAevalIdentity_7⟩ :=
    torsionBoundIdentity C hCF zeroRe hRS hC hu
  obtain ⟨hFilterEventuallyAtTop, hPolynomialEqAeval⟩ := Filter.eventually_atTop.1 logHeightLeFinrank
  have hr : m₀ % L < L := Nat.mod_lt _ hL0Impl
  obtain ⟨n, α, e, hnk, hnd, he, logHeightInProof_15, formHeightInProof_11, hidImpl⟩ := hAevalIdentity_7 (m₀ % L) hr
  have hAddEqDivAddMod : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← hidImpl m]; simp
  have hArithmeticRothEqAdd : ∀ m, (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← hidImpl m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := hArithmeticRothEqAdd (m₀ / L)
    simp only [arithmeticRoth_38, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [← hAddEqDivAddMod]
    exact_mod_cast h.le
  obtain ⟨R, hR1, hR2Impl⟩ := normLeR_9 σ α hn
  have hIdealEqPosOfNeZero : 0 < R := by
    obtain ⟨s, hs⟩ := hR1
    rw [← hs, norm_pos_iff]
    exact (map_ne_zero σ).2 (hnd.1 s)
  have hV : ∀ m, (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => hRMembership n _ _ (injectiveGt_29 σ hnd) hW R m
  have hLtInProof_10 := fun m hm =>
    hCS K σ τ hτ n (torsionBoundInProof k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he logHeightInProof_15 formHeightInProof_11 hD hW R hR1 hR2Impl m hm
  have hq : rangeSup_2 A n (Module.finrank ℚ K) (torsionBoundInProof k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H)) ≤ m₀ / L := by
    have h1 := Finset.le_sup (f := fun n => rangeSup_2 A n (Module.finrank ℚ K)
      (torsionBoundInProof k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound d * ((Finset.range (k + 1)).sup
      (fun n => rangeSup_2 A n d (torsionBoundInProof k H d) (C k d * (1 + k * H))) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hdegImpl))
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hL0Impl).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul hLbImpl (Nat.succ_le_succ h1)).trans (h2.trans hm₀)
  by_contra hneg
  rw [not_le] at hneg
  have hArithmeticRothEqBy : (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [hArithmeticRothEqAdd, hAddEqDivAddMod]; exact_mod_cast hneg
  have hDominantPartEqBy : (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (hLtInProof_10 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 hArithmeticRothEqBy.le)
    · exact h.2
  obtain ⟨m', hm', hHmMax⟩ := realInProof_33 n _ _ R hIdealEqPosOfNeZero hV _ hDominantPartEqBy (max (m₀ / L) hFilterEventuallyAtTop)
  have hArithmeticRothEqBy_2 : (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (hLtInProof_10 m' (hq.trans ((le_max_left _ _).trans hm'))).2 with h | h
    · exact absurd h.2 (not_lt.2 hHmMax.le)
    · exact h.1
  rw [hArithmeticRothEqAdd] at hArithmeticRothEqBy_2
  have hbig : hFilterEventuallyAtTop ≤ L * m' + m₀ % L := by
    have := (le_max_right _ _).trans hm'
    have := Nat.le_mul_of_pos_left m' hL0Impl
    omega
  have := hPolynomialEqAeval _ hbig
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem positivityFiniteWithRangeFactorial (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : IsSimpleRecurrenceNumberField) (zeroRe : NumberFieldTorsionBoundCondition) (hRS : NumberFieldInjectiveCondition_10) (hRMembership : InjectiveUnivFilterCondition)
    (hCS : NumberFieldStarRingEndCondition_5 A) (smoothCurve_4 : NumberFieldStarRingEndCondition_4) (hC : ComputableCondition_8 C) :
    PositivityFiniteWith (rangeFactorial_3 A C) := by
  intro k H a u hu hMvPowerSeries_14 m₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨K, fractionRingMvPolynomial_13, iN, σ, τ, L, hτ, hdegImpl, hL0Impl, hLbImpl, hD, hAevalIdentity_7⟩ :=
    torsionBoundIdentity C hCF zeroRe hRS hC hu
  have hr : m₀ % L < L := Nat.mod_lt _ hL0Impl
  obtain ⟨n, α, e, hnk, hnd, he, logHeightInProof_15, formHeightInProof_11, hidImpl⟩ := hAevalIdentity_7 (m₀ % L) hr
  have hAddEqDivAddMod : L * (m₀ / L) + m₀ % L = m₀ := Nat.div_add_mod m₀ L
  have hW : ∀ m, (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m).im = 0 := by
    intro m; rw [← hidImpl m]; simp
  have hArithmeticRothEqAdd : ∀ m, (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m).re = u (L * m + m₀ % L) := by
    intro m; rw [← hidImpl m]; simp
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h := hArithmeticRothEqAdd (m₀ / L)
    simp only [arithmeticRoth_38, Finset.univ_eq_empty, Finset.sum_empty, Complex.zero_re] at h
    rw [hAddEqDivAddMod] at h
    have h' : (u m₀ : ℝ) < 0 := by exact_mod_cast hneg
    linarith
  obtain ⟨R, hR1, hR2Impl⟩ := normLeR_9 σ α hn
  have hV : ∀ m, (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R m).im = 0 :=
    fun m => hRMembership n _ _ (injectiveGt_29 σ hnd) hW R m
  have hLtInProof_10 := fun m hm =>
    hCS K σ τ hτ n (torsionBoundInProof k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H))
      α e hnd he logHeightInProof_15 formHeightInProof_11 hD hW R hR1 hR2Impl m hm
  set T := rangeSup_2 A n (Module.finrank ℚ K) (torsionBoundInProof k H (Module.finrank ℚ K))
      (C k (Module.finrank ℚ K) * (1 + k * H))
  set submoduleInProof_6 := torsionBoundFactorial n (Module.finrank ℚ K) (torsionBoundInProof k H (Module.finrank ℚ K))
  have hbound : L * (T + submoduleInProof_6 + 1) ≤ rangeFactorial_3 A C k H := by
    have h1 := Finset.le_sup (f := fun n => rangeSup_2 A n (Module.finrank ℚ K)
      (torsionBoundInProof k H (Module.finrank ℚ K)) (C k (Module.finrank ℚ K) * (1 + k * H)) +
        torsionBoundFactorial n (Module.finrank ℚ K) (torsionBoundInProof k H (Module.finrank ℚ K)))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hnk))
    have h2 := Finset.le_sup (f := fun d => torsionBound d * ((Finset.range (k + 1)).sup
      (fun n => rangeSup_2 A n d (torsionBoundInProof k H d) (C k d * (1 + k * H)) +
        torsionBoundFactorial n d (torsionBoundInProof k H d)) + 1))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hdegImpl))
    exact (Nat.mul_le_mul hLbImpl (Nat.succ_le_succ h1)).trans h2
  have hbig : rangeFactorial_3 A C k H < m₀ :=
    not_le.1 fun hle => not_le.2 hneg (hMvPowerSeries_14 m₀ hle)
  have hq : T ≤ m₀ / L := by
    refine Nat.le_of_succ_le ((Nat.le_div_iff_mul_le hL0Impl).2 ?_)
    rw [mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : T + 1 ≤ T + submoduleInProof_6 + 1)).trans (hbound.trans hbig.le)
  have hArithmeticRothEqBy : (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) (m₀ / L)).re < 0 := by
    rw [hArithmeticRothEqAdd, hAddEqDivAddMod]; exact_mod_cast hneg
  have hDominantPartEqBy : (univFilter_7 (fun s => σ (e s)) (fun s => σ (α s)) R (m₀ / L)).re < 0 := by
    rcases (hLtInProof_10 _ hq).2 with h | h
    · exact absurd h.1 (not_lt.2 hArithmeticRothEqBy.le)
    · exact h.2
  obtain ⟨m', hHmIdentity_2, hCoeRestrictScalars, hHmMax⟩ :=
    smoothCurve_4 K σ τ hτ n (torsionBoundInProof k H (Module.finrank ℚ K)) α e R hnd.1 logHeightInProof_15 formHeightInProof_11 hV ⟨_, hDominantPartEqBy⟩ T
  have hArithmeticRothEqBy_2 : (arithmeticRoth_38 (fun s => σ (e s)) (fun s => σ (α s)) m').re < 0 := by
    rcases (hLtInProof_10 m' hHmIdentity_2).2 with h | h
    · exact absurd h.2 (not_lt.2 hHmMax.le)
    · exact h.1
  rw [hArithmeticRothEqAdd] at hArithmeticRothEqBy_2
  have finsuppSingle_53 : L * m' + m₀ % L ≤ rangeFactorial_3 A C k H := by
    have h6Impl : L * m' + m₀ % L < L * (T + submoduleInProof_6 + 1) := by
      have h7 : L * (m' + 1) ≤ L * (T + submoduleInProof_6 + 1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at h7
      omega
    omega
  have := hMvPowerSeries_14 _ finsuppSingle_53
  have h' : (0 : ℝ) ≤ u (L * m' + m₀ % L) := by exact_mod_cast this
  linarith

theorem arithmeticRoth_101 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hCF : IsSimpleRecurrenceNumberField) (zeroRe : NumberFieldTorsionBoundCondition) (hRS : NumberFieldInjectiveCondition_10) (hRMembership : InjectiveUnivFilterCondition)
    (seqInProof : NumberFieldStarRingEndCondition_2) (scaleInProof_6 : NumberFieldCardCondition_7) (hunitInProof_7 : NumberFieldFormHeightCondition_2) (zeroRe_7 : ComputableConditionCondition_9)
    (hTR : ArithmeticRothCondition_20) (zeroRe_3 : ArithmeticRothCondition_40) (smoothCurve_4 : NumberFieldStarRingEndCondition_4) :
    LiftPositivityCondition A C := by
  intro hA hC
  have hCS := zeroRe_7 A seqInProof hRMembership scaleInProof_6 hunitInProof_7 hA
  exact ⟨positivityThresholdWithRange_2 A C hCF zeroRe hRS hRMembership hCS (zeroRe_3 hTR) hC,
    positivityFiniteWithRangeFactorial A C hCF zeroRe hRS hRMembership hCS smoothCurve_4 hC⟩

theorem hlength_2 (zeroRe_5 : ArithmeticRothCondition_33) (zeroRe : NumberFieldTorsionBoundCondition)
    (zeroRe_6 : ArithmeticRothCondition_41) (monicInProof_37 : NumberFieldFinrankCondition_86) (zeroRe_2 : NumberFieldFinrankCondition_102) (scaleInProof_6 : NumberFieldCardCondition_7)
    (hEqInProof_38 : SubmoduleSpanCondition_17) (hKW : ArithmeticRothCondition_12) (zeroRe_4 : ArithmeticRothCondition_34) (scaleInProof_5 : ArithmeticRothCondition_32)
    (integerInProof_17 : NumberFieldMatrixCondition_35) (hlength : MatrixPolynomialCondition_2) (realInProof_52 : NumberFieldMatrixCondition_30) (injectiveAlgebraMap_25 : NumberFieldPolynomialCondition_7) :
    NumberFieldStarRingEndCondition_4 :=
  zeroRe_5 zeroRe (zeroRe_6 monicInProof_37 zeroRe_2 scaleInProof_6) hEqInProof_38 hKW (zeroRe_4 scaleInProof_5 integerInProof_17 hlength realInProof_52 injectiveAlgebraMap_25 scaleInProof_6) scaleInProof_6

theorem arithmeticRoth_92 (hCF : IsSimpleRecurrenceNumberField) (zeroRe : NumberFieldTorsionBoundCondition)
    (hRS : NumberFieldInjectiveCondition_10) (hRMembership : InjectiveUnivFilterCondition) (seqInProof : NumberFieldStarRingEndCondition_2) (scaleInProof_6 : NumberFieldCardCondition_7)
    (hunitInProof_7 : NumberFieldFormHeightCondition_2) (zeroRe_7 : ComputableConditionCondition_9) (hTR : ArithmeticRothCondition_20) (zeroRe_3 : ArithmeticRothCondition_40)
    (smoothCurve_4 : NumberFieldStarRingEndCondition_4) (hIntegrableGtMul : ComputableCondition_47) : ComputablePositivityThresholdWith := by
  rintro ⟨A, hasCompactSupportInProof_5, hA⟩ C hCc hC
  obtain ⟨h1, h2⟩ := arithmeticRoth_101 (fun n e d t => A (n, e, d, t)) (fun n d => C (n, d))
    hCF zeroRe hRS hRMembership seqInProof scaleInProof_6 hunitInProof_7 zeroRe_7 hTR zeroRe_3 smoothCurve_4 hA hC
  obtain ⟨c1, c2⟩ := hIntegrableGtMul A C hasCompactSupportInProof_5 hCc
  exact ⟨_, _, c1, c2, h1, h2⟩

end Arithmetic.Roth.Subspace

import P.BombieriLangHeights.SearchProcedures.AlgebraicIndependentGtMvPower

noncomputable section

namespace Arithmetic.SearchHeights.GetDCondition_2

open MvPolynomial V.SchemeSetting

theorem sIdentity_4 {n : ℕ} (p : MvPolynomial ℕ ℤ) (w : ℕ → ℂ) (a : ℂ)
    (u : ℕ → MvPowerSeries (Fin n) ℂ)
    (hu : ∀ l, u l - MvPowerSeries.C (w l) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (h₀ : aeval (logGtRec a w) p = 0) (h₁ : aeval (logGtRec a w) (pderiv 0 p) ≠ 0) :
    ∃ b : MvPowerSeries (Fin n) ℂ, aeval (logGtRec b u) p = 0 ∧ MvPowerSeries.constantCoeff b = a := by
  set I : Ideal (MvPowerSeries (Fin n) ℂ) := Ideal.span (Set.range MvPowerSeries.X)
  have hI : ∀ c ∈ I, MvPowerSeries.constantCoeff c = 0 := by
    intro c hc
    refine (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 ?_ hc
    rintro _ ⟨l, rfl⟩
    simp
  have hw : ∀ l, MvPowerSeries.constantCoeff (u l) = w l := by
    intro l
    have := hI _ (hu l)
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  have hc : (⇑MvPowerSeries.constantCoeff ∘ logGtRec (MvPowerSeries.C a) u) = logGtRec a w := by
    funext l
    cases l with
    | zero => simp
    | succ l => exact hw l
  have hm : (⇑(Ideal.Quotient.mk I) ∘ logGtRec (MvPowerSeries.C a) u) =
      ⇑((Ideal.Quotient.mk I).comp MvPowerSeries.C) ∘ logGtRec a w := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact Ideal.Quotient.eq.2 (hu l)
  have h₁' : (aeval (logGtRec Polynomial.X fun l => Polynomial.C (u l)) p).eval (MvPowerSeries.C a) ∈
      I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, aevalIdentity_229, aevalIdentity_139, hm,
      ← aevalIdentity_139 ((Ideal.Quotient.mk I).comp MvPowerSeries.C), h₀, map_zero]
  have h₂' : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative
      (aeval (logGtRec Polynomial.X fun l => Polynomial.C (u l)) p)).eval (MvPowerSeries.C a))) := by
    refine IsUnit.map _ ?_
    rw [polynomialEqAeval_4, aevalIdentity_229, MvPowerSeries.isUnit_iff_constantCoeff,
      aevalIdentity_139, hc]
    exact isUnit_iff_ne_zero.2 h₁
  obtain ⟨b, hb, hb'⟩ := isRootMemI_2 I _ _ h₁' h₂'
  refine ⟨b, ?_, ?_⟩
  · rw [← aevalIdentity_229]
    exact hb
  · have := hI _ hb'
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this

theorem _root_.Arithmetic.SearchHeights.isDomainMvPowerSeries : GetDCondition_2 := by
  intro hC N T Q x hT hadmImpl hR
  classical
  have : IsDomain (MvPowerSeries (Fin T.length) ℂ) := NoZeroDivisors.to_isDomain _
  let t : Fin T.length → MvPowerSeries (Fin T.length) ℂ :=
    fun l => MvPowerSeries.C (x (T.get l)) + MvPowerSeries.X l
  let u : ℕ → MvPowerSeries (Fin T.length) ℂ := fun l => if h : l < T.length then t ⟨l, h⟩ else 0
  have hu : ∀ l, u l - MvPowerSeries.C (comapEqValuation T x l) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
    intro l
    by_cases h : l < T.length
    · have hp : comapEqValuation T x l = x (T.get ⟨l, h⟩) := by simp [comapEqValuation, h]
      simp only [u, h, ↓reduceDIte, hp, t, add_sub_cancel_left]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hp : comapEqValuation T x l = 0 := by simp [comapEqValuation, h]
      simp [u, h, hp]
  have hcu : (⇑MvPowerSeries.constantCoeff ∘ u) = comapEqValuation T x := by
    funext l
    by_cases h : l < T.length
    · simp [u, h, t, comapEqValuation]
    · simp [u, h, comapEqValuation]
  have oneLeExpExp : ∀ i, i < N → i ∉ T → ∃ b : MvPowerSeries (Fin T.length) ℂ,
      aeval (logGtRec b u) (SearchProcedure.val (X : ℕ → MvPolynomial ℕ ℤ) (Q.getD i [])) = 0 ∧ MvPowerSeries.constantCoeff b = x i := by
    intro i hi hiTImpl
    obtain ⟨h₀, h₁⟩ := (hR i hi).resolve_left hiTImpl
    rw [aevalEqC hC] at h₀
    rw [aevalEqC hC, searchProcedureTendstoBound hC] at h₁
    exact sIdentity_4 _ _ _ u hu h₀ h₁
  choose! φ hφ hφ' using oneLeExpExp
  let Φ : ℕ → MvPowerSeries (Fin T.length) ℂ := fun i =>
    if h : i ∈ T then t ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h⟩ else φ i
  have hGetIdentity : ∀ l : Fin T.length, Φ (T.get l) = t l := by
    intro l
    simp only [Φ, List.get_mem, ↓reduceDIte]
    exact congrArg t (Fin.ext (List.get_idxOf hT l))
  have hMonomialIdentity : comapEqValuation T Φ = u := by
    funext l
    by_cases h : l < T.length
    · rw [show u l = t ⟨l, h⟩ by simp [u, h], ← hGetIdentity]
      simp [comapEqValuation, h]
    · simp [comapEqValuation, u, h]
  have hconst : ∀ i < N, MvPowerSeries.constantCoeff (Φ i) = x i := by
    intro i hi
    by_cases hiTImpl : i ∈ T
    · simp only [Φ, hiTImpl, ↓reduceDIte, t, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero]
      exact congrArg x (List.idxOf_get _)
    · simp only [Φ, hiTImpl, ↓reduceDIte]
      exact hφ' i hi hiTImpl
  have := RingHom.ker_isPrime
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom
  obtain ⟨z, hz⟩ := countEqLinearMap (RingHom.ker
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom)
  have hz' : ∀ f : MvPolynomial ℕ ℤ, aeval z f = 0 ↔ aeval Φ f = 0 := by
    intro f
    rw [← MvPolynomial.aeval_map_algebraMap (A := ℚ) z f, hz, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]
  refine ⟨z, ?_, ?_, ?_⟩
  ·
    rw [FilterCondition, algebraicIndependent_iff]
    intro g hg
    have h : aeval Φ (rename T.get g) = 0 := by
      have := (hz (rename T.get g)).1 (by rw [aeval_rename]; exact hg)
      simpa using this
    rw [aeval_rename] at h
    have hΦ : Φ ∘ T.get = t := funext hGetIdentity
    rw [hΦ] at h
    exact (algebraicIndependent_iff.1 (algebraicIndependentGtMvPower fun l => x (T.get l))) g h
  ·
    intro i hi
    by_cases hiTImpl : i ∈ T
    · exact Or.inl hiTImpl
    have hAevalEqChart : Φ i = φ i := by simp [Φ, hiTImpl]
    refine Or.inr ⟨?_, ?_⟩
    · rw [aevalEqC hC, aevalIdentity_378, hz', ← aevalIdentity_378, hMonomialIdentity, hAevalEqChart]
      exact hφ i hi hiTImpl
    · rw [aevalEqC hC, aevalIdentity_378, Ne, hz', ← aevalIdentity_378, hMonomialIdentity, searchProcedureTendstoBound hC]
      intro h0
      have := congrArg MvPowerSeries.constantCoeff h0
      rw [aevalIdentity_139, map_zero, arithmeticSearchHeightsEq, hconst i hi, hcu] at this
      have h₂ := ((hR i hi).resolve_left hiTImpl).2
      rw [aevalEqC hC, searchProcedureTendstoBound hC] at h₂
      exact h₂ this
  ·
    intro f hf
    have h : aeval Φ (rename (Fin.val : Fin N → ℕ) f) = 0 := by
      rw [← hz', aeval_rename]
      exact hf
    have := congrArg MvPowerSeries.constantCoeff h
    rw [aevalIdentity_139, map_zero, aeval_rename] at this
    have hfunImpl : ((⇑MvPowerSeries.constantCoeff ∘ Φ) ∘ Fin.val) = fun i : Fin N => x i :=
      funext fun i => hconst i i.2
    rwa [hfunImpl] at this

end Arithmetic.SearchHeights.GetDCondition_2

module
public import P.BombieriLangHeights.ExplicitHeights.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives

variable {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}

private theorem aevalMemAdjoin {L : Type} [Field L] {σ : Type} (O : ValuationSubring L) (y : σ → L)
    (hy : ∀ i, y i ∈ O) (p : MvPolynomial σ ℤ) : aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hy i)

private theorem cDistinct_22 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (h : O.valuation c = 1) : c ≠ 0 ∧ c ∈ O ∧ c⁻¹ ∈ O := by
  refine ⟨?_, (O.valuation_le_one_iff c).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  · rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  · rw [map_inv₀, h, inv_one]

private theorem powIdentity_598 {L : Type} [Field L] (a x J J' : L) (hx : x ≠ 0) (hJImpl : J ≠ 0)
    (hJ' : J' ≠ 0) :
    a / (x ^ k * J ^ m) = a / (x ^ k * J' ^ m) * (J' / J) ^ m := by
  rw [div_pow]
  field_simp

theorem oneLeValuation_2 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

theorem valuationEqOne_44 {L : Type} [Field L] (O : ValuationSubring L) {c : L}
    (hc : c ≠ 0) (h : c ∈ O) (h' : c⁻¹ ∈ O) : O.valuation c = 1 :=
  le_antisymm ((O.valuation_le_one_iff c).2 h) (oneLeValuation_2 O hc h')

theorem matrixDetNeZero_8 (hF : EqnCondition_2 P m k u f) :
    ∃ I : Fin P.n → Fin t, P.matrixDet (u ∘ I) ≠ 0 := by
  obtain ⟨I, hI, -⟩ :=
    hF ⊤ 0 (fun _ => ValuationSubring.mem_top _) (fun _ => ValuationSubring.mem_top _)
  exact ⟨I, hI⟩

theorem matrixDetMemO_3 (hF : EqnCondition_2 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O)
    (I : Fin P.n → Fin t) (hI0 : P.matrixDet (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, P.matrixDet (u ∘ I') ≠ 0 →
      P.matrixDet (u ∘ I') / P.matrixDet (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.matrixDet (u ∘ I) ^ m) ∈ O := by
  obtain ⟨I', hI', hf, -⟩ := hF O b hQ hb
  rw [powIdentity_598 _ _ _ _ (P.x_ne b) hI0 hI']
  exact mul_mem (hf i) (pow_mem (hI I' hI') m)

theorem matrixDetDistinct_2 (hF : EqnCondition_2 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (I : Fin P.n → Fin t) (hI0 : P.matrixDet (u ∘ I) ≠ 0)
    (hI : ∀ I' : Fin P.n → Fin t, (∀ l, I' l ∈ U) → P.matrixDet (u ∘ I') ≠ 0 →
      P.matrixDet (u ∘ I') / P.matrixDet (u ∘ I) ∈ O) (i : Fin N) :
    f i / (P.x b ^ k * P.matrixDet (u ∘ I) ^ m) ∈ O ∨
      ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', hf, hu⟩ := hF O b hQ hb
  have hvImpl := hu ⟨j, valuationEqOne_44 O hj0 (aevalMemAdjoin O _ hb _) hj⟩
  by_cases hallImpl : ∀ l, I' l ∈ U
  · left
    rw [powIdentity_598 _ _ _ _ (P.x_ne b) hI0 hI']
    exact mul_mem (hf i) (pow_mem (hI I' hallImpl hI') m)
  · push Not at hallImpl
    obtain ⟨l, hl⟩ := hallImpl
    exact Or.inr ⟨I' l, hl, cDistinct_22 O (hvImpl l)⟩

theorem existsHIAbsurd (hF : EqnCondition_2 P m k u f) (O : ValuationSubring P.K)
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (b : Fin (P.M + 1)) (hb : ∀ i, P.x i / P.x b ∈ O) (j : Fin P.r)
    (hj0 : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0)
    (hj : (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ ∈ O)
    (U : Set (Fin t)) (hU : ∀ I : Fin P.n → Fin t, (∀ l, I l ∈ U) → P.matrixDet (u ∘ I) = 0) :
    ∃ l ∉ U, u l ≠ 0 ∧ u l ∈ O ∧ (u l)⁻¹ ∈ O := by
  obtain ⟨I', hI', -, hu⟩ := hF O b hQ hb
  have hvImpl := hu ⟨j, valuationEqOne_44 O hj0 (aevalMemAdjoin O _ hb _) hj⟩
  by_cases hallImpl : ∀ l, I' l ∈ U
  · exact absurd (hU I' hallImpl) hI'
  · push Not at hallImpl
    obtain ⟨l, hl⟩ := hallImpl
    exact ⟨I' l, hl, cDistinct_22 O (hvImpl l)⟩

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition

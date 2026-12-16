module
public import P.SmallPlaneModels.ChartEquations.Arithmetic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]

theorem canonicalHeightsEqDegree {D : Dv k L} (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ D.degree) :
    (canonicalHeights_2 D : ℤ) + genusImpl k L = D.degree + 1 := by
  obtain ⟨_, W, hW⟩ := valuationSubringIdentity_2 (k := k) (F := L)
  have hc := hW.canonInProof
  have hWD : canonicalHeights_2 (W - D) = 0 := by
    rw [canonicalHeights_2, botIdentity_4 (by rw [map_sub, hc.asIdealEqP.1]; omega), finrank_bot]
  have := hc D
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem WithZeroExpCondition.lamNeZero {A : Dv k L} {s : L} {P : valuationSubringInProof k L} (h : WithZeroExpCondition A s P) : s ≠ 0 := by
  rintro rfl
  unfold WithZeroExpCondition at h
  exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem valuationIdentityIff_6 {A : Dv k L} {s : L} (hs : s ≠ 0) {P : valuationSubringInProof k L} :
    WithZeroExpCondition A s P ↔ P.valuationIdentity s = -A P := by
  rw [WithZeroExpCondition, P.subtypeIdentity hs, WithZero.exp_inj, neg_eq_iff_eq_neg]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem subIff_34 {A : Dv k L} {s : L} (hs : s ∈ pImpl A) {P : valuationSubringInProof k L} :
    WithZeroExpCondition A s P ↔ s ∉ pImpl (A - mvPolynomialEqAeval P) :=
  ⟨fNotMemSub, withZeroIdentity_2 hs⟩

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem WithZeroExpCondition.mul {A B : Dv k L} {s t : L} {P : valuationSubringInProof k L} (h : WithZeroExpCondition A s P) (h' : WithZeroExpCondition B t P) :
    WithZeroExpCondition (A + B) (s * t) P := by
  unfold WithZeroExpCondition at *
  rw [map_mul, h, h', Finsupp.add_apply, WithZero.exp_add]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem WithZeroExpCondition.pow {A : Dv k L} {s : L} {P : valuationSubringInProof k L} (h : WithZeroExpCondition A s P) (m : ℕ) :
    WithZeroExpCondition ((m : ℤ) • A) (s ^ m) P := by
  unfold WithZeroExpCondition at *
  rw [map_pow, h, Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem cardIff_3 {A : Dv k L} {s : L} (hs : s ∈ pImpl A) (h0 : s ≠ 0) :
    ∃ Z : Finset (valuationSubringInProof k L), (Z.card : ℤ) ≤ A.degree ∧ ∀ P, P ∈ Z ↔ ¬WithZeroExpCondition A s P := by
  have hE := Finsupp.le_def.1 ((addIff_4 h0).1 hs)
  refine ⟨(natDegreeBound k s + A).support, ?_, fun P => ?_⟩
  · rw [← zero_add A.degree, ← pderivLeTotalDegree (k := k) s, ← map_add, Finsupp.degree_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hE P
    have := Finsupp.mem_support_iff.1 hP
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  · rw [Finsupp.mem_support_iff, valuationIdentityIff_6 h0, Finsupp.add_apply, valuationIdentityIdentity_3]
    exact not_congr ⟨fun h => by omega, fun h => by omega⟩

theorem linearMapIdentity_10 {D D₁ D₂ : Dv k L} {s s' : L} (hs : s ∈ pImpl D₁) (hs' : s' ∈ pImpl D₂)
    (h0 : s ≠ 0) (h0Impl : s' ≠ 0) (transcendentalAlgebraMap_9 : ∀ P, WithZeroExpCondition D₁ s P ∨ WithZeroExpCondition D₂ s' P)
    (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ (D - D₁ - D₂).degree) :
    pImpl D = (pImpl (D - D₁)).map (LinearMap.mulLeft k s) ⊔ (pImpl (D - D₂)).map (LinearMap.mulLeft k s') := by
  have hdegImpl {E : Dv k L} {t : L} (ht : t ∈ pImpl E) (ht0Impl : t ≠ 0) : 0 ≤ E.degree :=
    not_lt.1 fun h => ht0Impl (by simpa [botIdentity_4 h] using ht)
  have hle {E : Dv k L} {t : L} (ht : t ∈ pImpl E) : (pImpl (D - E)).map (LinearMap.mulLeft k t) ≤ pImpl D :=
    Submodule.map_le_iff_le_comap.2 fun f hf => by
      simpa using mulMemAdd_2 ht hf
  have hrank {E : Dv k L} {t : L} (ht0Impl : t ≠ 0) :
      finrank k ((pImpl (D - E)).map (LinearMap.mulLeft k t)) = AlgebraicFunctionFields.V.canonicalHeights_2 (D - E) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ ht0Impl) _).finrank_eq.symm
  have hinf : (pImpl (D - D₁)).map (LinearMap.mulLeft k s) ⊓ (pImpl (D - D₂)).map (LinearMap.mulLeft k s') ≤
      (pImpl (D - D₁ - D₂)).map (LinearMap.mulLeft k (s * s')) := by
    rintro x ⟨⟨f, hf, rfl⟩, ⟨f', hf', hx⟩⟩
    simp only [LinearMap.mulLeft_apply] at hx ⊢
    have he : f' / s = f / s' := by
      rw [div_eq_div_iff h0 h0Impl, mul_comm, hx, mul_comm]
    refine ⟨f' / s, withZeroIff.2 fun P => ?_, by rw [LinearMap.mulLeft_apply, ← hx]; field_simp⟩
    rcases transcendentalAlgebraMap_9 P with h | h
    · have e : (D - D₁ - D₂) P = (D - D₂) P - D₁ P := by simp only [Finsupp.sub_apply]; ring
      rw [e, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact withZeroIff.1 hf' P
    · rw [he, Finsupp.sub_apply, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact withZeroIff.1 hf P
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((pImpl (D - D₁)).map (LinearMap.mulLeft k s))
    ((pImpl (D - D₂)).map (LinearMap.mulLeft k s'))
  have hi := (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  rw [hrank h0, hrank h0Impl] at hsup
  have d₁ := hdegImpl hs h0
  have d₂ := hdegImpl hs' h0Impl
  have e := canonicalHeightsEqDegree hD
  simp only [map_sub] at hD
  have e₁ := canonicalHeightsEqDegree (D := D - D₁) (by rw [map_sub]; omega)
  have e₂ := canonicalHeightsEqDegree (D := D - D₂) (by rw [map_sub]; omega)
  have e₀ := canonicalHeightsEqDegree (D := D) (by omega)
  simp only [map_sub] at e e₁ e₂
  refine (Submodule.eq_of_le_of_finrank_le (sup_le (hle hs) (hle hs')) ?_).symm
  change AlgebraicFunctionFields.V.canonicalHeights_2 D ≤ _
  change _ ≤ AlgebraicFunctionFields.V.canonicalHeights_2 _ at hi
  omega

end Arithmetic.CurveReduction

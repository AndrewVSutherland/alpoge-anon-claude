import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem liftRangeBound : ArithmeticCondition_249 := by
  intro hC hK hS hB L Ω F _ _ _ _ _ _ b S V hb hV β hβ C t g g' ht
  have k := hK L Ω F b S V hb hV
  let R := subringInProof_143 V hC β C
  obtain ⟨s, s0, hs⟩ := hB L Ω F b S V hb hV β hβ C t g g' ht
  have lift : ∀ γ ∈ S.rangeBound, V.Germ b γ C → ∃ a ∈ V.Loc γ C, γ.2.valuationIdentity (V.red γ.1 a) = 1 ∧ V.v (S.topInProof γ).1 a < 1 := by
    intro γ hγ h
    obtain ⟨z, hz⟩ := hC.ratFunc_3 _ _ γ.2
    have h0 : γ.2.oneLeFinrank 0 z := Or.inr (by omega)
    obtain ⟨a, ha, h1, h2⟩ := h.lift z h0
    refine ⟨a, ha, h1 ▸ hz, (hV.polynomialIdentityEqZero _ _ ha.2.2).1 ?_⟩
    rw [h2 hγ, (γ.2.iffAlgebraMap hC h0).2 (Or.inr hz.ge), map_zero]
  obtain ⟨a, ha, oneMemPow, s2⟩ := lift β hβ g
  obtain ⟨a', ha', powBoundInProof, s1⟩ := lift _ (S.topMemRangeBound.2 hβ) g'
  rw [locIdentity_21] at ha'
  rw [S.hTopIdentity] at s1
  have smImpl : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
  have keep : ∀ (i) (y z : F), V.v i y ≤ 1 → V.v i z < 1 → V.red i (y - z) = V.red i y := fun i y z h1 h2 => by
    rw [hV.redIdentity h1 h2.le, (hV.polynomialIdentityEqZero _ _ h2.le).2 h2, sub_zero]
  obtain ⟨c, c0, c1, hc⟩ : ∃ c : Ω, c ≠ 0 ∧ b c < 1 ∧ V.v β.1 (a * a') ≤ b c ∧ V.v (S.topInProof β).1 (a * a') ≤ b c := by
    obtain ⟨c₁, h1⟩ := (k.offDiagInProof β.1).2 (a * a')
    obtain ⟨c₂, h2⟩ := (k.offDiagInProof (S.topInProof β).1).2 (a * a')
    have p : a * a' ≠ 0 := mul_ne_zero (by rintro rfl; simp [k.zero, PlaceImpl.valuationEqWithZero] at oneMemPow)
      (by rintro rfl; simp [k.zero, PlaceImpl.valuationEqWithZero] at powBoundInProof)
    rcases le_total (b c₁) (b c₂) with h | h
    · exact ⟨c₂, by rintro rfl; exact p (by simpa using h2), h2 ▸ smImpl _ _ _ s2 ha'.2.2, h1 ▸ h, h2.le⟩
    · exact ⟨c₁, by rintro rfl; exact p (by simpa using h1), h1 ▸ mul_comm a a' ▸ smImpl _ _ _ s1 ha.2.1, h1.le, h2 ▸ h⟩
  have toAffinePoint : 0 < b c := by simpa [pos_iff_ne_zero] using c0
  have cp : ∀ n : ℕ, b (c ^ (n + 1)) < 1 := fun n => by rw [map_pow]; exact pow_lt_one₀ zero_le c1 n.succ_ne_zero
  have step : ∀ n : ℕ, ∃ x ∈ V.Loc β C, ∃ y ∈ V.Loc β C, β.2.valuationIdentity (V.red β.1 x) = 1 ∧ V.v (S.topInProof β).1 x < 1 ∧
      (S.topInProof β).2.valuationIdentity (V.red (S.topInProof β).1 y) = 1 ∧ V.v β.1 y < 1 ∧ ∃ e : Ω, ∃ r ∈ V.Loc β C,
        x * y = algebraMap Ω F e + algebraMap Ω F (c ^ (n + 1)) * r := by
    intro n
    induction n with
    | zero =>
      refine ⟨a, ha, a', ha', oneMemPow, s2, powBoundInProof, s1, 0, a * a' / algebraMap Ω F c, ⟨fun x hx => ?_, ?_, ?_⟩, ?_⟩
      · simpa [div_eq_mul_inv] using x.algebraMapInProof_3 hC.unfoldVAdd ((R.mul_mem ha ha').1 x hx) (x.algebraMapInProof_4 hC.ratFunc c⁻¹)
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ toAffinePoint).2 hc.1
      · rw [map_div₀, hV.ext]; exact (div_le_one₀ toAffinePoint).2 hc.2
      · rw [map_zero, zero_add, zero_add, pow_one, mul_div_cancel₀ _ (by simpa using c0)]
    | succ n ih =>
      obtain ⟨x, hx, y, hy, p1, p2, p3Impl, primrecGtPair, e, r, hr, he⟩ := ih
      obtain ⟨e', -, r₁, h₁, r₂, h₂, hspImpl⟩ := hS L Ω F b S V hb hV β hβ C g g' x hx y hy p1 p2 p3Impl primrecGtPair r hr
      have cm := algebraMapMemLoc V hC hV β C (cp n).le
      have q : ∀ i z, V.v i z ≤ 1 → V.v i (algebraMap Ω F (c ^ (n + 1)) * z) < 1 := fun i z h =>
        smImpl _ _ _ ((hV.ext _ _).trans_lt (cp n)) h
      refine ⟨_, R.sub_mem hx (R.mul_mem cm h₂), _, R.sub_mem hy (R.mul_mem cm h₁), ?_,
        Valuation.map_sub_lt _ p2 (q _ _ h₂.2.2), ?_, Valuation.map_sub_lt _ primrecGtPair (q _ _ h₁.2.1), e + c ^ (n + 1) * e',
        _, R.mul_mem (R.pow_mem (algebraMapMemLoc V hC hV β C c1.le) n) (R.mul_mem h₁ h₂), ?_⟩
      · rwa [keep _ _ _ hx.2.1 (q _ _ h₂.2.1)]
      · rwa [keep _ _ _ hy.2.2 (q _ _ h₁.2.2)]
      · simp only [map_add, map_mul, map_pow] at he ⊢
        linear_combination he + algebraMap Ω F c ^ (n + 1) * hspImpl
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one s0 c1
  obtain ⟨x, hx, y, hy, p1, p2, p3Impl, -, e, r, hr, he⟩ := step n
  have y1Impl : V.v (S.topInProof β).1 y = 1 := (hV.redIff hy.2.2).2 fun h => by simp [h, PlaceImpl.valuationEqWithZero] at p3Impl
  have lt : b (c ^ (n + 1)) < V.v (S.topInProof β).1 x := by
    rw [map_pow]
    exact ((pow_le_pow_of_le_one zero_le c1.le n.le_succ).trans_lt hn).trans_le (hs x hx p1)
  have be : b e = V.v (S.topInProof β).1 x := by
    have h1 : V.v (S.topInProof β).1 (algebraMap Ω F (c ^ (n + 1)) * r) < V.v (S.topInProof β).1 (x * y) := by
      rw [map_mul, map_mul, y1Impl, mul_one, hV.ext]
      exact (mul_le_of_le_one_right zero_le hr.2.2).trans_lt lt
    have h2 := Valuation.map_sub_eq_of_lt_left _ h1
    rwa [map_mul, y1Impl, mul_one, he, add_sub_cancel_right, hV.ext] at h2
  have e0 : 0 < b e := be ▸ zero_le.trans_lt lt
  have e1 : e ≠ 0 := by simpa [pos_iff_ne_zero] using e0
  have κ : b (c ^ (n + 1) / e) < 1 := by rw [map_div₀, div_lt_one₀ e0, be]; exact lt
  set u := 1 + algebraMap Ω F (c ^ (n + 1) / e) * r with hu
  have q : ∀ i, V.v i r ≤ 1 → V.v i u = 1 ∧ V.red i u = 1 := fun i h => by
    have h1 := smImpl i _ _ ((hV.ext _ _).trans_lt κ) h
    exact ⟨Valuation.map_one_add_of_lt _ h1, by
      rw [hu, hV.polynomialIdentityIdentity_2 _ _ _ (by simp) h1.le, (hV.polynomialIdentityEqZero _ _ h1.le).2 h1, add_zero, k.one]⟩
  have mulNotMemNonunits : u ∈ V.Loc β C := R.add_mem R.one_mem (R.mul_mem (algebraMapMemLoc V hC hV β C κ.le) hr)
  have u0 : u ≠ 0 := fun h => by simpa [h] using (q _ hr.2.1).1
  have lamGt : u⁻¹ ∈ V.Loc β C := ⟨fun z hz => z.inrOrderIdentity hC u0 ((z.valuationIdentityIff_2 hC u0 (mulNotMemNonunits.1 z hz)).1 fun h => by
    simpa [h, ValuationRedRedData.ev, (q _ hr.2.1).2, PlaceImpl.valuationEqOne _ hC] using (g.value u mulNotMemNonunits).2 z hz),
    by simp [(q _ hr.2.1).1], by simp [(q _ hr.2.2).1]⟩
  refine ⟨x, hx, _, R.mul_mem hy lamGt, p1, ?_, e, e1, be ▸ p2, ?_⟩
  · rwa [hV.polynomialIdentityIdentity _ _ _ hy.2.2 lamGt.2.2, hV.redIdentity_2 (q _ hr.2.2).1, (q _ hr.2.2).2, inv_one, mul_one]
  · rw [← mul_assoc, mul_inv_eq_iff_eq_mul₀ u0, he, hu, mul_add, mul_one, ← mul_assoc, ← map_mul,
      mul_div_cancel₀ _ e1]

end Arithmetic.FunctionFieldCurves.NodalReduction

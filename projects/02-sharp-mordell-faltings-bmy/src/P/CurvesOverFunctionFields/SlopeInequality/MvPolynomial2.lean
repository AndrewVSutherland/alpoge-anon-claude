import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem mvPolynomialInProof_114 : ArithmeticValuationCondition_2 := by
  intro hc hK hSK extInProof_4 k F _ _ _ _ X hg Q
  have hM := hc.unfoldVAdd
  have hA := hc.addValuationWithTop
  have hC := hc.ratFunc
  have hV := hc.ratFunc_2
  have hK0 : ∀ P', Q.AlgebraMapCondition_6 P' → Q.Y.K P' = 0 := fun P' hm => ((hSK k F X hg Q).2 P' hm).1
  have uniq : ∀ Δ₁ Δ₂ : PlaceImpl Q.Φ Q.G, Q.ZModRangeCondition Δ₁ → Q.ZModRangeCondition Δ₂ → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h₁ h₂
    by_contra hNeInProof
    have hm₁ : ∀ f, Δ₁.oneLeFinrank 0 (Q.j f) := h₁.1
    have hm₂ : ∀ f, Δ₂.oneLeFinrank 0 (Q.j f) := h₂.1
    obtain ⟨E, hE⟩ : ∃ E : EqnLocallyOpensToBaseData Q.Φ Q.G, E = (3 : ℤ) • Q.Y.K - Finsupp.single Δ₂ 1 := ⟨_, rfl⟩
    have hg' : (2 : ℤ) ≤ genusImpl Q.Φ Q.G := by rw [Q.genusIdentity]; exact_mod_cast hg
    have hdegImpl : 2 * (genusImpl Q.Φ Q.G : ℤ) ≤ E.asIdealEqP := by
      rw [hE, aevalLeTotalDegree, mulIdentity_59, finsuppEqMul, hc.ratFunc_7 _ _ Q.Y]
      linarith
    obtain ⟨q, hCoeffEqPolynomial, hq0Impl, hQMembership_3⟩ := ((hK Q.Φ Q.G Q.Y).2 E).2.2.2.2.1 hdegImpl Δ₁
    have monicInProof_35 : E Δ₂ = -1 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₂ h₂.1, Finsupp.single_eq_same]
      norm_num
    have hCoeffMemExpBound : E Δ₁ = 0 := by
      rw [hE, Finsupp.sub_apply, Finsupp.smul_apply, hK0 Δ₁ h₁.1, Finsupp.single_eq_of_ne hNeInProof]
      norm_num
    have hq3 : q ∈ Q.Y.R 3 0 := by
      refine withZeroExpLeExpLe hc.placeCondition ?_ hCoeffEqPolynomial
      rw [Finsupp.le_def]
      intro P
      have h0 : (0 : ℤ) ≤ Finsupp.single Δ₂ 1 P := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      rw [hE, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero]
      linarith
    rw [(extInProof_4 k F X hg Q).2.2 3 (by norm_num)] at hq3
    have keyImpl : ∀ g ∈ Submodule.span Q.Φ (Q.j '' X.R 3 0), Δ₁.oneLeFinrank 0 g ∧ Δ₂.oneLeFinrank 0 g ∧ Δ₁.val g = Δ₂.val g := by
      intro g hgs
      induction hgs using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨hm₁ f, hm₂ f, by rw [h₁.2 f, h₂.2 f]⟩
      | zero =>
        have e₁ := Δ₁.algebraMapEqC hM hA hC hV 0
        have e₂ := Δ₂.algebraMapEqC hM hA hC hV 0
        rw [map_zero] at e₁ e₂
        exact ⟨Δ₁.inlInProof_5 0, Δ₂.inlInProof_5 0, by rw [e₁, e₂]⟩
      | add x y _ _ hx hy =>
        exact ⟨hA _ _ Δ₁ 0 _ _ hx.1 hy.1, hA _ _ Δ₂ 0 _ _ hx.2.1 hy.2.1, by
          rw [Δ₁.addNePadicValRat hM hA hC hV hx.1 hy.1, Δ₂.addNePadicValRat hM hA hC hV hx.2.1 hy.2.1, hx.2.2, hy.2.2]⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        have g₁ := Δ₁.algebraMapInProof_4 hC c
        have g₂ := Δ₂.algebraMapInProof_4 hC c
        refine ⟨by simpa using Δ₁.algebraMapInProof_3 hM g₁ hx.1, by simpa using Δ₂.algebraMapInProof_3 hM g₂ hx.2.1, ?_⟩
        rw [Δ₁.algebraMapInProof_2 hM hA hC hV g₁ hx.1, Δ₂.algebraMapInProof_2 hM hA hC hV g₂ hx.2.1, Δ₁.algebraMapEqC hM hA hC hV,
          Δ₂.algebraMapEqC hM hA hC hV, hx.2.2]
    have key := keyImpl q hq3
    have hgeImpl := (hc.placeCondition _ _ E q).1 hCoeffEqPolynomial
    have h2 : Δ₂.oneLeFinrank 1 q := by have := hgeImpl Δ₂; rwa [monicInProof_35, neg_neg] at this
    have hv2Impl : Δ₂.val q = 0 := Δ₂.aevalEqC hM hA hC hV (by rwa [map_zero, sub_zero])
    have h1 := Δ₁.algebraMapInProof_8 hV key.1
    rw [key.2.2, hv2Impl, map_zero, sub_zero, Δ₁.valuationIdentityIff hq0Impl] at h1
    rw [hCoeffMemExpBound, add_zero] at hQMembership_3
    omega
  let φ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
  let ev := Algebra.TensorProduct.productMap (AlgHom.id k Q.Φ) Q.i
  let ψ := AlgEquiv.ofInjective φ Q.inj
  let evalEqZero_5 : φ.range.toSubring →+* Q.Φ := ev.toRingHom.comp (ψ.symm : φ.range →+* Q.Φ ⊗[k] F)
  have hφ : ∀ (c : Q.Φ) (f : F), φ (c ⊗ₜ f) = algebraMap Q.Φ Q.G c * Q.j f := fun c f => by
    simp [φ, Algebra.TensorProduct.productMap_apply_tmul]
  have logHeightLeFinrank : ∀ (c : Q.Φ) (f : F), ev (c ⊗ₜ f) = c * Q.i f := fun c f => by
    simp [ev, Algebra.TensorProduct.productMap_apply_tmul]
  have hI : RingHom.ker evalEqZero_5 ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hAevalEqBy : ∀ x, φ x ∈ φ.range.toSubring := fun x => AlgHom.mem_range_self φ x
  have hdiff : ∀ f : F, Q.j f - algebraMap Q.Φ Q.G (Q.i f) ∈ B.nonunits := by
    intro f
    refine hIB ⟨ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1), ?_, ?_⟩
    · show ev (ψ.symm (ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1))) = 0
      rw [AlgEquiv.symm_apply_apply, map_sub, logHeightLeFinrank, logHeightLeFinrank, one_mul, map_one, mul_one, sub_self]
    · show ((ψ (1 ⊗ₜ f - Q.i f ⊗ₜ 1) : φ.range) : Q.G) = _
      rw [AlgEquiv.ofInjective_apply, map_sub, hφ, hφ, map_one, one_mul, map_one, mul_one]
  have hValuationEqBy_6 : ∀ f : F, Q.j f ∈ B := fun f => by
    have := hAB (hAevalEqBy (1 ⊗ₜ f))
    rwa [hφ, map_one, one_mul] at this
  have hCBound_2 : ∀ c : Q.Φ, algebraMap Q.Φ Q.G c ∈ B := fun c => by
    have := hAB (hAevalEqBy (c ⊗ₜ 1))
    rwa [hφ, map_one, mul_one] at this
  have hNeInProof : B ≠ ⊤ := by
    intro htop
    have h := (B.mem_nonunits_iff_or).1 (hdiff X.x)
    rw [htop] at h
    rcases h with h | h
    · have := congrArg Q.Y.D h
      rw [map_sub, ← Q.frame.1, Q.Y.hD, Derivation.map_algebraMap, sub_zero, map_zero] at this
      exact one_ne_zero this
    · exact h (ValuationSubring.mem_top _)
  let Δ : PlaceImpl Q.Φ Q.G := ⟨B, hCBound_2, hNeInProof⟩
  have hByIdentity_404 : ∀ x ∈ B.nonunits, Δ.oneLeFinrank 1 x := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    have hxB : x ∈ B := (B.valuation_le_one_iff x).1 ((B.mem_nonunits_iff.1 hx).le)
    have hinv : x⁻¹ ∉ B := ((B.mem_nonunits_iff_or).1 hx).resolve_left hx0
    have h0 : 0 ≤ Δ.valuationIdentity x := (Δ.valuationIdentityIff hx0).1 ((hc.placeCondition_2 _ _ Δ x).1 hxB)
    right
    by_contra hlt
    have hx1 : Δ.valuationIdentity x⁻¹ = 0 := by rw [Δ.orderIdentity hM hx0]; omega
    exact hinv ((hc.placeCondition_2 _ _ Δ x⁻¹).2 (Or.inr hx1.symm.le))
  have hΔ : Q.ZModRangeCondition Δ := by
    refine ⟨fun f => (hc.placeCondition_2 _ _ Δ (Q.j f)).1 (hValuationEqBy_6 f), fun f => Δ.aevalEqC hM hA hC hV (hByIdentity_404 _ (hdiff f))⟩
  exact ⟨Δ, hΔ, fun Δ' h' => uniq Δ' Δ h' hΔ⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality

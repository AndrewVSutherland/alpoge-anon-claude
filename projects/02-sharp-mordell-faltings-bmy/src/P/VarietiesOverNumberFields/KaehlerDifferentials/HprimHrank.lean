module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField MvPolynomial SchemeToBaseSpecToBaseData

private theorem aevalEqAlgebraMap_3 {n : ℕ} {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] {φ : MvPolynomial (Fin n) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : K)
    (y : Fin n → K) : aeval (fun i => c * y i) φ = c ^ e * aeval y φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.1 hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

private theorem genericPointNotMemSupport {k : Type} [Field k] (V : SchemeToBaseSpecToBaseData k)
    {D : V.X.IdealSheafData} (hD : IsStrictNormalCrossingsDivisor D) : genericPoint V.X ∉ D.support := by
  obtain ⟨-, U, hU, n, f, J, ⟨-, hdim⟩, hJImpl⟩ := hD (genericPoint V.X)
  have hn : n = 0 := by
    have h0 : ringKrullDim (V.X.presheaf.stalk (genericPoint V.X)) = 0 :=
      ringKrullDim_eq_zero_of_field V.X.functionField
    rw [h0] at hdim
    exact_mod_cast hdim
  subst hn
  rw [Finset.eq_empty_of_isEmpty J, Finset.prod_empty, Ideal.span_singleton_one] at hJImpl
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hU, Scheme.mem_zeroLocus_iff]
  intro h
  exact h 1 (by rw [SetLike.mem_coe, hJImpl]; exact Submodule.mem_top)
    (by rwa [V.X.basicOpen_of_isUnit isUnit_one])

private theorem aevalNeZero_42 (hoff : NumberFieldIdealSheafDataCondition_10) (hlift : NumberFieldIdealSheafDataCondition_14)
    {k : Type} [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    {D : V.X.IdealSheafData} (hD : IsStrictNormalCrossingsDivisor D) {θ : 𝓞 k} (hθ : θ ≠ 0)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) {r : ℕ}
    (g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ)
    (hspanImpl : ∀ G e, G.IsHomogeneous e → V.SupportChartCondition θ D G →
      G ∈ Ideal.span (Set.range g)) :
    ∃ j, aeval (V.isHomogeneousEqEval_2 θ) (g j) ≠ 0 := by
  obtain ⟨G, e, hG, mDifferentiableAt, hunit⟩ := hoff k V D _ (genericPointNotMemSupport V hD)
  obtain ⟨b, hb⟩ := V.hChartMembership (genericPoint V.X)
  obtain ⟨c, hc, rangeConst⟩ := hunit b hb
  obtain ⟨N, L, hN, hL⟩ := hlift k V D θ hθ hgen
  obtain ⟨g', hHg_4, hHg_8, hg'⟩ := hL G e hG mDifferentiableAt b
  have hBaseMembership : aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k)) ≠ 0 := by
    rw [← rangeConst]
    exact (hc.map _).ne_zero
  have hb0Impl : V.coord b / V.coord 0 ≠ 0 := div_ne_zero (V.coordNeZero b) (V.coordNeZero 0)
  have evalEqNatDegree : (fun i => V.coord i / V.coord 0) =
      fun i => V.coord b / V.coord 0 * (V.coord i / V.coord b) := by
    funext i
    field_simp [V.coordNeZero i, V.coordNeZero b, V.coordNeZero 0]
  have hvalImpl : aeval (V.isHomogeneousEqEval_2 θ) g' = N * (V.coord b / V.coord 0) ^ L *
      ((V.coord b / V.coord 0) ^ e *
        aeval (fun i => V.coord i / V.coord b) (G.map (algebraMap (𝓞 k) k))) := by
    rw [← aevalEqAlgebraMap_3 (hG.map _), ← evalEqNatDegree]
    exact hg' V.K _
  have hNeInProof : aeval (V.isHomogeneousEqEval_2 θ) g' ≠ 0 := by
    rw [hvalImpl]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hN.ne') (pow_ne_zero _ hb0Impl))
      (mul_ne_zero (pow_ne_zero _ hb0Impl) hBaseMembership)
  by_contra h
  push Not at h
  have hle : Ideal.span (Set.range g) ≤ RingHom.ker (aeval (R := ℤ) (V.isHomogeneousEqEval_2 θ)) :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.2 (h j))
  exact hNeInProof (RingHom.mem_ker.1 (hle (hspanImpl g' (e + L) hHg_4 hHg_8)))

theorem hprimHrank : ArithmeticSchemeSettingCondition_30 := by
  intro hprim hprimHrank_2 hrank hderImpl hoff hlift hfin k _ _ V D hD
  obtain ⟨θ, hθ, hgen⟩ := hprim k
  obtain ⟨r, g, deg, hhom, hvan, hspanImpl⟩ := hfin k V D θ
  exact ⟨⟨θ, hθ, hgen, hprimHrank_2 k V θ hθ hgen,
    Classical.choice (hderImpl k V.K V.dim (hrank k V)), r, g, deg, hhom, hvan, hspanImpl,
    aevalNeZero_42 hoff hlift V hD hθ hgen g hspanImpl⟩⟩

end Arithmetic.V.SchemeSetting

module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialEqSupportMatrix
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AevalConditionStrictBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

open PointConditionCondition ArithmeticCondition_23 GCondition in
theorem torsionPoints_26 : PointConditionCondition := by
  intro G G' hJImpl hT errInProof_16 hSW torsionPoints_3 S g θ hA L _ _ _ _ δ finiteIndexInProof_48 b T H hδ hH o e he h0
  classical
  obtain ⟨Ω, _, _, _, _, Z, Φ, ζ, n, N, f, V, hZImpl, hIdealIdentity_8, hZu, hn, hAddSubgroupDistinct, hV, hVfImpl, hfh, hfe, hCoeffIdentity_2, hclImpl, hinv⟩ :=
    mvPolynomialEqSupportMatrix hJImpl.1 hT errInProof_16 hSW torsionPoints_3 S hA hδ hH he h0
  have memComplSingletonIff : G^[5] g + 15 ≤ G^[20] g := by
    have := hJImpl.1.addLeMax 15 (G^[5] g)
    rwa [← Function.iterate_add_apply] at this
  have hbound : 3 * n + 30 ≤ G^[99] g := by
    have := powBoundInProof_507 hJImpl.1 g
    omega
  have h5 : 5 ≤ G^[99] g := by omega
  refine ⟨n, f, V, hn.ne', hAddSubgroupDistinct.trans (powBoundInProof_38 hJImpl h5), hV.mono (powBoundInProof_38 hJImpl hbound), hVfImpl, hfe,
    fun p x hx hxo mkSubMk => ?_⟩
  have realInProof_45 : Z.Specialises S.E p := by
    have : p ∈ S.supportMatrix Z := by rw [hZu]; trivial
    exact this
  obtain ⟨J, hJ1, -, idealCondition⟩ := existsAddSubgroupPoint S hZImpl hIdealIdentity_8 hx hxo realInProof_45
  obtain ⟨p', hp', hHpInProof_2⟩ := hJ1 Φ f hCoeffIdentity_2 o he.1 mkSubMk
  refine ⟨p', hp', ?_, fun s hs y hy hyo hpInProof_3 => ?_⟩
  · have dependsOnInProof_16 := jMembership hJ1 hZImpl hx he.1 hxo
    have := J.sub_mem hHpInProof_2 (J.nsmul_mem dependsOnInProof_16 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact pMemH hH hclImpl (idealCondition _ _ this)
  · obtain ⟨σ, hLocEqZ, hWittVector_2⟩ := hinv s hs
    obtain ⟨w', hMkSubMk_4, hMkSubMk_3⟩ := mvPolynomialGtEval_2 S hZImpl hIdealIdentity_8 hx hxo realInProof_45 s
    have hContinuousWithinAtGt := homogeneousGtAeval S hZImpl (σ : Ω →ₐ[S.E] Ω) (by rw [hLocEqZ]; exact hMkSubMk_4) hfh hCoeffIdentity_2
    rw [hWittVector_2] at hContinuousWithinAtGt
    obtain ⟨v, hvImpl, hvy⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hy hMkSubMk_3
    have logHeightLeFinrank : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => evalIdentity_111 hvy (hfh l)
    obtain ⟨q, hq, hJq⟩ := hJ1 Φ _ hContinuousWithinAtGt o he.1 (by rw [logHeightLeFinrank]; exact mul_ne_zero (pow_ne_zero _ hvImpl) hpInProof_3)
    have h0q := J.sub_mem hJq hHpInProof_2
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (valueEqZero_211 S (idealCondition _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N hvImpl))
    have hfunImpl : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [logHeightLeFinrank, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N hvImpl)]
    rw [← hqp, hfunImpl]
    exact hq'

end Corollaries.LogCotangent

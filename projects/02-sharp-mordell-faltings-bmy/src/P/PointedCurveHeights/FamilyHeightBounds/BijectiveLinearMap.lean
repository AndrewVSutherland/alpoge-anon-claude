import P.PointedCurveHeights.FamilyHeightBounds.BranchTop

noncomputable section

namespace Arithmetic.SmoothCurve



open PiTensorProduct KaehlerDifferential in
theorem bijectiveGtDefault {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type} [Fintype ι] [Unique ι] (B : Module.Basis ι K V) :
    Function.Bijective fun s : K => s • B default := by
  refine ⟨smul_left_injective K (B.ne_zero default), fun x => ⟨B.repr x default, ?_⟩⟩
  have h := B.sum_repr x
  rw [Fintype.sum_unique] at h
  exact h

theorem bijectiveLinearMap : NumberFieldBasisCondition := by
  intro g k K _ _ _ _ hK t m ht
  refine ⟨?_, fun d => ?_⟩
  · have hb :
        Function.Bijective (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K t)) := by
      convert (g.dimensionInProof k K hK).2.2 t ht using 1
      funext s
      simp [LinearMap.toSpanSingleton_apply]
    let e := LinearEquiv.ofBijective _ hb
    let b : Module.Basis Unit K Ω[K⁄k] := (Module.Basis.singleton Unit K).map e
    let B := _root_.Basis.piTensorProduct fun _ : Fin m => b
    have hB : B default = power k m (KaehlerDifferential.D k K t) := by
      simp [B, b, e, power]
    rw [← hB]
    exact bijectiveGtDefault B
  · exact MultilinearMap.map_smul_univ _ _ _

end Arithmetic.SmoothCurve

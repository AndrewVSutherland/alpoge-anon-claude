module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SupportMatrixSpecialises
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HgenMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition_3
open LogForms

theorem intermediateFieldIdentity_60 {S : UltrafilterTendstoTendstoCharZero} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {W : S.G.Point L}
    {b b' : Fin (S.r + 1)} {y y' : Fin (S.r + 1) → L} (hy : W.SrcCompatAevalIffTgtData y) (hy' : W.SrcCompatAevalIffTgtData y') (hb : S.ω.AevalCondition b y)
    (hb' : S.ω.AevalCondition b' y') :
    IntermediateField.adjoin S.E (Set.range y) = IntermediateField.adjoin S.E (Set.range y') := by
  have key : ∀ {c : Fin (S.r + 1)} {z z' : Fin (S.r + 1) → L}, W.SrcCompatAevalIffTgtData z → W.SrcCompatAevalIffTgtData z' → S.ω.AevalCondition c z →
      IntermediateField.adjoin S.E (Set.range z) ≤ IntermediateField.adjoin S.E (Set.range z') := by
    intro c z z' hz hz' hc
    obtain ⟨u, -, hzu⟩ := hz'.existsAlgebraMapRange hz
    have hu : u = (z' c)⁻¹ := by
      have := congrFun hzu c
      simp only [hc.2.1, Pi.smul_apply, smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [hzu, Pi.smul_apply, smul_eq_mul, hu]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
      (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  exact le_antisymm (key hy hy' hb) (key hy' hy hb')

theorem pointHp {S : UltrafilterTendstoTendstoCharZero} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] (δ : S.G.Point L) {H : AddSubgroup (S.G.Point S.E)} (h : S.supportMatrix δ = H) :
    NumberFieldCondition H := by
  have hclImpl : ∀ p : S.G.Point S.E, S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) p → p ∈ H := by
    intro p hp
    rw [← h] at hp
    have hp' : p ∈ S.supportMatrix δ := (UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises S δ p).1 hp
    rwa [h] at hp'
  obtain ⟨b, y, hb, hy⟩ := Point.existsPointSmul S.homogeneous δ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    ((CharZeroMvPolynomialCondition_12.trdegLeCardinal S.E y).trans_lt Cardinal.natCast_lt_aleph0)
  have hδ : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) δ := by
    rw [← h]
    exact (UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises S δ δ).2 fun _ _ _ h0 => h0
  refine AddSubgroupPointCondition.supportMatrixSpecialises S H hclImpl (d := d) ?_ hδ hy hb hd.ge H h
  intro L' _ _ _ _ W hW b' y' hy' hb'
  rw [← h, UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.supportMatrixIffSpecialises] at hW
  obtain ⟨c, ξ, x, hξ, hx, hRepIdentity, hxc, hrel⟩ := hW.exists_etaleChart S.homogeneous
  rw [← hd, intermediateFieldIdentity_60 hy' hx hb' hxc, intermediateFieldIdentity_60 hy hξ hb hRepIdentity]
  exact PointGeneratesCondition.trdegBound_9 ξ x hrel

end Corollaries.LogCotangent.PointConditionCondition_3

import P.EffectiveFaltingsCosets.GroupSchemeLogForms.EtaleCoordinates
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.NumberFieldMvPolynomialCondition
import P.EffectiveFaltingsCosets.GenericPointSpecialisation.HomogeneousSpanning
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalEqZero2

namespace AbelianSetting.GrpOverSpecDomainData.ProofCondition_2

open Corollaries.LogCotangent MvPolynomial

theorem exists_isGenericPoint (pointZeroMem : AddSubgroupPointCondition) {K : Ground} [NumberField K] {r n : ℕ}
    {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} (hρ : Homogeneous ρ) {ω : LogForms ρ} (H : ω.GroupLaw)
    (span : ω.ValuationIdentityElimCondition) (closed : ω.Closed) (hdivImpl : ∀ m : ℕ, m ≠ 0 → ∀ p : H.Point Algebraic, ∃ q, m • q = p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), ω.IntermediateFieldAdjoinCondition_4 o ζ := by
  classical
  have : IsAlgClosure K Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : UltrafilterTendstoTendstoCharZero := ⟨K, r, Fin n, ρ, hρ, ω, H, span, closed, Algebraic⟩
  obtain ⟨H₀, hc⟩ := pointZeroMem S ⊤ fun _ _ => trivial
  obtain ⟨N, hN, hIdealIdentity_22⟩ := UltrafilterTendstoTendstoCharZero.AddSubgroupOfFiniteIndexCondition.nNeAddSubgroup S hc
  obtain ⟨-, -, -, K₀, _, _, _, _, Z, ⟨o, ξ, hinImpl, hZImpl, -⟩, hloc⟩ := hc
  have hallImpl : ∀ p : S.G.Point S.E, Z.Specialises S.E p := fun p => by
    obtain ⟨q, rfl⟩ := hdivImpl N hN p
    change N • q ∈ S.supportMatrix Z
    rw [hloc]
    exact hIdealIdentity_22 q trivial
  let L := IntermediateField.adjoin K (Set.range ξ)
  let ζ : Fin (r + 1) → L := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have hvalImpl : ∀ q : MvPolynomial (Fin (r + 1)) K, aeval ξ q = L.val (aeval ζ q) := fun q =>
    CorollariesLogCotangentCondition_8.aevalIdentity_27 L.val ζ q
  refine ⟨L, inferInstance, inferInstance, o, ζ, ⟨hinImpl.1, Subtype.ext hinImpl.2.1, fun i => ?_⟩, ?_, ?_⟩
  · exact L.val.injective (show L.val (aeval ζ (ρ i)) = L.val 0 by rw [map_zero, ← hvalImpl]; exact hinImpl.2.2 i)
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  intro L' _ _ P q m hq h0
  have mvPolynomialInProof_1029 : aeval ξ q = 0 := by rw [hvalImpl, h0, map_zero]
  have hE : ∀ p : S.G.Point S.E, aeval p.1.rep q = 0 := by
    intro p
    have hCoeffEqPolynomial := hallImpl p (q.map (algebraMap K Algebraic)) m (hq.map _) (by
      obtain ⟨u, -, hu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hZImpl (LogForms.Point.repInProof Z)
      rw [hu, CorollariesLogCotangentCondition_8.aevalEqAlgebraMap_2 (hq.map _), aeval_map_algebraMap, mvPolynomialInProof_1029, mul_zero])
    rwa [aeval_map_algebraMap] at hCoeffEqPolynomial
  obtain ⟨o', x, hx, hPx⟩ := LogForms.Point.existsPointSmul hρ P
  have hxq : aeval x q = 0 := by
    refine SubgroupOfCondition.aevalEqZero_17 (E := Algebraic) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      obtain ⟨p, hp⟩ := LogForms.Point.existsPoint (ω := ω) hρ (fun i => hy _ (.inl ⟨i, rfl⟩))
        ⟨o', hx.1, by rw [hyo]; exact one_ne_zero⟩
      obtain ⟨u, hu0, hu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hp (LogForms.Point.repInProof p)
      have := hE p
      rw [hu, CorollariesLogCotangentCondition_8.aevalEqAlgebraMap_2 hq] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  obtain ⟨u, -, hu⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange hPx (LogForms.Point.repInProof P)
  rw [hu, CorollariesLogCotangentCondition_8.aevalEqAlgebraMap_2 hq, hxq, mul_zero]

end AbelianSetting.GrpOverSpecDomainData.ProofCondition_2

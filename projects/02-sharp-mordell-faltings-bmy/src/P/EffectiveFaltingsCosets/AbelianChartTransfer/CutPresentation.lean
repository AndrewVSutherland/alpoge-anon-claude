import P.EffectiveFaltingsCosets.AbelianChartTransfer.PresentationResize2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.PolynomialEvalEval

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic.V.EffectiveForm

open SubgroupOfCondition_2 SubgroupOfCondition SubgroupOfCondition_3 AbelianSettingCondition ResizeOfMulInvTheory in
theorem cutPresentation_5 : AbelianSettingCondition_7 := by
  intro aevalAevalInProof cut presentation abelianSetting formsMvPolynomial continuousPlaceEq G G' hJImpl resize elimInProof_3 g K _ θ A r c hc n' σ e hn' hσ ballInProof_13
    W hW etaleCoordinatesAeval hWcImpl
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, hdata, _, _, hf⟩ :=
    aevalIdentity_60 aevalAevalInProof presentation abelianSetting resize hc
  have hirr := algebraicInProof abelianSetting hρ hΛ hf
  obtain ⟨FractionRingMvPolynomialCarrier, _, _, o, ξ, applyNonneg_2, aevalInProof_92, hadj, hξ⟩ := ncardEqAlgebraMap (E := Algebraic) hρ hirr
  have mvPolynomialInProof_1029 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic, AevalCondition_5 ρ y → aeval y q = 0) :=
    fun q m hq => aevalEqZero_10 hρ hirr applyNonneg_2 hξ hq
  have hgen := formsInProof_4 (ω := ω) hρ hΛ applyNonneg_2 aevalInProof_92 hadj mvPolynomialInProof_1029
  have hcoImpl := etaleCoordinatesIffAevalCondition hρ hΛ hf
  have hEqInvOfMulEqOneLeftIdentity : Homogeneous σ := fun i => ⟨e, hσ i⟩
  have aevalInProof_87 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hIsUnitEqBy : Set.univ ⊆ W := (abelianSetting K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := factorialBound_3 hf P
      exact etaleCoordinatesAeval P y hy fun i => (mvPolynomialInProof_1029 (σ i) e (hσ i)).1 (hno i) y ((hcoImpl y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := hWcImpl Set.univ hIsUnitEqBy isClosed_univ (isIrreducibleUniv A)
    exact hY'.2 (Set.subset_univ _)
  have hSpanIdentity_7 := formsMvPolynomial K r (Fin n) ρ hρ ω G₁ span closed FractionRingMvPolynomialCarrier o ξ hgen hΛ (Fin n') σ hEqInvOfMulEqOneLeftIdentity aevalInProof_87
  have hResize : ω.AevalTrdegCondition FractionRingMvPolynomialCarrier σ := fun L _ _ b x hx aevalInProof_84 =>
    trdegBound (E := Algebraic) hρ hirr aevalInProof_92 hξ mvPolynomialInProof_1029 σ hEqInvOfMulEqOneLeftIdentity
      (fun S hS isIntegralInProof_185 hValueNonneg_75 => existsTopBound cut abelianSetting hρ hΛ hf σ hW etaleCoordinatesAeval hWcImpl S hS isIntegralInProof_185 hValueNonneg_75) L b x hx.2.1 hx.2.2 aevalInProof_84
  have hSpanIdentity_12 := continuousPlaceEq K r (Fin n) ρ hρ ω G₁ span closed FractionRingMvPolynomialCarrier o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (hJImpl.1.valuationStrictBound_2 g).le
  obtain ⟨q, m, hqS, hq, hAevalIdentity_21, h⟩ := elimInProof_3 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed hdata FractionRingMvPolynomialCarrier o ξ hgen hSpanIdentity_12 (Fin n')
    σ e hσ hcard (fun i => sizedInProof (hJImpl.1.valuationStrictBound_2 g).le (ballInProof_13 i)) hResize hSpanIdentity_7
  refine ⟨q, m, sizedInProof (cardLePow hJImpl g) hqS, hq, ?_, fun F _ hKLeF P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact hAevalIdentity_21 ((mvPolynomialInProof_1029 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (hcoImpl y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion hKLeF).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimageImpl f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimageImpl, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_preimageImpl f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aevalIff_14 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [valueEqZero_145 hΛ, mul_zero, add_zero] at hz'
    exact .inr (sqrtLeExp hJImpl (logHeight_nonneg z) (oneLeLog_20 F) hz')

end AbelianSetting

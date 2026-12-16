import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace adjoinRoot_4

theorem ring (hP : NumberFieldIsDedekindDomainCondition_2) (F : Type) [Field F] [NumberField F]
    (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) :
    IsDiscreteValuationRing O ∧ Finite (IsLocalRing.ResidueField O) := by
  have e : O = IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F w.maximalIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    ext a
    rw [hO, hP F w.maximalIdeal a, NumberField.FinitePlace.mk_apply,
      NumberField.FinitePlace.norm_embedding_eq]
  subst e
  generalize w.maximalIdeal = l
  have hNeInProof := l.ne_bot
  have hd := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hNeInProof
    (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F l)
  refine ⟨hd, ?_⟩
  have : Finite (NumberField.RingOfIntegers F ⧸ l.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient hNeInProof
  exact Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal l.asIdeal _).toEquiv

theorem detLogIff (hCompInProof_9 : MatrixInProof_4) (leMaxRight : FilterCondition) (valuationSubringAtPrimeInProof : DifferentiableOnIccCondition) (M : ModelInProof) (g : ℕ)
    (w : AbsoluteValue M.F ℝ) (hw : ∀ a, a ∈ (algebraMap M.O M.F).range ↔ w a ≤ 1)
    (hg : AlgebraMapRangeCondition M.F M.K g) : ValuationSubringAlgebraMapCondition_6 M.K g w := by
  obtain ⟨Γ⟩ := hCompInProof_9 M
  obtain ⟨-, -, -, hconst, -⟩ := leMaxRight M Γ
  obtain ⟨hgen, φ, hφ, hdegImpl⟩ := valuationSubringAtPrimeInProof M Γ g hg
  refine ⟨Γ.V, M.AlgebraicClosureMvPolynomialCarrier, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, φ,
    fun a => (hconst a).trans (hw a), Γ.gEqInl, ?_, hgen, ?_, hdegImpl⟩
  · ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hm : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨b, rfl⟩ := (hconst a).1 hm
      have hf : f = ⟨_, Γ.base b⟩ := Subtype.ext (ha.symm.trans
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm)
      exact ⟨IsLocalRing.residue M.O b, by rw [hf, Γ.const b]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
      exact ⟨⟨_, Γ.base b⟩, ⟨algebraMap M.O M.F b,
        (IsScalarTower.algebraMap_apply M.O M.F M.K b).symm⟩, Γ.const b⟩
  · rintro ⟨c, hc⟩
    exact hφ (hc ▸ isAlgebraic_algebraMap c)

end adjoinRoot_4

theorem adjoinRoot_4 : MatrixFilterConditionCondition := by
  intro formHeightImpl hCompInProof_9 leMaxRight valuationSubringAtPrimeInProof supportRenameOfInjective_2 F K _ _ _ _ w O 𝒜 g hO
  obtain ⟨isDiscreteValuationRingComap_4, hfin⟩ := adjoinRoot_4.ring supportRenameOfInjective_2 F w O hO
  refine ⟨⟨isDiscreteValuationRingComap_4, hfin⟩, fun hA hg => ?_⟩
  have hfunImpl : IsFunctionFieldImpl F K := (((formHeightImpl F K).1 g).1 hg).1
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have hw : ∀ a, a ∈ (algebraMap O F).range ↔ w.1 a ≤ 1 := fun a =>
    (⟨fun ⟨b, hb⟩ => hb ▸ b.2, fun h => ⟨⟨a, h⟩, rfl⟩⟩ : a ∈ (algebraMap O F).range ↔ a ∈ O).trans
      (hO a)
  exact adjoinRoot_4.detLogIff hCompInProof_9 leMaxRight valuationSubringAtPrimeInProof
    { O := O, F := F, K := K, function := hfunImpl, valuationConditionIff := 𝒜, atlas := hA } g w.1 hw hg

end Arithmetic.SmoothCurve

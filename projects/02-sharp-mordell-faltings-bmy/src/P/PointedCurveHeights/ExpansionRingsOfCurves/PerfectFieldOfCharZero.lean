import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

theorem perfectFieldOfCharZero : ModelConditionCondition_93 := by
  intro b hsdImpl halImpl hkf hfr htrImpl F K _ _ _ _ g w O j hO hg ht 𝒜 P₀ T h𝒜 hP₀ hT hoff hOverBound primeFactorsInProof_6
  have : PerfectField F := PerfectField.ofCharZero
  obtain ⟨⟨isDiscreteValuationRingComap_4, hfin⟩, -⟩ := b.dimensionInProof_15 F K w O 𝒜 g hO
  have hfunImpl : IsFunctionFieldImpl F K := (((b.dimensionInProof_7 F K).1 g).1 hg).1
  let M : ModelInProof := { O := O, F := F, K := K, function := hfunImpl, valuationConditionIff := 𝒜, atlas := h𝒜 }
  obtain ⟨Γ⟩ := b.matrixInProof_490 M
  let _ := Γ.field
  let _ : Algebra M.AlgebraicClosureMvPolynomialCarrier Γ.L := Γ.algebra
  obtain ⟨hGLeSize, φ₀, hTraceIntermediateField, hDegreeOfIdentity⟩ := b.wideInProof M Γ g hg
  obtain ⟨-, honeImpl, -, hconst, -⟩ := b.filterCondition_3 M Γ
  have himgImpl : Γ.ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap M.AlgebraicClosureMvPolynomialCarrier Γ.L).range := by
    ext y
    constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have hmem : algebraMap M.F M.K a ∈ Γ.V := ha ▸ f.2
      obtain ⟨c, rfl⟩ := (hconst a).1 hmem
      have hf : f = ⟨_, Γ.base c⟩ :=
        Subtype.ext (by rw [← ha]; exact (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm)
      exact ⟨IsLocalRing.residue M.O c, by rw [hf, Γ.const]⟩
    · rintro ⟨r, rfl⟩
      obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
      exact ⟨⟨_, Γ.base c⟩,
        ⟨algebraMap M.O M.F c, (IsScalarTower.algebraMap_apply M.O M.F M.K c).symm⟩, Γ.const c⟩
  have hk0Impl : EqvSetoidCondition g w.1 φ₀ := by
    refine ⟨M.AlgebraicClosureMvPolynomialCarrier, Γ.L, inferInstance, inferInstance, inferInstance, Γ.ρ, fun a => ?_, Γ.gEqInl, himgImpl,
      hGLeSize, fun h => hTraceIntermediateField ?_, hDegreeOfIdentity⟩
    · refine (hconst a).trans ⟨fun ⟨c, hc⟩ => hc ▸ (hO _).1 c.2, fun h => ⟨⟨a, (hO a).2 h⟩, rfl⟩⟩
    · obtain ⟨r, hr⟩ := h
      exact hr ▸ isAlgebraic_algebraMap r
  obtain ⟨μ, Φ, -, -, hn⟩ := halImpl F K g w O j hO hg ht Γ.V φ₀ hk0Impl
  obtain ⟨φ, -, -, -, hφ⟩ := hn (2 * g + 1) (by omega)
  have hfoc : OrderCondition g w.1 j φ := hφ (by omega)
  obtain ⟨hB, hadj, -, -⟩ := hfr F K g w O j hO hg ht Γ.V φ hfoc
  have hTranscendentalEqBy : Transcendental F φ.1 := by
    have hneg := hfoc.2.2
    exact (hsdImpl F K g j hg ht φ.1 (-(j φ.1).order).toNat hfoc.2.1 (by omega) (by omega)).1
  obtain ⟨hHahnSeries_40, hSLeUniv⟩ := hkf F K g w O j hO hg ht Γ.V φ M.AlgebraicClosureMvPolynomialCarrier Γ.L Γ.ρ hfoc.1 Γ.gEqInl himgImpl
  have hByIdentity_701 : ∀ f, Field.ValuationSubringAlgebraMapCondition j f ↔ ∀ P ≠ P₀, Over F P → f ∈ P := by
    intro f
    constructor
    · intro hf P hNeInProof hP
      refine hf P hP ?_
      by_contra hno
      push Not at hno
      exact hNeInProof (ValuationSubring.ext _ _ fun y => ⟨fun hy => (hP₀ y).1 (hno y hy),
        fun hy => (b.haveIPrime F K g j hg ht).2 P hP hno y ((hP₀ y).2 hy)⟩)
    · rintro hf P hP ⟨y, hy, hyo⟩
      refine hf P ?_ hP
      rintro rfl
      exact absurd ((hP₀ y).2 hy) (not_le.2 hyo)
  have hOverIdentity_4 : Over F P₀ := fun c => (hP₀ _).1 (by
    rw [AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.order_C])
  have hTopDistinct_3 : P₀ ≠ ⊤ := by
    obtain ⟨t, httImpl⟩ := ht
    intro h
    have ht0Impl : j t ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.order_zero] at httImpl
      exact one_ne_zero httImpl.symm
    have hle : 0 ≤ (j t⁻¹).order := (hP₀ _).2 (by rw [h]; exact ValuationSubring.mem_top _)
    have htne : t ≠ 0 := fun h0 => ht0Impl (by rw [h0, map_zero])
    have hinv : j t⁻¹ * j t = 1 := by rw [← map_mul, inv_mul_cancel₀ htne, map_one]
    have hNeInProof : j t⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
    have hordImpl := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul hNeInProof ht0Impl, HahnSeries.order_one, httImpl] at hordImpl
    omega
  have hout : ModelValuationSubringSubalgebraData Γ P₀ T (existsCharZeroIsAlgClosed_2 O φ.1) :=
    { finite := hT
      off := hoff
      place := by
        intro P hP
        rcases Set.mem_insert_iff.1 hP with rfl | hP
        · exact ⟨hOverIdentity_4, hTopDistinct_3⟩
        · exact hOverBound P hP
      powDvdIdeal := primeFactorsInProof_6
      mem := fun f => (hB f).trans (and_comm.trans (and_congr_right' (hByIdentity_701 f)))
      specIdentity := by
        rw [hadj]
        exact (b.dimensionInProof_4 F K hfunImpl.1 φ.1 hTranscendentalEqBy).1.1
      fibre := ⟨existsCharZeroIsAlgClosed_2 M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ φ), hSLeUniv.symm, (b.dimensionInProof_4 M.AlgebraicClosureMvPolynomialCarrier Γ.L honeImpl (Γ.ρ φ) hHahnSeries_40).1.1⟩ }
  exact ⟨Γ.V, φ, hfoc, htrImpl M Γ P₀ T _ hout⟩

end Arithmetic.SmoothCurve

module

public import P.ResidueConePoints.ProfileSpans.LabSpanRange
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.CommuteMvPolynomialCondition
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
import P.ResidueConePoints.ProfileSpans.ConeIdentity3
import P.ResidueConePoints.ProfileSpans.MatrixConditionCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem submoduleMatrix_91 {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {y : W.M.F} (hy : IsFixedByStabilizer Z y)
    (h : IsDeterminedBy Z Z') : IsFixedByStabilizer Z' y :=
  fun g hg => hy g (ILeSqrtOfSqLeTheory.locEqZ h hg)

private theorem submoduleMatrix_177 {Γ : Type} {Z : MixedSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) :
    IsFixedByStabilizer Z (x ⊞₂ y) :=
  fun g hg => by rw [isometrySmulLipschitzWithEq, hx g hg, hy g hg]

private theorem submoduleMatrix_205 {Γ : Type} {Z : MixedSampleSpace → Γ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) (t : ℝ≥0) : IsFixedByStabilizer Z (t • x) :=
  fun g hg => by rw [smul_comm g t x, hx g hg]

private theorem injEqGt {Γ₁ Γ₂ pullInProof_22 : Type} {Z₁ : MixedSampleSpace → Γ₁} {Z₂ : MixedSampleSpace → Γ₂} (f : Γ₁ → Γ₂ → pullInProof_22) :
    IsDeterminedBy (fun ω => f (Z₁ ω) (Z₂ ω)) (pairVariables Z₁ Z₂) := by
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h
  simp only [h.1, h.2]

private theorem artinLSeriesIsSaturated_3 {Γ₀ Γ₁ : Type} [Fintype Γ₀] [Fintype Γ₁] [AddCommGroup Γ₀] [AddCommGroup Γ₁]
    {X : MixedSampleSpace → Γ₀} (hX : IsUniformLocal X) (f : Γ₀ →+ Γ₁) (hf : Function.Surjective f) {Y : MixedSampleSpace → Γ₁}
    (hY : ∀ ω, Y ω = f (X ω)) : IsUniformLocal Y := by
  have matroidIsBaseIff : Y = f ∘ X := funext hY
  rw [matroidIsBaseIff]
  exact hX.comp (cardEqFintypeCardCardSubtype f hf)

private theorem measurableConditionGtMax {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    ZeroFreeHalfPlane.MeasurableCondition n fun i μ => max (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, ⟨B₂, hB₂⟩, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).max (m₂ m), ⟨max B₁ B₂, fun m μ => max_le_max (hB₁ m μ) (hB₂ m μ)⟩,
    fun m μ => max_le_max (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

private theorem measurableConditionGtMin_2 {a b : ℕ → ℝ → ℝ≥0} (ha : ZeroFreeHalfPlane.MeasurableCondition n a) (hb : ZeroFreeHalfPlane.MeasurableCondition n b) :
    ZeroFreeHalfPlane.MeasurableCondition n fun i μ => min (a i μ) (b i μ) := by
  obtain ⟨m₁, ⟨B₁, hB₁⟩, d₁, z₁⟩ := ha
  obtain ⟨m₂, -, d₂, z₂⟩ := hb
  refine ⟨fun m => (m₁ m).min (m₂ m), ⟨B₁, fun m μ => (min_le_left _ _).trans (hB₁ m μ)⟩,
    fun m μ => min_le_min (d₁ m μ) (d₂ m μ), fun m hm => ?_⟩
  funext μ
  simp [z₁ m hm, z₂ m hm]

theorem coneGtMax (hW : ZeroFreeHalfPlane.IooCondition) {ξ₁ ξ₂ : σ → ℕ → ℝ → ℝ≥0} (h₁ : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (ξ₁ α))
    (h₂ : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n (ξ₂ α)) {K : ℝ≥0} (hK₁ : ∀ α i, ∀ μ ∈ windowRange p, ξ₁ α i μ ≤ K)
    (hK₂ : ∀ α i, ∀ μ ∈ windowRange p, ξ₂ α i μ ≤ K) {c : σ → ℝ → ℝ≥0} (hc : ∀ α, Measurable (c α))
    (hupImpl : ∀ α i, ∀ μ ∈ windowRange p, ξ₂ α i μ - c α μ ≤ ξ₁ α i μ - c α μ)
    (hdownImpl : ∀ α i, ∀ μ ∈ windowRange p, min (ξ₁ α i μ) (c α μ) ≤ min (ξ₂ α i μ) (c α μ))
    {h : (MixedSampleSpace → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h) {δ₁ δ₂ : ℝ}
    (hl₁ : DistSubmoduleCondition δ₁ (ZeroFreeHalfPlane.Cone.lNeCard S n ξ₁) h) (hl₂ : DistSubmoduleCondition δ₂ (ZeroFreeHalfPlane.Cone.lNeCard S n ξ₂) h) :
    DistSubmoduleCondition (δ₁ + δ₂) (ZeroFreeHalfPlane.Cone.lNeCard S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ)) h := by
  classical
  intro E T hIndepGt_2
  have hmax : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n fun i μ => max (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => measurableConditionGtMax (h₁ α) (h₂ α)
  have hminImpl : ∀ α, ZeroFreeHalfPlane.MeasurableCondition n fun i μ => min (ξ₁ α i μ) (ξ₂ α i μ) :=
    fun α => measurableConditionGtMin_2 (h₁ α) (h₂ α)
  obtain ⟨Δ, hΔ, hMemInsertSelfDistinct⟩ := isRatLeSqrt (σ → ZMod (p ^ n)) hIndepGt_2.1
  have hX : IsUniformLocal (pairVariables Δ (pairVariables E T)) := indepIff.2 ⟨hΔ, hIndepGt_2, hMemInsertSelfDistinct⟩
  let ddImpl := AddMonoidHom.fst (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)))
  let aaImpl := (AddMonoidHom.fst (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  let tt := (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n))).comp
    (AddMonoidHom.snd (σ → ZMod (p ^ n)) ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))))
  have u1 : IsUniformLocal (pairVariables E Δ) := artinLSeriesIsSaturated_3 hX (aaImpl.prod ddImpl)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [aaImpl, ddImpl]⟩) (fun ω => by simp [aaImpl, ddImpl])
  have primrecGtUnpair : IsUniformLocal (pairVariables (fun ω => E ω + T ω) Δ) := artinLSeriesIsSaturated_3 hX ((aaImpl + tt).prod ddImpl)
    (by rintro ⟨u, v⟩; exact ⟨(v, (u, 0)), by simp [aaImpl, ddImpl, tt]⟩) (fun ω => by simp [aaImpl, ddImpl, tt])
  have wittVector : IsUniformLocal (pairVariables (fun ω => E ω - Δ ω) T) := artinLSeriesIsSaturated_3 hX ((aaImpl - ddImpl).prod tt)
    (by rintro ⟨u, v⟩; exact ⟨(0, (u, v)), by simp [aaImpl, ddImpl, tt]⟩) (fun ω => by simp [aaImpl, ddImpl, tt])
  have u4 : IsUniformLocal (pairVariables (fun ω => E ω + T ω - Δ ω) (pairVariables E T)) := artinLSeriesIsSaturated_3 hX ((aaImpl + tt - ddImpl).prod (aaImpl.prod tt))
    (by rintro ⟨w, u, v⟩; exact ⟨(u + v - w, (u, v)), by simp [aaImpl, ddImpl, tt]⟩) (fun ω => by simp [aaImpl, ddImpl, tt])
  have hNLeT_2 : IsUniformLocal (pairVariables E (pairVariables (fun ω => E ω - Δ ω) T)) := artinLSeriesIsSaturated_3 hX (aaImpl.prod ((aaImpl - ddImpl).prod tt))
    (by rintro ⟨u, w, v⟩; exact ⟨(u - w, (u, v)), by simp [aaImpl, ddImpl, tt]⟩) (fun ω => by simp [aaImpl, ddImpl, tt])
  have hSupportEqSumLeCardNsmul : IsUniformLocal (pairVariables (pairVariables E Δ) T) := artinLSeriesIsSaturated_3 hX ((aaImpl.prod ddImpl).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u, w)), by simp [aaImpl, ddImpl, tt]⟩) (fun ω => by simp [aaImpl, ddImpl, tt])
  have hAddEqProd : IsUniformLocal (pairVariables (pairVariables (fun ω => E ω + T ω) Δ) T) := artinLSeriesIsSaturated_3 hX (((aaImpl + tt).prod ddImpl).prod tt)
    (by rintro ⟨⟨u, v⟩, w⟩; exact ⟨(v, (u - w, w)), by simp [aaImpl, ddImpl, tt]⟩) (fun ω => by simp [aaImpl, ddImpl, tt])
  have hIsUnitEqFrame : IsUniformLocal (pairVariables E (fun ω => E ω - Δ ω)) := artinLSeriesIsSaturated_3 hX (aaImpl.prod (aaImpl - ddImpl))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [aaImpl, ddImpl]⟩) (fun ω => by simp [aaImpl, ddImpl])
  have hEquivIdentity_8 : IsUniformLocal (pairVariables (fun ω => E ω + T ω) (fun ω => E ω + T ω - Δ ω)) := artinLSeriesIsSaturated_3 hX ((aaImpl + tt).prod (aaImpl + tt - ddImpl))
    (by rintro ⟨u, w⟩; exact ⟨(u - w, (u, 0)), by simp [aaImpl, ddImpl, tt]⟩) (fun ω => by simp [aaImpl, ddImpl, tt])
  have subInProof_14 : IsUniformLocal E := (indepIff.1 hIndepGt_2).1
  have inlInr_34 : IsUniformLocal T := (indepIff.1 hIndepGt_2).2.1
  have spanUniv_9 : IsUniformLocal fun ω => E ω + T ω := (indepIff.1 primrecGtUnpair).1
  have hRangeEqZMod : IsUniformLocal fun ω => E ω + T ω - Δ ω := (indepIff.1 u4).1
  have eInProof : IsUniformLocal fun ω => E ω - Δ ω := (indepIff.1 wittVector).1
  have towResolveRightMem : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α)) → ∀ {F : MixedSampleSpace → σ → ZMod (p ^ n)}, IsUniformLocal F →
      IsFixedByStabilizer F (ZeroFreeHalfPlane.Cone.lNeCard S n a F) := fun ha _ hF => ZeroFreeHalfPlane.Cone.submoduleMatrix_15 S ha hF
  have baseVarInProof_4 : ∀ {a : σ → ℕ → ℝ → ℝ≥0}, (∀ α, ZeroFreeHalfPlane.MeasurableCondition n (a α)) → ∀ {F : MixedSampleSpace → σ → ZMod (p ^ n)}, IsUniformLocal F →
      IsPolarToInvariants (ZeroFreeHalfPlane.Cone.lNeCard S n a F) := fun ha F hF => (ZeroFreeHalfPlane.Cone.spanIdentityEqv S ha).isCentered F hF
  have hSubmoduleMatrixEqInlInr : IsFixedByStabilizer T (h T) := fun g hg => by rw [hh g T inlInr_34, hg]
  have hLocIdentity_12 : IsFixedByStabilizer T (0 : W.M.F) := fun g _ => valueEqZero_4 g
  have hSubmoduleMatrixIdentity_116 : IsFixedByStabilizer Δ (K • entropyFiltration W Δ) := submoduleMatrix_205 (submoduleMatrix_3 hΔ.1) K
  have hMatrixConditionIdentity_56 : IsPolarToInvariants (K • entropyFiltration W Δ) := (matrixCondition hΔ.1).smul K
  have eqLocusFieldRingHomEq : IsFixedByStabilizer Δ (ZeroFreeHalfPlane.Cone.lNeCard S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ K • entropyFiltration W Δ) :=
    submoduleMatrix_177 (towResolveRightMem hminImpl hΔ) hSubmoduleMatrixIdentity_116
  have hCone_13 := IsDenseBoxTheory.matrixConditionCone_2 S hW hminImpl K hΔ
  have subalgebraMatrixOfReal := ConesTsubLeTsubIffRightTheory.coneIdentity_40 S hW h₁ h₂ hK₁ hK₂ hc hupImpl hdownImpl u1
  have cUImpl := ConesTsubLeTsubIffRightTheory.coneIdentity_40 S hW h₁ h₂ hK₁ hK₂ hc hupImpl hdownImpl primrecGtUnpair
  beta_reduce at cUImpl
  set ContainsSpecialLinearIsGalois := K • entropyFiltration W Δ with hKLeF
  set z := ZeroFreeHalfPlane.Cone.lNeCard S n (fun α i μ => min (ξ₁ α i μ) (ξ₂ α i μ)) Δ ⊞₂ ContainsSpecialLinearIsGalois with hz
  set P₁ := ZeroFreeHalfPlane.Cone.lNeCard S n ξ₁ with hP₁
  set P₂ := ZeroFreeHalfPlane.Cone.lNeCard S n ξ₂ with hP₂
  set Pm := ZeroFreeHalfPlane.Cone.lNeCard S n fun α i μ => max (ξ₁ α i μ) (ξ₂ α i μ) with hSubringGtMvPolynomial
  set U : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => E ω + T ω with hU
  set V : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => E ω + T ω - Δ ω with hV
  set E' : MixedSampleSpace → σ → ZMod (p ^ n) := fun ω => E ω - Δ ω with hEImpl
  have hSubmoduleMatrixIdentity_101 : IsFixedByStabilizer (pairVariables E T) (Pm U) := submoduleMatrix_91 (towResolveRightMem hmax spanUniv_9) (injEqGt fun a b => a + b)
  have hSubmoduleMatrixIdentity_68 : IsFixedByStabilizer (pairVariables E T) (Pm E) := submoduleMatrix_91 (towResolveRightMem hmax subInProof_14) (ExportDependsOnTheory.submoduleInjective E T)
  have hSubmoduleMatrixIdentity_92 : IsFixedByStabilizer (pairVariables E T) (h T) := submoduleMatrix_91 hSubmoduleMatrixEqInlInr (ExportDependsOnTheory.submoduleInjective_2 E T)
  have hNormEqBy_19 := distIdentity_3 hMemInsertSelfDistinct hCone_13 eqLocusFieldRingHomEq (submoduleMatrix_177 hSubmoduleMatrixIdentity_101 hSubmoduleMatrixIdentity_92) (submoduleMatrix_177 hSubmoduleMatrixIdentity_68 hSubmoduleMatrixIdentity_92)
  have hDistIdentityIdentity_9 := distIdentity_3 hMemInsertSelfDistinct hCone_13 eqLocusFieldRingHomEq hSubmoduleMatrixIdentity_101 hSubmoduleMatrixIdentity_92
  have toFunSingle_2 := distIdentity_3 hMemInsertSelfDistinct hCone_13 eqLocusFieldRingHomEq hSubmoduleMatrixIdentity_68 hSubmoduleMatrixIdentity_92
  have i1Impl : Indep E Δ := (indepIff.1 u1).2.2
  have i2Impl : Indep U Δ := (indepIff.1 primrecGtUnpair).2.2
  have powDivisibility : Indep (pairVariables E Δ) T := (indepIff.1 hSupportEqSumLeCardNsmul).2.2
  have mulLePow_6 : Indep (pairVariables U Δ) T := (indepIff.1 hAddEqProd).2.2
  have addBound_23 : Indep E E' := (indepIff.1 hIsUnitEqFrame).2.2
  have oneBound_24 : Indep U V := (indepIff.1 hEquivIdentity_8).2.2
  have fVImpl : IsDeterminedBy V (pairVariables U Δ) := injEqGt fun u d => u - d
  have hSubIdentity_41 : IsDeterminedBy E' (pairVariables E Δ) := injEqGt fun u d => u - d
  have hEqvIdentity : IsFixedByStabilizer (pairVariables U Δ) (P₁ U ⊞₂ P₂ V) :=
    submoduleMatrix_177 (submoduleMatrix_91 (towResolveRightMem h₁ spanUniv_9) (ExportDependsOnTheory.submoduleInjective U Δ)) (submoduleMatrix_91 (towResolveRightMem h₂ hRangeEqZMod) fVImpl)
  have algebraMapIdentity_5 : IsFixedByStabilizer (pairVariables E Δ) (P₁ E ⊞₂ P₂ E') :=
    submoduleMatrix_177 (submoduleMatrix_91 (towResolveRightMem h₁ subInProof_14) (ExportDependsOnTheory.submoduleInjective E Δ)) (submoduleMatrix_91 (towResolveRightMem h₂ eInProof) hSubIdentity_41)
  have hMatrixConditionEqOneBound : IsPolarToInvariants (P₁ U ⊞₂ P₂ V) := (polynomialIffMatrixCondition oneBound_24 (baseVarInProof_4 h₁ spanUniv_9) (towResolveRightMem h₁ spanUniv_9) (towResolveRightMem h₂ hRangeEqZMod)).2 (baseVarInProof_4 h₂ hRangeEqZMod)
  have hMatrixConditionEqAddBound : IsPolarToInvariants (P₁ E ⊞₂ P₂ E') := (polynomialIffMatrixCondition addBound_23 (baseVarInProof_4 h₁ subInProof_14) (towResolveRightMem h₁ subInProof_14) (towResolveRightMem h₂ eInProof)).2 (baseVarInProof_4 h₂ eInProof)
  have hMatrixConditionEqBy_13 : IsPolarToInvariants ((P₁ U ⊞₂ P₂ V) ⊞₂ ContainsSpecialLinearIsGalois) := by
    rw [cUImpl]; exact (polynomialIffMatrixCondition i2Impl (baseVarInProof_4 hmax spanUniv_9) (towResolveRightMem hmax spanUniv_9) eqLocusFieldRingHomEq).2 hCone_13
  have hMatrixConditionEqBy_11 : IsPolarToInvariants ((P₁ E ⊞₂ P₂ E') ⊞₂ ContainsSpecialLinearIsGalois) := by
    rw [subalgebraMatrixOfReal]; exact (polynomialIffMatrixCondition i1Impl (baseVarInProof_4 hmax subInProof_14) (towResolveRightMem hmax subInProof_14) eqLocusFieldRingHomEq).2 hCone_13
  have hDistIdentityIdentity_5 := (distIdentity_2 mulLePow_6 hMatrixConditionEqOneBound hMatrixConditionIdentity_56 hMatrixConditionEqBy_13 hEqvIdentity (submoduleMatrix_91 hSubmoduleMatrixIdentity_116 (ExportDependsOnTheory.submoduleInjective_2 U Δ)) hSubmoduleMatrixEqInlInr hLocIdentity_12).2.2
  have hDistIdentityIdentity_3 := (distIdentity_2 powDivisibility hMatrixConditionEqAddBound hMatrixConditionIdentity_56 hMatrixConditionEqBy_11 algebraMapIdentity_5 (submoduleMatrix_91 hSubmoduleMatrixIdentity_116 (ExportDependsOnTheory.submoduleInjective_2 E Δ)) hSubmoduleMatrixEqInlInr hLocIdentity_12).2.2
  simp only [boxEqTop] at hDistIdentityIdentity_5 hDistIdentityIdentity_3
  have i4Impl : Indep V (pairVariables E T) := (indepIff.1 u4).2.2
  have hSubmoduleMatrixIdentity_105 : IsFixedByStabilizer (pairVariables E T) (P₁ U) := submoduleMatrix_91 (towResolveRightMem h₁ spanUniv_9) (injEqGt fun a b => a + b)
  have hSubmoduleMatrixIdentity_59 : IsFixedByStabilizer (pairVariables E T) (P₁ E) := submoduleMatrix_91 (towResolveRightMem h₁ subInProof_14) (ExportDependsOnTheory.submoduleInjective E T)
  have hDistIdentityIdentity_7 := distIdentity_3 i4Impl (baseVarInProof_4 h₂ hRangeEqZMod) (towResolveRightMem h₂ hRangeEqZMod) hSubmoduleMatrixIdentity_105 hSubmoduleMatrixIdentity_92
  have hDistIdentityIdentity_13 := distIdentity_3 i4Impl (baseVarInProof_4 h₂ hRangeEqZMod) (towResolveRightMem h₂ hRangeEqZMod) hSubmoduleMatrixIdentity_59 hSubmoduleMatrixIdentity_92
  have valuationIdentity_8 := distIdentity_3 i4Impl (baseVarInProof_4 h₂ hRangeEqZMod) (towResolveRightMem h₂ hRangeEqZMod) (submoduleMatrix_177 hSubmoduleMatrixIdentity_105 hSubmoduleMatrixIdentity_92) (submoduleMatrix_177 hSubmoduleMatrixIdentity_59 hSubmoduleMatrixIdentity_92)
  have hDistEqBy_43 : dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ≤ δ₁ := by
    rw [boxMidIdentityEq (P₁ U), boxMidIdentityEq (P₁ E), ← hDistIdentityIdentity_7.2, ← hDistIdentityIdentity_13.2, valuationIdentity_8.1]
    exact hl₁ E T hIndepGt_2
  have powBoundInProof_12 : Indep E (pairVariables E' T) := (indepIff.1 hNLeT_2).2.2
  have hByIdentity_466 : IsDeterminedBy V (pairVariables E' T) := by
    intro ω ω' hw
    simp only [pairVariables, Prod.mk.injEq, hEImpl] at hw
    simp only [hV]
    calc E ω + T ω - Δ ω = (E ω - Δ ω) + T ω := by abel
      _ = (E ω' - Δ ω') + T ω' := by rw [hw.1, hw.2]
      _ = E ω' + T ω' - Δ ω' := by abel
  have hSubmoduleMatrixIdentity_57 : IsFixedByStabilizer (pairVariables E' T) (P₂ V) := submoduleMatrix_91 (towResolveRightMem h₂ hRangeEqZMod) hByIdentity_466
  have hSubmoduleMatrixIdentity_71 : IsFixedByStabilizer (pairVariables E' T) (P₂ E') := submoduleMatrix_91 (towResolveRightMem h₂ eInProof) (ExportDependsOnTheory.submoduleInjective E' T)
  have hSubmoduleMatrixIdentity_110 : IsFixedByStabilizer (pairVariables E' T) (h T) := submoduleMatrix_91 hSubmoduleMatrixEqInlInr (ExportDependsOnTheory.submoduleInjective_2 E' T)
  have hDistIdentityIdentity_2 := distIdentity_3 powBoundInProof_12 (baseVarInProof_4 h₁ subInProof_14) (towResolveRightMem h₁ subInProof_14) hSubmoduleMatrixIdentity_57 hSubmoduleMatrixIdentity_110
  have hDistIdentityIdentity_4 := distIdentity_3 powBoundInProof_12 (baseVarInProof_4 h₁ subInProof_14) (towResolveRightMem h₁ subInProof_14) hSubmoduleMatrixIdentity_71 hSubmoduleMatrixIdentity_110
  have e5 := distIdentity_3 powBoundInProof_12 (baseVarInProof_4 h₁ subInProof_14) (towResolveRightMem h₁ subInProof_14) (submoduleMatrix_177 hSubmoduleMatrixIdentity_57 hSubmoduleMatrixIdentity_110) (submoduleMatrix_177 hSubmoduleMatrixIdentity_71 hSubmoduleMatrixIdentity_110)
  have hDistEqBy_49 : dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ≤ δ₂ := by
    rw [← hDistIdentityIdentity_2.2, ← hDistIdentityIdentity_4.2, e5.1]
    have h5 := hl₂ E' T wittVector
    have hzInProof : (fun ω => E' ω + T ω) = V := by
      funext ω; simp only [hV, hEImpl]; abel
    rw [hzInProof] at h5
    exact h5
  calc dist (Pm U ⊞₂ h T) (Pm E ⊞₂ h T)
      = dist (z ⊞₂ (Pm U ⊞₂ h T)) (z ⊞₂ (Pm E ⊞₂ h T)) := hNormEqBy_19.1.symm
    _ = dist (((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ⊞₂ ContainsSpecialLinearIsGalois) (((P₁ E ⊞₂ P₂ E') ⊞₂ h T) ⊞₂ ContainsSpecialLinearIsGalois) := by
        rw [hDistIdentityIdentity_9.2, toFunSingle_2.2, boxMidIdentityEq z (Pm U), boxMidIdentityEq z (Pm E), ← cUImpl, ← subalgebraMatrixOfReal, hDistIdentityIdentity_5, hDistIdentityIdentity_3]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) + dist ContainsSpecialLinearIsGalois ContainsSpecialLinearIsGalois :=
        RadialMetricAction.ZeroSmulMetricSpaceTheory.distBound _ _ _ _
    _ = dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := by rw [dist_self, add_zero]
    _ ≤ dist ((P₁ U ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) +
          dist ((P₁ E ⊞₂ P₂ V) ⊞₂ h T) ((P₁ E ⊞₂ P₂ E') ⊞₂ h T) := dist_triangle _ _ _
    _ ≤ δ₁ + δ₂ := add_le_add hDistEqBy_43 hDistEqBy_49

end ArtinLSeries.IsSaturatedImpl

import Statements.SharpMordellConjecture
import P.PointedCurveHeights.FamilyHeightBounds.SharpMordellExplicit
import P.PointedCurveHeights.CurvesDiscsAndForms.DivisorForms
import P.PointedCurveHeights.CurvesDiscsAndForms.HeightAckermannBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace OneOfToNodalFamilyTheory

theorem definitions_agree :
    @_root_.SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic.V.EffectiveForm.jump ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight = @_root_.Arithmetic.MilnorWood.diffHeight ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc = @_root_.Arithmetic.MilnorWood.IsDisc ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe = @_root_.Arithmetic.MilnorWood.HeightLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPluriform = @_root_.Arithmetic.MilnorWood.IsPluriform ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm = @_root_.Arithmetic.MilnorWood.IsIntegralForm ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HasUnitMass = @_root_.Arithmetic.MilnorWood.HasUnitMass ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.FormsLe = @_root_.Arithmetic.MilnorWood.FormsLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.extend = @_root_.Arithmetic.MilnorWood.extend ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.regularOff = @_root_.Arithmetic.MilnorWood.regularOff ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDivisorDisc = @_root_.Arithmetic.MilnorWood.IsDivisorDisc ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightLe = @_root_.Arithmetic.MilnorWood.DivisorHeightLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPolarForm = @_root_.Arithmetic.MilnorWood.IsPolarForm ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe = @_root_.Arithmetic.MilnorWood.PolarFormsLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.SamePoints = @_root_.Arithmetic.MilnorWood.SamePoints ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic.SmoothCurve.formsOn ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic.SmoothCurve.constants ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic.SmoothCurve.localRing ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.VanishesAt = @_root_.Arithmetic.SmoothCurve.VanishesAt ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.bound = @_root_.Arithmetic.SmoothCurve.bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.power = @_root_.Arithmetic.SmoothCurve.power ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.pluriformsOn = @_root_.Arithmetic.SmoothCurve.pluriformsOn ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic = @_root_.Arithmetic.SmoothCurve.IsLogarithmic ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HasValue = @_root_.Arithmetic.SmoothCurve.HasValue ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.jacobianWith = @_root_.Arithmetic.SmoothCurve.jacobianWith ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsDualising = @_root_.Arithmetic.SmoothCurve.IsDualising ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodal = @_root_.Arithmetic.SmoothCurve.IsNodal ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsUnitAt = @_root_.Arithmetic.SmoothCurve.IsUnitAt ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Value = @_root_.Arithmetic.SmoothCurve.Value ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsFrame = @_root_.Arithmetic.SmoothCurve.IsFrame ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsImage = @_root_.Arithmetic.SmoothCurve.IsImage ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPresentation = @_root_.Arithmetic.SmoothCurve.IsPresentation ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Base = @_root_.Arithmetic.SmoothCurve.Base ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodalChart = @_root_.Arithmetic.SmoothCurve.IsNodalChart ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsAmple = @_root_.Arithmetic.SmoothCurve.IsAmple ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.primeSum = @_root_.Arithmetic.MilnorWood.primeSum ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve = @_root_.Arithmetic.MilnorWood.IsPointedCurve ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.GoodReduction = @_root_.Arithmetic.MilnorWood.GoodReduction ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc = @_root_.Arithmetic.MilnorWood.IsMarkedDisc ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedReduction = @_root_.Arithmetic.MilnorWood.MarkedReduction ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightLe = @_root_.Arithmetic.MilnorWood.MarkedHeightLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorReduction = @_root_.Arithmetic.MilnorWood.DivisorReduction :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rootIdentity_13 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound = @_root_.Arithmetic.MilnorWood.nestedBound := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound _root_.Arithmetic.MilnorWood.nestedBound
  rw [definitions_agree.1]

theorem rootIdentity_6 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightAt = @_root_.Arithmetic.MilnorWood.PointHeightAt := rfl

theorem rootIdentity_12 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal = @_root_.Arithmetic.MilnorWood.PointHeightDiagonal := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal _root_.Arithmetic.MilnorWood.PointHeightDiagonal
  rw [rootIdentity_13, rootIdentity_6]

theorem rootIdentity_4 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightAt = @_root_.Arithmetic.MilnorWood.MarkedHeightAt := rfl

theorem rootIdentity_5 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightAt = @_root_.Arithmetic.MilnorWood.DivisorHeightAt := rfl

theorem rootIdentity_7 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith = @_root_.Arithmetic.MilnorWood.PairHeightWith := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith _root_.Arithmetic.MilnorWood.PairHeightWith
  rw [rootIdentity_4, rootIdentity_5]

theorem rootIdentity_14 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal = @_root_.Arithmetic.MilnorWood.PairHeightDiagonal := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal _root_.Arithmetic.MilnorWood.PairHeightDiagonal
  rw [rootIdentity_13, rootIdentity_7]

abbrev rootArithmetic_3 {F : Type} [Field F] (C : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F) : _root_.Arithmetic.SmoothCurve F :=
  @_root_.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev rootSharpMordellConjecture_4 {F : Type} [Field F] (C : _root_.Arithmetic.SmoothCurve F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev rootArithmetic_11 {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) : _root_.Arithmetic.SmoothCurve.Pair F :=
  @_root_.Arithmetic.SmoothCurve.Pair.mk F _ (rootArithmetic_3 P.C) P.x P.Δ P.closed P.off

abbrev rootSharpMordellConjecture_2 {F : Type} [Field F] (P : _root_.Arithmetic.SmoothCurve.Pair F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.mk F _ (rootSharpMordellConjecture_4 P.C) P.x P.Δ P.closed P.off

abbrev rootArithmetic_28 {F : Type} [Field F] {P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (rootArithmetic_11 P).Split E n :=
  @_root_.Arithmetic.SmoothCurve.Pair.Split.mk F _ (rootArithmetic_11 P) E _ _ n (rootArithmetic_3 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev splitInProof {F : Type} [Field F] {P : _root_.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (rootSharpMordellConjecture_2 P).Split E n :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.Split.mk F _ (rootSharpMordellConjecture_2 P) E _ _ n (rootSharpMordellConjecture_4 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev rootArithmetic_19 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily) : _root_.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev rootSharpMordellConjecture_15 (Φ : _root_.Arithmetic.SmoothCurve.NodalFamily) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev rootArithmetic_16 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) : _root_.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.Arithmetic.SmoothCurve.PointedFamily.mk (rootArithmetic_19 Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev rootSharpMordellConjecture_5 (Φ : _root_.Arithmetic.SmoothCurve.PointedFamily) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.mk (rootSharpMordellConjecture_15 Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev rootArithmetic_35 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily) : _root_.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.Arithmetic.SmoothCurve.WeilFamily.mk (rootArithmetic_16 Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev rootSharpMordellConjecture_22 (Φ : _root_.Arithmetic.SmoothCurve.WeilFamily) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily.mk (rootSharpMordellConjecture_5 Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev rootArithmetic_33 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) : _root_.Arithmetic.SmoothCurve.PairFunction :=
  fun F i1Impl i2Impl P => @h F i1Impl i2Impl (rootSharpMordellConjecture_2 P)

abbrev rootSharpMordellConjecture (h : _root_.Arithmetic.SmoothCurve.PairFunction) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction :=
  fun F i1Impl i2Impl P => @h F i1Impl i2Impl (rootArithmetic_11 P)

theorem rootArithmetic_34 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (rootArithmetic_16 Φ).HasHeight s r k n (rootArithmetic_11 P) w := by
  obtain ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, σ, sumMemSubmodule_2⟩ := H
  exact ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, rootArithmetic_28 σ, sumMemSubmodule_2⟩

theorem hasHeight (Φ : _root_.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (rootSharpMordellConjecture_5 Φ).HasHeight s r k n (rootSharpMordellConjecture_2 P) w := by
  obtain ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, σ, sumMemSubmodule_2⟩ := H
  exact ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, splitInProof σ, sumMemSubmodule_2⟩

theorem rootArithmetic_32 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (rootArithmetic_33 h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (rootSharpMordellConjecture_22 Φ)
  exact ⟨c, fun F i1Impl i2Impl P w hg hw =>
    @hc F i1Impl i2Impl (rootSharpMordellConjecture_2 P) w hg (hasHeight Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem rootSharpMordellConjecture_19 (γ n : ℕ) (h : _root_.Arithmetic.SmoothCurve.PairFunction) (H : _root_.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (rootSharpMordellConjecture h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (rootArithmetic_35 Φ)
  exact ⟨c, fun F i1Impl i2Impl P w hg hw =>
    @hc F i1Impl i2Impl (rootArithmetic_11 P) w hg (rootArithmetic_34 Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem rootArithmetic_22 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.Arithmetic.SmoothCurve.IsPsiHeight γ n (rootArithmetic_33 h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨rootArithmetic_16 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (rootSharpMordellConjecture_4 C) x y, hk, hp, ?_⟩
  intro F i1Impl i2Impl P hg hd
  obtain ⟨w, ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, σ, sumMemSubmodule_2⟩, hc⟩ := @hw F i1Impl i2Impl (rootSharpMordellConjecture_2 P) hg hd
  exact ⟨w, ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, rootArithmetic_28 σ, sumMemSubmodule_2⟩, hc⟩

theorem rootSharpMordellConjecture_3 (γ n : ℕ) (h : _root_.Arithmetic.SmoothCurve.PairFunction) (H : _root_.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n (rootSharpMordellConjecture h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨rootSharpMordellConjecture_5 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (rootArithmetic_3 C) x y, hk, hp, ?_⟩
  intro F i1Impl i2Impl P hg hd
  obtain ⟨w, ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, σ, sumMemSubmodule_2⟩, hc⟩ := @hw F i1Impl i2Impl (rootArithmetic_11 P) hg hd
  exact ⟨w, ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, splitInProof σ, sumMemSubmodule_2⟩, hc⟩

theorem rootArithmetic_21 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists) : _root_.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨rootArithmetic_33 h, rootArithmetic_32 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (rootSharpMordellConjecture h')).1 (rootSharpMordellConjecture_19 γ n h' H')
    exact ⟨c, fun F i1Impl i2Impl P hg hd => @hc F i1Impl i2Impl (rootSharpMordellConjecture_2 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact rootArithmetic_32 γ n (rootSharpMordellConjecture h') ((hu (rootSharpMordellConjecture h')).2 ⟨c, fun F i1Impl i2Impl P hg hd => @hc F i1Impl i2Impl (rootArithmetic_11 P) hg hd⟩)

theorem rootSharpMordellConjecture_7 (H : _root_.Arithmetic.SmoothCurve.PsiExists) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨rootSharpMordellConjecture h, rootSharpMordellConjecture_19 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (rootArithmetic_33 h')).1 (rootArithmetic_32 γ n h' H')
    exact ⟨c, fun F i1Impl i2Impl P hg hd => @hc F i1Impl i2Impl (rootArithmetic_11 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact rootSharpMordellConjecture_19 γ n (rootArithmetic_33 h') ((hu (rootArithmetic_33 h')).2 ⟨c, fun F i1Impl i2Impl P hg hd => @hc F i1Impl i2Impl (rootSharpMordellConjecture_2 P) hg hd⟩)

theorem rootArithmetic_13 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (rootSharpMordellConjecture h) (rootSharpMordellConjecture_19 γ n h hh)
  exact ⟨C, fun F i1Impl i2Impl hr P hg hd => @hC F i1Impl i2Impl hr (rootSharpMordellConjecture_2 P) hg hd⟩

theorem rootSharpMordellConjecture_11 (H : _root_.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (rootArithmetic_33 h) (rootArithmetic_32 γ n h hh)
  exact ⟨C, fun F i1Impl i2Impl hr P hg hd => @hC F i1Impl i2Impl hr (rootArithmetic_11 P) hg hd⟩

theorem rootArithmetic_24 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad) : _root_.Arithmetic.SmoothCurve.FiniteBad :=
  fun F i1Impl i2Impl P => @H F i1Impl i2Impl (rootSharpMordellConjecture_2 P)

theorem rootSharpMordellConjecture_21 (H : _root_.Arithmetic.SmoothCurve.FiniteBad) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad :=
  fun F i1Impl i2Impl P => @H F i1Impl i2Impl (rootArithmetic_11 P)

theorem rootArithmetic_29 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete) : _root_.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => rootArithmetic_35 (Φ i), fun F i1Impl i2Impl P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F i1Impl i2Impl (rootSharpMordellConjecture_2 P) hg hd
  exact ⟨i, w, rootArithmetic_34 (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (rootSharpMordellConjecture_2 P) w hw⟩

theorem rootSharpMordellConjecture_20 (H : _root_.Arithmetic.SmoothCurve.Complete) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => rootSharpMordellConjecture_22 (Φ i), fun F i1Impl i2Impl P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F i1Impl i2Impl (rootArithmetic_11 P) hg hd
  exact ⟨i, w, hasHeight (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (rootArithmetic_11 P) w hw⟩

theorem rootArithmetic_36 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable) : _root_.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (rootSharpMordellConjecture_22 Φ) (rootSharpMordellConjecture_22 Ψ) g m h
  exact ⟨c, fun F i1Impl i2Impl P w w' hg hw hw' => @hc F i1Impl i2Impl (rootSharpMordellConjecture_2 P) w w' hg
    (hasHeight Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (hasHeight Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem rootSharpMordellConjecture_17 (H : _root_.Arithmetic.SmoothCurve.Comparable) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (rootArithmetic_35 Φ) (rootArithmetic_35 Ψ) g m h
  exact ⟨c, fun F i1Impl i2Impl P w w' hg hw hw' => @hc F i1Impl i2Impl (rootArithmetic_11 P) w w' hg
    (rootArithmetic_34 Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (rootArithmetic_34 Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem rootArithmetic_23 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne) : _root_.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact rootArithmetic_32 γ n (rootSharpMordellConjecture h) (H γ n h1 h2 (rootSharpMordellConjecture h) (rootSharpMordellConjecture_3 γ n h hh))

theorem oneOf (H : _root_.Arithmetic.SmoothCurve.PsiOfOne) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact rootSharpMordellConjecture_19 γ n (rootArithmetic_33 h) (H γ n h1 h2 (rootArithmetic_33 h) (rootArithmetic_22 γ n h hh))

theorem rootArithmetic_14 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (rootSharpMordellConjecture h) (rootSharpMordellConjecture_19 γ n h hh)
  exact ⟨c, fun s F i1Impl i2Impl hr hs P hg hd => @hc s F i1Impl i2Impl hr hs (rootSharpMordellConjecture_2 P) hg hd⟩

theorem rootSharpMordellConjecture_8 (G : ℕ → ℕ) (H : _root_.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (rootArithmetic_33 h) (rootArithmetic_32 γ n h hh)
  exact ⟨c, fun s F i1Impl i2Impl hr hs P hg hd => @hc s F i1Impl i2Impl hr hs (rootArithmetic_11 P) hg hd⟩

theorem rootIdentity_11 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.Arithmetic.SmoothCurve.Pair.DiscLe (rootArithmetic_11 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem rootIdentity_2 {F : Type} [Field F] [NumberField F] (P : _root_.Arithmetic.SmoothCurve.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe (rootSharpMordellConjecture_2 P) = _root_.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem rootIdentity_8 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.Arithmetic.SmoothCurve.discHeight F (rootArithmetic_11 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (rootIdentity_11 P)

theorem valueOf {F : Type} [Field F] [NumberField F] (P : _root_.Arithmetic.SmoothCurve.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F (rootSharpMordellConjecture_2 P) = _root_.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (rootIdentity_2 P)

theorem rootArithmetic_18 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := rootArithmetic_32 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F i1Impl i2Impl P w hg hw => ?_⟩
  rw [← valueOf P]
  exact @hc F i1Impl i2Impl P w hg hw

theorem rootSharpMordellConjecture_14 (H : _root_.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := rootSharpMordellConjecture_19 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F i1Impl i2Impl P w hg hw => ?_⟩
  rw [← rootIdentity_8 P]
  exact @hc F i1Impl i2Impl P w hg hw

theorem rootArithmetic_10 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F i1Impl i2Impl P hr hy hs
  rw [← valueOf P]
  exact @H s F i1Impl i2Impl (rootSharpMordellConjecture_2 P) hr hy hs

theorem rootSharpMordellConjecture_12 (G : ℕ → ℕ) (H : _root_.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F i1Impl i2Impl P hr hy hs
  rw [← rootIdentity_8 P]
  exact @H s F i1Impl i2Impl (rootArithmetic_11 P) hr hy hs

theorem rootArithmetic_17 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (rootSharpMordellConjecture_5 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F i1Impl i2Impl P w hg hw =>
    (congrFun (rootIdentity_2 P) (w + c)).mp (@hc F i1Impl i2Impl (rootSharpMordellConjecture_2 P) w hg (hasHeight Φ s r k n P w hw))⟩

theorem rootSharpMordellConjecture_23 (H : _root_.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (rootArithmetic_16 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F i1Impl i2Impl P w hg hw =>
    (congrFun (rootIdentity_11 P) (w + c)).mp (@hc F i1Impl i2Impl (rootArithmetic_11 P) w hg (rootArithmetic_34 Φ s r k n P w hw))⟩

theorem rootArithmetic_31 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := rootArithmetic_32 γ n _ hp Φ
    refine ⟨c, fun F i1Impl i2Impl P w hg hw => ?_⟩
    rw [← valueOf P]
    exact @hc F i1Impl i2Impl P w hg hw
  · intro r s ε hr hs he F i1Impl i2Impl hd P hg hn
    rw [← valueOf P]
    exact @hi r s ε hr hs he F i1Impl i2Impl hd (rootSharpMordellConjecture_2 P) hg hn

theorem rootSharpMordellConjecture_13 (G : ℕ → ℕ) (H : _root_.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := rootSharpMordellConjecture_19 γ n _ hp Φ
    refine ⟨c, fun F i1Impl i2Impl P w hg hw => ?_⟩
    rw [← rootIdentity_8 P]
    exact @hc F i1Impl i2Impl P w hg hw
  · intro r s ε hr hs he F i1Impl i2Impl hd P hg hn
    rw [← rootIdentity_8 P]
    exact @hi r s ε hr hs he F i1Impl i2Impl hd (rootArithmetic_11 P) hg hn

theorem rootArithmetic_25 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (rootSharpMordellConjecture h) (rootSharpMordellConjecture_3 γ n h hh)
  exact ⟨c, fun s F i1Impl i2Impl hr hs P hg hd => @hc s F i1Impl i2Impl hr hs (rootSharpMordellConjecture_2 P) hg hd⟩

theorem rootSharpMordellConjecture_16 (G : ℕ → ℕ) (H : _root_.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (rootArithmetic_33 h) (rootArithmetic_22 γ n h hh)
  exact ⟨c, fun s F i1Impl i2Impl hr hs P hg hd => @hc s F i1Impl i2Impl hr hs (rootArithmetic_11 P) hg hd⟩

theorem rootArithmetic_30 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (rootSharpMordellConjecture_5 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F i1Impl i2Impl P w hg hw
  obtain ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, σ, sumMemSubmodule_2⟩ := hw
  exact @hc F i1Impl i2Impl (rootSharpMordellConjecture_2 P) w hg ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, splitInProof σ, sumMemSubmodule_2⟩

theorem rootSharpMordellConjecture_9 (H : _root_.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (rootArithmetic_16 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F i1Impl i2Impl P w hg hw
  obtain ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, σ, sumMemSubmodule_2⟩ := hw
  exact @hc F i1Impl i2Impl (rootArithmetic_11 P) w hg ⟨E, j1Impl, j2Impl, hValuationSubringGtPowerSeries, rootArithmetic_28 σ, sumMemSubmodule_2⟩

theorem rootArithmetic_27 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell) : _root_.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (rootSharpMordellConjecture h) (rootSharpMordellConjecture_3 γ n h hh)
  exact ⟨C, fun F i1Impl i2Impl hr P hg hd => @hC F i1Impl i2Impl hr (rootSharpMordellConjecture_2 P) hg hd⟩

theorem rootSharpMordellConjecture_6 (H : _root_.Arithmetic.SmoothCurve.SharpMordell) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (rootArithmetic_33 h) (rootArithmetic_22 γ n h hh)
  exact ⟨C, fun F i1Impl i2Impl hr P hg hd => @hC F i1Impl i2Impl hr (rootArithmetic_11 P) hg hd⟩

theorem rootArithmetic_15 (g n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (rootSharpMordellConjecture_5 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (rootArithmetic_3 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P σ S
  exact @hB F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootSharpMordellConjecture_2 P) (splitInProof σ) S

theorem rootSharpMordellConjecture_18 (g n : ℕ) (h : _root_.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (rootArithmetic_16 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (rootSharpMordellConjecture_4 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P σ S
  exact @hB F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootArithmetic_11 P) (rootArithmetic_28 σ) S

theorem rootArithmetic_20 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties) : _root_.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F i1Impl i2Impl P E i3Impl i4Impl powBoundInProof_12
  obtain ⟨h1, E', j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, ⟨σ⟩⟩ := @h F i1Impl i2Impl (rootSharpMordellConjecture_2 P) E i3Impl i4Impl powBoundInProof_12
  exact ⟨fun n τ => h1 n (splitInProof τ), E', j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, ⟨rootArithmetic_28 σ⟩⟩

theorem rootSharpMordellConjecture_10 (h : _root_.Arithmetic.SmoothCurve.SplittingProperties) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F i1Impl i2Impl P E i3Impl i4Impl powBoundInProof_12
  obtain ⟨h1, E', j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, ⟨σ⟩⟩ := @h F i1Impl i2Impl (rootArithmetic_11 P) E i3Impl i4Impl powBoundInProof_12
  exact ⟨fun n τ => h1 n (rootArithmetic_28 τ), E', j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10, ⟨splitInProof σ⟩⟩

theorem inverse {F : Type} [Field F] [NumberField F] :
    (∀ P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F, rootSharpMordellConjecture_2 (rootArithmetic_11 P) = P ∧ (rootArithmetic_11 P).C.genus = P.C.genus ∧
      (rootArithmetic_11 P).degree = P.degree ∧ (rootArithmetic_11 P).conductor = P.conductor) ∧
    (∀ P : _root_.Arithmetic.SmoothCurve.Pair F, rootArithmetic_11 (rootSharpMordellConjecture_2 P) = P) ∧
    (∀ Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily, rootSharpMordellConjecture_22 (rootArithmetic_35 Φ) = Φ) ∧ ∀ Φ : _root_.Arithmetic.SmoothCurve.WeilFamily, rootArithmetic_35 (rootSharpMordellConjecture_22 Φ) = Φ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem rootIff_3 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.Arithmetic.MilnorWood.nestedBound 24) := by
  rw [rootIdentity_13]
  exact ⟨rootArithmetic_14 _, rootSharpMordellConjecture_8 _⟩

theorem rootIff_17 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.Arithmetic.MilnorWood.nestedBound 24) := by
  rw [rootIdentity_13]
  exact ⟨rootArithmetic_10 _, rootSharpMordellConjecture_12 _⟩

theorem least : _root_.SharpMordellConjecture.Least ↔ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.Arithmetic.SmoothCurve.Pair F),
    2 < 2 * P.C.genus + P.degree → IsGLB {h | P.DiscLe h} (_root_.Arithmetic.SmoothCurve.discHeight F P) :=
  ⟨fun H F i1Impl i2Impl P hy => @H F i1Impl i2Impl (rootSharpMordellConjecture_2 P) hy, fun H F i1Impl i2Impl P hy => @H F i1Impl i2Impl (rootArithmetic_11 P) hy⟩

theorem metricStrictBound (G : ℕ → ℕ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscMordell G ↔ _root_.Arithmetic.SmoothCurve.DiscMordell G := by
  constructor
  · intro h s F i1Impl i2Impl P
    exact @h s F i1Impl i2Impl (rootSharpMordellConjecture_2 P)
  · intro h s F i1Impl i2Impl P
    exact @h s F i1Impl i2Impl (rootArithmetic_11 P)

theorem line (n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n r a b B ↔ _root_.Arithmetic.SmoothCurve.LineHeightWith n r a b B := by
  constructor
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootSharpMordellConjecture_2 P)
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootArithmetic_11 P)

theorem point (g r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscHeightAt g r ε B ↔ _root_.Arithmetic.SmoothCurve.DiscHeightAt g r ε B := by
  constructor
  · intro h F i1Impl i2Impl C
    exact @h F i1Impl i2Impl (rootSharpMordellConjecture_4 C)
  · intro h F i1Impl i2Impl C
    exact @h F i1Impl i2Impl (rootArithmetic_3 C)

theorem rootIff (g r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightWith g r a b B ↔ _root_.Arithmetic.SmoothCurve.HeightWith g r a b B := by
  constructor
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 C
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootSharpMordellConjecture_4 C)
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 C
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootArithmetic_3 C)

theorem pair (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairHeightAt g n r ε B ↔ _root_.Arithmetic.SmoothCurve.PairHeightAt g n r ε B := by
  constructor
  · intro h F i1Impl i2Impl P
    exact @h F i1Impl i2Impl (rootSharpMordellConjecture_2 P)
  · intro h F i1Impl i2Impl P
    exact @h F i1Impl i2Impl (rootArithmetic_11 P)

theorem pole (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B ↔ _root_.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B := by
  constructor
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootSharpMordellConjecture_2 P)
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootArithmetic_11 P)

theorem canonical (g n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B ↔ _root_.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B := by
  constructor
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P C
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootSharpMordellConjecture_2 P) (rootSharpMordellConjecture_4 C)
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P C
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootArithmetic_11 P) (rootArithmetic_3 C)

theorem forms (g n d : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B ↔ _root_.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B := by
  constructor
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P σ S
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootSharpMordellConjecture_2 P) (splitInProof σ) S
  · intro h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 P σ S
    exact @h F E i1Impl i2Impl i3Impl i4Impl powBoundInProof_12 (rootArithmetic_11 P) (rootArithmetic_28 σ) S

theorem rootIff_2 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiFibre ↔ _root_.Arithmetic.SmoothCurve.PsiFibre :=
  ⟨fun ⟨h, H⟩ => ⟨_, rootArithmetic_22 0 4 h H⟩, fun ⟨h, H⟩ => ⟨_, rootSharpMordellConjecture_3 0 4 h H⟩⟩

theorem rootIff_5 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds ↔ _root_.Arithmetic.SmoothCurve.HeightAckermannBounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds _root_.Arithmetic.SmoothCurve.HeightAckermannBounds
  exact forall_congr' fun s => and_congr (forall_congr' fun n => imp_congr_right fun _ => line _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => and_congr
      (imp_congr_right fun _ => and_congr (point _ _ _ _) (rootIff _ _ _ _ _))
      (forall_congr' fun n => imp_congr_right fun _ => and_congr (pair _ _ _ _ _) (pole _ _ _ _ _)))

theorem rootIff_8 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds ↔ _root_.Arithmetic.SmoothCurve.CanonicalAckermannBounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds _root_.Arithmetic.SmoothCurve.CanonicalAckermannBounds
  exact forall_congr' fun s => forall_congr' fun g => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun _ => canonical _ _ _ _ _ _

theorem rootIff_7 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds ↔ _root_.Arithmetic.SmoothCurve.DivisorAckermannBounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds _root_.Arithmetic.SmoothCurve.DivisorAckermannBounds
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem named (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G ↔ _root_.Arithmetic.SmoothCurve.SharpMordellExplicit G :=
  ⟨rootArithmetic_31 G, rootSharpMordellConjecture_13 G⟩

theorem rootIff_6 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G ↔ _root_.Arithmetic.SmoothCurve.SharpMordellAllWith G :=
  ⟨rootArithmetic_14 G, rootSharpMordellConjecture_8 G⟩

theorem rootIff_4 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G ↔ _root_.Arithmetic.SmoothCurve.SharpMordellWith G :=
  ⟨rootArithmetic_25 G, rootSharpMordellConjecture_16 G⟩

theorem rootIff_11 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms ↔ _root_.Arithmetic.SmoothCurve.DivisorForms := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms _root_.Arithmetic.SmoothCurve.DivisorForms
  rw [rootIdentity_13]
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem rootIff_14 : _root_.SharpMordellConjecture.ExplicitInequalities ↔
    ((_root_.Arithmetic.SmoothCurve.SharpMordellExplicit fun s => ack 19 (s + 5)) ∧
      _root_.Arithmetic.SmoothCurve.SharpMordellAllWith fun s => ack 19 (s + 5)) := by
  unfold _root_.SharpMordellConjecture.ExplicitInequalities
  rw [named, rootIff_6]

theorem rootIff_16 : _root_.SharpMordellConjecture.SharpInequality ↔
    (_root_.Arithmetic.SmoothCurve.PsiExists ∧ _root_.Arithmetic.SmoothCurve.SharpMordellAll ∧ _root_.Arithmetic.SmoothCurve.FiniteBad) :=
  and_congr ⟨rootArithmetic_21, rootSharpMordellConjecture_7⟩ (and_congr ⟨rootArithmetic_13, rootSharpMordellConjecture_11⟩ ⟨rootArithmetic_24, rootSharpMordellConjecture_21⟩)

theorem rootIff_12 : _root_.SharpMordellConjecture.Comparisons ↔
    (_root_.Arithmetic.SmoothCurve.Complete ∧ _root_.Arithmetic.SmoothCurve.Comparable ∧ _root_.Arithmetic.SmoothCurve.PsiOfOne ∧
      _root_.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.Arithmetic.MilnorWood.nestedBound 24)) :=
  and_congr ⟨rootArithmetic_29, rootSharpMordellConjecture_20⟩ (and_congr ⟨rootArithmetic_36, rootSharpMordellConjecture_17⟩ (and_congr ⟨rootArithmetic_23, oneOf⟩ rootIff_3))

theorem iffRootSharpMordellConjecture_2 : _root_.SharpMordellConjecture.ExplicitConstantsForm ↔
    (_root_.Arithmetic.SmoothCurve.DiscIsPsi ∧ _root_.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.Arithmetic.MilnorWood.nestedBound 24) ∧
      _root_.Arithmetic.SmoothCurve.DiscsOfWeil ∧ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.Arithmetic.SmoothCurve.Pair F),
        2 < 2 * P.C.genus + P.degree → IsGLB {h | P.DiscLe h} (_root_.Arithmetic.SmoothCurve.discHeight F P)) :=
  and_congr ⟨rootArithmetic_18, rootSharpMordellConjecture_14⟩ (and_congr rootIff_17 (and_congr ⟨rootArithmetic_17, rootSharpMordellConjecture_23⟩ least))

theorem rootIff_9 : _root_.SharpMordellConjecture.AckermannBounds ↔
    ((_root_.Arithmetic.SmoothCurve.SharpMordellWith fun s => ack 19 (s + 5)) ∧
      (_root_.Arithmetic.SmoothCurve.DiscMordell fun s => ack 19 (s + 5)) ∧
      _root_.Arithmetic.SmoothCurve.HeightAckermannBounds ∧ _root_.Arithmetic.SmoothCurve.CanonicalAckermannBounds ∧ _root_.Arithmetic.SmoothCurve.DivisorAckermannBounds) := by
  unfold _root_.SharpMordellConjecture.AckermannBounds
  rw [rootIff_4, metricStrictBound, rootIff_5, rootIff_8, rootIff_7]

theorem rootIff_15 : _root_.SharpMordellConjecture.AuxiliaryInequalities ↔
    (_root_.Arithmetic.SmoothCurve.WeilOfDiscs ∧ _root_.Arithmetic.SmoothCurve.PsiFibre ∧ _root_.Arithmetic.SmoothCurve.SharpMordell) :=
  and_congr ⟨rootArithmetic_30, rootSharpMordellConjecture_9⟩ (and_congr rootIff_2 ⟨rootArithmetic_27, rootSharpMordellConjecture_6⟩)

theorem iffRootSharpMordellConjecture : _root_.SharpMordellConjecture.Families ↔
    ((∀ g n : ℕ, 2 < 2 * g + n → _root_.Arithmetic.SmoothCurve.PointedHeight g n) ∧
      _root_.Arithmetic.SmoothCurve.DivisorForms ∧ _root_.Arithmetic.SmoothCurve.SplittingProperties) :=
  and_congr (forall_congr' fun g => forall_congr' fun n => imp_congr_right fun _ => ⟨rootArithmetic_15 g n, rootSharpMordellConjecture_18 g n⟩)
    (and_congr rootIff_11 ⟨rootArithmetic_20, rootSharpMordellConjecture_10⟩)

theorem rootIff_13 : _root_.SharpMordellConjecture.Rings ↔
    (_root_.Arithmetic.MilnorWood.PointHeightDiagonal ∧ _root_.Arithmetic.MilnorWood.PairHeightDiagonal) :=
  Iff.of_eq (congrArg₂ And rootIdentity_12 rootIdentity_14)

end OneOfToNodalFamilyTheory

end

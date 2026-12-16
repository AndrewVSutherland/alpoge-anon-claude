import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.HypersurfaceFiniteness.ExplicitBounds

noncomputable section

open MvPolynomial Metric Arithmetic Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic

namespace ProjectiveVarieties

def MvPolynomialIdealCondition_3 (a b : ℕ) : Prop := ∀ (N n d M s e : ℕ) (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (x : Fin M → K) (g : Fin s → MvPolynomial (Fin M) k) (I : Ideal (MvPolynomial (Fin N) K)), x ≠ 0 →
  (∀ l, (g l).IsHomogeneous e) → IdealMvPolynomialCutMoveData n d a b I → MvPolynomialIsHomogeneousCondition_13 I →
  (∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → Log.OffBoundary g e x O → GoodReductionImpl n d a b O I) →
    (∃ (h : GL (Fin N) (AlgebraicClosure K)) (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))),
      (∀ f ∈ G, ∀ α, IsAlgebraic k (f.coeff α)) ∧
        ∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ IsSaturated (Ideal.span G) f) ∨
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios k p m (fun i => BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f i)) ∧
        ∀ i (O : ValuationSubring K), (∀ c : k, algebraMap k K c ∈ O) → Log.IsLogOn g e x O (BombieriLang.existsSubalgebraAlgebraicIndependent k m τ (f i))

def DerivationSpaceCondition : Prop := ∀ (k A : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (p : ℕ)
  (δ : Fin p → Derivation k A A) (W : (A →ₐ[k] ℂ) → ℝ) (U : Set (Space p)) (Φ : Space p → A →ₐ[k] ℂ) (g : Space p → ℂ)
  (V : Space p → Matrix (Fin p) (Fin p) ℂ), 0 < p → MatrixIsOpenCondition δ W → IsOpen U →
  (∀ a, AnalyticOnNhd ℂ (fun y => Φ y a) U) → AnalyticOnNhd ℂ g U →
  (∀ y ∈ U, g y ≠ 0 ∧ (V y).det ≠ 0 ∧ ∀ a j, fderiv ℂ (fun y' => Φ y' a) y (tendstoGtAtTop_3 j) = ∑ i, V y j i * Φ y (δ i a)) →
    ExpCondition U (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) ∧
      ∀ y ∈ U, ∃ r > 0, ∃ c > 0, SpaceContDiffCondition_2 (ball y r) c fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)

structure FramesData : Prop where
  hMap_77 : SpaceContDiffAtCondition → DerivationSpaceCondition
  globalInProof_8 : CharZeroHasTrdegCondition → MvPolynomialPolynomialCondition_2 → SmoothHypersurfaces.SubalgebraIsFractionRingCondition_3 → DerivationSpaceCondition → SmoothHypersurfaces.BelowInProof → SmoothHypersurfaces.SystemValuationCondition → SubalgebraIsFractionRingCondition_2
  submonoidCondition_5 : SubmonoidCondition_3 → PtsDetIdentityCondition → IdealAddSubmonoidCondition
  smoothHypersurfacesQuantitative_2 : InrGtFlowData → CharZeroAevalCondition → ValuationSubringSubgroupCondition → CharZeroValuationSubringCondition_16 → CharZeroIdealCondition_3 → AddSubmonoidEtaleCoordinates → MvPolynomialIsHomogeneousCondition_6 → SmoothHypersurfaces.CoeffEvalCondition →
    ∀ a b, 0 < a → ProjectiveVarietiesCondition_4 a b → MvPolynomialIdealCondition_3 a b

theorem szpiro {a b : ℕ} (ha : 0 < a) (hm : ProjectiveVarietiesCondition_4 a b) (f : SmoothHypersurfaces.TangentTangentSmoothHypersurfaces) (y : SmoothHypersurfaces.FramesData) (z : SmoothHypersurfaces.ExplicitBoundsImpl)
    (subringInProof_22 : PtsDetIdentityCondition) (decreasingByInProof : SmoothHypersurfaces.Hodge.ContinuousOnMetricCondition) (l : SmoothHypersurfacesCramerRadicalData) (m : TangentTangentSmoothHypersurfaces) (t : DeriveConstantRatioFlowData) (x : FramesData) :
    (NumberFieldHeightOneSpectrum_2 a b ∧ SzpiroImpl a b) ∧ MvPolynomialIdealCondition_3 a b :=
  have coeffIffRange := y.reg z.evaluation f.smoothHypersurfaces
  have ev := y.submonoidCondition_2 z.openPartialHomeomorphEqTarget z.birationalInProof z.birationalInProof_2 z.birationalInProof_7 f.smoothHypersurfaces
  have be := y.below z.birationalInProof_11 z.birationalInProof_12 (y.mvPolynomialDistinct z.birationalInProof_10)
  have prodEqZero : SmoothHypersurfaces.SmoothHypersurfacesSubmoduleChart := ⟨y.smoothHypersurfaces_2 z.compactness, y.smoothHypersurfaces_6 z.compactnessInProof,
    y.flowInProof z.integralFilter_2 coeffIffRange y.compactnessInProof_2, y.submoduleChart z.logInProof_20 f.smoothHypersurfaces,
    y.globalInProof_8 z.equivFinIsIntegral z.birationalInProof_9 ev (y.hMap_77 z.birationalInProof_4) be y.explicitConstantsForm⟩
  have equivPerm := x.globalInProof_8 z.equivFinIsIntegral z.birationalInProof_9 ev (x.hMap_77 z.birationalInProof_4) be y.explicitConstantsForm
  have toSubmoduleInProof_2 := x.submonoidCondition_5 z.birationalInProof_2 subringInProof_22
  have k := matrixRadical f l m
  have isNonarchimedeanFactorial := k.toSmoothHypersurfacesSatGenFlowData
  have mm := t.globalInProof_11 isNonarchimedeanFactorial
  have cl := t.closure k.field
  have fl := t.globalInProof_2 k mm cl
  have st := t.adjoinLeSubmodule k fl (t.globalInProof_7 k (t.sep isNonarchimedeanFactorial t.globalInProof_10 mm (t.ratio isNonarchimedeanFactorial t.globalInProof_10 (t.constant isNonarchimedeanFactorial))
    (t.hMap_95 isNonarchimedeanFactorial t.globalInProof_10 t.derive (t.isSchemeTheoreticallyDominantSpec isNonarchimedeanFactorial) (t.globalInProof_14 t.globalInProof_10))) cl fl) (t.zMod_57 k.aevalInProof)
    (t.submoduleLeSum k.aevalInProof) (t.lieEqIsNilpotent k.aevalInProof)
  ⟨szpiro_2 ha hm f prodEqZero decreasingByInProof equivPerm toSubmoduleInProof_2 l m t,
    x.smoothHypersurfacesQuantitative_2 k (m.globalInProof k (m.globalInProof_12 k) (m.globalInProof_9 k)) fl (t.stabInProof_7 k st (t.hMap_54 k (m.globalInProof_4 k)))
      (t.stabInProof_4 k st) (matrixRadicalTangent f toSubmoduleInProof_2 l m) (matrixRadicalArrGt f prodEqZero decreasingByInProof equivPerm l m) coeffIffRange a b ha hm⟩

end ProjectiveVarieties

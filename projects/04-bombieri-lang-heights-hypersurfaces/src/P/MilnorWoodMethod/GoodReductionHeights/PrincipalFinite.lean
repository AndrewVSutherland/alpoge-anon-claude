import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

noncomputable section

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem submoduleSubsetSpan_10 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {B : X → ℝ} (h : U.LinearIndependentCondition B) : U.ContinuousOnClosedBallCondition B :=
  Submodule.subset_span h

private theorem submoduleSubMem {U : SpaceMvPolynomialIsCoveringMapOnData X n} {φ : X → ℝ} (c : ℝ) (hα : U.LinearIndependentCondition U.α)
    (h : U.LinearIndependentCondition (φ + c • U.α)) : U.ContinuousOnClosedBallCondition φ := by
  have hφ : φ = (φ + c • U.α) - c • U.α := by simp
  rw [hφ]
  exact Submodule.sub_mem _ (submoduleSubsetSpan_10 h) (Submodule.smul_mem _ c (submoduleSubsetSpan_10 hα))

private theorem hdHl (hP : TopologicalSpaceSpaceCondition_6) (U : SpaceMvPolynomialIsCoveringMapOnData X n) {T : ValuationAlgebraMapNatTraceDualData X n} {φ φ' : X → ℝ}
    (e : ℤ) (h : T.CharZeroSchemeCondition φ) (h' : T.CharZeroSchemeCondition φ') : T.CharZeroSchemeCondition (φ + (e : ℝ) • φ') :=
  ((hP n X U φ φ').2.1 T e).2 h h'

private theorem differentiableOnConstOneNeZero (hP : TopologicalSpaceSpaceCondition_6) (U : SpaceMvPolynomialIsCoveringMapOnData X n) (T : ValuationAlgebraMapNatTraceDualData X n) : T.CharZeroSchemeCondition 0 :=
  ((hP n X U 0 0).2.1 T 0).1

end Weights

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private theorem targetEqIntegralIdentity (A : MvPolynomialLenData k K n) (P : FilterCondition_2 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (c M j e r : ℕ) : target A P a U c M j e r =
      0 + ((M : ℤ) : ℝ) • fieldEquivMatrixCondition A U c (integralIdentity_3 A a) + ((-(j : ℤ) : ℤ) : ℝ) • P.vEqAlgebraicIndependent 0 + ((j : ℤ) : ℝ) • P.vEqAlgebraicIndependent 1 +
        ((-(e : ℤ) : ℤ) : ℝ) • P.vEqAlgebraicIndependent 4 + ((r : ℤ) : ℝ) • P.factorialBound := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  push_cast
  ring

private theorem integralIdentityEqTarget (A : MvPolynomialLenData k K n) (P : FilterCondition_2 K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K}
    (U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n) (c M j e r : ℕ) :
    fieldEquivMatrixCondition A U c (integralIdentity_3 A a) + target A P a U c M j e r = target A P a U c (M + 1) j e r := by
  funext x
  simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem principalFinite : SystemConditionCondition_2 := by
  intro h principal exact finite base baseIdealMembership k K _ _ _ _ n c P A a l R U elimSym_2 hglue hvol hlead hElimIdentity_2 hunit hRealEqTrue
    hm B hn matrixZMod_46 hdetImpl dualNumber_35
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨transcendentalAlgebraMap_9, hbig, N, b, T, infinitePlaceInProof, ψ, σ, a₀, elimInProof_171, hByIdentity_32, hle, hle', hθ, hInfinitePlaceHle, hHdisc_3, hT⟩ :=
    baseIdealMembership k K (n + 1) c P A a l R U elimSym_2 hglue hvol hlead hElimIdentity_2 hunit hRealEqTrue hm
  set κ := fieldEquivMatrixCondition A U c (integralIdentity_3 A a)
  have hvar : U.IsConnectedCondition := hRealEqTrue.dimKer
  have hPullIdentity : U.MvPolynomialEvalCondition := hvar.1
  obtain ⟨-, -, -, -, -, -, hα, -, primeFactorsInProof_6⟩ := h.bGt.detIdentityZeroLeOne (n + 1) (MvPolynomialAevalCondition R) U hPullIdentity
  have hcovers : ElimCondition_2 U T := hByIdentity_32.covers
  have hByIdentity_232 : U.ContinuousOnClosedBallCondition κ := submoduleSubMem _ hα hHdisc_3
  have hHcovers_3 : U.ContinuousOnClosedBallCondition ((P.m : ℝ) • ψ) := submoduleSubMem _ hα hInfinitePlaceHle
  have hAddIdentity_72 : U.ContinuousOnClosedBallCondition ψ := by
    have hψ : ψ = (P.m : ℝ)⁻¹ • ((P.m : ℝ) • ψ) := by
      rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
    rw [hψ]
    exact Submodule.smul_mem _ _ hHcovers_3
  have hHcovers_2 : U.ContinuousOnClosedBallCondition P.θ :=
    Submodule.sub_mem _ (submoduleSubsetSpan_10 (transcendentalAlgebraMap_9 2)) (submoduleSubsetSpan_10 (transcendentalAlgebraMap_9 3))
  have hHcovers : ∀ v, U.ContinuousOnClosedBallCondition (U.normLeBoundedContinuousFunction ((P.m : ℝ) • ψ) κ v) := fun v =>
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (submoduleSubsetSpan_10 hα))
      (Submodule.smul_mem _ _ hHcovers_3)) (Submodule.smul_mem _ _ hByIdentity_232)
  have hTargetIdentity : ∀ M j e r, U.ContinuousOnClosedBallCondition (target A P a U c M j e r) := fun M j e r =>
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hByIdentity_232)
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (submoduleSubsetSpan_10 (transcendentalAlgebraMap_9 0)) (submoduleSubsetSpan_10 (transcendentalAlgebraMap_9 1)))))
      (Submodule.smul_mem _ _ (submoduleSubsetSpan_10 (transcendentalAlgebraMap_9 4)))) (Submodule.smul_mem _ _ (submoduleSubsetSpan_10 hbig))
  have hByIdentity_347 : ∀ v γ, (T γ).CharZeroSchemeCondition (U.normLeBoundedContinuousFunction ((P.m : ℝ) • ψ) κ v) := by
    intro v γ
    have hMatrixGt_2 : U.normLeBoundedContinuousFunction ((P.m : ℝ) • ψ) κ v =
        0 + ((v.1 : ℤ) : ℝ) • U.α + ((v.2.1 : ℤ) : ℝ) • ((P.m : ℝ) • ψ) + ((v.2.2 : ℤ) : ℝ) • κ := by
      simp [SpaceMvPolynomialIsCoveringMapOnData.normLeBoundedContinuousFunction]
    rw [hMatrixGt_2]
    exact hdHl principal U _ (hdHl principal U _
      (hdHl principal U _ (differentiableOnConstOneNeZero principal U _) (hT γ).2.2.1) (hT γ).2.2.2.1)
      (hT γ).2.2.2.2.1
  have hTargetEqBy_2 : ∀ M j e r γ, (T γ).CharZeroSchemeCondition (target A P a U c M j e r) := by
    intro M j e r γ
    have hγ := hT γ
    rw [targetEqIntegralIdentity]
    refine hdHl principal U _ (hdHl principal U _ (hdHl principal U _
      (hdHl principal U _ (hdHl principal U _ (differentiableOnConstOneNeZero principal U _)
      hγ.2.2.2.2.1) (hγ.2.2.2.2.2.2 0)) (hγ.2.2.2.2.2.2 1)) (hγ.2.2.2.2.2.2 4)) hγ.2.2.2.2.2.1
  have detIdentity_104 : ∀ Λ, ContinuousOn Λ U.Ω → (∀ γ, (T γ).CharZeroSchemeCondition Λ) → B.GenusConditionDerivationCondition U κ Λ := fun Λ hΛ hPowBound_91 =>
    h.rangeMemNonunits (n + 1) N (MvPolynomialAevalCondition R) U B T P.θ κ Λ (fun γ => a (b γ)) hvar hcovers (primeFactorsInProof_6 κ hByIdentity_232).1 hΛ
      (fun γ => ⟨(hT γ).1, hPowBound_91 γ, (hT γ).2.1⟩) hdetImpl
  have hdata : B.IsOpenIndepCondition U ψ κ P.θ P.m :=
    { dimKer := hvar
      pos := hm
      bound := h.bound (n + 1) (MvPolynomialAevalCondition R) U B ψ hPullIdentity hAddIdentity_72
        (((principal (n + 1) (MvPolynomialAevalCondition R) U P.ψ ψ).2.2.2 hle').2.2 hle B matrixZMod_46)
      cocyclesInProof := h.cocyclesInProof (n + 1) (MvPolynomialAevalCondition R) U B P.θ hPullIdentity hHcovers_2 hdetImpl dualNumber_35
      valuationIdentity_19 := h.valuationIdentity_19 (n + 1) N (MvPolynomialAevalCondition R) U B T P.θ (fun γ => a (b γ)) hvar hcovers (fun γ => (hT γ).1) hdetImpl
      free := ⟨c, hHdisc_3, hInfinitePlaceHle⟩
      boundary := ⟨⟨P.vEqAlgebraicIndependent 2, P.vEqAlgebraicIndependent 3, transcendentalAlgebraMap_9 2, transcendentalAlgebraMap_9 3, rfl⟩, hθ⟩
      finite := finite (n + 1) N (MvPolynomialAevalCondition R) U T P.θ κ (fun γ => a (b γ)) hvar hcovers (primeFactorsInProof_6 _ hHcovers_2).1
        (primeFactorsInProof_6 κ hByIdentity_232).1 (fun γ => ⟨(hT γ).1, (hT γ).2.1⟩)
      rangeMemNonunits := fun v => detIdentity_104 _ (primeFactorsInProof_6 _ (hHcovers v)).1 (hByIdentity_347 v)
      exact := ⟨_, fun v => exact (n + 1) _ N c (MvPolynomialAevalCondition R) U _ infinitePlaceInProof T σ a₀ hvar elimInProof_171 hByIdentity_32 _ (hHcovers v)
        (hByIdentity_347 v)⟩ }
  refine ⟨fun ε hε => ?_, fun M j e r => ⟨(primeFactorsInProof_6 _ (hTargetIdentity M j e r)).1, ?_⟩⟩
  · have hpos := h.positive n P.m (MvPolynomialAevalCondition R) B U ψ κ P.θ hdata ε hε
    obtain ⟨C, hC⟩ := hle'
    have hAEqBy : U.Le (κ - ψ + ε • U.α) (κ - P.ψ + ε • U.α) :=
      ⟨C, fun x hx => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; linarith [hC x hx]⟩
    exact ((principal (n + 1) (MvPolynomialAevalCondition R) U _ _).2.2.2 hAEqBy).2.1 hpos
  · rw [← integralIdentityEqTarget]
    exact base (n + 1) (MvPolynomialAevalCondition R) U B κ _ hPullIdentity
      (detIdentity_104 _ (primeFactorsInProof_6 _ (hTargetIdentity M j e r)).1 (hTargetEqBy_2 M j e r))

end Arithmetic.MilnorWood.Cone

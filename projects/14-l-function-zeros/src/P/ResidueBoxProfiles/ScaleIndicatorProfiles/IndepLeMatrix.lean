module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.NNRealCoeNonneg2
public import P.EntropyEstimates.ShiftedEntropyInequality.SumLeMul
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.IndicatorMin
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.PolynomialLeSqrt
public import P.WittLinearExtension.TeichmullerFibres.SubfieldIdealInclusion
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r n : ℕ}
  {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)}

theorem indepLeMatrix (hW : ZeroFreeHalfPlane.IooCondition) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : PolynomialAPosMeasurableCondition p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → SpecAlgebraicClosureCarrier)
    (hℓ : ∀ v, (ℓ v).idealInclusion p = v) {B : Set ℝ} (hB : MeasurableSetPolynomialCondition L B)
    {e : ℕ} (he : Odd e) (s : SpecAlgebraicClosureCarrier) :
    ∃ u : SpecAlgebraicClosureCarrier, ∀ (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) {Δ : Type} {Z' : MixedSampleSpace → Δ}
      {y : OnePoint (ZMod p) → W.M.F}, (∀ v ∈ N, IsFixedByStabilizer Z' (y v)) → IsUniformLocal Z → Indep Z Z' →
      radius (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z u) ^ 2 ≤
        conePairing (coneRevIdealInclusion S L r N ℓ y Z s) (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z u) := by
  classical
  obtain ⟨f, g, hfg, hδ, c, hcd, hfix, elimNode⟩ := sumLeMul_11 N hN he
  obtain ⟨t, ht⟩ := elimNode s
  refine ⟨t, fun Z Δ Z' y hy hZImpl indepInProof_43 => ?_⟩
  have hK : MeasurableConditionCondition n (depIndicator r L.a L.c L.polynomialInProof_4 B e) := ValRevAeRestrictMemTheory.depIndicatorPolynomial L hB.1 e
  have hKI : CastSuccSuccCondition p (depIndicator r L.a L.c L.polynomialInProof_4 B e) := (sqrtIdentity_6 L hB hrp he 0).2.2.2.2.2.2.2
  have hP := fun v : OnePoint (ZMod p) => sqrtIdentity_6 L hB hrp he (e - c v)
  set u : OnePoint (ZMod p) → W.M.F := fun v => if v ∈ N then y v else 0 with hu
  have huP : ∀ v, SubmoduleMatrixSubmoduleSize (u v) := by
    intro v
    by_cases hvImpl : v ∈ N
    · simp only [hu, if_pos hvImpl]
      exact (hy v hvImpl).impMono indepInProof_43.2.1
    · simp only [hu, if_neg hvImpl]
      exact (ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 (X := W.M.F) Z').impMono indepInProof_43.2.1
  have key := SubalgebraAbsoluteValueCondition.subfieldIdealInclusion S hW hn hZImpl hK hKI f g hfg hδ N (fun v => e - c v) hfix
    (fun v => sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b) (fun v => indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c)
    (fun v => (hP v).1) (fun v h0 => (hP v).2.2.2.2.2.1 h0) (fun v => (hP v).2.1) (fun v => (hP v).2.2.2.1)
    (fun v i l μ hμ _ => (hP v).2.2.2.2.2.2.1 i l μ hμ) ℓ ℓ hℓ hℓ (fun v _ => (hP v).2.2.1) u huP s t ht
  have hsum := polynomialLeSqrt L hB hrp he N hN c (maxNatDegree f g) hcd
  have hT : radius (coneRev S n (depIndicator r L.a L.c L.polynomialInProof_4 B e) Z t) ^ 2 =
      coneInProof_3 p n (depIndicator r L.a L.c L.polynomialInProof_4 B e) (depIndicator r L.a L.c L.polynomialInProof_4 B e) := by
    rw [← matrixEqPow]
    exact matrixIdentity_32 S hK hK hZImpl t
  have hlab : coneRevIdealInclusion S L r N ℓ y Z s = fibZMod p N (fun v =>
      coneRev S n (sqrtInProof_4 r L.a (depInProof_20 L.a B e) (e - c v) L.b) Z (ℓ v) ⊞₂
        coneRev S n (indicatorMin_3 r L.a (depInProof_20 L.a B e) (e - c v) L.b L.c) Z (ℓ v) ⊞₂ u v) (s.idealInclusion p) := by
    unfold coneRevIdealInclusion
    refine memMapInvFunEq (fun v hvImpl => ?_) _
    rw [← addIdentity_40 S (hP v).1 (hP v).2.1 hZImpl, (hP v).2.2.2.2.1]
    simp only [hu, if_pos hvImpl]
  rw [hT, hlab]
  exact le_trans hsum key

end ArtinLSeries.IndicatorProfiles

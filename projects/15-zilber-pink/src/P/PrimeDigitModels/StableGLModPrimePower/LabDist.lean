module

public import P.PrimeDigitModels.StableGLModPrimePower.GroupTheoryLemmas

import P.PrimeDigitModels.StableGLModPrimePower.ValuationMvPolynomialCondition

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
export _root_.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer (smul)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsFixedByStabilizer
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {D : PrimeDigitModel W} {η l : ℝ} {G : PrimePowerFiltrationRule W j}

namespace LiftingModel

variable [W.IsDense] {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l) (hG : IsGoodRule D η l j G)

variable {ϱ realInProof_38 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : PrimePowerFiltrationRule W (j + 1)}

include h hG

theorem Lift.finsuppEqZMod (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (s) :
    AtTopMatrixCondition G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (lab q (fun E => ϱ • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) s) ∧
    O.embed (lab q (fun E => ϱ • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1)) s) =
      O.Z.F γ (onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) s) ⊞₂
        ϱ • (O.G' (column g 0) ⊞₂ O.G' (column g 1)) :=
  OnePointIcoTheory.finsuppSingleEqMatrixIdentity_2 h hG hq g s

theorem Lift.labEqCard (hq : O.Lift ϱ γ q) (g : stableGLModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.embed (fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) (evenForm (column g 0)) (evenForm (column g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (column g 0) ⊞₂ O.G' (column g 1)) ⊞₂
        fibZMod p C (fun v => O.Z.F γ (onePointZMod_9 p (reduceModP (column g 0)) (reduceModP (column g 1)) v)) s := by
  rw [boxMidIdentityEq]
  exact (OnePointIcoTheory.addEqAevalIdentity h hG hq g C s).2

variable {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem labEqAdd (hq : O.Lift ϱ γ q) {σ : mixedRenamingGroup} (h1 : moveVar σ E₁ = evenForm (column (1 : stableGLModPow p j) 0))
    (h2 : moveVar σ E₂ = evenForm (column (1 : stableGLModPow p j) 1)) (v) :
    σ • lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      OnePointIcoTheory.onePointZMod_11 q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [OnePointIcoTheory.labIdentity_5 hq.isCenteredEquivariant.eqv (liftGtAdd h hG O ϱ).isCenteredEquivariant.eqv hE σ v, h1, h2]

theorem Lift.labIdentity (hq : O.Lift ϱ γ q) {Δ : Type} {Z : MixedSampleSpace → Δ}
    (hZImpl : Indep (pairVariables E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, IsFixedByStabilizer Z (y v)) (s) :
    fibZMod p C (fun v => lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ fibZMod p C y s := by
  obtain ⟨σ, h1, h2, I, hI, hVolumeIdentity_2⟩ := OnePointIcoTheory.locEqSubmoduleZMod_2 hE hZImpl
  have hoff : ∀ v ∈ C, SubmoduleDependsOnCondition p j (σ • y v) := fun v hvImpl =>
    ⟨I, IsFixedByStabilizer.renamingZIdentity (IsFixedByStabilizer.smul (hy v hvImpl) σ) hI, hVolumeIdentity_2⟩
  apply MulAction.injective σ
  dsimp only
  rw [actSubmoduleGt, isometrySmulLipschitzWithEq, actSubmoduleGt, actSubmoduleGt]
  simp only [isometrySmulLipschitzWithEq, labEqAdd h hG hE hq h1 h2]
  exact OnePointIcoTheory.split h hG hq C hoff s

theorem Lift.spanUnivGeMatrixCondition (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    IsAsymptotic (spanUniv_4 W (j + 1) ![E₁, E₂]) (fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • onePointZMod_13 D η l j E₁ E₂ ⊞₂
        indicatorIdentityZMod D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, IsPolarToInvariants (fibZMod p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • spanUniv_4 W (j + 1) ![E₁, E₂]) := by
  have hy := liftGtAdd h hG O ϱ
  refine (spanUnivGeMatrixCondition_2 h hq.isBoundedWeight hq.isCenteredEquivariant.eqv hy.isCenteredEquivariant.eqv hq.isAsymptotic_digitFiltration hy.isAsymptotic_digitFiltration hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := OnePointIcoTheory.algebraicNumbersEqConj hE
  have hc := (powEqIntegral_2 C).choose_spec.2.2 _ O.Z _ _
    (OnePointIcoTheory.linearIndependentZMod (1 : stableGLModPow p j)) γ hq.isBoundedWeight s
  rw [castGtNeSec O h hG] at hc
  rw [← OnePointIcoTheory.distSmulEqvEq σ, actSubmoduleGt, funext (labEqAdd h hG hE hq h1 h2),
    OnePointIcoTheory.powEqCard h hG hq 1 C s]
  congr 1
  exact hc.symm

theorem Lift.toNNRealLabGe {G' : PrimePowerFiltrationRule W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (windowMass η) ≤ C.card * α) (s) :
    let ValuationMvPolynomialCondition : ℝ≥0 → PrimePowerFiltrationRule W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (ValuationMvPolynomialCondition α) (G.up (j + 1)) E₁ E₂ v
    radius (fibZMod p C x s) ^ 2 =
      C.card ^ 2 * radius (x s) ^ 2 - 2 * C.card * α * lo η l * (hiEnd η l - lo η l) +
      (hiEnd η l ^ 2 - lo η l ^ 2) ∧
    dist (fibZMod p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hiEnd η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibZMod p C x s)
      (lab (ValuationMvPolynomialCondition (α - (C.card : ℝ≥0)⁻¹)) (ValuationMvPolynomialCondition (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * windowMass η) / C.card := by
  intro ValuationMvPolynomialCondition c x
  obtain ⟨σ, h1, h2⟩ := OnePointIcoTheory.algebraicNumbersEqConj (j := j) hE
  have hcomapImpl : (C.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    contrapose! hk
    simp [Nat.lt_one_iff.1 (by exact_mod_cast hk), Real.exp_pos]
  have hDLeG := (liftGtAdd h hG O c).isCenteredEquivariant.eqv
  have eA := ((OnePointIcoTheory.liftInProof_10 h hG hG' hα).smul h hG c).isCenteredEquivariant.eqv
  have hx : ∀ v, σ • x v = OnePointIcoTheory.onePointZMod_11 (fun E => c • OnePointIcoTheory.ValuationMvPolynomialCondition G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    change σ • x v = lab _ _ (evenForm (column (1 : stableGLModPow p j) 0)) (evenForm (column (1 : stableGLModPow p j) 1)) v
    rw [← h1, ← h2, ← OnePointIcoTheory.labIdentity_5 eA hDLeG hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, lab, boxIdentity, ValuationMvPolynomialCondition]
  have hH : σ • fibZMod p C x s = fibZMod p C (OnePointIcoTheory.onePointZMod_11 (fun E => c • OnePointIcoTheory.ValuationMvPolynomialCondition G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [actSubmoduleGt, funext hx]
  obtain ⟨singleIdentity, evalIdentity, polynomialEqMvPolynomial⟩ := OnePointIcoTheory.zeroGe_2 h hG hG' hα 1 C hk s
  refine ⟨?_, ?_, ?_⟩
  · rw [← OnePointIcoTheory.distSmulEqvEq σ (fibZMod p C x s), hH, ← OnePointIcoTheory.distSmulEqvEq σ (x s), hx]; exact singleIdentity
  · rw [← dist_smul σ, smul_comm σ, hH, hx]; exact evalIdentity
  · rw [← dist_smul σ, smul_comm σ _ (fibZMod p C x s), hH,
      OnePointIcoTheory.labIdentity_5 (OnePointIcoTheory.liftInProof_10 h hG hG' (tsub_le_self.trans hα)).isCenteredEquivariant.eqv
        (OnePointIcoTheory.liftInProof_10 h hG hG' hcomapImpl).isCenteredEquivariant.eqv hE σ s, h1, h2]
    exact polynomialEqMvPolynomial

set_option linter.unusedVariables false in
theorem Lift.labDist_2 (hq : O.Lift (hiEndNNReal η l) (windowTent η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := lab q (fun E => hiEndNNReal η l • G.up (j + 1) E) E₁ E₂
    dist (fibZMod p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(windowMass η) := by
  intro Φ
  obtain ⟨σ, h1, h2⟩ := OnePointIcoTheory.algebraicNumbersEqConj (j := j) hE
  have hΦ := labEqAdd h hG hE hq h1 h2
  rw [← dist_smul σ, smul_comm σ, actSubmoduleGt, funext hΦ, hΦ]
  exact OnePointIcoTheory.distCard h hG hq 1 C s

end LiftingModel

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry

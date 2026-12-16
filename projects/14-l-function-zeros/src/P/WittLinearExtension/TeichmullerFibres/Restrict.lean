module
public import P.WittLinearExtension.TeichmullerWords.EvalEqZero
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {r n : ℕ}

structure SubmoduleZModOnePointConData (S : PrimePowerFiltrationSystem D) (n : ℕ) (σ : FinSignTypeAttributeData r) (Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → FinSignTypeAttributeData r) (δ : ℝ) where
  η : MonotoneCharZeroCondition p W.M
  transNeENNReal : η.MatrixSubmonoidEndCondition
  onePointSubfield_8 : ∀ s : OnePoint (PrimeFieldClosure p), IsFixedByStabilizer Z (η.ringHomBound s)
  hDistBound_2 : ∀ v : SpecAlgebraicClosureCarrier, dist (η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p (v.idealInclusion p))) (coneRev S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, SubmoduleMatrixSubmoduleSize u → 0 ≤ conePairing (submonoidEnd.coeffEqSupport _ u) η
  neg : ∀ B : FamElimInrDepNilData, -coneInProof_9 p n σ - δ ≤ conePairing (submonoidEnd.coeffEqSupport _ (B.existsCharZeroIsAlgClosed W)) η
  curBound : η.ringHomEqSupport ≤ matrixZModRange p n σ + δ
  gen : ∀ j, UnivFilterCondition_2 p (y j) → ∀ v : SpecAlgebraicClosureCarrier, coneRev_3 p n (y j) σ - δ ≤ conePairing (submonoidEnd.coeffEqSupport _ (coneRev S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : SpecAlgebraicClosureCarrier, (v = none → UnivFilterCondition_2 p (y j)) →
      coneInProof_3 p n (y j) σ - δ ≤ submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p (v.idealInclusion p)) (coneRev S n (y j) Z v) η

variable (S : PrimePowerFiltrationSystem D) {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} {σ : FinSignTypeAttributeData r}

def SubmoduleZModOnePointConData.restrictImpl {J J' : Type} {y : J → FinSignTypeAttributeData r} {y' : J' → FinSignTypeAttributeData r} (f : J → J') (hf : ∀ j, y' (f j) = y j)
    {δ δ' : ℝ} (hLe_108 : δ' ≤ δ) (c : SubmoduleZModOnePointConData S n σ Z y' δ') : SubmoduleZModOnePointConData S n σ Z y δ where
  η := c.η
  transNeENNReal := c.transNeENNReal
  onePointSubfield_8 := c.onePointSubfield_8
  hDistBound_2 v := (c.hDistBound_2 v).trans hLe_108
  pos := c.pos
  neg B := le_trans (by linarith) (c.neg B)
  curBound := c.curBound.trans (by linarith)
  gen j hj v := by
    have h := c.gen (f j) (by rw [hf]; exact hj) v
    rw [hf] at h
    linarith
  con j hj v hvImpl := by
    have h := c.con (f j) (by rw [hf]; exact hj) v (by rw [hf]; exact hvImpl)
    rw [hf] at h
    linarith

end ArtinLSeries.ProjectiveLineCones

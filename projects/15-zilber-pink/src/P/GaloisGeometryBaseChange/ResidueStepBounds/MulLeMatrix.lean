module
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop
public import P.RationalPointApproximation.L2FiltrationBounds.MulLeMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.RedResTheory
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0
open Set

theorem mulLeMatrix_11 {𝔏 : Type} [CompleteRankLattice 𝔏] (u : L2Filtration 𝔏) {lo hi : ℝ} (hLoLeHi_2 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ conePairing (L2Filtration.ofLatticeElement B) u - conePairing (L2Filtration.ofLatticeElement A) u ∧
      conePairing (L2Filtration.ofLatticeElement B) u - conePairing (L2Filtration.ofLatticeElement A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.shift (-lo)).step 0 = ⊤ := by rw [L2Filtration.natAbsEqStep]; simpa using hlo
  have hsh : ∀ a, hi - lo < a → (u.shift (-lo)).step a = ⊥ := fun a ha => by
    rw [L2Filtration.natAbsEqStep]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := ZeroFreeHalfPlane.Field.mulLeMatrix_15 (u.shift (-lo)) le_rfl (by linarith) hs0 hsh hAB
  rw [L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentityEq, L2Filtration.matrixIdentityEq] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end ZeroFreeHalfPlane.Field.RedResTheory

module

public import P.RationalPointApproximation.TruncationBounds.ValuationLamCondition
public import P.RationalPointApproximation.TruncationBounds.Matrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

theorem zModLeMatrix_5 {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : IsIntegerStepWithin x R) {q : ℕ}
    (hq : 2 * R ≤ q) :
    𝔟.matrixLimUnder (zMod_9 u) x R ≤
      conePairing (L2Filtration.ofLatticeElement ((resInProof_4 P 𝔟).fiber (submatrixEqMul P (u : ZMod P), 1))) (A.reduceFiltration P x) + valuationIdentity P 𝔟 (u : ZMod P) q := by
  set v : ZMod P := (u : ZMod P) with hvImpl
  have hdetImpl : (zMod_9 u).det ≠ 0 := by simp [zMod_9, Matrix.det_fin_two]
  have hdet' : (toZeroMatrix (onePoint_9 P v)).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  obtain ⟨hfin, hrk, -, -⟩ := resIdentity_11 P h
  have hL : A.red P (mulEqPrime x R) = mulEqPrime (A.reduceFiltration P x) R := by
    unfold mulEqPrime
    rw [ArithmeticGaussianGeometry.redEqSupportMonomial]
    congr 1
  have key : ∀ e, FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (zMod_9 u) (2 * R) ⊓ mulEqPrime x R) ≤
      FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (zMod_9 u) (2 * R)) + FiniteMassSubmoduleSystem.rank ((resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix (onePoint_9 P v)) (2 * R) ⊓
        mulEqPrime (A.reduceFiltration P x) R) - FiniteMassSubmoduleSystem.rank ((famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e)) := by
    intro e
    have hj := matrixIdentity_398 u (2 * R) e
    have hjb := matrixIdentity_299 P u (2 * R) e
    have e1 := comapSubmoduleEqAdd (matrixInProof_66 (zMod_9 u) (2 * R) e) (𝔟.b e) (mulEqPrime x R)
    have hred : A.red P (𝔟.b e ⊓ (mulEqPrime x R).comap (matrixInProof_66 (zMod_9 u) (2 * R) e)) ≤
        A.red P (𝔟.b e) ⊓ (mulEqPrime (A.reduceFiltration P x) R).comap (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e) := by
      rw [hj, hjb, ← hL]
      exact ArithmeticGaussianGeometry.redBound P _ _ _
    have e2 : FiniteMassSubmoduleSystem.rank (𝔟.b e ⊓ (mulEqPrime x R).comap (matrixInProof_66 (zMod_9 u) (2 * R) e)) ≤
        FiniteMassSubmoduleSystem.rank (A.red P (𝔟.b e) ⊓ (mulEqPrime (A.reduceFiltration P x) R).comap (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e)) := by
      rw [← A.rank_red P (𝔟.b e ⊓ (mulEqPrime x R).comap (matrixInProof_66 (zMod_9 u) (2 * R) e))]
      exact FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe hred
    have e3Impl := comapSubmoduleEqAdd (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e) (A.red P (𝔟.b e)) (mulEqPrime (A.reduceFiltration P x) R)
    have hsub : (A.red P (𝔟.b e)).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e) ≤
        (resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix (onePoint_9 P v)) (2 * R) :=
      (le_iSup (fun e => (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e)) e).trans
        (resSubLeRes P h v (2 * R))
    have e4 : FiniteMassSubmoduleSystem.rank ((A.red P (𝔟.b e)).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e) ⊓ mulEqPrime (A.reduceFiltration P x) R) ≤
        FiniteMassSubmoduleSystem.rank ((resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix (onePoint_9 P v)) (2 * R) ⊓ mulEqPrime (A.reduceFiltration P x) R) :=
      FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (inf_le_inf_right _ hsub)
    have e5 := A.rank_red P (𝔟.b e)
    have hX := matrixBound_43 𝔟 hdetImpl (2 * R) e
    have hm := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf ((𝔟.b e).map (matrixInProof_66 (zMod_9 u) (2 * R) e)) (𝔟.supportMemIdeal (zMod_9 u) (2 * R) ⊓ mulEqPrime x R)
    have h7 : (𝔟.b e).map (matrixInProof_66 (zMod_9 u) (2 * R) e) ⊓ (𝔟.supportMemIdeal (zMod_9 u) (2 * R) ⊓ mulEqPrime x R) =
        (𝔟.b e).map (matrixInProof_66 (zMod_9 u) (2 * R) e) ⊓ mulEqPrime x R := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h8Impl : FiniteMassSubmoduleSystem.rank ((𝔟.b e).map (matrixInProof_66 (zMod_9 u) (2 * R) e) ⊔ (𝔟.supportMemIdeal (zMod_9 u) (2 * R) ⊓ mulEqPrime x R)) ≤
        FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (zMod_9 u) (2 * R)) := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - FiniteMassSubmoduleSystem.rank ((A.red P (𝔟.b e)).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) (2 * R) e))
    linarith
  have hlim := (filterGt P 𝔟 v (2 * R)).const_sub
    (FiniteMassSubmoduleSystem.rank (𝔟.supportMemIdeal (zMod_9 u) (2 * R)) + FiniteMassSubmoduleSystem.rank ((resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix (onePoint_9 P v)) (2 * R) ⊓
      mulEqPrime (A.reduceFiltration P x) R))
  have hJImpl := ge_of_tendsto' hlim key
  have hMulIdentityIdentity := SaturatedFamily.mulIdentity_17 𝔟 hdetImpl (2 * R)
  have hb := matrixBound_79 hfin hdet' (ArithmeticGaussianGeometry.supportMonomialRes P hx)
  have hz := matrixIdentity_399 P v
  simp only [onePointMatrix] at hz
  rw [hz] at hb
  have hom : valuationIdentity P 𝔟 v (2 * R) ≤ valuationIdentity P 𝔟 v q := monotoneGtValuationIdentity P h v hq
  unfold SaturatedFamily.matrixLimUnder at hb ⊢
  unfold valuationIdentity at hom
  rw [hrk] at hb
  push_cast at hMulIdentityIdentity hom ⊢
  unfold valuationIdentity
  linarith

end ZeroFreeHalfPlane

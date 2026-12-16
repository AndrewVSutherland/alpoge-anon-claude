module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IsCoprimeIffGcdEqOneDiteTrueTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem matrixBound_174 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (hptImpl : FamilyOperations.GcdCondition ν pt) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) (z : Fin k → FamImpl w Γ) (X : MixedSampleSpace → Γ)
    (y : w.A.M.F) (hy : y.firstMoment = 0) :
    ((k : ℝ) * t)⁻¹ * ∑ v, conePairing (BinaryForms.roundedTruncation R (t • (z v).Y X)) y ≤ conePairing ((FamilyOperations.aevalEqAlgebraMap hν pt t R z).Y X) y := by
  classical
  set D := FamilyOperations.supportMonomialData_2 hν t R z X with hD
  let nd : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ)
  have hInjectiveEqBy_28 : Function.Injective nd := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  let N : Finset (OnePoint ℚ) := Finset.univ.image nd
  let zzImpl : OnePoint ℚ → w.A.M.F := fun u => if h : ∃ v, nd v = u then D.z h.choose else 0
  have hzzImpl : ∀ v, D.z v = zzImpl (nd v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [zzImpl, h, dite_true]
    rw [hInjectiveEqBy_28 h.choose_spec]
  have hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd := by
    intro u
    simp [N]
  have hlinImpl : ∀ v, D.natDegreeNeEval v (BinaryForms.homogeneousCoords (nd v)) = 0 := by
    intro v
    simp [BinaryForms.Data.natDegreeNeEval, D, FamilyOperations.supportMonomialData_2, ZeroFreeHalfPlane.supportMonomialData, FamilyOperations.matrixInProof_13, BinaryForms.homogeneousCoords, nd]
  let Λ := BinaryForms.Frobenius.ackMembership ℚ
  have hHN := D.eRealSubmonoidEnd Λ N zzImpl nd hN hlinImpl hzzImpl
  have h1 := hHN.le (BinaryForms.submonoidEnd.coeffEqSupport Λ y) (by
    unfold BinaryForms.submonoidEnd.MatrixSubmonoidEndCondition
    rw [BinaryForms.submonoidEnd.matrixEqZero_9]
    simp)
  rw [BinaryForms.submonoidEnd.matrixIdentity_49] at h1
  have hoff : D.subalgebraMvPolynomial (atTopElim pt) := by
    refine ZeroFreeHalfPlane.zeroNeOneMatrix _ _ (Int.isCoprime_iff_gcd_eq_one.2 hptImpl.1) (fun v => ?_) _ R _
    have := hptImpl.2 v
    simp only [FamilyOperations.matrixInProof_13]
    simp
    intro h
    apply this
    linarith
  obtain ⟨s, c, hc, hs⟩ := BinaryForms.cDistinct hoff.1
  have h2 := BinaryForms.submonoidEnd.matrixBound_5 (BinaryForms.submonoidEnd.coeffEqSupport Λ y) (D.saturatedFiltration.submonoidEnd_3 Λ 0) s
  rw [BinaryForms.submonoidEnd.zIdentity_3, BinaryForms.SaturatedFiltration.matrixTendstoNhdsUniqueEq, BinaryForms.Frobenius.sIdentity_9] at h2
  have h3 : D.saturatedFiltration.fiber (BinaryForms.homogeneousCoords s) = D.saturatedFiltration.fiber (atTopElim pt) := by
    rw [ZeroFreeHalfPlane.cDistinctSupportMonomialEq D (BinaryForms.valueNeZero_4 s) hoff (by rw [hs]; simp; ring), BinaryForms.Data.stepIdentityUnusedVariablesEq D hoff]
  have hsum : ∑ u ∈ N, conePairing (zzImpl u) y = ∑ v, conePairing (BinaryForms.roundedTruncation R (t • (z v).Y X)) y := by
    rw [Finset.sum_image (fun a _ b _ h => hInjectiveEqBy_28 h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hzzImpl]
    rfl
  have hyc : y.shiftByNegFirstMoment = y := by
    unfold L2Filtration.shiftByNegFirstMoment
    rw [hy, neg_zero, L2Filtration.natAbsEqX]
  have hctr : conePairing (D.saturatedFiltration.fiber (atTopElim pt)).shiftByNegFirstMoment y = conePairing (D.saturatedFiltration.fiber (atTopElim pt)) y := by
    have e := L2Filtration.matrixIdentity_23 (L := w.A.M.Sub Unit) (by exact w.A.mass) (D.saturatedFiltration.fiber (atTopElim pt)) y
    rw [hyc, hy, mul_zero, sub_zero] at e
    exact e
  have key : ∑ v, conePairing (BinaryForms.roundedTruncation R (t • (z v).Y X)) y ≤ conePairing (D.saturatedFiltration.fiber (atTopElim pt)).shiftByNegFirstMoment y := by
    rw [hctr, matrixIdentity, ← h3, ← hsum]
    exact h1.trans h2
  show ((k : ℝ) * t)⁻¹ * _ ≤ conePairing (((k : ℝ≥0) * t)⁻¹ • (D.saturatedFiltration.fiber ((pt.1 : ℚ), (pt.2 : ℚ))).shiftByNegFirstMoment) y
  rw [matrixIdentity_4]
  push_cast
  exact mul_le_mul_of_nonneg_left key (by positivity)

end ArtinLSeries.Filter.IsCoprimeIffGcdEqOneDiteTrueTheory

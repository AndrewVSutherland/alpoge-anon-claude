import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.PointedCurveNormalForms.CoeffEqSingle
import P.PointedCurveHeights.PointedCurveNormalForms.HCSubsetAdjoin
import P.PointedCurveHeights.PointedCurveNormalForms.IsUnit
import P.PointedCurveHeights.PointedCurveNormalForms.MulEqTop

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

open NthStrictMonoOfPredTheory CoeffSingleSameCoeffSingleOfNeTheory

variable {R : Type} [CommRing R] {g : ℕ}

private theorem isUnitInProof_47 (finsuppSingle_53 : IsUnit (small g : R)) {k : ℕ} (hk0Impl : 0 < k)
    (hk : k ≤ (4 * g + 2) ^ 4) : IsUnit (k : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hk0Impl hk
  have h2 : (small g : R) = k * c := by
    unfold small
    rw [hc]
    push_cast
    ring
  exact isUnit_of_mul_isUnit_left (h2 ▸ finsuppSingle_53)

private theorem topLtMul {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g) (hC : C.IsAdmissibleImpl) : C.top < 2 * g := by
  unfold MvPolynomialPolynomialConstBallData.top
  rw [Finset.sup_lt_iff (by simp; omega)]
  intro i hi
  exact (hC.range i hi).2

private theorem subsemiringDep_27 (hS : NormedAddCommGroupInnerProduct_4) {C D E : MvPolynomialPolynomialConstBallData R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h1 : C.subsemiringDep D 1 Φ)
    (h2 : D.subsemiringDep E 1 Ψ) : C.subsemiringDep E 1 (Φ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · simpa using (((hS.genusInProof_2 R).2 1).2 Φ h1.1).2.1 1 Ψ h2.1
  · rw [← h2.2, ← h1.2, Subalgebra.map_map]
    rfl

private theorem coeffConditionSingle (k : ℕ) : CoeffCondition_2 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem valueEqZero_1216 (hS : NormedAddCommGroupInnerProduct_4) (hL : IsUnitSmallCondition) {C : MvPolynomialPolynomialConstBallData R g} (hg : 0 < g)
    (finsuppSingle_53 : IsUnit (small g : R)) (hC : C.IsAdmissibleImpl) (hE : C.ValuationSubringMvPolynomial) (n : ℕ) (hn : 1 ≤ n) :
    ∃ b C', C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C' ∧ C'.ValuationSubringMvPolynomial ∧
      ∀ h : Fin (2 * g), h.1 ∉ C.cardLeDistBound → 2 * g - h.1 < n → C'.existsMvPolynomialAeval_2 h.1 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨C', hC'⟩ := existsRangeHunit hS hg finsuppSingle_53 hC hE 0 (fun _ _ => rfl)
    obtain ⟨Φ, hΦ, -⟩ := hC'.2.2.2
    exact ⟨0, C', hC', hCSubsetAdjoin hS hC hE hC'.2.1 hC'.2.2.1 hΦ, fun h _ hh => by omega⟩
  | succ n hn ih =>
    obtain ⟨b, D, hSt, hDE, hz⟩ := ih
    by_cases hn2 : 2 * g < n
    · exact ⟨b, D, hSt, hDE, fun h hh hlt => hz h hh (by omega)⟩
    have hDv := hSt.2.1
    have hCastSuccIdentity := hSt.2.2.1
    obtain ⟨Φ, hΦ, -⟩ := hSt.2.2.2
    have hD2Impl : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hL R g C hg finsuppSingle_53 hC).1 _ _ _ hSt).1
    have hDtop : D.top = C.top := by unfold MvPolynomialPolynomialConstBallData.top; rw [hCastSuccIdentity]
    have htop := topLtMul hg hC
    have hJImpl : IsUnit ((D.top + n : ℕ) : R) := by
      refine isUnitInProof_47 finsuppSingle_53 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine isUnitInProof_47 finsuppSingle_53 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    let β : Fin (2 * g) → R := fun h =>
      if 2 * g - h.1 = n ∧ h.1 ∉ C.cardLeDistBound then ↑hJImpl.unit⁻¹ * ((2 * g : ℕ) * D.existsMvPolynomialAeval_2 h.1) else 0
    have hHC : ∀ h : Fin (2 * g), h.1 ∈ D.cardLeDistBound → β h = 0 := fun h hh => by
      simp only [β, hCastSuccIdentity ▸ hh, not_true_eq_false, and_false, ite_false]
    obtain ⟨D', hCells_3⟩ := existsRangeHunit hS hg finsuppSingle_53 hDv hDE β hHC
    obtain ⟨Ψ, hΨ, -⟩ := hCells_3.2.2.2
    have hSubsemiringDepIdentity : C.subsemiringDep D' 1 (Φ.trans Ψ) := subsemiringDep_27 hS hΦ hΨ
    have hPowEqHD : D'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
      ((hL R g D hg finsuppSingle_53 hDv).1 _ _ _ hCells_3).1
    have hHC_2 : D'.cardLeDistBound = C.cardLeDistBound := hCells_3.2.2.1.trans hCastSuccIdentity
    obtain ⟨b', hb', -⟩ := (hL R g C hg finsuppSingle_53 hC).2 D' (Φ.trans Ψ) hCells_3.2.1 hSubsemiringDepIdentity hPowEqHD
    refine ⟨b', D', hHC_2 ▸ hb', hCSubsetAdjoin hS hC hE hCells_3.2.1 hHC_2 hSubsemiringDepIdentity, fun h hh hlt => ?_⟩
    have hLogHeightEqBy_2 : h.1 ∉ D.cardLeDistBound := hCastSuccIdentity ▸ hh
    have key := mulEqTop hS hg finsuppSingle_53 hDv hDE hD2Impl n hn β (fun h' hlt' => by
      simp only [β]; rw [ite_eq_right_iff]; intro hc; omega) hCells_3 h hLogHeightEqBy_2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · rw [key.1 hlt]; exact hz h hh hlt
    · have k2Impl := key.2 heq
      simp only [β, heq, hh, not_false_eq_true, and_self, ite_true] at k2Impl
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self] at k2Impl
      exact (h2g.mul_right_eq_zero).mp k2Impl

theorem isChainNil : LiftCondition_96 := by
  intro hS hL R _ g C hg finsuppSingle_53 hC hE
  refine ⟨ProdUnivIffFinsumZeroTheory.isUnitInProof_54 hg finsuppSingle_53 hC hE, ?_, ?_⟩
  · obtain ⟨b, C', hSt, hEImpl, hz⟩ := valueEqZero_1216 hS hL hg finsuppSingle_53 hC hE (2 * g + 1) (by omega)
    have hg' := hSt.2.2.1
    refine ⟨b, C', ⟨hSt, ⟨((hL R g C hg finsuppSingle_53 hC).1 _ _ _ hSt).1, fun h hh hng => ?_⟩,
      ProdUnivIffFinsumZeroTheory.isUnitInProof_54 hg finsuppSingle_53 hSt.2.1 hEImpl⟩, hEImpl⟩
    exact hz ⟨h, hh⟩ (hg' ▸ hng) (by simp only; omega)
  · intro C' Φ hN hC' hN' hOrderDistinct hIso
    obtain ⟨b, hSt, hahnSeries_8⟩ := (hL R g C hg finsuppSingle_53 hC).2 C' Φ hC' hIso hN'.1
    rw [hOrderDistinct] at hSt
    have hCtop : C'.top = C.top := by unfold MvPolynomialPolynomialConstBallData.top; rw [hOrderDistinct]
    have htop := topLtMul hg hC
    have hb0Impl : ∀ n : ℕ, ∀ h : Fin (2 * g), 2 * g - h.1 < n → b h = 0 := by
      intro n
      induction n with
      | zero => intro h hlt; omega
      | succ n ih =>
        intro h hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact ih h hlt
        by_cases hMatrixBound : h.1 ∈ C.cardLeDistBound
        · exact hSt.1 h hMatrixBound
        have hn : 1 ≤ n := by omega
        have k2Impl := (mulEqTop hS hg finsuppSingle_53 hC hE hN.1 n hn b ih hSt h hMatrixBound).2 heq
        have e1 : C.existsMvPolynomialAeval_2 h.1 = 0 := hN.2 h.1 h.2 hMatrixBound
        have e2 : C'.existsMvPolynomialAeval_2 h.1 = 0 := hN'.2 h.1 h.2 (hOrderDistinct ▸ hMatrixBound)
        rw [e1, e2, mul_zero, zero_sub, eq_comm, neg_eq_zero] at k2Impl
        have hJImpl : IsUnit ((C.top + n : ℕ) : R) := by
          refine isUnitInProof_47 finsuppSingle_53 (by omega) ?_
          have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        exact (hJImpl.mul_right_eq_zero).mp k2Impl
    have hb : b = 0 := funext fun h => hb0Impl (2 * g + 1) h (by omega)
    have hfnImpl : C.instMulIdentityCard b = single (-(2 * g : ℕ) : ℤ) 1 := by
      simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, hb, hN.1]
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine isUnitInProof_47 finsuppSingle_53 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have hΦ : Φ = AlgEquiv.refl := (hS.root R (2 * g) _ (by omega) h2g (coeffConditionSingle _)).unique
      ⟨hIso.1, hfnImpl ▸ hahnSeries_8⟩ ⟨(hS.genusInProof_2 R).1, rfl⟩
    have hring : C'.ring = C.ring := by
      rw [← hIso.2, hΦ]
      exact Subalgebra.map_id C.ring
    exact ⟨(hS.genusInProof R g C hC).2.2.1 C' hC' hOrderDistinct hring, hΦ⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms

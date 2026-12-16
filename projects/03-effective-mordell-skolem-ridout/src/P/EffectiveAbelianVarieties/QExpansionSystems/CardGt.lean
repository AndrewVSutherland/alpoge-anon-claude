import P.EffectiveAbelianVarieties.ThetaNullHeights.ExponentIdentity
import P.EffectiveAbelianVarieties.QExpansionSystems.TermIsOfFinOrder
import P.EffectiveAbelianVarieties.QExpansionSystems.DegreeMvPowerSeriesConditionCongr

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

variable {g M : ℕ}

theorem mvPolynomialGt_52 (b : toLexInProof (Fin g) M) (t : Option (arithmeticAbelianHeights g)) :
    ∃ B, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} B fun ξ => M ^ 2 * mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval b) t := by
  have key := addGtTerm (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l q.1.1 * mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact ⟨_, key.congr fun ξ _ => by simp only [elimIdentity_11, mul_assoc, tsum_mul_left]⟩
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summableGtProd h.2 (mvPolynomialEqAeval b) []).of_norm
    | some q => simpa using (summableGtProd h.2 (mvPolynomialEqAeval b) [q.1.1, q.1.2]).of_norm

private theorem isOfFinOrderInProof (hM : M ≠ 0) (b : toLexInProof (Fin g) M) : IsOfFinOrder (phaseInProof_2 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, powEqOne_2 b⟩

private theorem PhaseSurjectiveSurjectivePhaseData.isOfFinOrderPhase (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : toLexInProof (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.powEqOne b⟩

theorem PhaseSurjectiveSurjectivePhaseData.nullGt (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (b : toLexInProof (Fin g) M) :
    ∃ B, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} B fun ξ => s.null (matrixInProof_94 M ξ) b := by
  refine ⟨_, (((keyElim g M (s.map b) none).mulGt_2 (isOfFinOrderInProof hM (s.map b))).mulGt_2
    (s.isOfFinOrderPhase hM b)).congr fun ξ hξ => ?_⟩
  rw [PhaseSurjectiveSurjectivePhaseData.null, mulIdentity_20 hξ.1, intermediateFieldIdentity_3 hξ.1, Option.elim_none, one_mul]

theorem PhaseSurjectiveSurjectivePhaseData.cardGt_4 (hM : M ≠ 0) (s : PhaseSurjectiveSurjectivePhaseData g M) (f : Frame g M) :
    ∃ B, DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixInProof_94 M ξ)} B fun ξ =>
      M ^ (8 * Fintype.card (Option (arithmeticAbelianHeights g))) * s.natDegreeIdentity (matrixInProof_94 M ξ) f := by
  choose B hB using fun q : Option (arithmeticAbelianHeights g) × Option (arithmeticAbelianHeights g) =>
    mvPolynomialGt_52 (s.map (f q.1)) q.2
  obtain ⟨C, hC⟩ := Finite.exists_le B
  have hdetImpl := DegreeMvPowerSeriesCondition.det (F := fun ξ => of fun i j => M ^ 2 * mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval (s.map (f i))) j)
    fun i j => (hB (i, j)).mono (hC _)
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => s.isOfFinOrderPhase hM _
  have h2 : IsOfFinOrder (∏ i, phaseInProof_2 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => isOfFinOrderInProof hM _
  refine ⟨_, (((hdetImpl.mulGt_2 h2).mulGt_2 h1).pow 4).congr fun ξ hξ => ?_⟩
  have e : (of fun i j => (M : ℂ) ^ 2 * mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval (s.map (f i))) j) =
      (M : ℂ) ^ 2 • of fun i j => mvPolynomialInProof_140 (matrixInProof_94 M ξ) (mvPolynomialEqAeval (s.map (f i))) j := rfl
  rw [e, det_smul, PhaseSurjectiveSurjectivePhaseData.natDegreeIdentity, exponentIdentity hξ, mvPolynomialDet]
  simp only [Function.comp]
  ring

end ExplicitAbelianVarieties

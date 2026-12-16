import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.HasDerivAtGtInr
import P.EffectiveAbelianVarieties.SiegelThetaSeriesBounds.Shift2
import P.EffectiveAbelianVarieties.QExpansionSystems.TermIsOfFinOrder
import P.EffectiveAbelianVarieties.QExpansionSystems.DegreeMvPowerSeriesConditionCongr

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights QExpansionSystems

variable {g M : ℕ}

private noncomputable def finsuppEquivFunOnFinite_6 (k : ℤ) (v : Fin g → ℤ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (kindInProof v) fun i => (v i + k).natAbs ^ 2)

private theorem natAbsLeDegree (k : ℤ) (v : Fin g → ℤ) (i : Fin g) :
    (v i).natAbs ≤ (finsuppEquivFunOnFinite_6 k v).degree := by
  refine le_trans ?_ (Finsupp.le_degree (.inl s(i, i)) _)
  change _ ≤ (v i + v i).natAbs ^ 2
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

private theorem termEqAdd (e : Bool) (b : toLexInProof (Fin g) M) {l v : Fin g → ℤ}
    (h : ∀ i, M * mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l i = v i) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) :
    (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
      (ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ if e then (matrixCarrier M ξ).2 else 0)) * term (matrixCarrier M ξ).1 (mvPolynomialEqAeval b) l) =
      ex ((fun i => 2 * (l i : ℂ) + (mvPolynomialEqAeval b).1 i) ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2) *
        expInProof_13 (finsuppEquivFunOnFinite_6 (if e then M else 0) v) ξ := by
  have h1 : ∀ k : ℤ, ∑ s, finsuppEquivFunOnFinite_6 k v s * ξ s =
      mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ matrixInProof_94 M (ξ ∘ .inl) *ᵥ mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l + ∑ i, (v i + k) ^ 2 * ξ (.inr i) := fun k => by
    rw [Fintype.sum_sum_type, sumIdentity_67 h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    change (((v i + k).natAbs ^ 2 : ℕ) : ℂ) * _ = _
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
    push_cast
    rfl
  have h2 : mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ (matrixCarrier M ξ).1 *ᵥ mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l =
      mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ matrixInProof_94 M (ξ ∘ .inl) *ᵥ mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l + ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) := by
    simp only [matrixCarrier, add_mulVec, dotProduct_add, ← h]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [mulVec_diagonal]
    ring
  rw [term, h2, expInProof_13, expInProof_13, h1]
  cases e with
  | false =>
    simp only [ex, Bool.false_eq_true, ite_false, dotProduct_zero, ← exp_add, Int.cast_zero, one_mul]
    congr 1
    simp only [add_zero]
    ring
  | true =>
    have h3 : ∑ i, (v i + M : ℂ) ^ 2 * ξ (.inr i) = ∑ i, (v i : ℂ) ^ 2 * ξ (.inr i) +
        2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ (matrixCarrier M ξ).2) + ∑ s, finsuppEquivFunOnFinite_2 g M s * ξ s := by
      simp only [Fintype.sum_sum_type, finsuppEquivFunOnFinite_2, matrixCarrier, dotProduct, ← h, Finset.mul_sum,
        Finsupp.coe_equivFunOnFinite_symm, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, ← Finset.sum_add_distrib, Nat.cast_pow]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [ex, ite_true, ← exp_add, Int.cast_natCast, h3]
    congr 1
    ring

private theorem addGtMul_7 (e : Bool) (b : toLexInProof (Fin g) M) (t : IsRightCarrier g) {c : ℂ} {A : ℕ}
    {p : (Fin g → ℤ) → ℤ} (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * inlInr_13 e x t = p v) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixCarrier M ξ).1} (A + 2 * g) fun ξ =>
      (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) *
        (c * inlInrTerm e (matrixCarrier M ξ).1 (if e then (matrixCarrier M ξ).2 else 0) (mvPolynomialEqAeval b) t) := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have hvImpl : ∀ l i, (M : ℂ) * mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [mvPolynomialPolynomial_4, mvPolynomialEqAeval, v]
    push_cast
    field_simp
  have htermImpl : ∀ ξ l, p (v l) * ex ((fun i => 2 * (l i : ℂ) + (mvPolynomialEqAeval b).1 i) ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2) *
      expInProof_13 (finsuppEquivFunOnFinite_6 (if e then M else 0) (v l)) ξ =
      (if e then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) * (c * (inlInr_13 e (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l) t *
        (ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ if e then (matrixCarrier M ξ).2 else 0)) *
          term (matrixCarrier M ξ).1 (mvPolynomialEqAeval b) l))) := fun ξ l => by
    rw [mul_assoc, ← termEqAdd e b (hvImpl l), ← hw _ _ (hvImpl l)]
    ring
  simp only [inlInrTerm, ← tsum_mul_left, ← htermImpl]
  refine addGtSum (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((MultisetCardCondition.natAbsMvPolynomial (p (v l))).mul (.mvPowerSeries_13 (isOfFinOrderPhase b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (natAbsLeDegree _ (v l)))
  · obtain ⟨s, hs, hl⟩ := lMemS b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ natAbsLeDegree _ (v l) i⟩
  · simp only [htermImpl]
    exact ((summableGtTerm_2 hξ.2 e _ (mvPolynomialEqAeval b) t).of_norm.mul_left _).mul_left _

private theorem PhaseSurjectiveRelBoundPhaseData.addGtIsRight (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M) (r : IsRightCarrier_2 g M)
    (t : IsRightCarrier g) {c : ℂ} {A : ℕ} {p : (Fin g → ℤ) → ℤ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) (x : Fin g → ℂ), (∀ i, M * x i = v i) → c * inlInr_13 r.isRight x t = p v) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixCarrier M ξ).1} (A + 2 * g) fun ξ =>
      (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) * (c * s.mvPolynomialIffEval (matrixCarrier M ξ) r t) := by
  have h1 : IsOfFinOrder (s.phase r) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.powEqOne r⟩
  have h2 (b : toLexInProof (Fin g) M) : IsOfFinOrder (phaseInProof_2 b) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, powEqOne_2 b⟩
  cases r with
  | inl b =>
    refine (((addGtMul_7 false (s.left b) t hp hw).mulGt_2 (h2 (s.left b))).mulGt_2 h1).congr
      fun ξ hξ => ?_
    simp only [mvPolynomialIffEval, Sum.map_inl, inlIdentity_12 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false]
    ring
  | inr b =>
    refine (((addGtMul_7 true (s.right b) t hp hw).mulGt_2 (h2 (s.right b))).mulGt_2 h1).congr
      fun ξ hξ => ?_
    simp only [mvPolynomialIffEval, Sum.map_inr, inrIdentity_4 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true]
    ring

theorem PhaseSurjectiveRelBoundPhaseData.mulGtIsRight (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M) (r : IsRightCarrier_2 g M) (e : Bool) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixCarrier M ξ).1} (2 * g) fun ξ =>
      (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) * s.mvPolynomialIffEval (matrixCarrier M ξ) r (.inl (.inl e)) := by
  have key := s.addGtIsRight hM r (.inl (.inl e)) (c := 1) (A := 0) (p := fun _ => if e = r.isRight then 1 else 0)
    (fun _ _ _ => by split_ifs <;> simp) fun _ _ _ => by simp [inlInr_13]
  simpa only [one_mul, zero_add] using key

private theorem PhaseSurjectiveRelBoundPhaseData.powGtIsRight (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M) (r : IsRightCarrier_2 g M)
    (t : IsRightCarrier g) : DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixCarrier M ξ).1} (M ^ 2 + M + 2 + 2 * g) fun ξ =>
      (if r.isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ else 1) * (M ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) r t) := by
  rcases t with (e | j) | q
  · refine (s.addGtIsRight hM r _ (A := M ^ 2) (p := fun _ => if e = r.isRight then M ^ 2 else 0)
      (fun _ n _ => ?_) fun _ _ _ => by simp [inlInr_13]).mono (by omega)
    split_ifs
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.lt_pow_self (by omega)).le
    · exact Nat.zero_le _
  · refine (s.addGtIsRight hM r _ (A := M + 1) (p := fun v => if r.isRight then M * v j else 0)
      (fun v n h => ?_) fun v x h => ?_).mono (by omega)
    · split_ifs
      · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ]
        exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le ((h j).trans (Nat.le_add_right _ _))
      · exact Nat.zero_le _
    · simp only [inlInr_13]
      split_ifs
      · rw [Int.cast_mul, ← h, Int.cast_natCast]
        ring
      · simp
  · refine (s.addGtIsRight hM r _ (A := 2) (p := fun v => v q.1.1 * v q.1.2) (fun v n h => ?_)
      fun v x h => ?_).mono (by omega)
    · rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul ((h _).trans (Nat.le_add_right _ _)) ((h _).trans (Nat.le_add_right _ _))
    · simp only [inlInr_13, Int.cast_mul, ← h]
      ring

theorem PhaseSurjectiveRelBoundPhaseData.cardGtUniv (hM : M ≠ 0) (s : PhaseSurjectiveRelBoundPhaseData g M) {ι : Type} [Fintype ι]
    [DecidableEq ι] (f : ι → IsRightCarrier_2 g M) (u : ι → IsRightCarrier g) :
    DegreeMvPowerSeriesCondition {ξ | subringMvPolynomial (matrixCarrier M ξ).1} (4 * (Fintype.card ι * (M ^ 2 + M + 2 + 2 * g +
      Fintype.card (Sym2 (Fin g) ⊕ Fin g)) + (Fintype.card ι).factorial + Fintype.card (Sym2 (Fin g) ⊕ Fin g))) fun ξ =>
      expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
        ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)).det ^ 4) := by
  have hdetImpl := DegreeMvPowerSeriesCondition.det (F := fun ξ => of fun i j => (if (f i).isRight then expInProof_13 (finsuppEquivFunOnFinite_2 g M) ξ
    else 1) * (M ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j))) fun i j => s.powGtIsRight hM (f i) (u j)
  refine (hdetImpl.pow 4).congr fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.mvPolynomialIffEval (matrixCarrier M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end ExplicitAbelianVarieties

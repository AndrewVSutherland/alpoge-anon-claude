module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.GenEqAlgebraMap
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Swap

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {y z : A.M.F} {R₀ R₁ e : ℕ}

def evalDistinctElim (x : ℚ) (R₀ e j : ℕ) : Matrix (Fin (2 * R₀ + 1)) (Fin e) ℚ := of fun k i =>
  if k.1 = 2 * R₀ - i.1 then i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) else 0
def evalIff (c x : ℚ) (R₀ e j : ℕ) : ℚ := 2 ^ e * c ^ ((e : ℤ) - 1 - j) * x ^ ((j : ℤ) - R₀)

theorem castAbsCastOne {x : ℚ} (hx : 1 ≤ x) (j : ℕ) : StepLogCondition_2 (evalDistinctElim x R₀ e j) 1 := by
  intro k i
  simp only [evalDistinctElim, of_apply]
  split_ifs
  · have h : |(i.1.choose j / 2 ^ e * x⁻¹ ^ (i.1 - 2 * R₀) : ℚ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_one₀ ((div_le_one (by positivity)).2 <| by
        exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos i.2.le))
        (by positivity)
        (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx))
    exact_mod_cast h
  · simp
theorem iteEqRightLeTotalLe (hy : BinaryForms.IsIntegerStepWithin y R₀) (x : ℚ) (j : ℕ) :
    (aevalEqZero_4 y R₀ e).map (evalDistinctElim x R₀ e j) ≤ subInProof_37 y R₀ := by
  refine truncLe fun k i hk => ?_
  have hk' : k.1 = 2 * R₀ - i.1 := by
    by_contra h
    exact hk (by simp [evalDistinctElim, h])
  rcases le_or_gt i.1 (2 * R₀) with h | h
  · refine le_of_eq (congrArg _ ?_)
    rw [hk', Nat.cast_sub h]
    push_cast
    ring
  · rw [show ((k.1 : ℕ) : ℝ) - R₀ = -R₀ by rw [hk', Nat.sub_eq_zero_of_le h.le]; simp, hy.2.1]
    exact le_top
theorem aevalIdentityEqEvalIff {a c : ℚ} (ha : a ≠ 0) (hc : c ≠ 0) {q : ℕ} (h : q ≤ e) (j : Fin q) (i : Fin e) :
    aevalIdentity_10 a c q e j i =
      evalIff c (c / a) R₀ e j * (matrixInProof_110 (c / a) R₀ * evalDistinctElim (c / a) R₀ e j) () i := by
  have hx : (c / a : ℚ) ≠ 0 := div_ne_zero hc ha
  rw [aevalIdentityEqPow h, Matrix.mul_apply,
    Finset.sum_eq_single ⟨2 * R₀ - i.1, by omega⟩ (fun k _ hk => by
      simp only [evalDistinctElim, of_apply]
      rw [if_neg fun h' => hk (Fin.ext h'), mul_zero]) (by simp)]
  simp only [matrixInProof_110, evalDistinctElim, of_apply, if_true]
  rcases lt_or_ge i.1 j with hij | hij
  · rw [Nat.choose_eq_zero_of_lt hij]
    simp
  rw [mul_left_comm ((c / a) ^ (_ : ℤ)), inv_pow, ← zpow_natCast (c / a) (i.1 - 2 * R₀),
    ← _root_.zpow_neg, ← zpow_add₀ hx, evalIff, mul_mul_mul_comm, ← zpow_add₀ hx,
    show (e : ℤ) - 1 - j = ((e - 1 - i.1 + (i.1 - j) : ℕ) : ℤ) by omega,
    show ((j : ℕ) : ℤ) - R₀ + (((2 * R₀ - i.1 : ℕ) : ℤ) - R₀ + -((i.1 - 2 * R₀ : ℕ) : ℤ)) =
      -((i.1 - j : ℕ) : ℤ) by omega, _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  field_simp
  ring
theorem logIdentity_131 {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (j : ℕ) : Real.log (evalIff c (c / a) R₀ e j) =
    e * Real.log 2 + (e - 1 - j) * Real.log c + (j - R₀) * Real.log (c / a) := by
  rw [evalIff]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_zpow]
  push_cast
  ring
variable (d : ArakelovDegree A) {Γ : A.M.Sub (Fin e)}

theorem supportMonomialPos {a c : ℕ} (ha : 0 < a) (hac : a ≤ c) (he : 2 * R₁ ≤ e) (hΓ : A.IsStepGenerated Γ)
    (xEqZero : A.IsFiniteStepGenerated y) (hy : BinaryForms.IsIntegerStepWithin y R₀) (subringInProof_8 : A.IsFiniteStepGenerated z) (le : Γ ≤ aevalEqZero_4 y R₀ e)
    (top : Γ.map (aevalIdentity_10 (a : ℚ) c (2 * R₁) e) ⊔ BinaryForms.mulEqPrime z R₁ = ⊤) {m : ℝ}
    (sectionsInProof_2 : d.rationalMapDegreeDefect (subInProof_37 y R₀) (matrixInProof_110 (c / a) R₀) ≤ y.firstMoment * Real.log (c / a) + m) :
    ∃ q : ℚ, 0 < q ∧
    d.rationalMapDegreeDefect (directSumSubspace Γ (BinaryForms.mulEqPrime z R₁)) (fromCols (aevalIdentity_10 (a : ℚ) c (2 * R₁) e) (q • 1)) -
        FiniteMassSubmoduleSystem.rank (BinaryForms.mulEqPrime z R₁) * Real.log q ≤
      ∑ j, subInProof_50 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.firstMoment) * Real.log (c / a)) -
        d.logBound_16 z y R₁ R₀ (c / a) + 2 * R₁ * (m + 3 * lamBinEntropy (4 * R₀ + 3)) +
        3 * lamBinEntropy ((2 * R₀ + 2) * (2 * R₁) + (e + 2 * R₁)) := by
  have hc : 0 < c := ha.trans_le hac
  have hx1 : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast hac)
  have hscImpl (j : Fin (2 * R₁)) : 0 < evalIff c (c / a) R₀ e j := by
    unfold evalIff
    positivity
  obtain ⟨q, hq, hn⟩ := genEqAlgebraMap (matrixInProof_110 (c / a) R₀) hscImpl
  refine ⟨q, hq, ?_⟩
  have hCardIdentity_4 := rootSub xEqZero R₀
  have ht := subEqTop_13 hy (zero_lt_one.trans_le hx1).ne'
  have hU (j : Fin (2 * R₁)) : A.IsStepGenerated (z.step (R₁ - j)) := subringInProof_8.2 _
  have mvPolynomialIffEval := fromColsBound_2 d hΓ hCardIdentity_4 ht hU (q := q) (ne_of_gt <| hscImpl ·) (castAbsCastOne hx1 ·)
    (fun _ => (monoIdentity _ le).trans (iteEqRightLeTotalLe hy _ _))
    (aevalIdentityEqEvalIff (by positivity) (by positivity) he)
    (by rw [directSumSubmodulesIdentity, smulMemMapSmulEq hq.ne'.isUnit, SubmoduleSystem.Sub.matrixEqS]; exact top)
  simp only [Fintype.card_fin] at mvPolynomialIffEval
  rw [show 2 * R₀ + 1 + 1 = 2 * R₀ + 2 by omega] at mvPolynomialIffEval
  rw [ArakelovDegree.logBound_16]
  set S₀ := subInProof_37 y R₀
  set t := matrixInProof_110 (c / a) R₀
  have mapsToIdentity : ∀ j : Fin (2 * R₁),
      d.rationalMapDegreeDefect (directSumSubspace S₀ (z.step (R₁ - j))) (fromCols (evalIff c (c / a) R₀ e j • t) (q • 1)) ≤
      subInProof_50 z R₁ j *
          (e * Real.log 2 + (e - 1 - j) * Real.log c - (R₀ - j - y.firstMoment) * Real.log (c / a)) -
        (d.supportGtLog S₀ t (z.step (R₁ - j)) - FiniteMassSubmoduleSystem.rank (z.step (R₁ - j)) * (y.firstMoment * Real.log (c / a))) +
        FiniteMassSubmoduleSystem.rank (z.step (R₁ - j)) * Real.log q + (m + 3 * lamBinEntropy (4 * R₀ + 3)) := fun j => by
    have h := fromColsLeLog d hCardIdentity_4 ht (hU j) (hscImpl j) hq (hn j)
    rw [Fintype.card_fin, show 2 * (2 * R₀ + 1) + 1 = 4 * R₀ + 3 by ring, logIdentity_131 ha hc] at h
    rw [subInProof_50]
    linear_combination h + sectionsInProof_2
  have key := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => mapsToIdentity j
  rw [iocEqRange R₁ fun s : ℝ =>
    d.supportGtLog S₀ t (z.step s) - FiniteMassSubmoduleSystem.rank (z.step s) * (y.firstMoment * Real.log |((c / a : ℚ) : ℝ)|)]
  simp only [BinaryForms.mulEqPrime, BinaryForms.sumIdentity_7, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul] at key ⊢
  push_cast [abs_of_nonneg (by positivity : (0 : ℝ) ≤ c / a)] at key ⊢
  linarith
end FromColsSubTheory
end ArithmeticProofFramework

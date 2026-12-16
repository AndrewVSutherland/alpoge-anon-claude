module

public import P.BinaryFormInterpolation.InterpolationDegreeBounds.Shift

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial RadialMetricAction

namespace NodeNodeTheory

section Node

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem powerSeriesEqEval_5 {a : ℕ} (ha : (a : ℚ) ≠ 0) {w : Fin k} (hu : ∀ v, F.u a w v ≠ 0)
    (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) {o : ℕ} {B : ℚ[X]}
    (hB : natDegreeIdentity F a comapIffValuation = (Polynomial.X - C (nodeInProof_5 F a w)) ^ o * B) :
    (∀ o' < o, PowerSeries.coeff o' (rootIff F a w comapIffValuation) = 0) ∧
      PowerSeries.coeff o (rootIff F a w comapIffValuation) =
        B.eval (nodeInProof_5 F a w) / (polynomialNode_4 F).eval (nodeInProof_5 F a w) ^ (2 * F.intermediateFieldFrame) := by
  have hNeInProof := polynomialNodeNeZero F ha hu
  have hAevalGtElim : PowerSeries.constantCoeff (shift (nodeInProof_5 F a w) (polynomialNode_4 F ^ (2 * F.intermediateFieldFrame))) =
      (polynomialNode_4 F).eval (nodeInProof_5 F a w) ^ (2 * F.intermediateFieldFrame) := by
    rw [powerSeriesEqEval, eval_pow]
  have hAevalEqZero_3 : IsUnit (shift (nodeInProof_5 F a w) (polynomialNode_4 F ^ (2 * F.intermediateFieldFrame))) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hAevalGtElim]; exact (pow_ne_zero _ hNeInProof).isUnit)
  have hidImpl : shift (nodeInProof_5 F a w) (polynomialNode_4 F ^ (2 * F.intermediateFieldFrame)) * rootIff F a w comapIffValuation =
      PowerSeries.X ^ o * shift (nodeInProof_5 F a w) B := by
    rw [← shiftIdentity_8 F ha hu, hB, map_mul, map_pow, shiftEqPowerSeries_2, sub_self, map_zero, zero_add]
  obtain ⟨G, hG⟩ : PowerSeries.X ^ o ∣ rootIff F a w comapIffValuation := hAevalEqZero_3.dvd_mul_left.1 ⟨_, hidImpl⟩
  have h2 : shift (nodeInProof_5 F a w) (polynomialNode_4 F ^ (2 * F.intermediateFieldFrame)) * G = shift (nodeInProof_5 F a w) B := by
    rw [hG, mul_left_comm] at hidImpl
    exact mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) hidImpl
  refine ⟨fun o' ho' => ?_, ?_⟩
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [hG, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, eq_div_iff (pow_ne_zero _ hNeInProof)]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, hAevalGtElim, powerSeriesEqEval] at h3
    rw [← h3, mul_comm]

theorem rangeIdentity_185 (c : Fin k) (n : ℕ) :
    ((Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m = F.mvPolynomialNeZero_3 c n)).card = n / k := by
  have hk : 0 < k := by have := F.two_le; omega
  have h : ∀ m, F.mvPolynomialNeZero_3 c m = F.mvPolynomialNeZero_3 c n ↔ m ≡ n [MOD k] := by
    intro m
    simp only [NodeInjInjectiveNodeData.mvPolynomialNeZero_3, Fin.ext_iff]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' _ h, fun h => Nat.ModEq.add_right _ h⟩
  rw [Finset.filter_congr (fun m _ => h m), ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (b := n) hk n]
  simp

theorem rangeIdentity_257 {a : ℕ} (ha : (a : ℚ) ≠ 0) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ) (n : ℕ) (q : ℚ[X])
    (hP : natDegreeIdentity F a comapIffValuation = (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) * q) :
    arithmeticRoth_3 F a (F.mvPolynomialNeZero_3 c n) (n / k) comapIffValuation =
      (∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
          (F.ProjectiveVarietiesCondition_3 a c m).eval (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n))) /
        (polynomialNode_4 F).eval (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n)) ^ (2 * F.intermediateFieldFrame) * q.eval (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n)) := by
  have heq : ∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m = F.mvPolynomialNeZero_3 c n), F.ProjectiveVarietiesCondition_3 a c m =
      (C (a : ℚ) * (Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n)))) ^ (n / k) := by
    rw [← rangeIdentity_185 F c n, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun m hm => by rw [polynomialIdentity_45 F ha, (Finset.mem_filter.1 hm).2]
  have hB : natDegreeIdentity F a comapIffValuation = (Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n))) ^ (n / k) *
      (C ((a : ℚ) ^ (n / k)) * (∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
        F.ProjectiveVarietiesCondition_3 a c m) * q) := by
    rw [hP, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m => F.mvPolynomialNeZero_3 c m = F.mvPolynomialNeZero_3 c n), heq, _root_.mul_pow, C_pow]
    ring
  have h1 := (powerSeriesEqEval_5 F ha (hu _) comapIffValuation hB).2
  rw [powerSeriesIdentity_18 F ha] at h1
  apply mul_left_cancel₀ (pow_ne_zero (n / k) ha)
  rw [h1]
  simp only [eval_mul, eval_C, eval_prod]
  ring

theorem mvPolynomialEqQ_3 {q : ℚ[X]} {e : ℕ} (hq : q.natDegree < e) :
    mvPolynomialInProof_349 (fun i : Fin e => q.coeff i) = q := by
  rw [mvPolynomialInProof_349, Fin.sum_univ_eq_sum_range (fun i => C (q.coeff i) * Polynomial.X ^ i)]
  conv_rhs => rw [q.as_sum_range' e hq]
  simp [C_mul_X_pow_eq_monomial]

end Node

end NodeNodeTheory

namespace NodeInjInjectiveNodeData

open NodeNodeTheory

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem existsLam_4 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k)
    (n : Fin (k * (2 * F.intermediateFieldFrame))) : ∃ lam : ℚ,
      |lam| = (a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
          (∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
            |((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℚ)|) *
          ∏ v, |((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℚ)| ^ (-((2 * F.intermediateFieldFrame : ℕ) : ℤ)) ∧
      ∀ (f : Fin (k * (2 * F.intermediateFieldFrame) - n) → ℚ) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ),
        (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a).mulVec comapIffValuation =
            (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame))).mulVec f →
          (∀ m : Fin (k * (2 * F.intermediateFieldFrame)), (m : ℕ) < n → (F.evalDistinctElim a c).mulVec comapIffValuation m = 0) ∧
            (F.evalDistinctElim a c).mulVec comapIffValuation n = lam * (monomialRow (F.nodeInProof_4 a (F.mvPolynomialNeZero_3 c n)) (k * (2 * F.intermediateFieldFrame) - n)).mulVec f () := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(a : ℚ) ^ (2 * (n : ℕ) + 1 - ((n : ℕ) / k)) *
      (∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
        ((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℚ)) *
      ∏ v, ((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℚ) ^ (-((2 * F.intermediateFieldFrame : ℕ) : ℤ)), ?_, ?_⟩
  · rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Finset.abs_prod, Finset.abs_prod]
    simp only [abs_zpow]
  intro f comapIffValuation hf
  have hP : natDegreeIdentity F a comapIffValuation = (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) * mvPolynomialInProof_349 f := by
    refine Polynomial.ext fun r => ?_
    by_cases hr : r < k * (2 * F.intermediateFieldFrame)
    · have := congrFun hf ⟨r, hr⟩
      rwa [matrixEqCoeff_6, matrixEqMvPolynomial_2] at this
    · have h1 := natDegreeLtMul F a comapIffValuation
      have h2 := mvPolynomialLtE (by omega : 1 ≤ k * (2 * F.intermediateFieldFrame) - n) f
      have h3 := rangeEqN F ha' c n
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt]
      exact natDegree_mul_le.trans_lt (by omega)
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [mulVecIdentity_4]
    have hdec : natDegreeIdentity F a comapIffValuation = (∏ i ∈ Finset.range (m : ℕ), F.ProjectiveVarietiesCondition_3 a c i) *
        (F.ProjectiveVarietiesCondition_3 a c (m : ℕ) * ((∏ i ∈ Finset.Ico ((m : ℕ) + 1) n, F.ProjectiveVarietiesCondition_3 a c i) * mvPolynomialInProof_349 f)) := by
      rw [hP, ← Finset.prod_range_mul_prod_Ico _ hm.le, Finset.prod_eq_prod_Ico_succ_bot hm]
      ring
    rw [rangeIdentity_257 F ha' hu c comapIffValuation (m : ℕ) _ hdec]
    simp [evalEqNode F ha']
  · rw [mulVecIdentity_4, rangeIdentity_257 F ha' hu c comapIffValuation n _ hP]
    have hptImpl : F.nodeInProof_4 a (F.mvPolynomialNeZero_3 c n) =
        ((((a : ℤ) * F.node (F.mvPolynomialNeZero_3 c n) + 1 : ℤ) : ℚ), (((a : ℤ) : ℤ) : ℚ)) := rfl
    have hs : ((((a : ℤ) * F.node (F.mvPolynomialNeZero_3 c n) + 1 : ℤ) : ℚ)) / (((a : ℤ) : ℤ) : ℚ) =
        nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n) := by
      simp only [nodeInProof_5]
      push_cast
      field_simp
    rw [hptImpl, matrixEqMvPolynomial (by push_cast; exact ha'), hs, polynomialNodeEqProd F ha']
    have hU : ∏ v, ((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun v _ => Int.cast_ne_zero.2 (hu _ v)
    have hcard : ((Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n)).card = n - n / k := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.range (n : ℕ))
        (fun m => F.mvPolynomialNeZero_3 c m = F.mvPolynomialNeZero_3 c n)
      simp only [← ne_eq] at this
      rw [rangeIdentity_185, Finset.card_range] at this
      omega
    have hgateInProof : ∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
        (F.ProjectiveVarietiesCondition_3 a c m).eval (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n)) = (a : ℚ) ^ (n - n / k) *
          ∏ m ∈ (Finset.range n).filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n),
            ((F.node (F.mvPolynomialNeZero_3 c n) - F.node (F.mvPolynomialNeZero_3 c m) : ℤ) : ℚ) := by
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun m _ => by rw [evalEqNode F ha']; push_cast; ring
    have hdivImpl : ∏ v, ((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℚ) / (a : ℚ) =
        (∏ v, ((F.u a (F.mvPolynomialNeZero_3 c n) v : ℤ) : ℚ)) / (a : ℚ) ^ k := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hn : (n : ℕ) < k * (2 * F.intermediateFieldFrame) := n.isLt
    have hok : (n : ℕ) / k ≤ n := Nat.div_le_self _ _
    have hpowImpl : (a : ℚ) ^ (2 * (n : ℕ) + 1 - (n : ℕ) / k) =
        (a : ℚ) ^ ((n : ℕ) - (n : ℕ) / k) * ((a : ℚ) ^ k) ^ (2 * F.intermediateFieldFrame) /
          (a : ℚ) ^ (k * (2 * F.intermediateFieldFrame) - n - 1) := by
      rw [eq_div_iff (pow_ne_zero _ ha'), ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    rw [hgateInProof, hdivImpl, Finset.prod_zpow, hpowImpl, _root_.zpow_neg, _root_.zpow_natCast, Int.cast_natCast, div_pow]
    field_simp

theorem matrixIdentity_848 {a : ℕ} (ha : 1 ≤ a) (hu : ∀ w v, F.u a w v ≠ 0) (c : Fin k) {n : ℕ}
    (hn : n ≤ k * (2 * F.intermediateFieldFrame)) (comapIffValuation : Fin (2 * F.intermediateFieldFrame) × Fin k → ℚ)
    (h : ∀ m : Fin (k * (2 * F.intermediateFieldFrame)), (m : ℕ) < n → (F.evalDistinctElim a c).mulVec comapIffValuation m = 0) :
    ∃ f : Fin (k * (2 * F.intermediateFieldFrame) - n) → ℚ, (intMatrixCast ℚ F.matrixInProof_40 * F.matrixInProof_16 a).mulVec comapIffValuation =
      (polyMulMatrix (∏ m ∈ Finset.range n, F.ProjectiveVarietiesCondition_3 a c m) (k * (2 * F.intermediateFieldFrame) - n) (k * (2 * F.intermediateFieldFrame))).mulVec f := by
  have ha' : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : ∀ n' ≤ n, ∃ q : ℚ[X], natDegreeIdentity F a comapIffValuation = (∏ m ∈ Finset.range n', F.ProjectiveVarietiesCondition_3 a c m) * q := by
    intro n' hn'
    induction n' with
    | zero => exact ⟨natDegreeIdentity F a comapIffValuation, by simp⟩
    | succ n' ih =>
      obtain ⟨q, hq⟩ := ih (by omega)
      have h0 := h ⟨n', by omega⟩ (by simp only; omega)
      rw [mulVecIdentity_4, rangeIdentity_257 F ha' hu c comapIffValuation n' q hq] at h0
      have hμ : ∏ m ∈ (Finset.range n').filter (fun m => F.mvPolynomialNeZero_3 c m ≠ F.mvPolynomialNeZero_3 c n'),
          (F.ProjectiveVarietiesCondition_3 a c m).eval (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m hm => by
          rw [evalEqNode F ha']
          exact mul_ne_zero ha' (sub_ne_zero.2 (by exact_mod_cast F.inj.ne (Finset.mem_filter.1 hm).2.symm))
      have hq0Impl : q.IsRoot (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n')) := by
        rcases mul_eq_zero.1 h0 with h1 | h1
        · exact absurd h1 (div_ne_zero hμ (pow_ne_zero _ (polynomialNodeNeZero F ha' (hu _))))
        · exact h1
      have hdivImpl := mul_divByMonic_eq_iff_isRoot.2 hq0Impl
      refine ⟨C (a : ℚ)⁻¹ * (q /ₘ (Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n')))), ?_⟩
      rw [Finset.prod_range_succ, hq, polynomialIdentity_45 F ha']
      conv_lhs => rw [← hdivImpl]
      rw [show ∀ L d : ℚ[X], L * ((Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n'))) * d) =
          L * (C (a : ℚ) * (Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n')))) * (C (a : ℚ)⁻¹ * d) from fun L d => by
        rw [show L * (C (a : ℚ) * (Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n')))) * (C (a : ℚ)⁻¹ * d) =
          L * ((Polynomial.X - C (nodeInProof_5 F a (F.mvPolynomialNeZero_3 c n'))) * d) * C ((a : ℚ) * (a : ℚ)⁻¹) by rw [C_mul]; ring,
          mul_inv_cancel₀ ha', C_1, mul_one]]
  obtain ⟨q, hq⟩ := key n le_rfl
  by_cases hq0Impl : q = 0
  · refine ⟨0, funext fun r => ?_⟩
    rw [matrixEqCoeff_6, hq, hq0Impl, mul_zero, coeff_zero, Matrix.mulVec_zero, Pi.zero_apply]
  · have hdegImpl : q.natDegree < k * (2 * F.intermediateFieldFrame) - n := by
      have h1 := natDegreeLtMul F a comapIffValuation
      rw [hq, natDegree_mul (rangeNeZero_3 F ha' c n) hq0Impl, rangeEqN F ha' c n] at h1
      omega
    refine ⟨fun i => q.coeff i, funext fun r => ?_⟩
    rw [matrixEqCoeff_6, matrixEqMvPolynomial_2, mvPolynomialEqQ_3 hdegImpl, hq]

end NodeInjInjectiveNodeData

end ArtinLSeries.NodeInterpolation

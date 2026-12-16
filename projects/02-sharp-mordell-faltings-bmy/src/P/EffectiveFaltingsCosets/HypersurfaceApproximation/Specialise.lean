module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.RangeNatDegree
public import P.EffectiveFunctionFields.DivisorialForms.MvPolynomial3

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm GPointConditionCondition.MonomialZeroEqZeroOfAevalEqZeroTheory

namespace ValuationConditionCondition_44

variable {K τ : Type} [Field K]

def specialiseImpl (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ H).map (aeval y).toRingHom

theorem specialiseEqAeval (y : τ → K) (H : MvPolynomial (Option τ) ℤ) (a : K) :
    (specialiseImpl y H).eval a = aeval (fun o : Option τ => o.elim a y) H := by
  induction H using MvPolynomial.induction_on with
  | C n => simp [specialiseImpl, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [specialiseImpl, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [specialiseImpl, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem specialiseNeZero [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ}
    (hH : H ≠ 0) : specialiseImpl y H ≠ 0 := by
  have h0 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ τ H).coeff k ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  intro hs
  apply hk
  have h1 : aeval y ((optionEquivLeft ℤ τ H).coeff k) = 0 := by
    have := congrArg (fun p => Polynomial.coeff p k) hs
    simpa [specialiseImpl, Polynomial.coeff_map] using this
  rw [← aeval_map_algebraMap ℚ] at h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hy.eq_zero_of_aeval_eq_zero _ h1, map_zero])

open Classical in
def filterBoundedDegree [Fintype τ] (y : τ → K) (g : ℕ) : Finset K :=
  ((mvPolynomialInProof_368 (Option τ) g).filter fun H => H ≠ 0 ∧ Bounded g H).biUnion fun H => (specialiseImpl y H).roots.toFinset

theorem aMembership_40 [CharZero K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K}
    (ha : AlgOfSize g y a) : a ∈ filterBoundedDegree y g := by
  classical
  obtain ⟨H, hH0, boundedDegree_138, hAnalyticOnNhdEqIsOpenBall⟩ := ha
  unfold filterBoundedDegree
  refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨hMemMvPolynomial boundedDegree_138, hH0, boundedDegree_138⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialiseNeZero hy hH0), Polynomial.IsRoot, specialiseEqAeval]
  exact hAnalyticOnNhdEqIsOpenBall

theorem algOfSize_93 [Fintype τ] {y : τ → K} {g : ℕ} {a : K} (ha : a ∈ filterBoundedDegree y g) : AlgOfSize g y a := by
  classical
  unfold filterBoundedDegree at ha
  obtain ⟨H, hH, ha⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨-, hH0, boundedDegree_138⟩ := Finset.mem_filter.1 hH
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, specialiseEqAeval] at ha
  exact ⟨H, hH0, boundedDegree_138, ha.2⟩

theorem cardBound_249 [Fintype τ] (y : τ → K) (g : ℕ) :
    (filterBoundedDegree y g).card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
  classical
  unfold filterBoundedDegree
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ H ∈ (mvPolynomialInProof_368 (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded g H), (specialiseImpl y H).roots.toFinset.card
      ≤ ∑ _H ∈ (mvPolynomialInProof_368 (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded g H), g := by
        refine Finset.sum_le_sum fun H hH => ?_
        have boundedDegree_138 := (Finset.mem_filter.1 hH).2.2
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        refine Polynomial.natDegree_map_le.trans ?_
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans boundedDegree_138.1
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        simpa using mvPolynomialLeCard_4 (σ := Option τ) (e := g)

end ValuationConditionCondition_44

open ValuationConditionCondition_44 ValuationConditionGCondition_2 in
theorem twoLePowLePowRight : ValuationConditionCondition_44 := by
  classical
  intro G G' hJImpl hT E g ι _ w hw hgen
  have hG := hJImpl.1
  have hframesInProof : SizeCalculus.ModelCondition G := hT.1
  have two_le : ∀ x, 2 * x + 2 ≤ G x := fun x => by
    have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 x
    nlinarith
  set S := filterBoundedDegree E.y g with hS
  set 𝒢 := S ∪ S.image (fun x : E.K => x⁻¹) with h𝒢
  have hgm : g ≤ G^[5] g := (Nat.le_add_right g 5).trans (addLeMax hG g 5)
  have monicInProof_33 : G g ≤ G^[5] g := by simpa using powBoundInProof_6 hG g (show 1 ≤ 5 by norm_num)
  have hcard : 𝒢.card ≤ G^[5] g := by
    have h1 : S.card ≤ G^[4] g := by
      refine (cardBound_249 E.y g).trans ((addBound_223 hG g _).trans ?_)
      rw [show G^[4] g = G^[3] (G g) from Function.iterate_succ_apply G 3 g]
      refine (hG.1.iterate 3) ?_
      have := hw.1
      have := two_le g
      omega
    have h2 : 2 * G^[4] g ≤ G^[5] g := by
      have := two_le (G^[4] g)
      rw [show G^[5] g = G (G^[4] g) from Function.iterate_succ_apply' G 4 g]
      omega
    calc 𝒢.card ≤ S.card + (S.image fun x : E.K => x⁻¹).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ G^[5] g := by omega
  have valuationCondition_94 : ∀ x ∈ 𝒢, AlgOfSize (G^[5] g) E.y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact algOfSize (algOfSize_93 hx) hgm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have halImpl := algOfSize_93 ha
      exact algOfSize (hframesInProof.1 E g a a halImpl halImpl).2.2.2.1 monicInProof_33
  have hwmImpl : E.FamImpl (G^[5] g) w := ⟨hw.1.trans hgm, hw.2.1.trans hgm, fun l => algOfSize (hw.2.2 l) hgm⟩
  obtain ⟨h, coneInProof_47, listHeightLog, hptImpl⟩ := hT.2.2.1 E (G^[5] g) ι w 𝒢 hwmImpl hgen ⟨hcard, valuationCondition_94⟩
  have hMap_14 : G (G^[5] g) ≤ G' g := by
    have := powBoundInProof_38 hJImpl g (n := 6) (by norm_num)
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨h, boundedDegree coneInProof_47 hMap_14, listHeightLog, fun F _ w' hs hw' => ?_⟩
  obtain ⟨z, hHbmax, hzw⟩ := hptImpl F w' hs hw'
  refine ⟨z, fun a ha => ?_, fun l => (hzw l).2⟩
  have haS : a ∈ S := aMembership_40 E.indep ha
  have haAImpl : a ∈ z.A := hHbmax a (Finset.mem_union_left _ haS)
  refine ⟨haAImpl, fun h0 hvImpl => ?_⟩
  have hIABound : a⁻¹ ∈ z.A := hHbmax _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS))
  have hφ : z.φ ⟨a, haAImpl⟩ * z.φ ⟨a⁻¹, hIABound⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hva : z.val a = z.φ ⟨a, haAImpl⟩ := by simp [Arithmetic.V.PointImpl.val, haAImpl]
  rw [hva] at hvImpl
  rw [hvImpl, zero_mul] at hφ
  exact zero_ne_one hφ

end Corollaries.LogCotangent

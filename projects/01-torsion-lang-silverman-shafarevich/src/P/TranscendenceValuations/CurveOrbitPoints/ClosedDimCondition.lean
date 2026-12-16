import P.TranscendenceValuations.CurveOrbitPoints.SequenceOfBlowups2Transfer
import P.TranscendenceValuations.CurveOrbitPoints.CardBound

namespace FunctionFieldHeights
open MvPolynomial NumberField Height Filter
variable {N : ℕ}

structure ClosedDimCondition (f : EncPrimrecCondition AlgebraicClosureCarrier N) where
  two_le : 2 ≤ f.d
  x : ℕ → Fin (N + 1) → AlgebraicClosureCarrier
  step : ∀ n, x (n + 1) = f.eNNRealIdentity (x n)
  hNeInProof_5 : ∀ m n, m ≠ n → ∀ c : AlgebraicClosureCarrier, x m ≠ c • x n

namespace ClosedDimCondition
variable {f : EncPrimrecCondition AlgebraicClosureCarrier N} (o : ClosedDimCondition f)

theorem addIdentity_59 (m n : ℕ) : o.x (m + n) = (f.pow n).eNNRealIdentity (o.x m) := by
  rw [EncPrimrecCondition.powIdentity_22]
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, o.step, ih, Function.iterate_succ_apply']

theorem algebraMapEqZero_2 : ∃ K : Subfield AlgebraicClosureCarrier, NumberField K ∧ (∀ n i, o.x n i ∈ K) ∧ ∀ i α, (f.F i).coeff α ∈ K := by
  classical
  obtain ⟨K, h1, h2⟩ := finiteDimensionalMembership (Finset.univ.image (o.x 0) ∪ Finset.univ.biUnion fun i => (f.F i).coeffs)
  have h3 : ∀ i α, (f.F i).coeff α ∈ K := fun i α => by
    by_cases h : (f.F i).coeff α = 0
    · exact h ▸ K.zero_mem
    · exact h2 _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, coeff_mem_coeffs α h⟩))
  refine ⟨K, h1, fun n => ?_, h3⟩
  induction n with
  | zero => exact fun i => h2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  | succ n ih => exact fun i => o.step n ▸ eval_mem (fun α _ => h3 i α) ih

theorem rankLePow (K : Subfield AlgebraicClosureCarrier) [NumberField K] (hx : ∀ n i, o.x n i ∈ K) (hF : ∀ i α, (f.F i).coeff α ∈ K) :
    ∃ a b : ℝ, 0 < a ∧ (∀ n, logHeight (fun i => transitionMapImpl K (o.x n i)) ≤ b * f.d ^ n) ∧
      ∀ᶠ n in atTop, a * f.d ^ n ≤ logHeight fun i => transitionMapImpl K (o.x n i) := by
  choose F e1 e2 using fun i => exists_liftImpl K (f.F i) (hF i)
  obtain ⟨C, hC⟩ := logHeightLeC (k := AlgebraicClosureCarrier) F f.d (fun i => e2 i _ (f.hom i)) fun y h => f.hYEqZero y fun i => by
    rw [← e1, eval_map]; exact h i
  have h1 : ∀ n, K.subtype ∘ (fun i => transitionMapImpl K (o.x n i)) = o.x n := fun n => funext fun i => transitionMapEqC (hx n i)
  refine logHeightPos (fun n i => transitionMapImpl K (o.x n i)) f.d o.two_le C (fun n => ?_) fun m n h c e =>
    o.hNeInProof_5 m n h c (by rw [← h1 m, ← h1 n, e]; rfl)
  rw [show (fun i => transitionMapImpl K (o.x (n + 1) i)) = fun i => eval (fun j => transitionMapImpl K (o.x n j)) (F i) from funext fun i =>
    K.subtype.injective (by rw [map_eval, h1, e1]; exact (transitionMapEqC (hx _ i)).trans (congrFun (o.step n) i))]
  exact hC _

theorem atTopInProof_6 (p : Fin (N + 1) → AlgebraicClosureCarrier) : ∀ᶠ n in atTop, ∀ c : AlgebraicClosureCarrier, o.x n ≠ c • p := by
  by_cases h : ∃ (m : ℕ) (c : AlgebraicClosureCarrier), o.x m = c • p
  · obtain ⟨m, c, h⟩ := h
    have hc : c ≠ 0 := fun e => o.hNeInProof_5 m (m + 1) (by omega) 0 (by rw [h, e, zero_smul, zero_smul])
    filter_upwards [eventually_gt_atTop m] with n hn c' e
    exact o.hNeInProof_5 n m hn.ne' (c' / c) (by rw [e, h, smul_smul, div_mul_cancel₀ _ hc])
  · exact Eventually.of_forall fun n c e => h ⟨n, c, e⟩

end ClosedDimCondition
end FunctionFieldHeights

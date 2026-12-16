module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_9
open NumberField Module TopologicalSpace Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

private theorem valueIdentity_5 {k F : Type} [Field k] [Field F] [Algebra k F] {V : Variety k} (P : V.Point F) {f : V.K}
    (hf : RegAt P.pt f) (n : ℕ) : P.value (f ^ n) = P.value f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.schemeIdentity, map_one]
  | succ n ih => rw [pow_succ, pow_succ, P.mulDistinct ((localRingImpl P.pt).pow_mem hf n) hf, ih]

private theorem normEqOfFn (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero =>
    have h := (hL F).1 w 1 1
    have h1 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
    have h2 := h.1
    rw [one_mul] at h2
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm)
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

private theorem normPos (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F) {x : F} (hx : x ≠ 0) :
    0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h.symm)

private theorem boundBound_10 (hL : NumberFieldPlaceCondition) {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (w : Place F) (N : ι → ℕ+) (i : ι) : w.bound (N i) ≤ w.bound (∏ j, N j) := by
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

theorem placeBound (hL : NumberFieldPlaceCondition) (hP : NumberFieldAdjoinCondition) {k : Type} [Field k] [NumberField k]
    {V : Variety k} {q s : ℕ} (𝒜 : V.Atlas q s) (A : V.Divisor) (a : Fin (q + 1) → V.K)
    (ha : ∀ i, A.EqnCondition_3 (𝒜.U i) (a i)) (m : ℕ) (σ₀ : V.K) (hσ : A.WittVectorMvPolynomialCondition m σ₀) (N : ℕ+) :
    ∃ N'' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (c : Place F → Fin (q + 1)),
      (∀ w, P.pt ∈ (𝒜.U (c w)).1) → P.pt ∉ A.supportIdentity_2 → IsUnitAt P.pt σ₀ →
      (∀ (w : Place F) j, w.norm (P.value (𝒜.t (c w) j)) ≤ w.bound N) →
        (fun w : Place F ↦ -Real.log (w.norm (P.value (a (c w))))).support.Finite ∧
          -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w : Place F, -Real.log (w.norm (P.value (a (c w)))) := by
  classical
  have hmem : ∀ i, σ₀ * a i ^ m ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    (𝒜.coordinates i _).1 fun x hx => by
      have he := A.eqnNeZero x
      have h : σ₀ * a i ^ m = σ₀ * A.eqn x ^ m * (a i / A.eqn x) ^ m := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m he)]
      rw [h]
      exact (localRingImpl x).mul_mem (hσ x) ((localRingImpl x).pow_mem (ha i x hx).2.1 m)
  choose N' hN' using fun i => hP k V (Fin s) (𝒜.t i) _ (hmem i) N
  refine ⟨∏ i, N' i, fun F _ _ _ P c hc hA hCardIdentity_12 ht => ?_⟩
  have hunit : ∀ w, IsUnitAt P.pt (a (c w)) := fun w => by
    have h2 : IsUnitAt P.pt (A.eqn P.pt) := by
      by_contra h
      exact hA h
    have h3 := (ha (c w) P.pt (hc w)).mul h2
    rwa [div_mul_cancel₀ _ (A.eqnNeZero _)] at h3
  have hx0 : P.value σ₀ ≠ 0 := P.valueIff.2 hCardIdentity_12
  have key : ∀ w : Place F, Real.log (w.norm (P.value σ₀)) - Real.log (w.bound (∏ i, N' i)) ≤
      m * -Real.log (w.norm (P.value (a (c w)))) := fun w => by
    have hreg : ∀ j, RegAt P.pt (𝒜.t (c w) j) := fun j =>
      (𝒜.coordinates (c w) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hc w)
    obtain ⟨-, hle⟩ := hN' (c w) F P w hreg (ht w)
    rw [P.mulDistinct hCardIdentity_12.2.1 ((localRingImpl P.pt).pow_mem (hunit w).2.1 m), valueIdentity_5 P (hunit w).2.1,
      ((hL F).1 w _ _).1, normEqOfFn hL] at hle
    have hx := normPos hL w hx0
    have hy := normPos hL w (P.valueIff.2 (hunit w))
    have h := Real.log_le_log (by positivity) (hle.trans (boundBound_10 hL w N' (c w)))
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    rw [mul_neg]
    linarith
  have hpiece : ∀ i, {w : Place F | P.value (a i) ≠ 0 ∧ w.norm (P.value (a i)) ≠ 1}.Finite := fun i => by
    by_cases h : P.value (a i) = 0
    · exact Set.finite_empty.subset fun w hw => hw.1 h
    · exact ((hL F).2.2.1 _ h).1.subset fun w hw => hw.2
  have hfin : (fun w : Place F ↦ -Real.log (w.norm (P.value (a (c w))))).support.Finite := by
    refine (Set.finite_iUnion hpiece).subset fun w hw => Set.mem_iUnion.2 ⟨c w, ?_⟩
    refine ⟨P.valueIff.2 (hunit w), fun h1 => hw ?_⟩
    simp [h1]
  have h1 : (fun w : Place F ↦ Real.log (w.norm (P.value σ₀))).support.Finite :=
    ((hL F).2.2.1 _ hx0).1.subset fun w hw h => hw (by simp [h])
  have inlInr : (((∏ i, N' i : ℕ+) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have h2 : (fun w : Place F ↦ Real.log (w.bound (∏ i, N' i))).support.Finite :=
    ((hL F).2.2.1 _ inlInr).1.subset fun w hw h => hw (by simp only [Place.bound, h, inv_one, max_self, Real.log_one])
  have hsum := finsum_le_finsum ((h1.union h2).subset (Function.support_sub _ _))
    (hfin.subset (Function.support_mul_subset_right _ _)) key
  rw [finsum_sub_distrib h1 h2, ((hL F).2.2.1 _ hx0).2, (hL F).2.2.2.1, ← mul_finsum] at hsum
  exact ⟨hfin, by linarith⟩

end Arithmetic.CompleteVarieties.ArithmeticCondition_9

module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.IsAlgebraicIntermediateField

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.Order
open MvPolynomial Arithmetic.V.EffectiveForm
open scoped Nat

variable {K : Type} [Field K] [CharZero K]

theorem subringPos_4 {ι : Type} (w : ι → K) {x : K} (hx : x ∈ subalgebraInProof_16 w) :
    ∃ M : ℕ, 0 < M ∧ (M : K) * x ∈ Subring.closure (Set.range w) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using Subring.subset_closure hx⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have h : (q.den : K) * algebraMap ℚ K q = (q.num : K) := by
      rw [eq_ratCast, Rat.cast_def]
      field_simp
    rw [h]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, hAevalEqZero⟩ := hx
    obtain ⟨M', hM', hMulVecEqZero⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x + y) = (M' : K) * ((M : K) * x) + (M : K) * ((M' : K) * y) := by
      push_cast; ring
    rw [h]
    exact add_mem (mul_mem (natCast_mem _ _) hAevalEqZero) (mul_mem (natCast_mem _ _) hMulVecEqZero)
  | mul x y _ _ hx hy =>
    obtain ⟨M, hM, hAevalEqZero⟩ := hx
    obtain ⟨M', hM', hMulVecEqZero⟩ := hy
    refine ⟨M * M', Nat.mul_pos hM hM', ?_⟩
    have h : ((M * M' : ℕ) : K) * (x * y) = ((M : K) * x) * ((M' : K) * y) := by push_cast; ring
    rw [h]
    exact mul_mem hAevalEqZero hMulVecEqZero

theorem toSubringBound_2 {ι : Type} (w : ι → K) (N : ℕ) {x : K} (hx : x ∈ subringInProof_59 N w) : x ∈ subalgebraInProof_16 w := by
  have h : subringInProof_59 N w ≤ (subalgebraInProof_16 w).toSubring := by
    rw [subringInProof_59, Subring.closure_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have h := (subalgebraInProof_16 w).algebraMap_mem ((N : ℚ)⁻¹)
      simpa using h
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact h hx

variable {G : ℕ → ℕ}

theorem aevalIdentity_198 (hK : FamCardCondition G) (E : FieldCharZeroCharZeroQuotData) {g : ℕ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : ι → E.K) (v : κ × μ → E.K) (hw : E.FamImpl g w) (hvImpl : E.FamImpl g v) (hκ : Fintype.card κ ≤ g) :
    ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ, (∀ i j, Bounded (G g) (b i j)) ∧
      (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
      ∀ a : κ → E.K, (∀ j, a j ∈ subalgebraInProof_16 w) → (∀ s, ∑ j, a j * v (j, s) = 0) →
        ∃ c : Fin (G g) → E.K, (∀ i, c i ∈ subalgebraInProof_16 w) ∧ ∀ j, a j = ∑ i, c i * aeval w (b i j) := by
  classical
  obtain ⟨b, hb, aevalElim_16, hallImpl⟩ := hK E g ι κ μ w v hw hvImpl hκ
  refine ⟨b, hb, aevalElim_16, fun a ha hs => ?_⟩
  choose M hM0Impl hM using fun j => subringPos_4 w (ha j)
  have hP0 : 0 < ∏ j, M j := Finset.prod_pos fun j _ => hM0Impl j
  have inlInr : (G g)! * ∏ j, M j ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero _) hP0.ne'
  have hmem : ∀ j, a j ∈ subringInProof_59 ((G g)! * ∏ j, M j) w := by
    intro j
    obtain ⟨q, hq⟩ : M j ∣ ∏ j, M j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hMaxNonnegativeLeM : (M j : E.K) ≠ 0 := Nat.cast_ne_zero.mpr (hM0Impl j).ne'
    have hN : (((G g)! * ∏ j, M j : ℕ) : E.K) ≠ 0 := Nat.cast_ne_zero.mpr inlInr
    have h : a j = (((G g)! * q : ℕ) : E.K) * ((((G g)! * ∏ j, M j : ℕ) : E.K))⁻¹ * ((M j : E.K) * a j) := by
      rw [hq] at hN ⊢
      push_cast at hN ⊢
      have h1 : ((G g)! : E.K) ≠ 0 := left_ne_zero_of_mul hN
      have hq0Impl : (q : E.K) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
      field_simp
    rw [h]
    refine mul_mem (mul_mem (natCast_mem _ _) (Subring.subset_closure (Set.mem_insert _ _)))
      (Subring.closure_mono (Set.subset_insert _ _) (hM j))
  obtain ⟨c, hc⟩ := hallImpl _ inlInr (dvd_mul_right _ _) (fun j => ⟨a j, hmem j⟩) hs
  exact ⟨fun i => c i, fun i => toSubringBound_2 w _ (c i).2, hc⟩

end Arithmetic.EffectiveAlgebra.Order

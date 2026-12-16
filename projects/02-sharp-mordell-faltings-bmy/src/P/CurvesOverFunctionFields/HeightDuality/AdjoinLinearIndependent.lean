import P.CurvesOverFunctionFields.HeightDuality.RangeEqTop

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module Set
open scoped NNReal

namespace LinearIndependentSmulAddNsmulTheory

theorem pEqZero {K E κ τ : Type} [Field K] [Field E] [Algebra K E] {m : ℕ} {y : Fin m → E}
    (hy : AlgebraicIndependent K y) {α : κ → Fin m →₀ ℕ} (hα : Function.Injective α) {e : τ → E}
    (hl : LinearIndependent (adjoin K (range y)) e) {f : E} (pairIdentity : f ≠ 0) :
    LinearIndependent K fun p : κ × τ => (∏ j, y j ^ α p.1 j) * (f * e p.2) := by
  let b : κ → adjoin K (range y) := fun k =>
    ⟨∏ j, y j ^ α k j, prod_mem fun j _ => pow_mem (subset_adjoin K (range y) ⟨j, rfl⟩) _⟩
  have hb : LinearIndependent K b := by
    refine .of_comp (adjoin K (range y)).val.toLinearMap ?_
    convert ((MvPolynomial.basisMonomials (Fin m) K).linearIndependent.map' (MvPolynomial.aeval y).toLinearMap
      (LinearMap.ker_eq_bot.2 hy)).comp α hα using 1
    funext k
    simp [b, MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  exact linearIndependent_smul (c := fun i => f * e i) hb (hl.map' (LinearMap.mulLeft (adjoin K (range y)) f)
    (LinearMap.ker_eq_bot.2 (mul_right_injective₀ pairIdentity)))

variable (F K E : Type) {M : Type} [Field F] [Field M] [Field K] [Field E] [Algebra F M] [Algebra M E] [Algebra K E]

def U (A : Finset M) (k : ℕ) : Submodule K E := Submodule.span K (algebraMap M E '' ValuationMvPolynomialCondition F (k • isAlgClosedIsLocalRing id A))

variable {F K E} {A : Finset M}

theorem mul {k l : ℕ} {z z' : E} (hz : z ∈ U F K E A k) (hz' : z' ∈ U F K E A l) : z * z' ∈ U F K E A (k + l) := by
  have := Submodule.mul_mem_mul hz hz'
  rw [U, U, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, by rw [add_nsmul]; exact ValuationMvPolynomialCondition.mul ha hb, map_mul _ _ _⟩

theorem ackMembership (k : ℕ) : (1 : E) ∈ U F K E A k :=
  Submodule.subset_span ⟨1, ValuationMvPolynomialCondition.mono (nsmul_nonneg (valueNonneg_73 _ _) k) ValuationMvPolynomialCondition.ackMembership, map_one _⟩

theorem inlMemInr {σ : Type} {y : σ → E} (hy : ∀ j, y j ∈ U F K E A 1) (β : σ → ℕ) (s : Finset σ) :
    ∏ j ∈ s, y j ^ β j ∈ U F K E A (∑ j ∈ s, β j) := by
  classical
  have hpowImpl : ∀ j (k : ℕ), y j ^ k ∈ U F K E A k := fun j k => by
    induction k with
    | zero => simpa using ackMembership 0
    | succ k h => rw [pow_succ]; exact mul h (hy j)
  induction s using Finset.induction_on with
  | empty => simpa using ackMembership 0
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul (hpowImpl _ _) ih

end LinearIndependentSmulAddNsmulTheory

open LinearIndependentSmulAddNsmulTheory in
theorem subIffLeExp : RegularConditionCondition_2 := by
  intro hD hI hM F M E _ _ _ _ _ _ _ m W A hW hA hF
  classical
  let y : Fin m → E := fun j => ∑ i ∈ A, W (j, i) * algebraMap M E i
  have hy : AlgebraicIndependent (adjoin F (range W)) y := by
    have := algebraicIndependentAdjoin hF.free (range .inl) .inr Sum.inr_injective (by simp)
    rwa [← range_comp] at this
  have hr : range (mvPolynomialEqAeval W id fun _ => A) = range W ∪ range y := Sum.elim_range _ _
  obtain ⟨e, he, hl⟩ := (hI F M E _).1 (range W)
    (fun z hz => subset_adjoin _ _ (by rw [hr]; exact .inl hz)) hW.top hF.fin
  have hl' : LinearIndependent (adjoin (adjoin F (range W)) (range y)) e := by
    have : ∀ N : IntermediateField F E, N = adjoin F (range (mvPolynomialEqAeval W id fun _ => A)) → LinearIndependent N e := by
      rintro _ rfl
      exact hl
    exact this ((adjoin (adjoin F (range W)) (range y)).restrictScalars F) (by rw [adjoin_adjoin_left, hr])
  choose e₀ he₀ using he
  obtain ⟨c, f, pairIdentity, hf⟩ := hD F M A (Finset.univ.image e₀) hA
  refine ⟨c, fun n => (hI F M E (adjoin F (range W))).2 _ _ ?_⟩
  obtain ⟨α, hα, hn⟩ := hM m n
  have hyU : ∀ j, y j ∈ U F (adjoin F (range W)) E A 1 := fun j => sum_mem fun i hi =>
    (U F (adjoin F (range W)) E A 1).smul_mem ⟨W (j, i), subset_adjoin F (range W) ⟨_, rfl⟩⟩
      (Submodule.subset_span ⟨i, by simpa using ValuationMvPolynomialCondition.isAlgClosedIsLocalRing id hi, rfl⟩)
  refine SrcCompatAevalIffTgtData.equivFinCastLE _ (fun p => ?_) (pEqZero hy hα hl' ((map_ne_zero (algebraMap M E)).2 pairIdentity))
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, asIdealEqP])
  have h1 : algebraMap M E f * e p.2 ∈ U F (adjoin F (range W)) E A c := Submodule.subset_span
    ⟨_, ((ValuationMvPolynomialCondition.sInclusion _ _).1 hf).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ p.2)), by rw [map_mul, ← he₀, id]⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hn p.1)
  have := mul (mul (inlMemInr hyU (α p.1) .univ) (ackMembership k)) h1
  rw [mul_one] at this
  have h2 : ∀ n', n' = ∑ j, α p.1 j + k → _ ∈ U F (adjoin F (range W)) E A (n' + c) := fun _ e => e ▸ this
  exact h2 n hk

end Arithmetic.ModuliHeights.HeightDuality

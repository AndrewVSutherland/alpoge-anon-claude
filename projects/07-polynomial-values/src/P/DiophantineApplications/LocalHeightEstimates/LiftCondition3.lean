module
public import P.DiophantineApplications.LocalHeightEstimates.EvalLePow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem valueEqC (hV : DerivationValuationCondition) (O : pointsImpl F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, valueImpl O (x + y) = valueImpl O x + valueImpl O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, valueImpl O (x * y) = valueImpl O x * valueImpl O y) ∧
    ∀ c : F, valueImpl O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

private theorem regAtEqMvPolynomial (hV : DerivationValuationCondition) (O : pointsImpl F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ valueImpl O (aeval t p) = p.eval (valueImpl O t) := by
  obtain ⟨haddImpl, hmul, hc⟩ := valueEqC hV O
  have hpowImpl : ∀ n : ℕ, t ^ n ∈ O.1 ∧ valueImpl O (t ^ n) = valueImpl O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, haddImpl _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (hpowImpl n).1, by rw [hmul _ ha _ (hpowImpl n).1, hc, (hpowImpl n).2]⟩

private theorem valueIdentity_4 (hV : DerivationValuationCondition) (O : pointsImpl F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ valueImpl O (∑ i ∈ s, f i) = ∑ i ∈ s, valueImpl O (f i) := by
  classical
  obtain ⟨haddImpl, -, hc⟩ := valueEqC hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [haddImpl _ (hf a) _ ih.1, ih.2]⟩

private theorem valueEqTable_2 (hV : DerivationValuationCondition) (𝓑 : MatrixIsSymmHermiteHermiteData F K) (O : pointsImpl F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (hSpanGtWithLp : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    valueImpl O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (matrixDerivative_2 𝓑.m 𝓑.table l k a).eval (valueImpl O 𝓑.t) * valueImpl O (𝓑.ω a)) /
        (matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := valueEqC hV O
  have hiterImpl : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact hSpanGtWithLp l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  obtain ⟨hδ, hOneLeMul_7⟩ := regAtEqMvPolynomial hV O ht (matrixDet_12 𝓑.m 𝓑.table)
  have integerInProof_21 : ∀ n : ℕ, aeval 𝓑.t (matrixDet_12 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      valueImpl O (aeval 𝓑.t (matrixDet_12 𝓑.m 𝓑.table) ^ n) =
        (matrixDet_12 𝓑.m 𝓑.table).eval (valueImpl O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := regAtEqMvPolynomial hV O ht (matrixDet_12 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have htermImpl : ∀ a, aeval 𝓑.t (matrixDerivative_2 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (regAtEqMvPolynomial hV O ht _).1 (hω a)
  have h := congrArg (valueImpl O) (aevalIdentity_187 𝓑 l k)
  rw [hmul _ (integerInProof_21 (k + 1)).1 _ (hiterImpl k), (integerInProof_21 (k + 1)).2,
    (valueIdentity_4 hV O Finset.univ _ htermImpl).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (regAtEqMvPolynomial hV O ht _).1 _ (hω a), (regAtEqMvPolynomial hV O ht _).2]

end Values

theorem liftCondition_95 : LiftCondition_76 := by
  intro hV G G' hL hR F K _ _ _ _ 𝓑 P₀ y g H O hS hP l k
  obtain ⟨hMem_2, hdisc, hAevalEqAlgebraMap_3⟩ := hP
  obtain ⟨hOMembership_3, hBB⟩ := hAevalEqAlgebraMap_3 𝓑.t (Or.inl rfl)
  have hω : ∀ a, 𝓑.ω a ∈ O.1 ∧ ht (valueImpl O (𝓑.ω a)) ≤ H := fun a =>
    hAevalEqAlgebraMap_3 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))
  have hSpanGtWithLp : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (hAevalEqAlgebraMap_3 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hH : 0 ≤ H := (valueNonneg_2 _).trans hBB
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.degree.1
    rw [hS.model.natDegree_eq, Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    exact h1
  have hd : ∀ l l' a, (𝓑.table l l' a).natDegree ≤ 2 * g := by
    intro l l' a
    by_cases h : 𝓑.table l l' a = 0
    · simp [h]
    · have := 𝓑.hTableLeAdd l l' a h
      have := hS.cardBound_5 l
      have := hS.cardBound_5 l'
      omega
  rw [valueEqTable_2 hV 𝓑 O hMem_2 hOMembership_3 (fun a => (hω a).1) hSpanGtWithLp hdisc l k]
  refine (evalLePow_6 hL.1 𝓑.m 𝓑.table g H (valueImpl O 𝓑.t)
    (fun a => valueImpl O (𝓑.ω a)) hm hd hS.table hBB (fun a => (hω a).2) l k).trans ?_
  gcongr
  exact_mod_cast hL.2 (g + k)

end Corollaries.Curves

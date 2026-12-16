import P.BombieriLangHeights.SearchProcedures.ExistsToAlgebraToRatAlgHom
import P.BombieriLangHeights.SearchProcedures.PolynomialAeval

noncomputable section

namespace Arithmetic.SearchHeights.ModelConditionCondition_9

open MvPolynomial V.SchemeSetting GetDCondition_2

theorem aevalEqZero_100 (hC : SearchProcedureMvPolynomialCondition) {N : ℕ} {T : List ℕ} {Q : List SearchProcedure}
    (hadmImpl : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (hx : FilterCondition T x) (hR : LamCountableCondition N T Q η)
    (hB : BelowInProof N η x) (g : MvPolynomial (Fin N) ℚ) (hg : aeval (fun i : Fin N => x i) g = 0) :
    aeval (fun i : Fin N => η i) g = 0 := by
  by_contra hw
  set R₀ := Algebra.adjoin ℚ (Set.range fun l : Fin T.length => η (T.get l))
  have halg : ∀ i < N, IsAlgebraic R₀ (η i) := by
    intro i hi
    by_cases hiTImpl : i ∈ T
    · have h₁ : η i = η (T.get ⟨T.idxOf i, List.idxOf_lt_length_iff.2 hiTImpl⟩) := by
        rw [List.idxOf_get]
      have h₂ : η i ∈ R₀ := h₁ ▸ Algebra.subset_adjoin ⟨_, rfl⟩
      exact isAlgebraic_algebraMap (R := R₀) (A := ℂ) ⟨η i, h₂⟩
    · exact isAlgebraicGen_3 hC T η _ _ ((hR i hi).resolve_left hiTImpl)
  have hS : ∀ g : MvPolynomial (Fin N) ℚ,
      aeval (fun i : Fin N => η i) g ∈ Subalgebra.algebraicClosure R₀ ℂ := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, IsScalarTower.algebraMap_apply ℚ R₀ ℂ]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p j hp =>
      simpa using mul_mem hp ((Subalgebra.mem_algebraicClosure R₀ ℂ).2 (halg j j.2))
  obtain ⟨q, hq0Impl, hq⟩ := ((Subalgebra.mem_algebraicClosure R₀ ℂ).1 (hS g)).exists_nonzero_coeff_and_aeval_eq_zero
    (mem_nonZeroDivisors_of_ne_zero hw)
  have hsurj : ∀ c : R₀, ∃ h : MvPolynomial (Fin T.length) ℚ,
      aeval (fun l => η (T.get l)) h = c := by
    intro c
    have h₂ : (c : ℂ) ∈ (aeval fun l : Fin T.length => η (T.get l) :
        MvPolynomial (Fin T.length) ℚ →ₐ[ℚ] ℂ).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact c.2
    obtain ⟨h, hh⟩ := h₂
    exact ⟨h, hh⟩
  choose G hG using hsurj
  let ι : Fin T.length → Fin N := fun l => ⟨T.get l, hadmImpl _ (List.get_mem _ _)⟩
  let H : MvPolynomial (Fin N) ℚ :=
    ∑ j ∈ Finset.range (q.natDegree + 1), rename ι (G (q.coeff j)) * g ^ j
  have hG' : ∀ c, aeval ((fun i : Fin N => η i) ∘ ι) (G c) = c := hG
  have hH : aeval (fun i : Fin N => η i) H = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hq
    simp only [H, map_sum, map_mul, map_pow, aeval_rename, hG']
    simpa [Algebra.smul_def] using hq
  have hx₀ := aevalEqZero_71 hB H hH
  simp only [H, map_sum, map_mul, map_pow, aeval_rename, hg] at hx₀
  simp only [Finset.sum_range_succ', pow_succ, mul_zero, Finset.sum_const_zero, zero_add, pow_zero,
    mul_one] at hx₀
  have hG₀ : G (q.coeff 0) = 0 := (algebraicIndependent_iff.1 hx) _ hx₀
  apply hq0Impl
  have := hG (q.coeff 0)
  rw [hG₀, map_zero] at this
  exact Subtype.ext this.symm

theorem _root_.Arithmetic.SearchHeights.filterConditionSwap : ModelConditionCondition_9 := by
  intro hC N T Q hadmImpl
  classical
  refine ⟨?_, fun η x hx hR hB => ?_⟩
  · by_cases hex : ∃ specCommRingCat_9, FilterCondition T specCommRingCat_9 ∧ LamCountableCondition N T Q specCommRingCat_9
    swap
    · exact ⟨∅, fun η hη hr => (hex ⟨η, hη, hr⟩).elim⟩
    obtain ⟨specCommRingCat_9, hValueNonneg_4, -⟩ := hex
    let t₀ : Fin T.length → ℂ := fun l => specCommRingCat_9 (T.get l)
    let u₀ : ℕ → ℂ := fun l => if h : l < T.length then t₀ ⟨l, h⟩ else 0
    let S : Fin N → Set ℂ := fun i => Set.range t₀ ∪ {a | CharZeroValuationSubringCondition_2 (Q.getD i []) a u₀}
    have hS : ∀ i, (S i).Finite := fun i => (Set.finite_range t₀).union (polynomialAeval_9 hC _ _)
    let e : (Fin N → ℂ) → ℕ → ℂ := fun v i => if h : i < N then v ⟨i, h⟩ else 0
    have hZImpl := (Set.Finite.pi (t := S) hS).image e
    refine ⟨hZImpl.toFinset, fun η hη hr => ?_⟩
    have := countableMvPolynomial_2 (ι := Fin T.length)
    obtain ⟨σ, hσ⟩ := existsToAlgebraToRatAlgHom
      (aeval fun l : Fin T.length => η (T.get l) : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom
      (aeval t₀ : MvPolynomial _ ℚ →ₐ[ℚ] ℂ).toRingHom (by
        ext g
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        constructor <;> intro h
        · rw [(injective_iff_map_eq_zero _).1 hη g h, map_zero]
        · rw [(injective_iff_map_eq_zero _).1 hValueNonneg_4 g h, map_zero])
    have cardInProof_130 : ∀ l, σ (η (T.get l)) = t₀ l := fun l => by simpa using hσ (X l)
    have hMonomialIdentity : ⇑σ ∘ comapEqValuation T η = u₀ := by
      rw [compApplyGetDEqGetElemEq _ (map_zero σ)]
      funext l
      by_cases h : l < T.length
      · simp [comapEqValuation, u₀, h, ← cardInProof_130 ⟨l, h⟩]
      · simp [comapEqValuation, u₀, h]
    have he : ∀ i : Fin N, e (fun i => σ (η i)) i = σ (η i) := fun i => by simp [e]
    have hrel : ∀ f : MvPolynomial (Fin N) ℤ,
        aeval (fun i : Fin N => e (fun i => σ (η i)) i) f = σ (aeval (fun i : Fin N => η i) f) := by
      intro f
      have hfunImpl : (fun i : Fin N => e (fun i => σ (η i)) i) = ⇑σ ∘ fun i : Fin N => η i := funext he
      rw [hfunImpl, aevalIdentity_139]
    refine ⟨e fun i => σ (η i), hZImpl.mem_toFinset.2 ⟨fun i => σ (η i), fun i _ => ?_, rfl⟩,
      fun f hf => ?_, fun f hf => ?_⟩
    · by_cases hiTImpl : (i : ℕ) ∈ T
      · refine Or.inl ⟨⟨T.idxOf (i : ℕ), List.idxOf_lt_length_iff.2 hiTImpl⟩, ?_⟩
        rw [← cardInProof_130, List.idxOf_get]
      · refine Or.inr ?_
        obtain ⟨h₁, h₂⟩ := (hr i i.2).resolve_left hiTImpl
        have key : ∀ p : SearchProcedure, p.val (logGtRec (σ (η i)) u₀) = σ (p.val (logGtRec (η i) (comapEqValuation T η))) := by
          intro p
          rw [aevalEqC hC (logGtRec (σ (η i)) u₀), aevalEqC hC (logGtRec (η i) (comapEqValuation T η)),
            aevalIdentity_139, arithmeticSearchHeightsEq, hMonomialIdentity]
        exact ⟨by rw [key, h₁, map_zero], by rw [key]; exact (map_ne_zero σ).2 h₂⟩
    · rw [hrel, hf, map_zero]
    · rw [hrel] at hf
      exact (map_eq_zero_iff σ σ.injective).1 hf
  · have hkerImpl : RingHom.ker (aeval (fun i : Fin N => η i) : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom =
        RingHom.ker (aeval fun i : Fin N => x i : MvPolynomial (Fin N) ℚ →ₐ[ℚ] ℂ).toRingHom := by
      ext g
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact ⟨aevalEqZero_71 hB g, aevalEqZero_100 hC hadmImpl hx hR hB g⟩
    have := countableMvPolynomial_2 (ι := Fin N)
    obtain ⟨σ, hσ⟩ := existsToAlgebraToRatAlgHom _ _ hkerImpl
    exact ⟨σ, fun i hi => by simpa using hσ (X ⟨i, hi⟩)⟩

end Arithmetic.SearchHeights.ModelConditionCondition_9

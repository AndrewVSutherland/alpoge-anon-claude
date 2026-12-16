import P.EffectiveAbelianVarieties.ComputableUniformBounds.MatrixPeriodPeriodData

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem evalGt_18 (h : subringMvPolynomial Ω) (hN : Even N) {H : MvPolynomial (ρ × toLexInProof ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → V ν) (i : ρ) :
    WittVectorMvPolynomialCondition N Ω (d i) fun t => eval (fun v => valuationIdentity_4 N Ω (Function.update a i t v.1) v.2) H := by
  refine WittVectorMvPolynomialCondition.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases hvImpl : v.1 = i
    · simpa [hvImpl] using valuationIdentityGt h hN v.2
    · simpa [hvImpl, Ne.symm hvImpl] using WittVectorMvPolynomialCondition.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem totalDegreeBound_27 {H : MvPolynomial (ρ × toLexInProof ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) : d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem keyEval : MatrixMvPolynomialCondition_6 := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → V (Fin g),
      (∀ i ∈ s, a i = nNeValuation M (l i)) ∧ eval (fun v => valuationIdentity_4 N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => evalGt_18 h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (WittVectorMvPolynomialCondition.inlMemInr S sec).valueNeZero_99 h hN M₀ hM
        ((Finset.sum_le_sum fun H m => totalDegreeBound_27 (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (WittVectorMvPolynomialCondition.prodNeZero h S sec fun H m => Function.ne_iff.2 ⟨a H i, by simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end ExplicitAbelianVarieties

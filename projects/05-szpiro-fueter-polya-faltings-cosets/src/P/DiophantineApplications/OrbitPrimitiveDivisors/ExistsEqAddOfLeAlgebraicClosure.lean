module
public import P.DiophantineApplications.OrbitPrimitiveDivisors.FinrankConditionCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open MvPolynomial IsHomogeneousSquarefreeCondition FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d) (β : F)

private theorem existsAevalFind {j : ℕ} {a : AlgebraicClosure F}
    (h0 : aeval ![a, 1] (f.mvPolynomialInProof_110 β j) = 0)
    (h1 : aeval ![a, 1] (pderiv 0 (f.mvPolynomialInProof_110 β j)) ≠ 0) : ∃ τ, f.AevalConditionAevalCondition_3 β τ a := by
  classical
  have hex : ∃ s, aeval ![a, 1] (f.mvPolynomialInProof_110 β s) = 0 := ⟨j, h0⟩
  obtain ⟨τ, inlInProof_57, hAevalMvPolynomial_2⟩ : ∃ τ, aeval ![a, 1] (f.mvPolynomialInProof_110 β τ) = 0 ∧
      ∀ s < τ, aeval ![a, 1] (f.mvPolynomialInProof_110 β s) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have hNotLtIdentity_2 : τ ≤ j := not_lt.mp fun h => hAevalMvPolynomial_2 j h h0
  refine ⟨τ, ⟨inlInProof_57, hAevalMvPolynomial_2⟩, fun hd0Impl => h1 ?_⟩
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  set y : Fin 2 → AlgebraicClosure F := fun e => aeval ![a, 1] (f.mvPolynomialInProof_90 τ e) with hy
  have hyneImpl : y ≠ 0 := by rw [hy, aevalEqPow_2]; exact powNeZero_5 f τ hx
  have hInrIdentity_7 : y 0 = algebraMap F _ β * y 1 := by
    have := inlInProof_57
    simp only [mvPolynomialInProof_110, map_sub, map_mul, aeval_C] at this
    rw [sub_eq_zero] at this
    simpa only [hy] using this
  have hy1 : y 1 ≠ 0 := fun h => hyneImpl (by funext e; fin_cases e <;> simp [hInrIdentity_7, h])
  have hj : j = (j - τ) + τ := by omega
  have hT : aeval y (f.mvPolynomialInProof_110 β (j - τ)) = 0 := by
    have := h0
    rwa [hj, addEqBind, aeval_bind₁] at this
  have hfac := (aevalIdentity_165 (Ψ := f.mvPolynomialInProof_90 τ) (f.isHomogeneousInProof_16 β (j - τ))
    (x := ![a, 1]) (y := y) (fun e => rfl) hT).1
  have hW : y 1 * aeval ![a, 1] (pderiv 0 (f.mvPolynomialInProof_90 τ 0)) -
      y 0 * aeval ![a, 1] (pderiv 0 (f.mvPolynomialInProof_90 τ 1)) = 0 := by
    simp only [mvPolynomialInProof_110, map_sub, pderiv_C_mul, map_mul, aeval_C] at hd0Impl
    rw [hInrIdentity_7]
    linear_combination y 1 * hd0Impl
  rw [hW, mul_zero, ← addEqBind, ← hj] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hy1

private theorem existsFinCasesFieldSimp {j : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (hx1 : x 1 ≠ 0) (h : f.AevalMvPolynomialCondition_2 β j x) : ∃ τ, f.AevalConditionAevalCondition_3 β τ (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.isHomogeneousInProof_16 β j
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aevalEqAlgebraMap_2 hG] at h0
  rw [hx, aevalEqAlgebraMap_2 hG.pderiv] at hk
  have h0Impl := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine existsAevalFind f β h0Impl fun hd0Impl => ?_
  have he := aevalIdentity_117 hG ![x 0 / x 1, 1]
  rw [h0Impl, mul_zero, hd0Impl, mul_zero, zero_add] at he
  have heImpl : aeval ![x 0 / x 1, 1] (pderiv 1 (f.mvPolynomialInProof_110 β j)) = 0 := by simpa using he
  fin_cases k
  · exact hk (by simp [hd0Impl])
  · exact hk (by simp [heImpl])

private theorem finiteEmptySubset_2 (τ : ℕ) : {a | f.AevalConditionAevalCondition_3 β τ a}.Finite := by
  by_cases hP : pNeTotalDegree (f.mvPolynomialInProof_110 β τ) = 0
  · refine Set.finite_empty.subset fun a ha => ha.2 ?_
    rw [← aevalIdentity_70, ← polynomialEqPderiv, hP]
    simp
  · refine ((pNeTotalDegree (f.mvPolynomialInProof_110 β τ)).rootSet_finite (AlgebraicClosure F)).subset fun a ha => ?_
    rw [Polynomial.mem_rootSet, aevalIdentity_70]
    exact ⟨hP, ha.1.1⟩

private theorem existsProjectivizationAlgebraic (mkRep : f.ProjectivizationAlgebraicClosure β) (L : ℕ) :
    ∃ i ≥ L, ∃ a, f.AevalConditionAevalCondition_3 β i a := by
  by_contra! hL
  have hsub : {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
      P.rep 1 = 0}.Subsingleton := by
    intro P hP Q hQ
    have hAevalGtElim : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by funext e; fin_cases e <;> simp_all)
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    funext e
    fin_cases e <;> simp_all
  have hinj : Set.InjOn
      (fun P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) =>
        P.rep 0 / P.rep 1)
      ({P | ∃ i, f.AevalMvPolynomialCondition_2 β i P.rep} \ {P | P.rep 1 = 0}) := by
    intro P hP Q hQ hPQ
    have hP1 : P.rep 1 ≠ 0 := hP.2
    have hQ1Impl : Q.rep 1 ≠ 0 := hQ.2
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    simp only at hPQ
    rw [div_eq_div_iff hP1 hQ1Impl] at hPQ
    funext e
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_eq_iff hQ1Impl]
      linear_combination -hPQ
    · exact div_mul_cancel₀ _ hQ1Impl
  refine ((mkRep.sdiff hsub.finite).image hinj) (((Set.finite_Iio L).biUnion
    fun τ _ => finiteEmptySubset_2 f β τ).subset ?_)
  rintro _ ⟨P, ⟨⟨j, hj⟩, hP1⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := existsFinCasesFieldSimp f β hP1 hj
  refine Set.mem_biUnion (x := τ) ?_ hτ
  by_contra h
  exact hL τ (not_lt.mp h) _ hτ

private theorem bindForm {s : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (h : f.AevalMvPolynomialCondition_2 β (s + 1) x) : f.AevalMvPolynomialCondition_2 β s (f.algebraicClosureInProof_5 x) := by
  obtain ⟨h0, k, hk⟩ := h
  have hT : f.mvPolynomialInProof_110 β (s + 1) = bind₁ f.form (f.mvPolynomialInProof_110 β s) := by
    rw [addEqBind, mvPolynomialEqForm]
  have logHeightLeFinrank : ∀ G, aeval x (bind₁ f.form G) = aeval (f.algebraicClosureInProof_5 x) G := fun G => by
    rw [aeval_bind₁]
    rfl
  refine ⟨by rw [← logHeightLeFinrank, ← hT]; exact h0, ?_⟩
  by_contra! hallImpl
  apply hk
  rw [hT, pderivEqBind]
  simp [Fin.sum_univ_two, logHeightLeFinrank, hallImpl]

private theorem succIterateSuccApply_5 {s : ℕ} (k : ℕ) {x : Fin 2 → AlgebraicClosure F}
    (h : f.AevalMvPolynomialCondition_2 β (s + k) x) : f.AevalMvPolynomialCondition_2 β s (f.algebraicClosureInProof_5^[k] x) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (bindForm f β h)

theorem existsEqAddOfLeAlgebraicClosure : NumberFieldAlgebraicClosureCondition_2 := by
  intro F _ _ d f β _ mkRep i
  obtain ⟨j, hj, a, ha⟩ := existsProjectivizationAlgebraic f β mkRep i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  refine ⟨f.algebraicClosureInProof_5^[k] ![a, 1], powNeZero_5 f k hx,
    succIterateSuccApply_5 f β k ⟨ha.1.1, 0, ha.2⟩, fun s hs => ?_⟩
  rw [aevalIdentity_261]
  exact ha.1.2 _ (by omega)

end Corollaries.EffectiveNumberFieldBounds

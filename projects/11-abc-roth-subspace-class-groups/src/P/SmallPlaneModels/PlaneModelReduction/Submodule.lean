import P.SmallPlaneModels.PlaneModelReduction.ValuationIdentity

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ModelInProof K δ Λ) (i : K →+* AlgebraicNumbers)
  {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : MvPolynomialPolynomialConstBallData Ω) (y : Ω)

def ModelInProof.submoduleInProof_89 (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) : Ω :=
  C.aevalElim (valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ))

private theorem smulDefMapMulLe (v : Place Ω) (a : AlgebraicNumbers) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem valuationLeOne_5 (v : Place Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : AlgebraicNumbers[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (smulDefMapMulLe v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem oneBound_107 {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (hvImpl : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap AlgebraicNumbers Ω b) + algebraMap AlgebraicNumbers Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [hvImpl.2, exp_le_one_iff]
    omega
  · have := smulDefMapMulLe v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem aevalEqExp {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (hvImpl : C.Over v b e)
    {P : AlgebraicNumbers[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap AlgebraicNumbers Ω (Q.eval b) +
      (C.t - algebraMap AlgebraicNumbers Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap AlgebraicNumbers Ω b) * aeval C.t S) < v.1 (algebraMap AlgebraicNumbers Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, hvImpl.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (valuationLeOne_5 v (oneBound_107 C hvImpl) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := hvImpl.1
          omega
  have elimInProof_170 : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, hvImpl.2, elimInProof_170, mul_one,
        ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem valueEqAeval_4 (P : (𝓞 K)[X]) (t z : Ω) :
    valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) t z (Polynomial.C P) =
        aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [valueImpl, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem algebraMapEqZero_19 {b : AlgebraicNumbers} (hb : valueImpl i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [valueImpl, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | hn0Impl
  · simp at this
  · exact (pow_eq_zero_iff hn0Impl.ne').mp this

private theorem derivativeNeZero_4 {b : AlgebraicNumbers} (hb : valueImpl i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (algebraMapEqZero_19 M i hb)

private theorem latticePowAdd (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :
    M.submoduleInProof_89 i C y (c + c') = M.submoduleInProof_89 i C y c + M.submoduleInProof_89 i C y c' := by
  simp only [ModelInProof.submoduleInProof_89, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.aevalElimIdentity _ _ _ _ _

private theorem submoduleIdentity_148 (a : AlgebraicNumbers) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :
    M.submoduleInProof_89 i C y (a • c) = a • M.submoduleInProof_89 i C y c := by
  simp only [ModelInProof.submoduleInProof_89, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.aevalElimIdentity_2 _ _ _ _ _

private theorem submoduleLeOne_4 (overInProof_24 : AlgebraicNumbersPlaceCondition_2) (hPK : AlgebraicNumbersPlaceCondition_3) (hU : NumberFieldFinitePlaceCondition_2)
    (hg : M.FilterCondition i C y) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (hvImpl : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) : v.1 (M.submoduleInProof_89 i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg hvImpl he
  have ht := oneBound_107 C hvImpl
  have hy := C.valuationLeOne_4 ht (M.isIntegralIsDominant i C y hg)
  have hByIdentity_70 : e ≤ δ := ((overInProof_24 Ω C).2.1 v b e hvImpl).trans (M.oneBound_50 i C y hg).2
  unfold ModelInProof.submoduleInProof_89
  rw [valueEqAeval_4 i M.R, valueEqAeval_4 i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ hvImpl hByIdentity_70 (algebraMapEqZero_19 M i hb)
      (derivativeNeZero_4 M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hValueNonneg_26 : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, hvalImpl⟩ := aevalEqExp C hvImpl hValueNonneg_26
  have hdegImpl : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul hByIdentity_70 (hm.trans (natDegree_map_le.trans hdegImpl))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (smulDefMapMulLe v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, hvalImpl, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem ModelInProof.algebraicNumbersNeSubmodule (overInProof_24 : AlgebraicNumbersPlaceCondition_2) (hderivLift : AlgebraicNumbersPlaceCondition) (hPK : AlgebraicNumbersPlaceCondition_3)
    (hU : NumberFieldFinitePlaceCondition_2) (hg : M.FilterCondition i C y) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (hvImpl : C.Over v b e)
    (he : 2 ≤ e) :
    ∃ W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.submoduleInProof_89 i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg hvImpl he
  have hByIdentity_70 : e ≤ δ := ((overInProof_24 Ω C).2.1 v b e hvImpl).trans (M.oneBound_50 i C y hg).2
  let W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :=
    { carrier := {c | v.1 (C.d (M.submoduleInProof_89 i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.submoduleInProof_89 i C y (c + c'))) < _
        rw [latticePowAdd, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := submoduleIdentity_148 M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.submoduleInProof_89 i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.submoduleInProof_89 i C y (a • c))) < _
        rw [submoduleIdentity_148, Derivation.map_smul]
        exact (smulDefMapMulLe v a _).trans_lt hc }
  have hk₀ : v.1 (M.submoduleInProof_89 i C y c₀) = exp (-1 : ℤ) := by
    unfold ModelInProof.submoduleInProof_89
    rw [valueEqAeval_4 i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ hvImpl hByIdentity_70 (algebraMapEqZero_19 M i hb)
      (derivativeNeZero_4 M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have hByIdentity_266 : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.submoduleInProof_89 i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.expIdentity_48 hderivLift hvImpl hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => hByIdentity_266 (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.expBound_28 hderivLift hvImpl
      (submoduleLeOne_4 M i C y overInProof_24 hPK hU hg hvImpl he c))
    (not_lt.mp fun h => hc h)

end ExplicitBounds.PlaneModelReduction

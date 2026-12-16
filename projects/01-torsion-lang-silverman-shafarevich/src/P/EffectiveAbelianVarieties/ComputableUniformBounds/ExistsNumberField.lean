import P.EffectiveAbelianVarieties.ComputableUniformBounds.EvalEqZero
import P.EffectiveAbelianVarieties.ComputableUniformBounds.Dense2
import P.EffectiveAbelianVarieties.TraceHeightBounds.EncardLeCard
import P.EffectiveAbelianVarieties.ComputableUniformBounds.IntermediateFieldDiagonal
import P.EffectiveAbelianVarieties.ComputableUniformBounds.LeftNeZeroOfMulRightNeZeroOfMul
import P.EffectiveAbelianVarieties.ComputableUniformBounds.KeyEval

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K MvPolynomial Filter Topology Height Module

private theorem existsIsAlgebraicEval {ι : Type} {d : ℕ} {ρ : (Fin d → Option (Option (Fin 1))) → ℂ}
    (alg : ∀ m, IsAlgebraic ℚ (ρ m)) (b : ι) (f : Option (Fin 1) → ι)
    (ne : (∑ m, C (ρ m) * ∏ j, X ((m j).elim b f) : MvPolynomial ι ℂ) ≠ 0) : ∃ S : Set ℂ, S.Finite ∧ ∀ v : ι → ℂ,
      v (f none) ≠ 0 → v (f (some 0)) / v (f none) ∉ S → IsAlgebraic ℚ (v (f (some 0)) / v (f none)) →
        eval v (∑ m, C (ρ m) * ∏ j, X ((m j).elim b f)) = 0 → IsAlgebraic ℚ (v b / v (f none)) := by
  let A := algebraicClosure ℚ ℂ
  let p : Polynomial (Polynomial A) := ∑ m, .C (.C ⟨ρ m, mem_algebraicClosure_iff.2 (alg m)⟩) *
    ∏ j, (m j).elim .X (·.elim 1 fun _ => .C .X)
  have val : ∀ v : ι → ℂ, v (f none) ≠ 0 → eval v (∑ m, C (ρ m) * ∏ j, X ((m j).elim b f)) = v (f none) ^ d *
      p.eval₂ (Polynomial.eval₂RingHom (algebraMap A ℂ) (v (f (some 0)) / v (f none))) (v b / v (f none)) := by
    intro v v₀
    rw [← Polynomial.coe_eval₂RingHom, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, map_prod, map_prod, mul_left_comm, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine congrArg₂ _ (by simp) (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | i <;> simp [mul_div_cancel₀ _ v₀, Fin.fin_one_eq_zero]
  have p₀ : p ≠ 0 := fun z => mul_ne_zero ne (X_ne_zero (f none)) (MvPolynomial.funext fun v => by
    rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
    exact fun v₀ => by rw [val v v₀, z, Polynomial.eval₂_zero, mul_zero])
  refine ⟨_, (Polynomial.finite_setOfPred_isRoot (Polynomial.leadingCoeff_ne_zero.2 p₀)).image (↑),
    fun v v₀ out a zero => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : A, algebraMap A ℂ u = v (f (some 0)) / v (f none) :=
    ⟨⟨_, mem_algebraicClosure_iff.2 a⟩, rfl⟩
  refine IsAlgebraic.restrictScalars (S := A) ℚ ⟨p.map (Polynomial.evalRingHom u), fun z => out ⟨u, ?_, hu⟩, ?_⟩
  · simpa using congrArg (·.coeff p.natDegree) z
  · rw [val v v₀, ← hu] at zero
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← (mul_eq_zero.1 zero).resolve_left (pow_ne_zero _ v₀)]
    congr 1
    ext <;> simp

private theorem expLtMatrix {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : subringMvPolynomial Ω) {s t : toLexInProof (Fin g) N}
    (free : ∀ c d : ℂ, (∀ a, c * valuationIdentity_4 N Ω a s = d * valuationIdentity_4 N Ω a t) → c = 0 ∧ d = 0) :
    ∃ r, {u | ∃ a, valuationIdentity_4 N Ω a s ≠ 0 ∧ valuationIdentity_4 N Ω a t / valuationIdentity_4 N Ω a s = u} ∈ 𝓝 r := by
  obtain ⟨φ, d, e⟩ := differentiableNeValuationIdentity (N := N) h
  obtain ⟨P, hP⟩ := h.algebraMapEqAeval
  have analyticAtGtPolynomial (b) := analyticOnNhdInProof isOpen_univ (d b).differentiableOn
  obtain ⟨w, hw⟩ : ∃ w, φ s w ≠ 0 := by
    by_contra! z
    exact one_ne_zero (free 1 0 fun a => by obtain ⟨c, -, k⟩ := e a; simp [k, z]).1
  have isOpenMemTarget := (d s).continuous.continuousAt.eventually_ne hw
  rcases ((analyticAtGtPolynomial t w trivial).fun_div (analyticAtGtPolynomial s w trivial) hw).eventually_constant_or_nhds_le_map_nhds with k | k
  · have := (analyticAtGtPolynomial t).eq_of_eventuallyEq ((analyticOnNhd_const (v := φ t w / φ s w)).mul (analyticAtGtPolynomial s))
      ((isOpenMemTarget.and k).mono fun z q => (div_eq_iff q.1).1 q.2)
    refine absurd (free (φ t w / φ s w) 1 fun a => ?_).2 one_ne_zero
    obtain ⟨c, -, q⟩ := e a
    simp only [q, Pi.smul_apply, smul_eq_mul, congrFun this (mapsToIdentity Ω a)]
    ring
  · refine ⟨_, k (isOpenMemTarget.mono fun z q => ⟨P.symm z, ?_⟩)⟩
    obtain ⟨c, c₀, r⟩ := e (P.symm z)
    rw [← hP, P.apply_symm_apply] at r
    simp [r, c₀, q, mul_div_mul_left]

theorem existsNumberField_9 {N : ℕ} (N₀ : N ≠ 0) (hN : 8 ∣ N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L), Nonempty (MatrixValuationIdentityDenseLogData 1 N L) := by
  classical
  have even : 2 ∣ N := dvd_trans ⟨4, rfl⟩ hN
  have M₀ := mul_ne_zero N₀ (denseInProof_4 1 N).factorial_ne_zero
  obtain ⟨L, _, _, ⟨z⟩⟩ := (keyFiniteEmpty_2 1 _ M₀ (even.mul_right _)).1
  obtain ⟨f, d, ρ, -, free, -, rel⟩ := leAddLeftFree leftNeZeroOfMulRightNeZeroOfMul rootInfinitePlace keyEval 1 N _ L z
    (even_iff_two_dvd.2 even) (twoDvdRightNeZeroOfMul N₀ (even_iff_two_dvd.2 even)) M₀ dvd_rfl
  obtain ⟨y, hy, -⟩ := rootInfinitePlace 1 N _ L z M₀ (dvd_mul_right _ _) 0
  rw [show nNeValuation _ 0 = 0 by ext <;> simp [nNeValuation, weierstrassPIdentity]] at hy
  choose S fin alg using fun b : {b // b ∉ Set.range f} => existsIsAlgebraicEval (ρ := fun m => z.i (ρ b m))
    (fun m => (Algebra.IsAlgebraic.isAlgebraic (ρ b m)).algHom z.i.toRatAlgHom) b.1 f fun e => by
      obtain ⟨a, ha⟩ := (rel b b.2).2
      exact ha (by rw [e, map_zero, map_zero])
  obtain ⟨r, hr⟩ := expLtMatrix z.pNeEval (s := f none) (t := f (some 0)) fun c d k => by
    have := free (C c * X none - C d * X (some 0)) 1 ((isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _))
      fun a => by simp [k a]
    exact ⟨by simpa using congrArg (eval (Pi.single none 1)) this,
      by simpa using congrArg (eval (Pi.single (some 0) 1)) this⟩
  obtain ⟨u, hu, isOpenMemTarget⟩ := denseIsAlgebraic.inter_nhds_nonempty (eventually_mem_nhds_iff.2 hr)
  obtain ⟨F, _, _, i, -, -, v, -, -, hvImpl⟩ := finiteDimensionalMembership z.i z.i (x := fun _ : Unit => u) fun _ => hu
  have inj : Function.Injective fun m : ℕ => v () + (m : F)⁻¹ := fun m n e =>
    Nat.cast_injective (inv_injective (add_left_cancel e))
  have lim : Tendsto (fun m : ℕ => i (v () + (m : F)⁻¹)) cofinite (𝓝 u) := by
    simpa [hvImpl, Nat.cofinite_eq_atTop] using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_add u
  obtain ⟨m, ⟨a, a₀, ha⟩, out, high⟩ := ((lim.eventually isOpenMemTarget).and (((i.injective.comp inj).tendsto_cofinite.eventually
    (Set.finite_iUnion fin).compl_mem_cofinite).and (inj.tendsto_cofinite.eventually (Northcott.finite_le
      (h := logHeight₁) ((logHeight y / finrank ℚ L + 5) * finrank ℚ F)).compl_mem_cofinite))).exists
  have out' : valuationIdentity_4 N z.Ω a (f (some 0)) / valuationIdentity_4 N z.Ω a (f none) ∉ ⋃ b, S b := by rwa [ha]
  generalize v () + (m : F)⁻¹ = q at ha high
  have ratio : IsAlgebraic ℚ (valuationIdentity_4 N z.Ω a (f (some 0)) / valuationIdentity_4 N z.Ω a (f none)) :=
    ha ▸ (Algebra.IsAlgebraic.isAlgebraic q).algHom i.toRatAlgHom
  obtain ⟨K, _, _, j, e, e', x, he, heImpl, hx⟩ := finiteDimensionalMembership z.i i
    (x := fun b => valuationIdentity_4 N z.Ω a b / valuationIdentity_4 N z.Ω a (f none)) fun b => by
      by_cases k : b ∈ Set.range f
      · obtain ⟨_ | k, rfl⟩ := k
        · exact div_self a₀ ▸ isAlgebraic_one
        · exact Subsingleton.elim 0 k ▸ ratio
      · exact alg ⟨b, k⟩ _ a₀ (fun o => out' (Set.mem_iUnion.2 ⟨_, o⟩)) ratio ((rel b k).1 a)
  have submatrixInProof : IdealSpanCondition j x (valuationIdentity_4 N z.Ω a) := ⟨_, a₀, funext fun b => by simp [hx, mul_div_cancel₀ _ a₀]⟩
  have ry : IdealSpanCondition j (fun b => e (y b)) (valuationIdentity_4 N z.Ω 0) := hy.imp fun κ k => ⟨k.1, by simp [k.2, funext_iff, he]⟩
  obtain ⟨K', _, _, j', k⟩ := existsNumberFieldValuationIdentity z.pNeEval N₀ (dvd_trans ⟨2, rfl⟩ hN) submatrixInProof ry
  choose w hw using k
  refine ⟨K', _, ‹_›, ⟨z.Ω, a, j', w, z.pNeEval, hw, fun Q n => evalEqZero_93 z.pNeEval N₀ fun rat => high ?_⟩⟩
  have le := logHeightBound_11 z.pNeEval N₀ hN rat submatrixInProof (y := fun b => e (y b)) (by
    rwa [show intermediateFieldInProof_3 N z.Ω = valuationIdentity_4 N z.Ω 0 from funext fun b => by simp [valuationIdentityEqIntermediate z.pNeEval, intermediateFieldInProof_3, algebraicIndependentEqZero, sym, ex]])
  have two : (fun k => e' (![q, 1] k)) = x ∘ ![f (some 0), f none] := funext fun k => j.injective (by
    fin_cases k <;> simp [heImpl, hx, ha, a₀])
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  change logHeight₁ q ≤ _
  rw [← div_le_iff₀ (Nat.cast_pos.2 finrank_pos), ← div_one q, logHeight₁_div_eq_logHeight, ← ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity e',
    ← ComputableAlgebraicNumbers.matrixInProof_38.logHeightIdentity e, div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  exact (two ▸ logHeight_comp_le _ x).trans (le.trans_eq (by norm_num))

end ExplicitAbelianVarieties

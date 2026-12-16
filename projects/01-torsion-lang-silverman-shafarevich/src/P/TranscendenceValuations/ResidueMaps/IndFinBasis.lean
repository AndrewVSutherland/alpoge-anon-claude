import P.TranscendenceValuations.PrimeReductionFilters.Module
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter IntermediateField Module
noncomputable section
variable {k K K' ι σ : Type} [Field k] [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}

theorem linearIndependentMemSubmodule [Algebra K K'] [subringMvPolynomial_3 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (ValuationSubringOverCondition W) (submoduleInProof_2 W' ∘ b)) {a : K'} (h : a ∈ W') :
    (∀ i, b.repr a i ∈ W) ∧ submoduleInProof_2 W' a = ∑ i, submoduleInProof_2 W (b.repr a i) • submoduleInProof_2 W' (b i) := by
  have c := coordImpl b li Finset.univ (b.repr a) (by rwa [b.sum_repr])
  exact ⟨fun i => c i (Finset.mem_univ i), by rw [← submoduleIdentity_51 b li _ _ c, b.sum_repr]⟩
theorem algebraicIndependentEqZero [Algebra K K'] [subringMvPolynomial_3 W W'] [Fintype ι] (b : Basis ι K K') (li : LinearIndependent (ValuationSubringOverCondition W) (submoduleInProof_2 W' ∘ b)) :
    finrank (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') = finrank K K' ∧ ∀ a ∈ W', Algebra.trace K K' a ∈ W ∧
      Algebra.trace (ValuationSubringOverCondition W) _ (submoduleInProof_2 W' a) = submoduleInProof_2 W (Algebra.trace K K' a) := by
  classical
  let b' : Basis ι (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') := Basis.mk li fun x _ => by
    obtain ⟨a, h, rfl⟩ := surjectiveSubmodule x
    rw [(linearIndependentMemSubmodule b li h).2]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have e : ∀ i, b' i = submoduleInProof_2 W' (b i) := fun i => Basis.mk_apply _ _ i
  have r : ∀ a ∈ W', ∀ i, b'.repr (submoduleInProof_2 W' a) i = submoduleInProof_2 W (b.repr a i) := fun a h i => by
    rw [(linearIndependentMemSubmodule b li h).2]
    simp only [← e]
    rw [b'.repr_sum_self]
  refine ⟨by rw [finrank_eq_card_basis b, finrank_eq_card_basis b'], fun a h => ?_⟩
  have m := fun i => mul_mem h (neZeroSubmoduleMem b li i)
  simp only [Algebra.trace_eq_matrix_trace b, Algebra.trace_eq_matrix_trace b', Matrix.trace, Matrix.diag_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  refine ⟨sum_mem fun i _ => (linearIndependentMemSubmodule b li (m i)).1 i, ?_⟩
  rw [submoduleIdentity_18 _ _ fun i _ => (linearIndependentMemSubmodule b li (m i)).1 i]
  exact Finset.sum_congr rfl fun i _ => by rw [e, ← submoduleIdentity_6 h (neZeroSubmoduleMem b li i), r _ (m i)]

theorem fieldIdentity [Algebra k K] [Fintype σ] [DecidableEq σ] (z : σ → K) (D : σ → Derivation k K K)
    (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (V : ValuationSubring k) [subringMvPolynomial_3 V W] (U : ValuationSubring (adjoin k (Set.range z)))
    [subringMvPolynomial_3 U W] {n : ℕ} (b : Basis (Fin n) (adjoin k (Set.range z)) K) (li : LinearIndependent (ValuationSubringOverCondition U) (submoduleInProof_2 W ∘ b))
    (algebraicIndependentElim : AlgebraicIndependent (ValuationSubringOverCondition V) (submoduleInProof_2 W ∘ z)) (hD : ∀ i j, D i (b j) ∈ W) (hn : submoduleInProof_2 W (n.factorial : ℕ) ≠ 0) :
    ∃ D', frameInProof (k := ValuationSubringOverCondition V) (submoduleInProof_2 W ∘ z) D' ∧ ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (submoduleInProof_2 W a) = submoduleInProof_2 W (D i a) := by
  have lb : ∀ i (x y : K), D i (x * y) = x * D i y + y * D i x := fun i x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let S : Subsemiring K :=
    { carrier := {a | a ∈ W ∧ (∀ i, D i a ∈ W) ∧ submoduleInProof_2 W a ∈ adjoin (ValuationSubringOverCondition V) (Set.range (submoduleInProof_2 W ∘ z))}
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun i => by rw [lb]; exact add_mem (mul_mem x.1 (y.2.1 i)) (mul_mem y.1 (x.2.1 i)),
        by rw [submoduleIdentity_6 x.1 y.1]; exact mul_mem x.2.2 y.2.2⟩
      one_mem' := ⟨one_mem W, fun i => by rw [Derivation.map_one_eq_zero]; exact zero_mem W, by rw [submoduleEqW]; exact one_mem _⟩
      add_mem' := fun x y => ⟨add_mem x.1 y.1, fun i => by rw [map_add]; exact add_mem (x.2.1 i) (y.2.1 i),
        by rw [submoduleIdentity_15 x.1 y.1]; exact add_mem x.2.2 y.2.2⟩
      zero_mem' := ⟨zero_mem W, fun i => by rw [map_zero]; exact zero_mem W, by rw [submoduleEqZero]; exact zero_mem _⟩ }
  have realInProof_5 : ∀ j, z j ∈ W := fun j => aMemW_2 (algebraicIndependentElim.linearIndependent.ne_zero j)
  have mulKroneckerMul : ∀ j, z j ∈ S := fun j => ⟨realInProof_5 j, fun i => by rw [du]; split_ifs; exacts [one_mem W, zero_mem W], subset_adjoin _ _ ⟨j, rfl⟩⟩
  have cS : ∀ q ∈ V, algebraMap k K q ∈ S := fun q h => ⟨isAlgebraicIffAlgebraicClosure.2 h, fun i => by rw [Derivation.map_algebraMap]; exact zero_mem W,
    by rw [← algebraMapEqSubmodule (W := V)]; exact IntermediateField.algebraMap_mem _ _⟩
  have algebraMapIdeal : ∀ u ∈ S, submoduleInProof_2 W u ≠ 0 → u⁻¹ ∈ S := fun u h r => ⟨wMembership_5 r, fun i => by
    rw [Derivation.leibniz_inv, smul_eq_mul]; exact mul_mem (neg_mem (pow_mem (wMembership_5 r) 2)) (h.2.1 i), by rw [submoduleIdentity_24 r]; exact inv_mem h.2.2⟩
  have lm : LinearIndependent (ValuationSubringOverCondition V) (submoduleInProof_2 W ∘ fun m : σ →₀ ℕ => ∏ j, z j ^ m j) := by
    have := (MvPolynomial.basisMonomials σ (ValuationSubringOverCondition V)).linearIndependent.map' (MvPolynomial.aeval (submoduleInProof_2 W ∘ z)).toLinearMap
      (LinearMap.ker_eq_bot.2 algebraicIndependentElim)
    convert this using 1
    funext m
    rw [Function.comp_apply, submoduleIdentity_14 _ _ fun j _ => pow_mem (realInProof_5 j) _]
    simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, submoduleIdentity_13 (realInProof_5 _)]
  have evalIdentity_4 : ∀ P : MvPolynomial σ k, ∃ q : k, ∃ u ∈ S, submoduleInProof_2 W u ≠ 0 ∧ MvPolynomial.aeval z P = algebraMap k K q * u := fun P => by
    obtain ⟨q, c, h, e, u⟩ := monicEqAlgebraMap _ lm P.support fun m => P.coeff m
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp only [Algebra.smul_def] at e u
    rcases u with rfl | u
    · exact ⟨0, 1, one_mem S, by rw [submoduleEqW]; exact one_ne_zero, by rw [e, map_zero, zero_mul, zero_mul]⟩
    · exact ⟨q, _, sum_mem fun m x => mul_mem (cS _ (h m x).1) (prod_mem fun j _ => pow_mem (mulKroneckerMul j) _), u, e⟩
  have fr : ∀ c : adjoin k (Set.range z), ∃ q : k, ∃ u ∈ S, submoduleInProof_2 W u ≠ 0 ∧ algebraMap _ K c = algebraMap k K q * u := fun c => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_range_iff k z c.1).1 c.2
    obtain ⟨q, u, h, r, x⟩ := evalIdentity_4 P
    obtain ⟨q', u', h', r', x'⟩ := evalIdentity_4 Q
    refine ⟨q / q', u * u'⁻¹, mul_mem h (algebraMapIdeal _ h' r'), ?_, e.trans ?_⟩
    · rw [submoduleIdentity_6 h.1 (wMembership_5 r'), submoduleIdentity_24 r']; exact mul_ne_zero r (inv_ne_zero r')
    · rw [x, x', map_div₀, mul_div_mul_comm, div_eq_mul_inv u]
  have dualInProof_2 : ∀ c ∈ U, algebraMap _ K c ∈ S := fun c h => by
    obtain ⟨q, u, m, r, e⟩ := fr c
    have := mul_mem ((isAlgebraicIffAlgebraicClosure (W' := W)).2 h) (wMembership_5 r)
    rw [e, mul_inv_cancel_right₀ (aNeZero_2 r)] at this
    rw [e]
    exact mul_mem (cS q (isAlgebraicIffAlgebraicClosure.1 this)) m
  have mvPolynomialIff : ∀ i, ∀ a ∈ W, D i a ∈ W := fun i a h => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun j _ => ?_
    have := dualInProof_2 _ ((linearIndependentMemSubmodule b li h).1 j)
    rw [Algebra.smul_def, lb]
    exact add_mem (mul_mem this.1 (hD i j)) (mul_mem (neZeroSubmoduleMem b li j) (this.2.1 i))
  have lc : ∀ i (q : k) (x : K), D i (algebraMap k K q * x) = algebraMap k K q * D i x := fun i q x => by
    rw [lb, Derivation.map_algebraMap, mul_zero, add_zero]
  have smImpl : ∀ i, ∀ a ∈ W, submoduleInProof_2 W a = 0 → submoduleInProof_2 W (D i a) = 0 := fun i a h r => by
    obtain ⟨c, c', -, e, u⟩ := monicEqAlgebraMap b li Finset.univ (b.repr a)
    rw [b.sum_repr] at e
    rcases u with rfl | u
    · rw [e, map_zero, zero_mul, map_zero, submoduleEqZero]
    obtain ⟨q, u', m, r', e'⟩ := fr c
    rw [e', mul_assoc] at e
    rw [submoduleIffValuation_2 h, e, map_mul, map_mul, valuationEqOne_47 u, valuationEqOne_47 r', mul_one, mul_one] at r
    rw [submoduleIffValuation_2 (mvPolynomialIff i a h), e, lc, map_mul]
    exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (mvPolynomialIff i _ (mul_mem m.1 (aMemW_2 u))))).trans_lt r
  have ex : ∀ i, ∃ D' : Derivation (ValuationSubringOverCondition V) (ValuationSubringOverCondition W) (ValuationSubringOverCondition W), ∀ a ∈ W, D' (submoduleInProof_2 W a) = submoduleInProof_2 W (D i a) := fun i => by
    obtain ⟨T, t⟩ := algebraMapIdentity_4 (W := W) (W' := W) (D i).toLinearMap.toAddMonoidHom (mvPolynomialIff i) (smImpl i)
    replace t : ∀ a ∈ W, T (submoduleInProof_2 W a) = submoduleInProof_2 W (D i a) := t
    have t1 : ∀ (c : ValuationSubringOverCondition V) x, T (c • x) = c • T x := fun c x => by
      obtain ⟨c, hc, rfl⟩ := surjectiveSubmodule c
      obtain ⟨x, hx, rfl⟩ := surjectiveSubmodule x
      rw [← submoduleIdentity_44 hc hx, t _ (smul_mem' hc hx), t _ hx, ← submoduleIdentity_44 hc (mvPolynomialIff i x hx), Derivation.map_smul]
    have t2 : ∀ x y, T (x * y) = x • T y + y • T x := fun x y => by
      obtain ⟨x, hx, rfl⟩ := surjectiveSubmodule x
      obtain ⟨y, hy, rfl⟩ := surjectiveSubmodule y
      rw [← submoduleIdentity_6 hx hy, t _ (mul_mem hx hy), t _ hx, t _ hy, lb, submoduleIdentity_15 (mul_mem hx (mvPolynomialIff i y hy)) (mul_mem hy (mvPolynomialIff i x hx)),
        submoduleIdentity_6 hx (mvPolynomialIff i y hy), submoduleIdentity_6 hy (mvPolynomialIff i x hx), smul_eq_mul, smul_eq_mul]
    exact ⟨Derivation.mk' ⟨⟨T, map_add T⟩, t1⟩ t2, t⟩
  choose D' d using ex
  have sp : Submodule.span (adjoin (ValuationSubringOverCondition V) (Set.range (submoduleInProof_2 W ∘ z))) (Set.range (submoduleInProof_2 W ∘ b)) = ⊤ := top_unique fun x _ => by
    obtain ⟨a, h, rfl⟩ := surjectiveSubmodule x
    rw [(linearIndependentMemSubmodule b li h).2]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def, algebraMapEqSubmodule]
    exact Submodule.smul_mem _ (⟨_, (dualInProof_2 _ ((linearIndependentMemSubmodule b li h).1 j)).2.2⟩ : adjoin (ValuationSubringOverCondition V) (Set.range (submoduleInProof_2 W ∘ z)))
      (Submodule.subset_span ⟨j, rfl⟩)
  have fd : FiniteDimensional (adjoin (ValuationSubringOverCondition V) (Set.range (submoduleInProof_2 W ∘ z))) (ValuationSubringOverCondition W) :=
    ⟨Submodule.fg_def.2 ⟨_, Set.finite_range _, sp⟩⟩
  refine ⟨D', ⟨fun i j => ?_, algebraicIndependentElim, fd, by_contra fun x => hn ?_⟩, fun i a h => ⟨mvPolynomialIff i a h, d i a h⟩⟩
  · rw [Function.comp_apply, d i _ (realInProof_5 j), du]
    split_ifs
    exacts [submoduleEqW, submoduleEqZero]
  · have e := Algebra.trace_algebraMap (S := ValuationSubringOverCondition W) (1 : adjoin (ValuationSubringOverCondition V) (Set.range (submoduleInProof_2 W ∘ z)))
    rw [Algebra.trace_eq_zero_of_not_isSeparable x, LinearMap.zero_apply, nsmul_one] at e
    have e' := congrArg (algebraMap _ (ValuationSubringOverCondition W)) e
    rw [map_zero, map_natCast] at e'
    obtain ⟨j, y⟩ := Nat.dvd_factorial finrank_pos ((finrank_le_of_span_eq_top sp).trans_eq (Fintype.card_fin n))
    rw [submoduleEqN_2, y, Nat.cast_mul, ← e', zero_mul]

theorem adjoinRange_9 [Algebra 𝕜 K] [subringPadicAlgCl 𝕜 K] [Finite σ] (z : σ → K) : subringPadicAlgCl 𝕜 (adjoin 𝕜 (Set.range z)) where
  toCharZero := charZero_of_injective_algebraMap (algebraMap 𝕜 _).injective
  reg a x := by
    obtain ⟨q, e⟩ := mem_bot.1 (subringPadicAlgCl.reg _ (x.algHom (adjoin 𝕜 (Set.range z)).val))
    exact mem_bot.2 ⟨q, Subtype.ext e⟩
  fg := by
    suffices h : adjoin 𝕜 (Set.range fun j => (⟨z j, subset_adjoin _ _ ⟨j, rfl⟩⟩ : adjoin 𝕜 (Set.range z))) = ⊤ from
      h ▸ fg_adjoin_of_finite (Set.finite_range _)
    refine top_unique ?_
    rintro ⟨a, h⟩ -
    induction h using adjoin_induction with
    | mem x m => obtain ⟨j, rfl⟩ := m; exact subset_adjoin _ _ ⟨j, rfl⟩
    | algebraMap q => exact IntermediateField.algebraMap_mem _ q
    | add x y _ _ hx hy => exact add_mem hx hy
    | inv x _ hx => exact inv_mem hx
    | mul x y _ _ hx hy => exact mul_mem hx hy

end
end UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory
namespace UniformBoundedness.RelativeReductionModP
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open FgDefMulInvCancelRightTheory Filter IntermediateField
theorem indFinBasis : ProConditionFiniteDimensional 𝕜 := fun W r K K' _ _ _ _ _ _ _ _ => by
  refine ⟨fun _ => (r.ind K K' _ _ (Module.finBasis K K').linearIndependent).mono fun p h _ => algebraicIndependentEqZero _ h, fun σ _ _ z D f => ?_⟩
  haveI := adjoinRange_9 (𝕜 := 𝕜) z
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap 𝕜 K).injective
  haveI := f.fin
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K
  filter_upwards [r.ind _ K _ _ b.linearIndependent, r.valuationBound_15 K σ z f.ind, r.map _ K (IsScalarTower.toAlgHom 𝕜 (adjoin 𝕜 (Set.range z)) K),
    eventually_all.2 fun i => eventually_all.2 fun j => r.mem K (D i (b j)),
    oneIdentity_36 (K := K) r (Nat.cast_ne_zero.2 (Module.finrank (adjoin 𝕜 (Set.range z)) K).factorial_ne_zero)] with p h1 h2 h3 h4 h5 _
  obtain ⟨β, e⟩ := existsMatrix_5 (algebraMap (adjoin 𝕜 (Set.range z)) K) h3
  letI : subringMvPolynomial_3 (W _ p) (W K p) := ⟨β, e⟩
  exact fieldIdentity z D f.dual _ _ b h1 h2 h4 h5
end UniformBoundedness.RelativeReductionModP

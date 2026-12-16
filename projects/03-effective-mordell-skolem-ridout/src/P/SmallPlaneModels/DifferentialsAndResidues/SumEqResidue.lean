module
public import P.SmallPlaneModels.DifferentialsAndResidues.AdjoinSimpleFinsumCongr
public import P.SmallPlaneModels.DifferentialsAndResidues.PowEqValuationIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField Polynomial
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

private theorem valuationSubringSubsetSupport {x : F} (hx : CoeffSubfieldCondition k x) (h : F) :
    {P : valuationSubringInProof k F | existsPresheafStalk k x P h ≠ 0} ⊆
      Function.support (natDegreeBound k h) ∪ Function.support (supportValuationSubring k x) := by
  intro P hP
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hnot
  apply hP
  apply valueEqZero_67 hx
  rw [map_mul]
  refine mul_le_one' ?_ ?_
  · rw [← valuationSubringInProof.vAddIffValuation, ← valuationIdentityIdentity_3, hnot.1]
  · rw [← valuationSubringInProof.vAddIffValuation]
    have e := supportValuationSubringEq hx P
    rw [hnot.2] at e
    exact le_of_eq e

theorem valuationSubringDistinct_3 {x : F} (hx : CoeffSubfieldCondition k x) (h : F) :
    {P : valuationSubringInProof k F | existsPresheafStalk k x P h ≠ 0}.Finite :=
  (Set.Finite.union (natDegreeBound k h).hasFiniteSupport (supportValuationSubring k x).hasFiniteSupport).subset
    (valuationSubringSubsetSupport hx h)

private theorem valuationSubringIdentity_30 {x : F} (hx : CoeffSubfieldCondition k x) (g h : F) :
    ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (g + h) =
      ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P g + ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P h := by
  simp_rw [huHcardIdentity hx]
  exact finsum_add_distrib (valuationSubringDistinct_3 hx g) (valuationSubringDistinct_3 hx h)

private theorem valuationSubringIdentity_25 {x : F} (hx : CoeffSubfieldCondition k x) (a : k) (h : F) :
    ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (algebraMap k F a * h) =
      a * ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P h := by
  simp_rw [algebraMapEqMul hx]
  exact (mul_finsum _ _).symm

private theorem valuationSubringEqZero_7 {t : F} (ht : CoeffSubfieldCondition k t) (n : ℤ) :
    ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k t P (t ^ n) = 0 := by
  have ht0Impl : t ≠ 0 := fun e => ht.1 (e ▸ isAlgebraic_zero)
  by_cases hn : n = -1
  · subst hn
    have e : ∀ P : valuationSubringInProof k F, existsPresheafStalk k t P (t ^ (-1 : ℤ)) = ((natDegreeBound k t P : ℤ) : k) := by
      intro P
      rw [valuationIdentityIdentity_3, ← valuationIdentityIdentity_12 ht P ht0Impl, oneIdentity_3 ht, zpow_neg_one, one_div]
    simp_rw [e]
    rw [finsum_eq_sum_of_support_subset _ (s := (natDegreeBound k t).support), ← Int.cast_sum]
    · have := pderivLeTotalDegree (k := k) t
      rw [Finsupp.degree_apply] at this
      rw [this, Int.cast_zero]
    · intro P hP
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hP (by simp [h0])
  refine finsum_eq_zero_of_forall_eq_zero fun P => ?_
  rcases lt_or_ge (P.valuationIdentity t) 0 with hlt | hgeImpl
  · rw [powEqValuationIdentity ht n P hlt]
    simp [hn]
  by_cases hreg : 0 ≤ n * P.valuationIdentity t
  · apply valueEqZero_67 ht
    rw [map_mul]
    refine mul_le_one' ?_ (oneBound_10 P ((valuationSubringInProof.vAddIffValuation P t).1 hgeImpl))
    rw [← valuationSubringInProof.vAddIffValuation, valuationSubringInProof.valuationIdentityIdentity]
    exact hreg
  have hpos : 0 < P.valuationIdentity t := by
    rcases hgeImpl.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hreg
      exact absurd le_rfl hreg
  have hneg : n < 0 := by
    by_contra hn'
    exact hreg (mul_nonneg (not_lt.1 hn') hgeImpl)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
  have hm : m ≠ 1 := by omega
  have e : t ^ (-(m : ℤ)) = ((t - algebraMap k F 0) ^ m)⁻¹ := by
    rw [map_zero, sub_zero, zpow_neg, zpow_natCast]
  rw [e, algebraMapEqValuationIdentity ht 0 m P (by rwa [map_zero, sub_zero])]
  simp [hm]

private theorem valuationSubringEqZero_8 {x : F} (hx : CoeffSubfieldCondition k x) (c : k) (n : ℤ) :
    ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P ((x - algebraMap k F c) ^ n) = 0 := by
  set t := x - algebraMap k F c with adicAbvAddLeMax_2
  have hdt : derivationRatFunc k x t = 1 := by
    rw [adicAbvAddLeMax_2, map_sub, oneIdentity_3 hx, Derivation.map_algebraMap, sub_zero]
  have ht : CoeffSubfieldCondition k t := (iffMulIdentityOneIdentity hx).2 (by rw [hdt]; exact one_ne_zero)
  have hdx : derivationRatFunc k t x = 1 := by
    have : x = t + algebraMap k F c := by rw [adicAbvAddLeMax_2, sub_add_cancel]
    rw [this, map_add, oneIdentity_3 ht, Derivation.map_algebraMap, add_zero]
  have e : ∀ P : valuationSubringInProof k F, existsPresheafStalk k x P (t ^ n) = existsPresheafStalk k t P (t ^ n) := fun P => by
    rw [mulIdentity_141 ht hx P, hdx, mul_one]
  simp_rw [e]
  exact valuationSubringEqZero_7 ht n

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem algebraMapNeZero_13 {x : F} (hx : CoeffSubfieldCondition k x) (c : k) :
    x - algebraMap k F c ≠ 0 :=
  sub_ne_zero.2 fun e => hx.1 (by rw [e]; exact isAlgebraic_algebraMap c)

private theorem valuationSubringEqZero_6 {x : F} (hx : CoeffSubfieldCondition k x) (B : k[X]) :
    ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (aeval x B) = 0 := by
  induction B using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, valuationSubringIdentity_30 hx, hp, hq, add_zero]
  | monomial j a =>
    have e : aeval x (monomial j a) = algebraMap k F a * (x - algebraMap k F 0) ^ (j : ℤ) := by
      rw [aeval_monomial, map_zero, sub_zero, zpow_natCast]
    rw [e, valuationSubringIdentity_25 hx, valuationSubringEqZero_8 hx, mul_zero]

private theorem valuationSubringEqZero_4 {x : F} (hx : CoeffSubfieldCondition k x) (c : k) (m : ℕ) :
    ∀ B : k[X],
      ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (aeval x B / (x - algebraMap k F c) ^ m) = 0 := by
  induction m with
  | zero =>
    intro B
    rw [pow_zero, div_one]
    exact valuationSubringEqZero_6 hx B
  | succ m ih =>
    intro B
    have hB := modByMonic_add_div B (X - C c)
    rw [modByMonic_X_sub_C_eq_C_eval] at hB
    have hNeInProof := algebraMapNeZero_13 hx c
    have e : aeval x B / (x - algebraMap k F c) ^ (m + 1) =
        aeval x (B /ₘ (X - C c)) / (x - algebraMap k F c) ^ m +
          algebraMap k F (B.eval c) * (x - algebraMap k F c) ^ (-((m + 1 : ℕ) : ℤ)) := by
      conv_lhs => rw [← hB]
      rw [map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, valuationSubringIdentity_30 hx, ih, valuationSubringIdentity_25 hx, valuationSubringEqZero_8 hx,
      mul_zero, add_zero]

private theorem valuationSubringEqZero_10 {x : F} (hx : CoeffSubfieldCondition k x) (n : ℕ) :
    ∀ q : k[X], q.natDegree ≤ n → ∀ p : k[X],
      ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P (aeval x p / aeval x q) = 0 := by
  induction n with
  | zero =>
    intro q hq p
    rw [eq_C_of_natDegree_le_zero hq, aeval_C, div_eq_mul_inv, ← map_inv₀, mul_comm,
      valuationSubringIdentity_25 hx, valuationSubringEqZero_6 hx, mul_zero]
  | succ n ih =>
    intro q hq p
    by_cases hq0Impl : q.natDegree = 0
    · exact ih q (by omega) p
    have hConstantCoeffEqZero_2 : q ≠ 0 := by
      rintro rfl
      exact hq0Impl natDegree_zero
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q fun h => hq0Impl (natDegree_eq_of_degree_eq_some h)
    obtain ⟨R, hMulLeM, hPrimeNatAbs⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hConstantCoeffEqZero_2 c
    have hm : 0 < rootMultiplicity c q := (rootMultiplicity_pos hConstantCoeffEqZero_2).2 hc
    have hR0Impl : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hMulLeM
      exact hConstantCoeffEqZero_2 hMulLeM
    have hDegreeLeMul : R.natDegree ≤ n := by
      have hdegImpl := congrArg natDegree hMulLeM
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hR0Impl, natDegree_pow,
        natDegree_X_sub_C] at hdegImpl
      omega
    obtain ⟨A, B, hAB⟩ :=
      ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 hPrimeNatAbs).pow_left (m := rootMultiplicity c q)
    have hAB' := congrArg (aeval x) hAB
    rw [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at hAB'
    have hNeInProof := pow_ne_zero (rootMultiplicity c q) (algebraMapNeZero_13 hx c)
    have hAevalDistinct_5 : aeval x R ≠ 0 := fun e => hx.1 ⟨R, hR0Impl, e⟩
    have e : aeval x p / aeval x q = aeval x (p * A) / aeval x R +
        aeval x (p * B) / (x - algebraMap k F c) ^ rootMultiplicity c q := by
      conv_lhs => rw [hMulLeM]
      rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_mul,
        div_add_div _ _ hAevalDistinct_5 hNeInProof, div_eq_div_iff (mul_ne_zero hNeInProof hAevalDistinct_5) (mul_ne_zero hAevalDistinct_5 hNeInProof)]
      linear_combination
        (-(aeval x p * aeval x R * (x - algebraMap k F c) ^ rootMultiplicity c q)) * hAB'
    rw [e, valuationSubringIdentity_30 hx, ih R hDegreeLeMul, valuationSubringEqZero_4 hx, add_zero]

private theorem submoduleInProof_489 {x : F} (hx : CoeffSubfieldCondition k x) (g : k⟮x⟯) :
    let _ : submoduleInProof_4 k k⟮x⟯ := submoduleRestrictScalars (k := k) hx
    ∑ᶠ b : valuationSubringInProof k k⟮x⟯, existsPresheafStalk k (AdjoinSimple.gen k x) b g = 0 := by
  let _ : submoduleInProof_4 k k⟮x⟯ := submoduleRestrictScalars (k := k) hx
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := k) g.1).1 g.2
  have e : g = aeval (AdjoinSimple.gen k x) r / aeval (AdjoinSimple.gen k x) s := by
    apply Subtype.ext
    rw [hrs]
    simp
  rw [e]
  exact valuationSubringEqZero_10 (intermediateFieldAdjoinSimple hx) _ s le_rfl r

private theorem sumIdentity_240 {α β M : Type} [AddCommMonoid M] (f : α → M)
    (g : α → β) (hf : (Function.support f).Finite) :
    ∑ᶠ a, f a = ∑ᶠ (b : β), ∑ᶠ (a : α) (_ : g a = b), f a := by
  classical
  have hs : Function.support f ⊆ hf.toFinset := by simp
  have fib : ∀ b, ∑ᶠ (a : α) (_ : g a = b), f a = ∑ a ∈ hf.toFinset with g a = b, f a :=
    fun b => finsum_cond_eq_sum_of_cond_iff f fun {a} ha => by simp [ha]
  simp_rw [fib]
  rw [finsum_eq_sum_of_support_subset _ hs,
    finsum_eq_sum_of_support_subset _ (hf.toFinset.support_of_fiberwise_sum_subset_image f g),
    Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem g ha]

theorem sumEqResidue {x : F} (hx : CoeffSubfieldCondition k x) (h : F) :
    ∑ᶠ P : valuationSubringInProof k F, existsPresheafStalk k x P h = 0 := by
  let _ : submoduleInProof_4 k k⟮x⟯ := submoduleRestrictScalars (k := k) hx
  rw [sumIdentity_240 _ (intermediateFieldInProof_15 x).finrankBound (valuationSubringDistinct_3 hx h)]
  refine (finsum_congr fun b => letIInProof_5 hx h b).trans ?_
  exact submoduleInProof_489 hx _

end FunctionFieldDifferentials

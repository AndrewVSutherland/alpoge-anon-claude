import P.TranscendenceValuations.ReductionModPrimes.ValuationOver
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open IntermediateField Filter Submodule IsLocalRing
noncomputable section
namespace IntermediateFieldSubgroupEquiv
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}
def comapInProof_2 (W : ValuationSubring K) : W →+* ValuationSubringOverCondition W := residue W
theorem submoduleEqIsLocalRing (h : a ∈ W) : submoduleInProof_2 W a = comapInProof_2 W ⟨a, h⟩ := dif_pos h
theorem submoduleEqResidue (a : W) : submoduleInProof_2 W a = comapInProof_2 W a := dif_pos a.2
theorem submoduleEqZero_10 (h : a ∉ W) : submoduleInProof_2 W a = 0 := dif_neg h
theorem submoduleEqZero : submoduleInProof_2 W 0 = 0 := (submoduleEqResidue 0).trans (map_zero _)
theorem submoduleEqW : submoduleInProof_2 W 1 = 1 := (submoduleEqResidue 1).trans (map_one _)
theorem submoduleIdentity_15 (h : a ∈ W) (k : b ∈ W) : submoduleInProof_2 W (a + b) = submoduleInProof_2 W a + submoduleInProof_2 W b :=
  (submoduleEqResidue ((⟨a, h⟩ : W) + ⟨b, k⟩)).trans (by rw [map_add, submoduleEqIsLocalRing h, submoduleEqIsLocalRing k])
theorem submoduleIdentity_22 (h : a ∈ W) (k : b ∈ W) : submoduleInProof_2 W (a - b) = submoduleInProof_2 W a - submoduleInProof_2 W b :=
  (submoduleEqResidue ((⟨a, h⟩ : W) - ⟨b, k⟩)).trans (by rw [map_sub, submoduleEqIsLocalRing h, submoduleEqIsLocalRing k])
theorem submoduleIdentity_6 (h : a ∈ W) (k : b ∈ W) : submoduleInProof_2 W (a * b) = submoduleInProof_2 W a * submoduleInProof_2 W b :=
  (submoduleEqResidue ((⟨a, h⟩ : W) * ⟨b, k⟩)).trans (by rw [map_mul, submoduleEqIsLocalRing h, submoduleEqIsLocalRing k])
theorem submoduleIdentity_13 (h : a ∈ W) (n : ℕ) : submoduleInProof_2 W (a ^ n) = submoduleInProof_2 W a ^ n := (submoduleEqResidue ((⟨a, h⟩ : W) ^ n)).trans (by rw [map_pow, submoduleEqIsLocalRing h])
theorem submoduleIdentity_18 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : submoduleInProof_2 W (∑ i ∈ s, f i) = ∑ i ∈ s, submoduleInProof_2 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact submoduleEqZero
  | insert a s n ih => rw [Finset.sum_insert n, Finset.sum_insert n, submoduleIdentity_15 (h a) (sum_mem fun i _ => h i), ih]
theorem submoduleIdentity_14 {ι : Type} (s : Finset ι) {f : ι → K} (h : ∀ i, f i ∈ W) : submoduleInProof_2 W (∏ i ∈ s, f i) = ∏ i ∈ s, submoduleInProof_2 W (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact submoduleEqW
  | insert a s n ih => rw [Finset.prod_insert n, Finset.prod_insert n, submoduleIdentity_6 (h a) (prod_mem fun i _ => h i), ih]
theorem surjectiveSubmodule (x : ValuationSubringOverCondition W) : ∃ a ∈ W, submoduleInProof_2 W a = x := let ⟨a, e⟩ := residue_surjective (R := W) x; ⟨a, a.2, (submoduleEqResidue a).trans e⟩
theorem submoduleIffValuation (h : a ∈ W) : submoduleInProof_2 W a = 0 ↔ W.valuation a < 1 := by
  rw [submoduleEqIsLocalRing h]; exact (residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem submoduleIffToR (h : a ∈ W) : submoduleInProof_2 W a = 0 ↔ a = 0 ∨ a⁻¹ ∉ W := (submoduleIffValuation h).trans (W.mem_nonunits_iff.symm.trans W.mem_nonunits_iff_or)
theorem submoduleIdentity_24 (a : K) : submoduleInProof_2 W a⁻¹ = (submoduleInProof_2 W a)⁻¹ := by
  by_cases z : a = 0
  · simp [z, submoduleEqZero]
  by_cases h : a ∈ W <;> by_cases k : a⁻¹ ∈ W
  · exact eq_inv_of_mul_eq_one_left (by rw [← submoduleIdentity_6 k h, inv_mul_cancel₀ z, submoduleEqW])
  · rw [submoduleEqZero_10 k, (submoduleIffToR h).2 (.inr k), inv_zero]
  · rw [submoduleEqZero_10 h, (submoduleIffToR k).2 (.inr (by rwa [inv_inv])), inv_zero]
  · exact ((W.mem_or_inv_mem a).elim h k).elim
theorem perfectFieldResidueField {W : ValuationSubring 𝕜} {p : ℕ} [hp : Fact p.Prime] [CharP (ValuationSubringOverCondition W) p] : PerfectField (ValuationSubringOverCondition W) := by
  let := ZMod.algebra (ValuationSubringOverCondition W) p
  have : Algebra.IsAlgebraic (ZMod p) (ValuationSubringOverCondition W) := ⟨fun x => by
    obtain ⟨a, h, rfl⟩ := surjectiveSubmodule x
    obtain ⟨f, n, e⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ 𝕜).2 (Algebra.IsAlgebraic.isAlgebraic a)
    refine ⟨f.primPart.map (Int.castRingHom _), fun z => (Nat.prime_iff_prime_int.1 hp.1).not_unit (f.isPrimitive_primPart _
      ((Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1
        (by simpa using congrArg (·.coeff i) z))), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, submoduleEqIsLocalRing h, RingHom.ext_int (RingHom.comp _ _) ((comapInProof_2 W).comp (Int.castRingHom W)),
      ← Polynomial.hom_eval₂, W.subtype_injective (a₂ := 0) ((Polynomial.hom_eval₂ _ _ W.subtype _).trans (by
        rw [RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ 𝕜)]; exact Polynomial.aeval_primPart_eq_zero n e)), map_zero]⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)
theorem existsIdealQuotient_2 {α : K →+* K'} (e : W'.comap α = W) : ∃ β, matrixInProof_20 W W' α β := by
  subst e
  refine ⟨Ideal.Quotient.lift _ ((comapInProof_2 W').comp ((α.comp (W'.comap α).subtype).codRestrict W' fun a => a.2)) fun a h =>
    (submoduleEqIsLocalRing (W := W') (a := α a) a.2).symm.trans ((submoduleIffToR (W := W') (a := α a) a.2).2 (((submoduleIffToR a.2).1 ((submoduleEqResidue a).trans ((residue_eq_zero_iff a).2 h))).imp
      (fun z => by rw [z, map_zero]) fun z t => z (show α _ ∈ W' by rwa [map_inv₀]))), rfl, fun a => ?_⟩
  by_cases h : a ∈ W'.comap α
  · rw [submoduleEqIsLocalRing h, submoduleEqIsLocalRing (show α a ∈ W' from h)]; rfl
  · rw [submoduleEqZero_10 h, submoduleEqZero_10 (show α a ∉ W' from h)]; exact RingHom.map_zero _
variable [Algebra K K'] [o : subringMvPolynomial_3 W W'] {g : K'} {U : Submodule K K'}
theorem algebraMapIff_17 : algebraMap K K' a ∈ W' ↔ a ∈ W := by rw [← o.boundedDegreeRename_2.1]; rfl
theorem submoduleEqAlgebraMap (a : K) : submoduleInProof_2 W' (algebraMap K K' a) = algebraMap (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') (submoduleInProof_2 W a) := (o.boundedDegreeRename_2.2 a).symm
theorem matrixMembership_7 (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := (Algebra.smul_def a g).symm ▸ mul_mem (algebraMapIff_17.2 h) k
theorem submoduleIdentity_44 (h : a ∈ W) (k : g ∈ W') : submoduleInProof_2 W' (a • g) = submoduleInProof_2 W a • submoduleInProof_2 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, submoduleIdentity_6 (algebraMapIff_17.2 h) k, submoduleEqAlgebraMap (W := W)]
theorem submoduleIff_13 {x : ValuationSubringOverCondition W'} : x ∈ grpOver W W' U ↔ ∃ g ∈ U, g ∈ W' ∧ submoduleInProof_2 W' g = x := by
  refine ⟨fun h => ?_, fun ⟨g, a, _, e⟩ => subset_span ⟨g, a, e⟩⟩
  induction h using span_induction with
  | mem x h =>
    obtain ⟨g, a, rfl⟩ := h
    by_cases k : g ∈ W'
    exacts [⟨g, a, k, rfl⟩, ⟨0, zero_mem _, zero_mem _, submoduleEqZero.trans (submoduleEqZero_10 k).symm⟩]
  | zero => exact ⟨0, zero_mem _, zero_mem _, submoduleEqZero⟩
  | add x y _ _ a b =>
    obtain ⟨g, a, c, rfl⟩ := a
    obtain ⟨g', b, d, rfl⟩ := b
    exact ⟨_, add_mem a b, add_mem c d, submoduleIdentity_15 c d⟩
  | smul c x _ a =>
    obtain ⟨g, a, b, rfl⟩ := a
    obtain ⟨t, d, rfl⟩ := surjectiveSubmodule c
    exact ⟨_, U.smul_mem t a, matrixMembership_7 d b, submoduleIdentity_44 d b⟩
variable {ι : Type} {f : ι → K'}
theorem submoduleIdentity_86 (s : Finset ι) (h : ∀ i, f i ∈ W') {c : ι → K} (k : ∀ i, c i ∈ W) :
    ∑ i ∈ s, c i • f i ∈ W' ∧ submoduleInProof_2 W' (∑ i ∈ s, c i • f i) = ∑ i ∈ s, submoduleInProof_2 W (c i) • submoduleInProof_2 W' (f i) :=
  ⟨sum_mem fun i _ => matrixMembership_7 (k i) (h i), (submoduleIdentity_18 s fun i => matrixMembership_7 (k i) (h i)).trans
    (Finset.sum_congr rfl fun i _ => submoduleIdentity_44 (k i) (h i))⟩
theorem existsNumberFieldFinrank [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (ValuationSubringOverCondition W) (submoduleInProof_2 W' ∘ f)) (c : ι → K) (z : c ≠ 0) :
    ∃ j, c j ≠ 0 ∧ (∀ i, (c j)⁻¹ * c i ∈ W) ∧ submoduleInProof_2 W' (∑ i, ((c j)⁻¹ * c i) • f i) ≠ 0 := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 z
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, m⟩ := Finite.exists_max fun i => W.valuation (c i)
  have j0Impl : c j ≠ 0 := fun e => n (by simpa [e] using m i)
  have k : ∀ i, (c j)⁻¹ * c i ∈ W := fun i => (W.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (m i) zero_le)
  refine ⟨j, j0Impl, k, fun e => ?_⟩
  have := Fintype.linearIndependent_iff.1 l _ ((submoduleIdentity_86 _ h k).2.symm.trans e) j
  rw [inv_mul_cancel₀ j0Impl, submoduleEqW] at this
  exact one_ne_zero this
theorem co [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (ValuationSubringOverCondition W) (submoduleInProof_2 W' ∘ f)) {c : ι → K} (k : ∑ i, c i • f i ∈ W') :
    (∀ i, c i ∈ W) ∧ (submoduleInProof_2 W' (∑ i, c i • f i) = 0 → ∀ i, submoduleInProof_2 W (c i) = 0) := by
  suffices t : ∀ i, c i ∈ W from ⟨t, fun e => Fintype.linearIndependent_iff.1 l _ ((submoduleIdentity_86 _ h t).2.symm.trans e)⟩
  by_cases z : c = 0
  · simp [z]
  obtain ⟨j, j0Impl, a, b⟩ := existsNumberFieldFinrank h l c z
  have : c j ∈ W := by_contra fun n => b (by
    simp only [mul_smul, ← Finset.smul_sum]
    rw [submoduleIdentity_44 ((W.mem_or_inv_mem _).resolve_left n) k, submoduleIdentity_24, submoduleEqZero_10 n, inv_zero, zero_smul])
  exact fun i => mul_inv_cancel_left₀ j0Impl (c i) ▸ mul_mem this (a i)
theorem spanBound_23 [Fintype ι] (h : ∀ i, f i ∈ W') (l : LinearIndependent (ValuationSubringOverCondition W) (submoduleInProof_2 W' ∘ f)) :
    grpOver W W' (span K (Set.range f)) ≤ span _ (Set.range (submoduleInProof_2 W' ∘ f)) := fun x k => by
  obtain ⟨g, a, b, rfl⟩ := submoduleIff_13.1 k
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 a
  rw [(submoduleIdentity_86 _ h (co h l b).1).2]
  exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
theorem valuationBound_15 (h : ∀ i, f i ∈ W') (l : AlgebraicIndependent (ValuationSubringOverCondition W) (submoduleInProof_2 W' ∘ f)) (k : g ∈ adjoin K (Set.range f)) :
    submoduleInProof_2 W' g ∈ adjoin (ValuationSubringOverCondition W) (Set.range (submoduleInProof_2 W' ∘ f)) := by
  have m : ∀ μ : ι →₀ ℕ, (μ.prod fun i n => f i ^ n) ∈ W' ∧ submoduleInProof_2 W' (μ.prod fun i n => f i ^ n) = μ.prod fun i n => submoduleInProof_2 W' (f i) ^ n := fun μ =>
    ⟨prod_mem fun i _ => pow_mem (h i) _, (submoduleIdentity_14 _ fun i => pow_mem (h i) _).trans (Finset.prod_congr rfl fun i _ => submoduleIdentity_13 (h i) _)⟩
  have t : ∀ P : MvPolynomial ι K, ∃ c : K, ∃ u ∈ W', submoduleInProof_2 W' u ≠ 0 ∧ submoduleInProof_2 W' u ∈ adjoin (ValuationSubringOverCondition W) (Set.range (submoduleInProof_2 W' ∘ f)) ∧
      MvPolynomial.aeval f P = algebraMap K K' c * u := fun P => by
    by_cases z : P = 0
    · exact ⟨0, 1, one_mem _, submoduleEqW (W := W') ▸ one_ne_zero, submoduleEqW (W := W') ▸ one_mem _, by simp [z]⟩
    obtain ⟨μ, n⟩ := MvPolynomial.support_nonempty.2 z
    obtain ⟨j, j0Impl, a, b⟩ := existsNumberFieldFinrank (W := W) (fun μ : P.support => (m μ.1).1) (by
      convert ((MvPolynomial.basisMonomials ι (ValuationSubringOverCondition W)).linearIndependent.map' (MvPolynomial.aeval (submoduleInProof_2 W' ∘ f)).toLinearMap
        (LinearMap.ker_eq_bot.2 l)).comp _ (Subtype.val_injective (p := (· ∈ P.support))) using 1
      exact funext fun μ => by simp [(m μ.1).2, MvPolynomial.aeval_monomial]) (fun μ => P.coeff μ.1)
      (Function.ne_iff.2 ⟨⟨μ, n⟩, MvPolynomial.mem_support_iff.1 n⟩)
    have := submoduleIdentity_86 Finset.univ (fun μ : P.support => (m μ.1).1) a
    refine ⟨P.coeff j.1, _, this.1, b, this.2 ▸ sum_mem fun μ _ => IntermediateField.smul_mem _ ((m μ.1).2 ▸ prod_mem fun i _ =>
      pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _), ?_⟩
    rw [← Algebra.smul_def, Finset.smul_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun μ _ => by rw [smul_smul, mul_inv_cancel_left₀ j0Impl, Algebra.smul_def]; rfl
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K f g).1 k
  obtain ⟨c, u, u1, primrecGtUnpair, wittVector, e⟩ := t P
  obtain ⟨d, v, v1, v2, v3, e'⟩ := t Q
  have i := fun {u} (a : u ∈ W') (b : submoduleInProof_2 W' u ≠ 0) => not_or.1 (mt (submoduleIffToR a).2 b)
  rw [e, e', ← div_mul_div_comm, ← map_div₀, div_eq_mul_inv u]
  by_cases n : algebraMap K K' (c / d) ∈ W'
  · rw [submoduleIdentity_6 n (mul_mem u1 (not_not.1 (i v1 v2).2)), submoduleIdentity_6 u1 (not_not.1 (i v1 v2).2), submoduleIdentity_24, submoduleEqAlgebraMap (W := W)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (mul_mem wittVector (inv_mem v3))
  · rw [submoduleEqZero_10 fun z => n (by
      have := (i u1 primrecGtUnpair).1
      have := (i v1 v2).1
      convert mul_mem (mul_mem z v1) (not_not.1 (i u1 primrecGtUnpair).2) using 1
      field_simp)]
    exact zero_mem _
omit o in
theorem evalEqZero_3 (h : U.FG) : ∃ (n : ℕ) (f : Fin n → K'), LinearIndependent K f ∧ span K (Set.range f) = U :=
  have := Module.Finite.iff_fg.2 h
  ⟨_, U.subtype ∘ Module.finBasis K U, (Module.finBasis K U).linearIndependent.map' _ U.ker_subtype, by
    rw [Set.range_comp, ← map_span, Module.Basis.span_eq, map_subtype_top]⟩
end
instance instEqTopIffSubfieldClass : subringPadicAlgCl 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem fgTopIffEssFiniteTypeIff {K : Type} [Field K] [Algebra 𝕜 K] [subringPadicAlgCl 𝕜 K] {E : IntermediateField 𝕜 K} (h : E.FG) : subringPadicAlgCl 𝕜 E :=
  have := algebraRat.charZero 𝕜
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap 𝕜 E).injective
  ⟨fg_top_iff.2 (essFiniteType_iff.2 h), fun a k => let ⟨q, e⟩ := IntermediateField.mem_bot.1 (subringPadicAlgCl.reg a.1 (k.algHom E.val))
    IntermediateField.mem_bot.2 ⟨q, Subtype.ext e⟩⟩
theorem valuationEqOne_4 (K : Type) [Field K] [Algebra 𝕜 K] [subringPadicAlgCl 𝕜 K] : ∃ (ι : Type) (_ : Finite ι) (z : ι → K), AlgebraicIndependent 𝕜 z ∧
    FiniteDimensional (adjoin 𝕜 (Set.range z)) K := by
  obtain ⟨s, e⟩ := subringPadicAlgCl.fg (k := 𝕜) (K := K)
  have : Algebra.IsAlgebraic (Algebra.adjoin 𝕜 (s : Set K)) K := isAlgebraic_adjoin_iff_top.1 ⟨fun a =>
    isAlgebraic_algebraMap (⟨a, e.ge trivial⟩ : adjoin 𝕜 (s : Set K))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := 𝕜) (s : Set K)
  have := b.isAlgebraic_field
  have : Algebra.EssFiniteType 𝕜 K := fg_top_iff.1 subringPadicAlgCl.fg
  have := Algebra.EssFiniteType.of_comp 𝕜 (adjoin 𝕜 (Set.range ((↑) : t → K))) K
  exact ⟨t, s.finite_toSet.subset a, _, b.1, Algebra.finite_of_essFiniteType_of_isAlgebraic⟩
theorem isPrimeIffEval : ∀ᶠ p in filterInProof, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
variable {W : Wf 𝕜} (r : KillingFormToSubmoduleCondition W) {K K' : Type} [Field K] [Field K'] [Algebra 𝕜 K] [subringPadicAlgCl 𝕜 K] [Algebra 𝕜 K'] [subringPadicAlgCl 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
include r
variable (K K') in
theorem pMemIdeal : ∀ᶠ p in filterInProof, Nonempty (subringMvPolynomial_3 (W K p) (W K' p)) :=
  (r.map K K' (IsScalarTower.toAlgHom 𝕜 K K')).mono fun _ e => let ⟨β, h⟩ := existsIdealQuotient_2 e; ⟨β, h⟩
theorem eventuallyAllMemMem {ι : Type} [Finite ι] (f : ι → K') : ∀ᶠ p in filterInProof, ∀ i, f i ∈ W K' p := eventually_all.2 fun i => r.mem K' (f i)
theorem charPIsLocalRing : ∀ᶠ p in filterInProof, CharP (ValuationSubringOverCondition (W K p)) p ∧ PerfectField (ValuationSubringOverCondition (W 𝕜 p)) := by
  filter_upwards [isPrimeIffEval, r.charPIsLocalRing, pMemIdeal r 𝕜 K] with p hp l ⟨o⟩
  have e : (p : ValuationSubringOverCondition (W 𝕜 p)) = 0 := (map_natCast (comapInProof_2 _) p).symm.trans ((submoduleEqResidue _).symm.trans ((submoduleIffValuation (natCast_mem _ p)).2 l))
  have := Fact.mk hp
  have := (CharP.charP_iff_prime_eq_zero hp).2 e
  exact ⟨(CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast o.β, e, map_zero]), perfectFieldResidueField (p := p)⟩
theorem spanIdentity_126 {s : Set K'} (h : s.Finite) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) (span K s) = span _ (submoduleInProof_2 _ '' s) := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent K s
  have := (h.subset a).fintype
  filter_upwards [eventuallyAllMemMem r ((↑) : b → K'), r.ind K K' b _ l] with p m i o
  refine le_antisymm (.trans (by rw [Subtype.range_coe, e]) ((spanBound_23 m i).trans (span_mono ?_))) (span_mono (Set.image_mono subset_span))
  rintro _ ⟨x, rfl⟩
  exact ⟨x, a x.2, rfl⟩
theorem countableLeIntermediateField {s : Set K'} {a : K'} (h : a ∈ adjoin K s) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], submoduleInProof_2 (W K' p) a ∈ adjoin (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) '' s) := by
  induction h using adjoin_induction with
  | mem x h => exact .of_forall fun p o => subset_adjoin _ _ ⟨x, h, rfl⟩
  | algebraMap x => exact .of_forall fun p o => (submoduleEqAlgebraMap (W := W K p) (W' := W K' p) x).symm ▸ IntermediateField.algebraMap_mem _ _
  | add x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [submoduleIdentity_15 c d]; exact add_mem a b
  | inv x _ a =>
    filter_upwards [a] with p a o
    rw [submoduleIdentity_24]; exact inv_mem a
  | mul x y _ _ a b =>
    filter_upwards [a, b, r.mem K' x, r.mem K' y] with p a b c d o
    rw [submoduleIdentity_6 c d]; exact mul_mem a b
variable (K') in
theorem gen : ∃ (ι : Type) (_ : Finite ι) (f : ι → K'), ∀ᶠ p in filterInProof, ∀ F : Subfield (ValuationSubringOverCondition (W K' p)), (∀ i, submoduleInProof_2 _ (f i) ∈ F) →
    (∀ c, submoduleInProof_2 _ (algebraMap 𝕜 K' c) ∈ F) → ∀ x, x ∈ F := by
  obtain ⟨ι, _, z, a, _⟩ := valuationEqOne_4 (𝕜 := 𝕜) K'
  have := fgTopIffEssFiniteTypeIff (fg_adjoin_of_finite (F := 𝕜) (Set.finite_range z))
  let b := Module.finBasis (adjoin 𝕜 (Set.range z)) K'
  refine ⟨_, inferInstance, Sum.elim z b, ?_⟩
  filter_upwards [pMemIdeal r 𝕜 K', pMemIdeal r (adjoin 𝕜 (Set.range z)) K', eventuallyAllMemMem r z, eventuallyAllMemMem r b, r.valuationBound_15 K' ι z a, r.ind _ K' _ b b.linearIndependent]
    with p ⟨o⟩ ⟨o'⟩ m m' g i F h h' x
  obtain ⟨x, k, rfl⟩ := surjectiveSubmodule x
  rw [← b.sum_repr x] at k ⊢
  rw [(submoduleIdentity_86 _ m' (co m' i k).1).2]
  refine sum_mem fun j _ => ?_
  rw [Algebra.smul_def, ← submoduleEqAlgebraMap]
  refine mul_mem ((adjoin_le_iff (S := Set.range (submoduleInProof_2 (W K' p) ∘ z)) (T := F.toIntermediateField fun c : ValuationSubringOverCondition (W 𝕜 p) => ?_)).2
    (Set.range_subset_iff.2 fun i => h (.inl i)) (valuationBound_15 m g (b.repr x j).2)) (h (.inr j))
  obtain ⟨c, -, rfl⟩ := surjectiveSubmodule c
  exact (o.boundedDegreeRename_2.2 c).symm ▸ h' c
theorem natDegreeNeEval {U : Submodule K K'} (h : U.FG) (T : K' →ₗ[K] K') : ∀ᶠ p in filterInProof, ∀ g ∈ U, g ∈ W K' p → (T g ∈ W K' p ∧
    (submoduleInProof_2 (W K' p) (T g) = 0 → ∃ g' ∈ U, T g' = 0 ∧ submoduleInProof_2 (W K' p) g' = submoduleInProof_2 _ g)) ∧ (submoduleInProof_2 (W K' p) g = 0 → submoduleInProof_2 (W K' p) (T g) = 0) := by
  obtain ⟨_, b, l', e'⟩ := evalEqZero_3 (h.map T)
  choose c c1 c2 using fun i => e'.le (subset_span ⟨i, rfl⟩)
  obtain ⟨_, a, l, e⟩ := evalEqZero_3 h
  filter_upwards [pMemIdeal r K K', eventuallyAllMemMem r a, eventuallyAllMemMem r (T ∘ a), eventuallyAllMemMem r b, eventuallyAllMemMem r c, r.ind K K' _ a l, r.ind K K' _ b l']
    with p ⟨o⟩ m1 prodEqMul maxLeMaxRightMap modelInProof i i' g u v
  obtain ⟨x, q⟩ := (mem_span_range_iff_exists_fun K).1 (e.ge u)
  obtain ⟨y, q'⟩ := (mem_span_range_iff_exists_fun K).1 (e'.ge ⟨g, u, rfl⟩)
  have t := co m1 i (q ▸ v)
  have t' := submoduleIdentity_86 Finset.univ prodEqMul t.1
  rw [show ∑ i, x i • (T ∘ a) i = T g by simp [← q]] at t'
  refine ⟨⟨t'.1, fun z => ?_⟩, fun z => by simp [t'.2, t.2 (q ▸ z)]⟩
  have s := co maxLeMaxRightMap i' (q' ▸ t'.1)
  have s' := submoduleIdentity_86 Finset.univ modelInProof s.1
  exact ⟨g - ∑ i, y i • c i, sub_mem u (sum_mem fun i _ => U.smul_mem _ (c1 i)), by simp [c2, q'], by
    simp [submoduleIdentity_22 v s'.1, s'.2, s.2 (q' ▸ z)]⟩
theorem stepLeN {U U' : Submodule K K'} (h : U'.FG) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) U ≤ grpOver _ _ U' → U ≤ U' := by
  by_cases n : U ≤ U'
  · exact .of_forall fun _ _ _ => n
  obtain ⟨g, u, v⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨_, a, l, rfl⟩ := evalEqZero_3 h
  filter_upwards [eventuallyAllMemMem r a, r.ind K K' _ (fun i => Option.elim i g a) (linearIndependent_option.2 ⟨l, v⟩)] with p m i o t
  have := linearIndependent_option.1 i
  exact (this.2 (spanBound_23 m this.1 (t (subset_span ⟨g, u, rfl⟩)))).elim
end IntermediateFieldSubgroupEquiv
open IntermediateFieldSubgroupEquiv

theorem evalEqPow : ProConditionCharPCondition 𝕜 := by
  intro W r K K' _ _ _ _ _ _ _ _
  refine ⟨(pMemIdeal r K K').and (charPIsLocalRing r), fun _ _ _ _ => submoduleIff_13, fun s h => ?_, fun U U' h h' => ⟨?_, fun T =>
    (natDegreeNeEval r h T).mono fun _ k g a b => (k g a b).1⟩⟩
  · by_cases e : adjoin K s = ⊤
    · obtain ⟨ι, _, f, k⟩ := gen r K'
      filter_upwards [spanIdentity_126 (K := K) r h, k, eventually_all.2 fun i => countableLeIntermediateField r (e.ge (mem_top (x := f i)))] with p a b c o
      exact ⟨a, fun _ => eq_top_iff.2 fun x _ => b (adjoin (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) '' s)).toSubfield (fun i => c i) (fun c => by
        rw [IsScalarTower.algebraMap_apply 𝕜 K K', ← o.boundedDegreeRename_2.2]; exact IntermediateField.algebraMap_mem _ _) x⟩
    · filter_upwards [spanIdentity_126 (K := K) r h] with p a o
      exact ⟨a, fun z => (e z).elim⟩
  have k := stepLeN r (U := U) h'
  obtain ⟨s, a, rfl⟩ := Submodule.fg_def.1 h
  obtain ⟨t, b, rfl⟩ := Submodule.fg_def.1 h'
  have := a.to_subtype
  have := b.to_subtype
  filter_upwards [k, spanIdentity_126 (K := K) r a, spanIdentity_126 (K := K) r b, spanIdentity_126 (K := K) r (a.mul b), spanIdentity_126 (K := K) r (a.union b),
    eventuallyAllMemMem r ((↑) : s → K'), eventuallyAllMemMem r ((↑) : t → K')] with p k e1 e2 e3Impl e4 m m' o
  refine ⟨?_, by rw [← span_union, e4, e1, e2, Set.image_union, span_union], k⟩
  rw [span_mul_span, e3Impl, e1, e2, span_mul_span, ← Set.image2_mul, ← Set.image2_mul, Set.image_image2, Set.image2_image_left,
    Set.image2_image_right, Set.image2_congr fun x u y v => submoduleIdentity_6 (m ⟨x, u⟩) (m' ⟨y, v⟩)]
theorem aevalEqRange : SubringContainsSpecialLinear 𝕜 := by
  intro W r L σ _ _ _ _ _ z D s G I H _ _ _ _ M Ω _ _ _ _ _ U m u a b
  obtain ⟨τ, e⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
  obtain ⟨t, f, q⟩ := Submodule.fg_def.1 m
  have l : ∀ g ∈ M, g ∈ span Ω t := fun g h => span_subset_span 𝕜 Ω t (q.ge h)
  filter_upwards [a, b, natDegreeNeEval r ((fg_span f).sup u) (τ ∘ₗ U.mkQ), natDegreeNeEval r m ((τ ∘ₗ U.mkQ).restrictScalars 𝕜)]
    with p a b c d o C k j n i v g h
  obtain ⟨x, x1, x2Impl⟩ := a C k j n i v g h
  obtain ⟨y, y1Impl, y2⟩ := b C k j n i v g h
  by_cases z : C g = 0
  · exact ⟨0, ⟨zero_mem M, zero_mem U⟩, submoduleEqZero.trans z.symm⟩
  have powBoundInProof_2 : x ∈ W L p := by_contra fun w => z (x2Impl.symm.trans (submoduleEqZero_10 w))
  have hRLeY : y ∈ W L p := by_contra fun w => z (y2.symm.trans (submoduleEqZero_10 w))
  have := (c _ (sub_mem (mem_sup_left (l x x1)) (mem_sup_right y1Impl)) (sub_mem powBoundInProof_2 hRLeY)).2 (by rw [submoduleIdentity_22 powBoundInProof_2 hRLeY, x2Impl, y2, sub_self])
  rw [map_sub, show (τ ∘ₗ U.mkQ) y = 0 from (congrArg τ ((Quotient.mk_eq_zero U).2 y1Impl)).trans (map_zero τ), sub_zero] at this
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := (d x x1 powBoundInProof_2).1.2 this
  exact ⟨w, ⟨w1Impl, (Quotient.mk_eq_zero U).1 ((LinearMap.congr_fun e _).symm.trans ((congrArg U.mkQ w2Impl).trans (map_zero _)))⟩, submoduleExpSym.trans x2Impl⟩

end
end UniformBoundedness.RelativeReductionModP

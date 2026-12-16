import P.TranscendenceValuations.ReductionModPrimes.ValuationOver
set_option autoImplicit false

namespace UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory
open UniformBoundedness.ReductionModP hiding subringPadicAlgCl Wf KillingFormToSubmoduleCondition CharZeroCardCondition ProCondition ProConditionCharPCondition ProConditionFiniteDimensional FullCondition_2 ValuationCondition Dv SubmoduleCharZeroCondition UniformBoundsGeneralPosition FiniteDimensionalFinrankCondition_2 SubringContainsSpecialLinear FrameValuationCondition FullCondition_3 FullConditionCharZeroCondition ValuationCondition_8
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter
noncomputable section
variable {K K' ι : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}

def ρ (W : ValuationSubring K) : W →+* ValuationSubringOverCondition W := IsLocalRing.residue W
theorem submoduleIdentity_27 (h : a ∈ W) : submoduleInProof_2 W a = ρ W ⟨a, h⟩ := dif_pos h
theorem submoduleEqZero_13 (h : a ∉ W) : submoduleInProof_2 W a = 0 := dif_neg h
theorem submoduleEqZero : submoduleInProof_2 W 0 = 0 := (submoduleIdentity_27 (zero_mem W)).trans (map_zero (ρ W))
theorem submoduleEqW : submoduleInProof_2 W 1 = 1 := (submoduleIdentity_27 (one_mem W)).trans (map_one (ρ W))
theorem submoduleIdentity_15 (ha : a ∈ W) (hb : b ∈ W) : submoduleInProof_2 W (a + b) = submoduleInProof_2 W a + submoduleInProof_2 W b := by
  rw [submoduleIdentity_27 ha, submoduleIdentity_27 hb, submoduleIdentity_27 (add_mem ha hb), ← map_add]; rfl
theorem submoduleIdentity_22 (ha : a ∈ W) (hb : b ∈ W) : submoduleInProof_2 W (a - b) = submoduleInProof_2 W a - submoduleInProof_2 W b := by
  rw [submoduleIdentity_27 ha, submoduleIdentity_27 hb, submoduleIdentity_27 (sub_mem ha hb), ← map_sub]; rfl
theorem submoduleIdentity_6 (ha : a ∈ W) (hb : b ∈ W) : submoduleInProof_2 W (a * b) = submoduleInProof_2 W a * submoduleInProof_2 W b := by
  rw [submoduleIdentity_27 ha, submoduleIdentity_27 hb, submoduleIdentity_27 (mul_mem ha hb), ← map_mul]; rfl
theorem submoduleIdentity_13 (ha : a ∈ W) (n : ℕ) : submoduleInProof_2 W (a ^ n) = submoduleInProof_2 W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, submoduleEqW]
  | succ n ih => rw [pow_succ, pow_succ, submoduleIdentity_6 (pow_mem ha n) ha, ih]
theorem submoduleEqN_2 (n : ℕ) : submoduleInProof_2 W n = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, submoduleEqZero]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, submoduleIdentity_15 (natCast_mem W n) (one_mem W), ih, submoduleEqW]
theorem submoduleIdentity_18 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : submoduleInProof_2 W (∑ i ∈ s, f i) = ∑ i ∈ s, submoduleInProof_2 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact submoduleEqZero
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, submoduleIdentity_15 (h i (Finset.mem_cons_self _ _)) (sum_mem k), ih k]
theorem submoduleIdentity_14 (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : submoduleInProof_2 W (∏ i ∈ s, f i) = ∏ i ∈ s, submoduleInProof_2 W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact submoduleEqW
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, submoduleIdentity_6 (h i (Finset.mem_cons_self _ _)) (prod_mem k), ih k]
theorem surjectiveSubmodule (x : ValuationSubringOverCondition W) : ∃ a ∈ W, submoduleInProof_2 W a = x :=
  let ⟨y, e⟩ := IsLocalRing.residue_surjective (R := W) x; ⟨y, y.2, (submoduleIdentity_27 y.2).trans e⟩
theorem submoduleIffValuation_2 (h : a ∈ W) : submoduleInProof_2 W a = 0 ↔ W.valuation a < 1 := by
  rw [submoduleIdentity_27 h]; exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem aMemW_2 (h : submoduleInProof_2 W a ≠ 0) : a ∈ W := by_contra fun n => h (submoduleEqZero_13 n)
theorem valuationEqOne_47 (h : submoduleInProof_2 W a ≠ 0) : W.valuation a = 1 :=
  ((W.valuation_le_one_iff a).2 (aMemW_2 h)).eq_of_not_lt (mt (submoduleIffValuation_2 (aMemW_2 h)).2 h)
theorem aNeZero_2 (h : submoduleInProof_2 W a ≠ 0) : a ≠ 0 := fun z => h (z ▸ submoduleEqZero)
theorem wMembership_5 (h : submoduleInProof_2 W a ≠ 0) : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, valuationEqOne_47 h, inv_one])
theorem mvPolynomialIdentity (z : a ≠ 0) (h : a ∈ W) (i : a⁻¹ ∈ W) : submoduleInProof_2 W a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := submoduleInProof_2 W a⁻¹) (by rw [← submoduleIdentity_6 h i, mul_inv_cancel₀ z, submoduleEqW])
theorem submoduleIdentity_24 (h : submoduleInProof_2 W a ≠ 0) : submoduleInProof_2 W a⁻¹ = (submoduleInProof_2 W a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← submoduleIdentity_6 (aMemW_2 h) (wMembership_5 h), mul_inv_cancel₀ (aNeZero_2 h), submoduleEqW])
theorem submoduleEqMatrix [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ W) : submoduleInProof_2 W M.det = (M.map (submoduleInProof_2 W)).det := by
  let M' : Matrix ι ι W := Matrix.of fun i j => ⟨_, h i j⟩
  have e : M.det = (M'.det : K) := (W.subtype.map_det M').symm
  rw [e, submoduleIdentity_27 M'.det.2]
  exact ((ρ W).map_det M').trans (congrArg Matrix.det (Matrix.ext fun i j => (submoduleIdentity_27 (h i j)).symm))
theorem algebraMapIdentity_4 (T : K →+ K') (h : ∀ a ∈ W, T a ∈ W') (z : ∀ a ∈ W, submoduleInProof_2 W a = 0 → submoduleInProof_2 W' (T a) = 0) :
    ∃ T' : ValuationSubringOverCondition W →+ ValuationSubringOverCondition W', ∀ a ∈ W, T' (submoduleInProof_2 W a) = submoduleInProof_2 W' (T a) := by
  choose s s1 s2 using surjectiveSubmodule (W := W)
  have k : ∀ a ∈ W, submoduleInProof_2 W' (T (s (submoduleInProof_2 W a))) = submoduleInProof_2 W' (T a) := fun a m => by
    rw [← sub_eq_zero, ← submoduleIdentity_22 (h _ (s1 _)) (h a m), ← map_sub]
    exact z _ (sub_mem (s1 _) m) (by rw [submoduleIdentity_22 (s1 _) m, s2, sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => submoduleInProof_2 W' (T (s x))) fun x y => ?_, k⟩
  have := k _ (add_mem (s1 x) (s1 y))
  rwa [submoduleIdentity_15 (s1 x) (s1 y), s2, s2, map_add, submoduleIdentity_15 (h _ (s1 x)) (h _ (s1 y))] at this
theorem existsMatrix_5 (α : K →+* K') (h : W'.comap α = W) : ∃ β, matrixInProof_20 W W' α β := by
  have m : ∀ a, α a ∈ W' ↔ a ∈ W := fun a => SetLike.ext_iff.1 h a
  obtain ⟨T, k⟩ := algebraMapIdentity_4 (W := W) (W' := W') α.toAddMonoidHom (fun a => (m a).2) fun a ha z => by_contra fun n =>
    mvPolynomialIdentity (fun y => aNeZero_2 n (by rw [y]; exact map_zero α)) ha ((m _).1 (by rw [map_inv₀]; exact wMembership_5 n)) z
  replace k : ∀ a ∈ W, T (submoduleInProof_2 W a) = submoduleInProof_2 W' (α a) := k
  have k1Impl : T 1 = 1 := by rw [← submoduleEqW, k _ (one_mem W), map_one, submoduleEqW]
  have k2Impl : ∀ x y, T (x * y) = T x * T y := fun x y => by
    obtain ⟨x, hx, rfl⟩ := surjectiveSubmodule x
    obtain ⟨y, hy, rfl⟩ := surjectiveSubmodule y
    rw [← submoduleIdentity_6 hx hy, k _ (mul_mem hx hy), k _ hx, k _ hy, map_mul, submoduleIdentity_6 ((m _).2 hx) ((m _).2 hy)]
  refine ⟨⟨⟨⟨T, k1Impl⟩, k2Impl⟩, map_zero T, map_add T⟩, h, fun a => ?_⟩
  by_cases ha : a ∈ W
  · exact k a ha
  · rw [submoduleEqZero_13 ha, submoduleEqZero_13 (mt (m a).1 ha), map_zero]

section
variable [Algebra K K'] [o : subringMvPolynomial_3 W W'] {g : K'}
theorem algebraMapEqSubmodule (a : K) : algebraMap (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') (submoduleInProof_2 W a) = submoduleInProof_2 W' (algebraMap K K' a) := o.boundedDegreeRename_2.2 a
theorem isAlgebraicIffAlgebraicClosure : algebraMap K K' a ∈ W' ↔ a ∈ W := SetLike.ext_iff.1 o.boundedDegreeRename_2.1 a
theorem smul_mem' (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := by rw [Algebra.smul_def]; exact mul_mem (isAlgebraicIffAlgebraicClosure.2 h) k
theorem submoduleIdentity_44 (h : a ∈ W) (k : g ∈ W') : submoduleInProof_2 W' (a • g) = submoduleInProof_2 W a • submoduleInProof_2 W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, algebraMapEqSubmodule, submoduleIdentity_6 (isAlgebraicIffAlgebraicClosure.2 h) k]
theorem submoduleMemGrpOver {U : Submodule K K'} (h : g ∈ U) : submoduleInProof_2 W' g ∈ grpOver W W' U := Submodule.subset_span ⟨g, h, rfl⟩
theorem grpOverBound_4 {U U' : Submodule K K'} (h : U ≤ U') : grpOver W W' U ≤ grpOver W W' U' := Submodule.span_mono (Set.image_mono h)
theorem subIdentity_2 : grpOver W W' ⊤ = ⊤ := top_unique fun x _ => let ⟨_, _, e⟩ := surjectiveSubmodule x; e ▸ submoduleMemGrpOver trivial
variable (g : ι → K') (li : LinearIndependent (ValuationSubringOverCondition W) (submoduleInProof_2 W' ∘ g)) (s : Finset ι) (c : ι → K)
include li
theorem neZeroSubmoduleMem (i : ι) : g i ∈ W' := aMemW_2 (li.ne_zero i)
theorem submoduleIdentity_51 (h : ∀ i ∈ s, c i ∈ W) : submoduleInProof_2 W' (∑ i ∈ s, c i • g i) = ∑ i ∈ s, submoduleInProof_2 W (c i) • submoduleInProof_2 W' (g i) := by
  rw [submoduleIdentity_18 _ _ fun i m => smul_mem' (h i m) (neZeroSubmoduleMem g li i)]
  exact Finset.sum_congr rfl fun i m => submoduleIdentity_44 (h i m) (neZeroSubmoduleMem g li i)
theorem monicEqAlgebraMap : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧
    ∑ i ∈ s, c i • g i = algebraMap K K' q * ∑ i ∈ s, c' i • g i ∧ (q = 0 ∨ submoduleInProof_2 W' (∑ i ∈ s, c' i • g i) ≠ 0) := by
  suffices H : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧ (q = 0 ∨ submoduleInProof_2 W' (∑ i ∈ s, c' i • g i) ≠ 0) by
    obtain ⟨q, c', h, k⟩ := H
    refine ⟨q, c', h, ?_, k⟩
    rw [← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [(h i m).2, mul_smul]
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨0, 0, fun i m => ⟨zero_mem W, by rw [h i m, zero_mul]⟩, .inl rfl⟩
  obtain ⟨i₀, h⟩ := not_forall.1 h
  obtain ⟨m₀, h⟩ := Classical.not_imp.1 h
  obtain ⟨j, m, k⟩ := s.exists_max_image (fun i => W.valuation (c i)) ⟨i₀, m₀⟩
  have z : c j ≠ 0 := fun z => h (by simpa [z] using k i₀ m₀)
  have l : ∀ i ∈ s, c i / c j ∈ W := fun i x => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (k i x) zero_le)
  refine ⟨c j, fun i => c i / c j, fun i x => ⟨l i x, (mul_div_cancel₀ _ z).symm⟩, .inr fun e => ?_⟩
  rw [submoduleIdentity_51 g li s _ l] at e
  have := linearIndependent_iff'.1 li s (fun i => submoduleInProof_2 W (c i / c j)) e j m
  rw [div_self z, submoduleEqW] at this
  exact one_ne_zero this
theorem coordImpl (h : ∑ i ∈ s, c i • g i ∈ W') : ∀ i ∈ s, c i ∈ W := fun i m => by
  obtain ⟨q, c', k, e, u⟩ := monicEqAlgebraMap g li s c
  rw [(k i m).2]
  refine mul_mem ?_ (k i m).1
  rcases u with rfl | u
  · exact zero_mem W
  · have := mul_mem h (wMembership_5 u)
    rw [e, mul_inv_cancel_right₀ (aNeZero_2 u)] at this
    exact isAlgebraicIffAlgebraicClosure.1 this
end
theorem towerImpl {K'' : Type} [Field K''] {W'' : ValuationSubring K''} [Algebra K K'] [Algebra K' K''] [Algebra K K''] [subringMvPolynomial_3 W W'] [subringMvPolynomial_3 W' W'']
    [subringMvPolynomial_3 W W''] (h : IsScalarTower K K' K'') : IsScalarTower (ValuationSubringOverCondition W) (ValuationSubringOverCondition W') (ValuationSubringOverCondition W'') := IsScalarTower.of_algebraMap_eq fun x => by
  obtain ⟨a, -, rfl⟩ := surjectiveSubmodule x
  rw [algebraMapEqSubmodule, algebraMapEqSubmodule, algebraMapEqSubmodule, ← IsScalarTower.algebraMap_apply]
theorem oneIdentity_36 {𝒲 : Wf 𝕜} (r : KillingFormToSubmoduleCondition 𝒲) [Algebra 𝕜 K] [subringPadicAlgCl 𝕜 K] (z : a ≠ 0) : ∀ᶠ p in filterInProof, submoduleInProof_2 (𝒲 K p) a ≠ 0 :=
  ((r.mem K a).and (r.mem K a⁻¹)).mono fun _ h => mvPolynomialIdentity z h.1 h.2
theorem instEqTopIffSubfieldClass : subringPadicAlgCl 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩

end
end UniformBoundedness.RelativeReductionModP.FgDefMulInvCancelRightTheory

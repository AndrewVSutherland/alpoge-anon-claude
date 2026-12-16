import P.FunctionFieldValuations.GaussValuationExtensions.ValuationLtOne

noncomputable section
namespace Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem polynomialIdentityEqIsLocalRing (V : OrderEmbOfFinCondition L W) {ι : Type} (s : Finset ι) (g : ι → L) (hg : ∀ i ∈ s, g i ∈ V.V) :
    V.polynomialIdentity (∑ i ∈ s, g i) = ∑ i ∈ s, V.polynomialIdentity (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [V.polynomialIdentityEqZero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, V.polynomialIdentityIdentity_2 (hg a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

variable [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] (h : ClosureContractData) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem polynomialIdentityMemResidueField_2 {V : OrderEmbOfFinCondition L W} (hV : V ∈ isReducedCompleteOrthogonal W f) {p : K[X]} (hp : ∀ n, p.coeff n ∈ W) :
    V.polynomialIdentity (aeval f p) ∈ (ResidueField W)⟮V.polynomialIdentity f⟯ := by
  have fVImpl := fMembership_4 h hW hV
  have hm : ∀ i, algebraMap K L (p.coeff i) * f ^ i ∈ V.V := fun i =>
    V.V.mul_mem _ _ ((algebraMapMembership V _).2 (hp i)) (V.V.pow_mem fVImpl i)
  rw [aeval_eq_sum_range, polynomialIdentityEqIsLocalRing _ _ _ (fun i _ => by rw [Algebra.smul_def]; exact hm i)]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, V.polynomialIdentityIdentity ((algebraMapMembership V _).2 (hp i)) (V.V.pow_mem fVImpl i), V.redIdentity_4 fVImpl]
  refine mul_mem ?_ (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [show algebraMap K L (p.coeff i) = algebraMap K L ((⟨p.coeff i, hp i⟩ : W) : K) from rfl, V.polynomialIdentityEqAlgebraMap]
  exact IntermediateField.algebraMap_mem _ _

theorem polynomialIdentityMemResidueField (hf : Transcendental K f) {V : OrderEmbOfFinCondition L W} (hV : V ∈ isReducedCompleteOrthogonal W f) {r : L} (hr : r ∈ K⟮f⟯)
    (hRMembership_2 : r ∈ V.V) : V.polynomialIdentity r ∈ (ResidueField W)⟮V.polynomialIdentity f⟯ := by
  obtain ⟨p, u, hu, hu1, e⟩ := mvPolynomialEqEval h hW hf hr
  have hRangeEqZMod := valuationEqOne_86 h hW hf hV hu hu1
  have matrixInProof_133 := (V.V.valuation_le_one_iff _).1 hRangeEqZMod.le
  have hp : V.polynomialIdentity (aeval f p) = V.polynomialIdentity r * V.polynomialIdentity (aeval f u) := by rw [← e, V.polynomialIdentityIdentity hRMembership_2 matrixInProof_133]
  have hu0 : V.polynomialIdentity (aeval f u) ≠ 0 := V.polynomialIdentityIffValuation_2.2 hRangeEqZMod
  have : V.polynomialIdentity r = V.polynomialIdentity (aeval f p) / V.polynomialIdentity (aeval f u) := by rw [hp, mul_div_cancel_right₀ _ hu0]
  rw [this]
  have hpW := (aevalMemValuationSubring h hW hV p).1 (e ▸ V.V.mul_mem _ _ hRMembership_2 matrixInProof_133)
  exact div_mem (polynomialIdentityMemResidueField_2 h hW hV hpW) (polynomialIdentityMemResidueField_2 h hW hV hu)

theorem polynomialIdentityIdentity_40 {V : OrderEmbOfFinCondition L W} (hV : V ∈ isReducedCompleteOrthogonal W f) {μ : V.AlgebraicClosureMvPolynomialCarrier} (hμ : μ ∈ (ResidueField W)⟮V.polynomialIdentity f⟯) :
    ∃ r ∈ K⟮f⟯, r ∈ V.V ∧ V.polynomialIdentity r = μ := by
  induction hμ using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨f, mem_adjoin_simple_self K f, fMembership_4 h hW hV, rfl⟩
  | algebraMap a =>
    obtain ⟨w, rfl⟩ := residue_surjective a
    exact ⟨algebraMap K L w, IntermediateField.algebraMap_mem _ _, (algebraMapMembership V _).2 w.2, V.polynomialIdentityEqAlgebraMap w⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr, hRMembership_2, rfl⟩ := hx
    obtain ⟨s, hs, hValuationEqOne_4, rfl⟩ := hy
    exact ⟨r + s, add_mem hr hs, V.V.add_mem _ _ hRMembership_2 hValuationEqOne_4, V.polynomialIdentityIdentity_2 hRMembership_2 hValuationEqOne_4⟩
  | inv x _ hx =>
    obtain ⟨r, hr, hRMembership_2, rfl⟩ := hx
    by_cases h0 : V.polynomialIdentity r = 0
    · exact ⟨0, zero_mem _, V.V.zero_mem, by rw [h0, inv_zero, V.polynomialIdentityEqZero]⟩
    have u := V.polynomialIdentityIffValuation_2.1 h0
    exact ⟨r⁻¹, inv_mem hr, (V.V.valuation_le_one_iff _).1 (by rw [map_inv₀, u, inv_one]), V.redIdentity_2 u⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr, hRMembership_2, rfl⟩ := hx
    obtain ⟨s, hs, hValuationEqOne_4, rfl⟩ := hy
    exact ⟨r * s, mul_mem hr hs, V.V.mul_mem _ _ hRMembership_2 hValuationEqOne_4, V.polynomialIdentityIdentity hRMembership_2 hValuationEqOne_4⟩

theorem tNeAlgebraMap_2 (hf : Transcendental K f) {ι : Type} [_root_.Finite ι] {a : ι → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hNeInProof : ∃ i, a i ≠ 0) : ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ isReducedCompleteOrthogonal W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ i0, a i0 ≠ 0 ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, V.V.valuation (a i0 / algebraMap K L t) = 1 := by
  obtain ⟨valueEqZero_27, hV0⟩ := (h.closure K L W hW f hf).2.1
  choose c hc using fun i => valuationBound_9 h hW valueEqZero_27 (a i)
  obtain ⟨i0, hi0Impl, hmax⟩ := Set.exists_max_image {i | a i ≠ 0} (fun i => W.valuation (c i)) (Set.toFinite _) hNeInProof
  have c0 : ∀ i, a i ≠ 0 → c i ≠ 0 := fun i hi z => by
    have := hc i; simp only [z, map_zero, Valuation.zero_iff] at this; exact hi this
  have toPNeZero := (_root_.map_ne_zero (algebraMap K L)).2 (c0 i0 hi0Impl)
  have mvPolynomialEqSum : ∀ i, a i / algebraMap K L (c i0) ∈ valueEqZero_27.V := fun i => by
    by_cases hi : a i = 0
    · simp [hi]
    rw [← valueEqZero_27.V.valuation_le_one_iff, map_div₀, hc i, ← map_div₀, ← map_div₀, valueEqZero_27.V.valuation_le_one_iff,
      algebraMapMembership, ← comapIffValuation_17 W (c0 i0 hi0Impl)]
    exact hmax i hi
  have normLeDeriv : valueEqZero_27.V.valuation (a i0 / algebraMap K L (c i0)) = 1 := by
    rw [map_div₀, hc i0, div_self ((Valuation.ne_zero_iff _).2 toPNeZero)]
  have hF : ∀ i, a i / algebraMap K L (c i0) ∈ K⟮f⟯ := fun i =>
    div_mem (ha i) (IntermediateField.algebraMap_mem _ _)
  refine ⟨c i0, c0 i0 hi0Impl, fun i V hV => xMembership_24 h hW hf (hF i) hV0 hV (mvPolynomialEqSum i), i0, hi0Impl, fun V hV => ?_⟩
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (xMembership_24 h hW hf (hF i0) hV0 hV (mvPolynomialEqSum i0)))
    (not_lt.1 fun hl => ?_)
  have := valuationLtOne_101 h hW hf (hF i0) hV hV0 hl
  rw [normLeDeriv] at this; exact lt_irrefl _ this

end Arithmetic.FunctionFieldValuations.CoeAevalGenApplyValuationLeOneIffTheory

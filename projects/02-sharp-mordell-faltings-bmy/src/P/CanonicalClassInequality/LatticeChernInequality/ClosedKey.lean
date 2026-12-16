import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.Count

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace closedKey_3

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ρ : ℕ}

theorem reprEqZero_2 (e : Basis (Fin ρ) K W) {i j : Fin ρ} {z : W}
    (hz : z ∈ Submodule.span K (e '' {k | k < i})) (hj : i ≤ j) : e.repr z j = 0 := by
  rw [e.mem_span_image] at hz
  by_contra h
  exact absurd (hz (Finsupp.mem_support_iff.mpr h)) (not_lt.mpr hj)

theorem reprIdentity_2 (e : Basis (Fin ρ) K W) (S : Set W) (i : Fin ρ) (a : K) :
    (∃ z ∈ Submodule.span K (e '' {k | k < i}), a • e i + z ∈ S) ↔
      ∃ w ∈ S, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = a := by
  constructor
  · rintro ⟨z, hz, hw⟩
    refine ⟨_, hw, fun j hj => ?_, ?_⟩
    · simp [reprEqZero_2 e hz hj.le, hj.ne]
    · simp [reprEqZero_2 e hz le_rfl]
  · rintro ⟨w, hw, hupImpl, hi⟩
    refine ⟨w - a • e i, ?_, by simpa using hw⟩
    rw [e.mem_span_image]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    simp only [Set.mem_ofPred_eq]
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with h | h
    · exact hj (by simp [hupImpl j h, h.ne])
    · subst h
      exact hj (by simp [hi])

end closedKey_3

theorem closedKey_3 : ArithmeticCondition_291 := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ ρ G e o M memSpanImage
  have := hx.closed
  have hA : ∀ i : Fin ρ, {j | FinsuppSingleCondition o j i} = {j | j < i} := fun i => Set.ext fun j => memSpanImage j i
  have key : ∀ (V : ValuationSubring K) i a,
      (∃ z ∈ Submodule.span K (e '' {j | FinsuppSingleCondition o j i}), a • e i + z ∈ zModIff V 1 (G : Set W)) ↔
        TotalDegreeCondition_2 G e V i a := by
    intro V i a
    rw [hA i]
    refine (closedKey_3.reprIdentity_2 e (zModIff V 1 (G : Set W)) i a).trans ?_
    simp only [TotalDegreeCondition_2, iffHBoundToAddSubgroup, SetLike.mem_coe]
  have hSubmoduleEqBy_72 : ∀ i, e i ∉ Submodule.span K (e '' {j | FinsuppSingleCondition o j i}) := by
    intro i h
    rw [hA i, e.mem_span_image, e.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero] at h
    exact lt_irrefl i (h (Finset.mem_singleton_self i))
  have hMemSpanImage : MvPolynomialReflMoveIntegerCases L Ω o G e M ↔
      ∀ V, Over L Ω V → ∀ i a, TotalDegreeCondition_2 G e V i a ↔ V.valuation a ≤ logHeightLeFinrank_2 (M i) V := by
    constructor
    · intro h V hV i a
      rw [← key]
      exact (h i).2 V hV a
    · intro h i
      exact ⟨hSubmoduleEqBy_72 i, fun V hV a => (key V i a).trans (h V hV i a)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [hMemSpanImage]
    constructor
    · rintro ⟨hab, hle⟩ V hV i a
      obtain ⟨u, hu⟩ := appIdentity_2 (M i) V
      have hu0 := uNeZero hu
      have hvImpl := gEqZero.mp hu
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr hu0
      constructor
      · intro ha
        have h1 := (V.valuation_le_one_iff _).mpr (hle V hV i u a hu ha)
        calc V.valuation a = V.valuation (a / u) * V.valuation u := by
              rw [← map_mul, div_mul_cancel₀ a hu0]
          _ ≤ 1 * V.valuation u := mul_le_mul_left h1 _
          _ = logHeightLeFinrank_2 (M i) V := by rw [one_mul, hvImpl]
      · intro ha
        rw [← hvImpl] at ha
        have h1 : V.valuation (a / u) ≤ 1 := by
          rw [map_div₀, div_eq_mul_inv]
          calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left ha _
            _ = 1 := mul_inv_cancel₀ hvu
        obtain ⟨w, hw, hupImpl, hi⟩ := hab V hV i u hu
        refine ⟨(a / u) • w, iffHBoundToAddSubgroup.mpr (smulIff _ (by simpa using h1) (iffHBoundToAddSubgroup.mp hw)),
          fun j hj => by simp [hupImpl j hj], ?_⟩
        simp [hi, div_mul_cancel₀ a hu0]
    · intro h
      refine ⟨fun V hV i u hu => (h V hV i u).mpr (gEqZero.mp hu).le,
        fun V hV i u u' hu hu' => ?_⟩
      have h1 := (h V hV i u').mp hu'
      rw [← gEqZero.mp hu] at h1
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr (uNeZero hu)
      rw [← V.valuation_le_one_iff, map_div₀, div_eq_mul_inv]
      calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left h1 _
        _ = 1 := mul_inv_cancel₀ hvu
  · have hallImpl : ∀ i, e i ∈ Submodule.span K (G : Set W) := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        obtain ⟨u, hu0, hu⟩ := uNeValuation (M i) (⊤ : ValuationSubring K)
        obtain ⟨z, hz, hw⟩ := ((h i).2 ⊤ overValuationSubring_2 u).mpr hu.le
        have hzG : z ∈ Submodule.span K (G : Set W) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨j, hj, rfl⟩
          exact ih j ((memSpanImage j i).mp hj)
        have h2 : u • e i ∈ Submodule.span K (G : Set W) := by
          simpa using Submodule.sub_mem _ (yMemSubmodule_2 hw) hzG
        exact (Submodule.smul_mem_iff _ hu0).mp h2
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hallImpl i

end Arithmetic.Parshin.LatticeChernInequality

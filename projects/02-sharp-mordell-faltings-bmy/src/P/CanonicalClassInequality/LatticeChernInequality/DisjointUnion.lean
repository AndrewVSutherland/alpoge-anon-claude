import P.CanonicalClassInequality.WeightedNodeInequality.MemMapAddLe
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section Norm

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] {b : Valuation Ω ℝ≥0} {ν : Y → ℝ≥0}
  {U : Submodule Ω Y}

theorem valueEqZero_40 (h : PeriodPairMatrixPrimData b ν U) : ν 0 = 0 := let ⟨_, _, _, h⟩ := h; h.toFunEqZero

theorem symEq (h : PeriodPairMatrixPrimData b ν U) (c : Ω) {φ : Y} (hφ : φ ∈ U) : ν (c • φ) = b c * ν φ := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact h.smul c hφ

theorem addIdentity_8 (h : PeriodPairMatrixPrimData b ν U) {φ ψ : Y} (hφ : φ ∈ U) (hψ : ψ ∈ U) {r : ℝ≥0} (h1 : ν φ ≤ r) (h2 : ν ψ ≤ r) :
    ν (φ + ψ) ≤ r := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact (h.add_memInProof hφ hψ).trans (sup_le h1 h2)

theorem sumLeR (h : PeriodPairMatrixPrimData b ν U) {ι : Type} (s : Finset ι) {φ : ι → Y} {r : ℝ≥0} (hφ : ∀ i ∈ s, φ i ∈ U ∧ ν (φ i) ≤ r) :
    ν (∑ i ∈ s, φ i) ≤ r :=
  (Finset.sum_induction φ (fun z => z ∈ U ∧ ν z ≤ r) (fun _ _ a c => ⟨add_mem a.1 c.1, addIdentity_8 h a.1 c.1 a.2 c.2⟩)
    ⟨zero_mem _, by simp [valueEqZero_40 h]⟩ hφ).2

theorem cDistinct_5 (h : PeriodPairMatrixPrimData b ν U) {φ : Y} (hφ : φ ∈ U) (h0 : φ ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ b c = ν φ := by
  obtain ⟨r, e, rfl, h⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hφ
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (by simp [hn])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => b (a i)
  refine ⟨a j, fun e0 => hi ?_, by rw [h, hj]⟩
  have := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [hj, e0] at this
  simpa using this

theorem valuationBound_37 {Y' : Type} [AddCommGroup Y'] [Module Ω Y'] (f : Y →ₗ[Ω] Y') {φ : Y} (hφ : φ ∈ U) :
    adjoinRootMaximalIdeal ν f U (f φ) ≤ ν φ :=
  csInf_le' ⟨φ, hφ, rfl, rfl⟩

end Norm

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]

theorem FinsuppSingleCondition.notLtIrrefl (o : monomialOrder σ) (i : σ) : ¬FinsuppSingleCondition o i i := lt_irrefl _

theorem FinsuppSingleCondition.trans {o : monomialOrder σ} {i j k : σ} (h : FinsuppSingleCondition o i j) (h' : FinsuppSingleCondition o j k) : FinsuppSingleCondition o i k := lt_trans h h'

theorem FinsuppSingleCondition.disjointUnionImpl (o : monomialOrder σ) {i j : σ} (h : i ≠ j) : FinsuppSingleCondition o i j ∨ FinsuppSingleCondition o j i :=
  lt_or_gt_of_ne fun e => h (Finsupp.single_left_injective one_ne_zero (o.toSyn.injective e))

theorem univGt_9 [IsAlgClosed K] [Fintype σ] (o : monomialOrder σ) (e : Basis σ K W) (S : σ → Finset K) (h : ∀ i, rootsInProof (S i)) :
    MvPolynomialReflMoveIntegerCases L Ω o (Finset.univ.biUnion fun i => (S i).image (· • e i)) e fun i => isAlgClosedIsLocalRing K (S i) := fun i => by
  have k : ∀ z ∈ Submodule.span K (e '' {j | FinsuppSingleCondition o j i}), e.coord i z = 0 := fun z hz => by
    have := (e.mem_span_image).mp hz
    by_contra hn
    exact FinsuppSingleCondition.notLtIrrefl o i (this (Finsupp.mem_support_iff.mpr hn))
  refine ⟨fun hi => by simpa using k _ hi, fun V _ a => ⟨fun ⟨z, hz, hm⟩ => ?_, fun ha => ⟨0, zero_mem _, ?_⟩⟩⟩
  · have := valuationLeMul_3 (γ' := logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (S i)) V) ?_ (specIffTop (e.coord i) hm)
    · rw [map_add, k z hz] at this
      simpa using this
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ S j, s • e j = g := by simpa using hg
      by_cases hj : j = i
      · subst hj; simpa using valuationBound_27 (h j) V hs
      · simp [hj]
  · obtain ⟨s, hs, mvPolynomialSubring⟩ := valuationIdentity_27 (K := K) (h i) V
    have es' : V.valuation s = logHeightLeFinrank_2 (isAlgClosedIsLocalRing K (S i)) V := mvPolynomialSubring
    have s0 : s ≠ 0 := fun e0 => valueNeZero_25 _ V (by rw [← es', e0, map_zero])
    have : a • e i + 0 = (a / s) • s • e i := by rw [smul_smul, div_mul_cancel₀ _ s0, add_zero]
    rw [this]
    refine addSubgroupSubsetClosureMem (by simpa using ⟨i, s, hs, rfl⟩) ?_
    rwa [map_div₀, es', div_le_one₀ (valuePos_32 _ V)]

end Arithmetic.Parshin.LatticeChernInequality

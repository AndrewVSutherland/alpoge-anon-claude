import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

namespace SubmoduleSpanCondition_30

open Module FunctionFieldCurves
open scoped NNReal Classical

variable {Ω F : Type} {ρ : ℕ}

def cardInProof_104 (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) : Fin (mvPolynomialSubring d).card → Fin ρ → Ω := fun j => ((mvPolynomialSubring d).equivFin.symm j : Fin ρ → Ω)

theorem cardInProof_111 (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) (j : Fin (mvPolynomialSubring d).card) : cardInProof_104 d j ∈ (mvPolynomialSubring d : Set (Fin ρ → Ω)) :=
  ((mvPolynomialSubring d).equivFin.symm j).2

theorem rangeCard_4 (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) : Set.range (cardInProof_104 d) = (mvPolynomialSubring d : Set (Fin ρ → Ω)) := by
  ext v
  constructor
  · rintro ⟨j, rfl⟩
    exact cardInProof_111 d j
  · intro hvImpl
    exact ⟨(mvPolynomialSubring d).equivFin ⟨v, hvImpl⟩, by simp [cardInProof_104]⟩

variable {L : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {n : ℕ}

def univSup (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) (b : Valuation Ω ℝ≥0) (a : Fin n → Ω) : ℝ≥0 :=
  (d.sup fun i => b i.c) * Finset.univ.sup fun j => b (a j)

theorem finsuppIdentity_7 (a : Fin n → Ω) : ∑ j, a j • (Pi.single j 1 : Fin n → Ω) = a := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem mulIdentity_1516 (c : Ω) (a : Fin n → Ω) :
    ∑ j, a j • (c • Pi.single j 1 : Fin n → Ω) = fun k => a k * c := by
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem valuationDistinct_3 (b : Valuation Ω ℝ≥0) {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    ∃ i ∈ d, (d.sup fun i => b i.c) = b i.c ∧ i.c ≠ 0 := by
  obtain ⟨i₁, hi₁, hc₁⟩ := hc
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup d ⟨i₁, hi₁⟩ fun i => b i.c
  refine ⟨i, hi, he, fun h0 => ?_⟩
  have h1 : b i₁.c ≤ d.sup fun i => b i.c := Finset.le_sup (f := fun i => b i.c) hi₁
  rw [he, h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h1
  exact hc₁ h1

theorem univSup_17 (b : Valuation Ω ℝ≥0) {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    PeriodPairMatrixPrimData b (univSup (n := n) d b) ⊤ := by
  obtain ⟨i, -, he, hi⟩ := valuationDistinct_3 b hc
  refine ⟨n, fun j => i.c⁻¹ • Pi.single j 1, ?_, ?_⟩
  · refine Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2
      ⟨fun j => a j * i.c, ?_⟩
    rw [mulIdentity_1516]
    funext k
    simp [mul_assoc, mul_inv_cancel₀ hi]
  · intro a
    rw [mulIdentity_1516, univSup, he, NNReal.mul_finset_sup]
    refine Finset.sup_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_left_comm, mul_inv_cancel₀ ((Valuation.ne_zero_iff b).2 hi), mul_one]

theorem univSupGt (aevalEqZero : BothOffVData L t) {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hc : ∃ i ∈ d, i.c ≠ 0) :
    SubmoduleSpanCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => univSup (n := n) d b.1) ⊤ := by
  refine ⟨fun b => univSup_17 b.1 hc, ?_⟩
  obtain ⟨N, -, hN, -⟩ := aevalEqZero.level GenElimCondition.numberFieldEqOne (d.image ExplicitConstantsFormCarrier.c)
  refine ⟨N, n, fun j => Pi.single j 1, ?_, ?_, ?_⟩
  · exact Submodule.eq_top_iff'.2 fun a => (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨a, finsuppIdentity_7 a⟩
  · intro γ b b' hm a
    simp only [finsuppIdentity_7, univSup]
    congr 1
    · refine Finset.sup_congr rfl fun i hi => ?_
      rw [show b'.1 i.c = b.1 (γ i.c) from hm i.c,
        show γ i.c = i.c from γ.commutes ⟨i.c, hN _ (Finset.mem_image_of_mem _ hi)⟩]
    · exact Finset.sup_congr rfl fun j _ => hm (a j)
  · refine hNNInProof (oneNeZeroMem aevalEqZero (d.image ExplicitConstantsFormCarrier.c)) fun b hb a => ?_
    obtain ⟨i, hi, -, hi0Impl⟩ := valuationDistinct_3 b.1 hc
    have h2 : b.1 i.c = 1 := (hb _ (Finset.mem_image_of_mem _ hi)).2 hi0Impl
    have h1 : (d.sup fun i => b.1 i.c) = 1 := le_antisymm
      (Finset.sup_le fun i' hi' => (hb _ (Finset.mem_image_of_mem _ hi')).1)
      (h2.symm.le.trans (Finset.le_sup (f := fun i => b.1 i.c) hi))
    simp only [finsuppIdentity_7, univSup, h1, one_mul]

theorem valuationBound_37 {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] (ν : V → ℝ≥0)
    (f : V →ₗ[Ω] V') (a : V) : adjoinRootMaximalIdeal ν f ⊤ (f a) ≤ ν a :=
  csInf_le (OrderBot.bddBelow _) ⟨a, Submodule.mem_top, rfl, rfl⟩

end SubmoduleSpanCondition_30

open FunctionFieldCurves SubmoduleSpanCondition_30 in
theorem unfoldMean : GroundConditionCondition_5 := by
  intro k
  unfold SubmoduleSpanCondition_30 NodalReduction.ArithmeticCondition_49
  intro L Ω _ _ _ t hb F ρ d hc hs
  have aevalEqZero := k.meanInProof hb
  set f := Fintype.linearCombination Ω (cardInProof_104 d) with hf
  have hr : (⊤ : Submodule Ω (Fin (mvPolynomialSubring d).card → Ω)).map f = ⊤ := by
    rw [Submodule.map_top, hf, Fintype.range_linearCombination, rangeCard_4, hs]
  have hμ : SubmoduleSpanCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => univSup (n := (mvPolynomialSubring d).card) d b.1) ⊤ := univSupGt aevalEqZero hc
  have hq := ((k.spanRange_3.degree L Ω t hb (Fin (mvPolynomialSubring d).card → Ω) (Fin ρ → Ω) (Fin ρ → Ω)).parEqShift _ f ⊤ hμ).1
  rw [hr] at hq
  refine ⟨fun b => adjoinRootMaximalIdeal (univSup d b.1) f ⊤, hq, fun b v => ?_⟩
  constructor
  · intro (h : adjoinRootMaximalIdeal (univSup d b.1) f ⊤ v ≤ 1) i hi
    obtain ⟨a, -, ha, he⟩ := ((k.spanRange_3.norm Ω _ (Fin ρ → Ω) b.1).realInProof_16 (univSup d b.1) f ⊤
      (hμ.1 b)).2 v (hr ▸ Submodule.mem_top)
    have hle : ∀ j, b.1 (i.c * a j) ≤ 1 := fun j => by
      refine le_trans ?_ (he ▸ h)
      rw [map_mul, univSup]
      exact mul_le_mul' (Finset.le_sup (f := fun i => b.1 i.c) hi)
        (Finset.le_sup (f := fun j => b.1 (a j)) (Finset.mem_univ j))
    have hvImpl : i.c • v = ∑ j, (⟨i.c * a j, hle j⟩ : b.1.integer) • cardInProof_104 d j := by
      rw [← ha, hf, Fintype.linearCombination_apply, Finset.smul_sum]
      simp [Subring.smul_def, smul_smul]
    rw [hvImpl]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (cardInProof_111 d j))
  · intro h
    obtain ⟨i, hi, he, hi0Impl⟩ := valuationDistinct_3 b.1 hc
    have hm := h i hi
    rw [← rangeCard_4, Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨o, ho⟩ := hm
    simp only [Subring.smul_def] at ho
    have hfaImpl : f (fun j => i.c⁻¹ * o j) = v := by
      rw [hf, Fintype.linearCombination_apply]
      simp_rw [← smul_smul]
      rw [← Finset.smul_sum, ho, smul_smul, inv_mul_cancel₀ hi0Impl, one_smul]
    have hC : b.1 i.c ≠ 0 := (Valuation.ne_zero_iff _).2 hi0Impl
    rw [← hfaImpl]
    refine (valuationBound_37 _ f _).trans ?_
    rw [univSup, he]
    calc b.1 i.c * Finset.univ.sup (fun j => b.1 (i.c⁻¹ * o j)) ≤ b.1 i.c * (b.1 i.c)⁻¹ := by
          refine mul_le_mul' le_rfl (Finset.sup_le fun j _ => ?_)
          rw [map_mul, map_inv₀]
          exact mul_le_of_le_one_right' ((Valuation.mem_integer_iff _ _).1 (o j).2)
      _ = 1 := mul_inv_cancel₀ hC

end Arithmetic.Parshin.CanonicalClassInequality

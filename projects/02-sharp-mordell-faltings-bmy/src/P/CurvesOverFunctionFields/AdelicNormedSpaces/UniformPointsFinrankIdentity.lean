import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis
import P.CurvesOverFunctionFields.AdelicNormedSpaces.SubmoduleIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SumSmulSumUnivSuccTheory

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν ν' : V → ℝ≥0}

theorem submoduleIdentity_215 {n : ℕ}
    (ih : ∀ e f : Fin n → V, UnivSupCondition b ν e → UnivSupCondition b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        UnivSupCondition b ν E ∧ UnivSupCondition b ν' fun i => C i • E i)
    (e f : Fin (n + 1) → V) (g : Fin (n + 1) → Fin (n + 1) → Ω) (he : UnivSupCondition b ν e) (hf : UnivSupCondition b ν' f)
    (hfg : ∀ i, f i = ∑ j, g i j • e j) (hmax : ∀ i j, b (g i j) ≤ b (g 0 0)) (h0 : g 0 0 ≠ 0) :
    ∃ (E : Fin (n + 1) → V) (C : Fin (n + 1) → Ω),
      Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        UnivSupCondition b ν E ∧ UnivSupCondition b ν' fun i => C i • E i := by
  have hb0Impl : 0 < b (g 0 0) := (Valuation.pos_iff b).mpr h0
  have hq : ∀ i j, b (g i j / g 0 0) ≤ 1 := fun i j => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax i j) hb0Impl.le
  have heImpl : UnivSupCondition b ν (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (e 0) fun j : Fin n => e j.succ : Fin (n + 1) → V) = e := Fin.cons_self_tail e
    rwa [h1]
  have hf' : UnivSupCondition b ν' (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) := by
    have h1 : (Fin.cons (f 0) fun j : Fin n => f j.succ : Fin (n + 1) → V) = f := Fin.cons_self_tail f
    rwa [h1]
  set u := e 0 + ∑ j : Fin n, (g 0 j.succ / g 0 0) • e j.succ with starProjectionInProof
  have coefficientNormInProof := UnivSupCondition.consInProof_12 heImpl (t := fun j : Fin n => g 0 j.succ / g 0 0) fun j => hq 0 j.succ
  have hT2Impl := UnivSupCondition.consInProof_9 hf' (t := fun i : Fin n => -(g i.succ 0 / g 0 0)) fun i => by
    rw [Valuation.map_neg]; exact hq i.succ 0
  set fs : Fin n → V := fun i => f i.succ + -(g i.succ 0 / g 0 0) • f 0 with hmonoInProof_4
  set mvPolynomialSubring : Fin n → V := fun j => e j.succ with succInProof_16
  have hu : g 0 0 • u = f 0 := by
    rw [hfg 0, Fin.sum_univ_succ, starProjectionInProof, smul_add, Finset.smul_sum]
    simp only [smul_smul, mul_div_cancel₀ _ h0]
  have hmem : ∀ i, fs i ∈ Submodule.span Ω (Set.range mvPolynomialSubring) := by
    intro i
    have hc : g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0) = 0 := by
      rw [smul_smul, ← add_smul, neg_mul, div_mul_cancel₀ _ h0, add_neg_cancel, zero_smul]
    have hsum : ∀ c : Fin n → Ω, ∑ j : Fin n, c j • e j.succ ∈ Submodule.span Ω (Set.range mvPolynomialSubring) := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx : fs i = (g i.succ 0 • e 0 + -(g i.succ 0 / g 0 0) • (g 0 0 • e 0)) +
        (∑ j : Fin n, g i.succ j.succ • e j.succ + -(g i.succ 0 / g 0 0) • ∑ j : Fin n, g 0 j.succ • e j.succ) := by
      rw [hmonoInProof_4]
      simp only
      rw [hfg, hfg, Fin.sum_univ_succ, Fin.sum_univ_succ, smul_add]
      abel
    rw [hx, hc, zero_add]
    exact Submodule.add_mem _ (hsum _) (Submodule.smul_mem _ _ (hsum _))
  have uniformPoints : UnivSupCondition b ν mvPolynomialSubring := UnivSupCondition.computableGtTail heImpl
  have hfsImpl : UnivSupCondition b ν' fs := UnivSupCondition.computableGtTail hT2Impl
  have hspanImpl : Submodule.span Ω (Set.range fs) = Submodule.span Ω (Set.range mvPolynomialSubring) :=
    submoduleIdentity_128 hfsImpl.linearIndependentGtPow uniformPoints.linearIndependentGtPow hmem
  obtain ⟨E', C', hEvalDistinct_4, hUniformPointsHspan_2, hUniformPointsHspan⟩ := ih mvPolynomialSubring fs uniformPoints hfsImpl hspanImpl
  have consSelfTail : UnivSupCondition b ν (Fin.cons u E' : Fin (n + 1) → V) := UnivSupCondition.consInProof_17 coefficientNormInProof hUniformPointsHspan_2 hEvalDistinct_4
  have hCE : (fun i => (Fin.cons (g 0 0) C' : Fin (n + 1) → Ω) i • (Fin.cons u E' : Fin (n + 1) → V) i) =
      Fin.cons (f 0) fun i => C' i • E' i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hu
    · simp
  refine ⟨Fin.cons u E', Fin.cons (g 0 0) C', ?_, consSelfTail, ?_⟩
  · refine submoduleIdentity_128 consSelfTail.linearIndependentGtPow he.linearIndependentGtPow fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
        (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
    · simp only [Fin.cons_succ]
      have h1 : E' i ∈ Submodule.span Ω (Set.range mvPolynomialSubring) := hEvalDistinct_4 ▸ Submodule.subset_span ⟨i, rfl⟩
      exact Submodule.span_mono (Set.range_comp_subset_range Fin.succ e) h1
  · rw [hCE]
    refine UnivSupCondition.consInProof_17 (x := fs) hT2Impl hUniformPointsHspan ?_
    refine submoduleIdentity_128 hUniformPointsHspan.linearIndependentGtPow hfsImpl.linearIndependentGtPow fun i => ?_
    rw [hspanImpl, ← hEvalDistinct_4]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem polynomialNeNum (n : ℕ) :
    ∀ e f : Fin n → V, UnivSupCondition b ν e → UnivSupCondition b ν' f →
      Submodule.span Ω (Set.range f) = Submodule.span Ω (Set.range e) →
      ∃ (E : Fin n → V) (C : Fin n → Ω), Submodule.span Ω (Set.range E) = Submodule.span Ω (Set.range e) ∧
        UnivSupCondition b ν E ∧ UnivSupCondition b ν' fun i => C i • E i := by
  induction n with
  | zero =>
    intro e f he hf _
    refine ⟨e, fun _ => 0, rfl, he, ?_⟩
    have h1 : (fun i : Fin 0 => (0 : Ω) • e i) = f := funext fun i => i.elim0
    rw [h1]
    exact hf
  | succ n ih =>
    intro e f he hf hs
    have hmem : ∀ i, f i ∈ Submodule.span Ω (Set.range e) := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
    choose g hg using fun i => UnivSupCondition.yMemSubmodule_2 (f i) (hmem i)
    obtain ⟨⟨k, l⟩, -, existsDenCast⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin (n + 1) × Fin (n + 1) => b (g p.1 p.2)) Finset.univ_nonempty
    have h0 : g k l ≠ 0 := by
      intro h
      have hz : ∀ j, g 0 j = 0 := fun j => (Valuation.zero_iff b).mp
        (le_antisymm ((existsDenCast (0, j) (Finset.mem_univ _)).trans (by rw [h, Valuation.map_zero])) (by positivity))
      have h1 := hf.apply 0
      rw [hg 0] at h1
      simp only [hz, zero_smul, Finset.sum_const_zero] at h1
      rw [hf.toFunEqZero] at h1
      exact zero_ne_one h1
    let σ := Equiv.swap (0 : Fin (n + 1)) k
    let τ := Equiv.swap (0 : Fin (n + 1)) l
    have hrange : Set.range (e ∘ τ) = Set.range e := τ.surjective.range_comp e
    obtain ⟨E, C, hE, consSelfTail, hOneIdentity_19⟩ := submoduleIdentity_215 ih (e ∘ τ) (f ∘ σ) (fun i j => g (σ i) (τ j))
      (UnivSupCondition.algebraicNumbers_2 he τ) (UnivSupCondition.algebraicNumbers_2 hf σ)
      (fun i => by
        simp only [Function.comp_apply]
        rw [hg (σ i)]
        exact (Equiv.sum_comp τ fun j => g (σ i) j • e j).symm)
      (fun i j => by
        simp only [σ, τ, Equiv.swap_apply_left]
        exact existsDenCast (σ i, τ j) (Finset.mem_univ _))
      (by simpa [σ, τ] using h0)
    exact ⟨E, C, hE.trans (by rw [hrange]), consSelfTail, hOneIdentity_19⟩

theorem dropEqSum {r : ℕ} {W : Submodule Ω V} {E : Fin r → V} {C : Fin r → Ω} (consSelfTail_2 : ValuationMatrixCondition_3)
    (hE : Submodule.span Ω (Set.range E) = W) (consSelfTail : UnivSupCondition b ν E) (hOneIdentity_19 : UnivSupCondition b ν' fun i => C i • E i) :
    drop ν ν' W = ∑ i, logLeNatAbs (b (C i)) := by
  have : FiniteDimensional Ω W := PeriodPairMatrixPrimData.instFiniteDimensionalFractionRing ⟨r, E, hE, consSelfTail⟩
  have hC0Impl : ∀ i, C i ≠ 0 := by
    intro i hi
    have h1 := hOneIdentity_19.apply i
    simp only [hi, zero_smul] at h1
    rw [hOneIdentity_19.toFunEqZero] at h1
    exact zero_ne_one h1
  let τ := finCongr (PeriodPairMatrixPrimData.finrankIdentity_3 consSelfTail hE)
  have hEImpl : Submodule.span Ω (Set.range (E ∘ τ)) = W := by
    rw [τ.surjective.range_comp E, hE]
  have hm : ∀ i, algebraMapIdentity W i ∈ Submodule.span Ω (Set.range (E ∘ τ)) := fun i => by
    rw [hEImpl]; exact framePreMembership W i
  choose G' hG using fun i => UnivSupCondition.yMemSubmodule_2 (algebraMapIdentity W i) (hm i)
  let G : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := G'
  have hv1 : integralIdentity Ω ν (algebraMapIdentity W) = b G.det := by
    rw [show algebraMapIdentity W = fun i => ∑ j, G i j • (E ∘ τ) j from funext hG]
    exact consSelfTail_2 Ω V b ν _ (E ∘ τ) G (UnivSupCondition.algebraicNumbers_2 consSelfTail τ)
  let D : Matrix (Fin (finrank Ω W)) (Fin (finrank Ω W)) Ω := Matrix.diagonal fun j => (C (τ j))⁻¹
  have hv2Impl : integralIdentity Ω ν' (algebraMapIdentity W) = b (G * D).det := by
    have h1 : algebraMapIdentity W = fun i => ∑ j, (G * D) i j • ((fun i => C i • E i) ∘ τ) j := by
      funext i
      rw [hG i]
      refine Finset.sum_congr rfl fun j _ => ?_
      show G' i j • E (τ j) = (G * Matrix.diagonal fun j => (C (τ j))⁻¹) i j • (C (τ j) • E (τ j))
      rw [smul_smul, Matrix.mul_diagonal, mul_assoc, inv_mul_cancel₀ (hC0Impl _), mul_one]
    rw [h1]
    exact consSelfTail_2 Ω V b ν' _ ((fun i => C i • E i) ∘ τ) (G * D) (UnivSupCondition.algebraicNumbers_2 hOneIdentity_19 τ)
  have hG0Impl : G.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hw0 (funext (Fintype.linearIndependent_iff.mp (linearIndependentEqW W).1 w ?_))
    simp_rw [hG, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hw j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
    rw [hj, zero_smul]
  have hbG : b G.det ≠ 0 := (Valuation.ne_zero_iff b).mpr hG0Impl
  have hP : ∀ j ∈ Finset.univ, b (C (τ j))⁻¹ ≠ 0 := fun j _ =>
    (Valuation.ne_zero_iff b).mpr (inv_ne_zero (hC0Impl _))
  unfold drop
  rw [hv1, hv2Impl, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_prod, mulBoundInProof_5 hbG
    (Finset.prod_ne_zero_iff.mpr hP), prodEqSum _ _ hP]
  simp only [map_inv₀, logInvEq, Finset.sum_neg_distrib, sub_add_cancel_left, neg_neg]
  exact Equiv.sum_comp τ fun i => logLeNatAbs (b (C i))

end SumSmulSumUnivSuccTheory

open SumSmulSumUnivSuccTheory in
theorem uniformPointsFinrankIdentity : ModelConditionCondition_20 := by
  intro _ consSelfTail_2 Ω V _ _ _ b ν ν' W hν hν'
  obtain ⟨r, e, uniformPoints, hAppendIdentity⟩ := hν
  obtain ⟨r', f, hfsImpl, hAppendIdentity_3⟩ := hν'
  obtain rfl : r' = r := (PeriodPairMatrixPrimData.finrankIdentity_3 hAppendIdentity_3 hfsImpl).symm.trans (PeriodPairMatrixPrimData.finrankIdentity_3 hAppendIdentity uniformPoints)
  obtain ⟨E, C, hE, consSelfTail, hOneIdentity_19⟩ := polynomialNeNum r' e f hAppendIdentity hAppendIdentity_3 (hfsImpl.trans uniformPoints.symm)
  exact ⟨r', E, C, hE.trans uniformPoints, consSelfTail, hOneIdentity_19, dropEqSum consSelfTail_2 (hE.trans uniformPoints) consSelfTail hOneIdentity_19⟩

end Arithmetic.FunctionFieldCurves

import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition3
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

noncomputable section
namespace Arithmetic.ErrSizeTheory
open AbcStatement NumberField Module Arithmetic.V Arithmetic.V.SharpForm Arithmetic.CompleteVarieties

namespace DepthCondition_3

theorem valuationEqUnder {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {x : K} (hx : x ∈ z.A) (n : ℕ) :
    z.val (x ^ n) = z.val x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, SharpForm.valuationEqOne]
  | succ n ih => rw [pow_succ, pow_succ, SharpForm.algebraMapInProof_2 z (pow_mem hx n) hx, ih]

theorem eqOrNeInvZeroEq {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ := by
  have h := SharpForm.algebraMapInProof_2 z hx hx'
  rw [mul_inv_cancel₀ h0, SharpForm.valuationEqOne] at h
  exact (eq_inv_of_mul_eq_one_right h.symm)

section Norms
variable (hPL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
include hPL

theorem normEqOne : w.norm 1 = 1 := by
  obtain ⟨hm, -⟩ := hPL F
  have h := (hm w 1 1).1
  have h0 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero ((hm w 1 1).2.2.2.1.mp h0)
  rw [mul_one] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

theorem normEqOfFn (x : F) (n : ℕ) : w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, normEqOne hPL]
  | succ n ih => rw [pow_succ, pow_succ, ((hPL F).1 w _ _).1, ih]

theorem unfoldLeRflLe_3 {ι : Type} (x : ι → F) : normNormFinrank w x ≤ w.logNorm := by
  unfold normNormFinrank
  split_ifs
  · exact le_rfl
  · exact ((hPL F).2.1 w 1 1).2.2.1

end Norms

theorem logBound_353 {A j J hi H B : ℝ} {num den : ℕ} (hA : 0 < A) (hj : 0 < j) (hJImpl : 0 ≤ J)
    (hhi : 0 ≤ hi) (hH : hi ≤ H) (hB : 1 ≤ B) (hden : 1 ≤ den)
    (h : 1 ≤ B * ((A * j⁻¹) ^ den * hi ^ num * J ^ den)) :
    -Real.log A - (num / den : ℝ) * Real.log H + Real.log j ≤ Real.log J + Real.log B := by
  have hB0 : 0 < B := by linarith
  have hprodImpl : 0 < (A * j⁻¹) ^ den * hi ^ num * J ^ den := by
    by_contra hle
    have := not_lt.mp hle
    nlinarith
  have hJ0Impl : 0 < J := by
    rcases hJImpl.lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_pow (by omega), mul_zero] at hprodImpl
      exact absurd hprodImpl (lt_irrefl 0)
  have hNatDegreeEqNatDegreeComp : 0 < hi ^ num := by
    rcases (pow_nonneg hhi num).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero, zero_mul] at hprodImpl
      exact absurd hprodImpl (lt_irrefl 0)
  have hji : 0 < j⁻¹ := inv_pos.2 hj
  have differentiableOnEqExp := Real.log_le_log one_pos h
  rw [Real.log_one, Real.log_mul hB0.ne' hprodImpl.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hNatDegreeEqNatDegreeComp.ne', Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul hA.ne' hji.ne', Real.log_inv] at differentiableOnEqExp
  have hnum : (num : ℝ) * Real.log hi ≤ num * Real.log H := by
    rcases Nat.eq_zero_or_pos num with h0 | h0
    · simp [h0]
    · have hi0Impl : 0 < hi := by
        rcases hhi.lt_or_eq with h' | h'
        · exact h'
        · rw [← h', zero_pow h0.ne'] at hNatDegreeEqNatDegreeComp
          exact absurd hNatDegreeEqNatDegreeComp (lt_irrefl 0)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hi0Impl hH) (Nat.cast_nonneg _)
  have hd : (1 : ℝ) ≤ den := by exact_mod_cast hden
  have hd0Impl : (0 : ℝ) < den := by linarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hdB : Real.log B ≤ den * Real.log B := by nlinarith
  have expand : (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den =
      den * Real.log J + den * Real.log B + den * Real.log A + num * Real.log H - den * Real.log j := by
    field_simp
    ring
  have hmainImpl : 0 ≤ (Real.log J + Real.log B - (-Real.log A - (num / den : ℝ) * Real.log H + Real.log j)) * den := by
    rw [expand]
    nlinarith
  have := (mul_nonneg_iff_of_pos_right hd0Impl).1 hmainImpl
  linarith

end DepthCondition_3

open DepthCondition_3 in
theorem hPdimTHcard_2 : DepthCondition_3 := by
  intro hPL injectiveAlgebraMap_25 hPdimT F _ _ 𝒢 a L s r Φ t φ κ c h j w N pNat_3 hfin hcard hreg ht hφ hκ algOfSize_108 hcountInProof_3 hw
  classical
  obtain ⟨hm, hbdImpl, -⟩ := hPL F
  have hpos : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (hm w x x).2.2.1 (Ne.symm fun h0 => hx ((hm w x x).2.2.2.1.mp h0))
  have hPowEqMatrix : ∀ f, 𝒢.CoeffEvalCondition 2 L f → (f ≠ 0 → 𝒢.z.val f ≠ 0) ∧ 𝒢.CoeffEvalCondition 2 (L + 1) f⁻¹ := fun f hf =>
    (injectiveAlgebraMap_25 F 𝒢 a 2 L).2.2.2.2.1 f pNat_3 hf
  obtain ⟨⟨l₀, hl₀⟩, overInProof_24⟩ := hcountInProof_3
  have : Nonempty (Fin r) := ⟨l₀⟩
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => w.norm (𝒢.z.val (j l)))
    ⟨l₀, Finset.mem_univ _⟩
  have hNormIdentity_15 : 0 < w.norm (𝒢.z.val (j l₀)) := hpos _ ((hPowEqMatrix _ (hreg _ (algOfSize_108 l₀).2)).1 hl₀)
  have hjl : j l ≠ 0 := by
    intro h0
    have := hl l₀ (Finset.mem_univ _)
    rw [h0, SharpForm.valueEqZero_2, ((hm w 0 0).2.2.2.1).mpr rfl] at this
    linarith
  have hNormIdentity_19 : (⨆ l', w.norm (𝒢.z.val (j l'))) = w.norm (𝒢.z.val (j l)) :=
    le_antisymm (ciSup_le fun l' => hl l' (Finset.mem_univ _))
      (le_ciSup (f := fun l' => w.norm (𝒢.z.val (j l'))) (Set.finite_range _).bddAbove l)
  let β := {x : 𝒢.K // x ∈ Φ ∧ ∃ (u : Fin 𝒢.s → 𝒢.K) (i : Fin r),
    x = (κ / (φ * j l)) ^ c.den * h i ^ c.num * matrixDet_2 𝒢.D u ^ c.den ∧ (∀ e, u e ∈ Φ) ∧ matrixDet_2 𝒢.D u ∈ Φ}
  haveI := hfin.to_subtype
  have hinj : Function.Injective fun x : β => (⟨x.1, x.2.1⟩ : Φ) := by
    intro x y hxy
    apply Subtype.ext
    have := congrArg (fun p : Φ => (p : 𝒢.K)) hxy
    simpa using this
  haveI : Finite β := Finite.of_injective _ hinj
  letI : Fintype β := Fintype.ofFinite β
  have hβ : Fintype.card β ≤ Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective _ hinj
  obtain ⟨⟨bv, hBoundedDegreeIdentity_10, u, i, rfl, hHPdimT_4, hPowerSeriesEqIdeal⟩, hb0Impl, hle⟩ := hPdimT F (Fin s) β 𝒢 a L t (fun x : β => x.1) pNat_3
    (by rw [Fintype.card_fin]; omega) (fun i => hreg _ (ht i)) (fun x => hreg _ x.2.1)
    (fun O hO => by
      obtain ⟨u, i, hu, hJImpl, hb, hvImpl⟩ := overInProof_24 l hjl O hO
      exact ⟨⟨_, hb, u, i, rfl, hu, hJImpl⟩, hvImpl⟩) w N hw
  have hden := c.den_pos
  have hJ0Impl : matrixDet_2 𝒢.D u ≠ 0 := fun h0 => hb0Impl (by simp only; rw [h0, zero_pow hden.ne', mul_zero])
  have hConstantCoeffEqZero : φ ≠ 0 := fun h0 => hb0Impl (by simp only; rw [h0, zero_mul, div_zero, zero_pow hden.ne', zero_mul, zero_mul])
  have hValueNonneg_22 : κ ≠ 0 := fun h0 => hb0Impl (by simp only; rw [h0, zero_div, zero_pow hden.ne', zero_mul, zero_mul])
  have hA : ∀ f ∈ Φ, f ∈ 𝒢.z.A := fun f hf => (hreg f hf).1
  have hInjectiveEqMvPolynomial : φ⁻¹ ∈ 𝒢.z.A := ((hPowEqMatrix φ (hreg φ hφ)).2).1
  have hji : (j l)⁻¹ ∈ 𝒢.z.A := ((hPowEqMatrix _ (hreg _ (algOfSize_108 l).2)).2).1
  have hIdealIdentity_9 := hA κ hκ
  have hφA := hA φ hφ
  have hMvPolynomialLeMax := hA _ (algOfSize_108 l).2
  have submoduleSubfield_5 := hA _ (algOfSize_108 i).1
  have hJA := hA _ hPowerSeriesEqIdeal
  have hq : κ / (φ * j l) = κ * φ⁻¹ * (j l)⁻¹ := by rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
  have hqA : κ * φ⁻¹ * (j l)⁻¹ ∈ 𝒢.z.A := mul_mem (mul_mem hIdealIdentity_9 hInjectiveEqMvPolynomial) hji
  have hbv : 𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * matrixDet_2 𝒢.D u ^ c.den) =
      (𝒢.z.val κ / 𝒢.z.val φ * (𝒢.z.val (j l))⁻¹) ^ c.den * 𝒢.z.val (h i) ^ c.num *
        𝒢.z.val (matrixDet_2 𝒢.D u) ^ c.den := by
    rw [hq, SharpForm.algebraMapInProof_2 _ (mul_mem (pow_mem hqA _) (pow_mem submoduleSubfield_5 _)) (pow_mem hJA _),
      SharpForm.algebraMapInProof_2 _ (pow_mem hqA _) (pow_mem submoduleSubfield_5 _), DepthCondition_3.valuationEqUnder _ hqA,
      DepthCondition_3.valuationEqUnder _ submoduleSubfield_5, DepthCondition_3.valuationEqUnder _ hJA,
      SharpForm.algebraMapInProof_2 _ (mul_mem hIdealIdentity_9 hInjectiveEqMvPolynomial) hji, SharpForm.algebraMapInProof_2 _ hIdealIdentity_9 hInjectiveEqMvPolynomial,
      DepthCondition_3.eqOrNeInvZeroEq _ hφA hInjectiveEqMvPolynomial hConstantCoeffEqZero, DepthCondition_3.eqOrNeInvZeroEq _ hMvPolynomialLeMax hji hjl, div_eq_mul_inv]
  have hbnImpl : w.norm (𝒢.z.val ((κ / (φ * j l)) ^ c.den * h i ^ c.num * matrixDet_2 𝒢.D u ^ c.den)) =
      (w.norm (𝒢.z.val κ / 𝒢.z.val φ) * (w.norm (𝒢.z.val (j l)))⁻¹) ^ c.den * w.norm (𝒢.z.val (h i)) ^ c.num *
        w.norm (𝒢.z.val (matrixDet_2 𝒢.D u)) ^ c.den := by
    rw [hbv, (hm w _ _).1, (hm w _ _).1, DepthCondition_3.normEqOfFn hPL, DepthCondition_3.normEqOfFn hPL,
      DepthCondition_3.normEqOfFn hPL, (hm w _ _).1,
      (hm w (𝒢.z.val (j l)) (𝒢.z.val (j l))).2.1]
  have hle' := hle
  simp only at hle'
  rw [hbnImpl] at hle'
  have hAlgebraMapEqZeroLtIff := (hPowEqMatrix κ (hreg κ hκ)).1 hValueNonneg_22
  have incInProof := (hPowEqMatrix φ (hreg φ hφ)).1 hConstantCoeffEqZero
  have hOneBound_32 := (hPowEqMatrix _ (hreg _ (algOfSize_108 l).2)).1 hjl
  have hH : w.norm (𝒢.z.val (h i)) ≤ ⨆ i', w.norm (𝒢.z.val (h i')) :=
    le_ciSup (f := fun i' => w.norm (𝒢.z.val (h i'))) (Set.finite_range _).bddAbove i
  have key := DepthCondition_3.logBound_353 (hpos _ (div_ne_zero hAlgebraMapEqZeroLtIff incInProof)) (hpos _ hOneBound_32) (hm w _ 0).2.2.1 (hm w _ 0).2.2.1 hH
    (hbdImpl w _ 1).1 hden hle'
  have hch := DepthCondition_3.unfoldLeRflLe_3 hPL w (𝒢.z.val ∘ u)
  refine ⟨u, hHPdimT_4, hJ0Impl, ?_⟩
  rw [hNormIdentity_19, NNRat.cast_def]
  linarith

end Arithmetic.ErrSizeTheory

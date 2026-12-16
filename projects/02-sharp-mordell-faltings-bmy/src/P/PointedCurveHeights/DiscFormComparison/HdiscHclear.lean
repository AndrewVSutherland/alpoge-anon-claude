import P.PointedCurveHeights.DiscFormComparison.AvoidsCenters2

noncomputable section

open NumberField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation
open GenusImpl GenusImpl.NormalForms DiscFormComparison

private theorem algebraMapIdentity_432 {E : Type} [Field E] (e : E) (k : ℤ) :
    (algebraMap E E⸨X⸩ e).coeff k = if k = 0 then e else 0 := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    Algebra.algebraMap_self_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> rfl

theorem hdiscHclear : AvoidsCentersCondition_5 := by
  intro hdiscInProof_3 kInProof_3 hInv relativeFormAvoidsCenters F E _ _ _ _ g n m A χ v w ι μ η hg hm hOrderDistinct hvImpl hdisc hplImpl hint
  obtain ⟨hModularFormIdentity, y, a, N, hHclearHdisc, hyWImpl, haW, hclear⟩ := relativeFormAvoidsCenters F E g n m A χ w.1 ι μ η hdisc hplImpl
  obtain ⟨Ψ, J, y₀, z₀, hGenusHcoverAdm, hchain, hvalImpl, pairInProof_27⟩ := hdiscInProof_3 F E g A w.1 ι μ hg hOrderDistinct hModularFormIdentity
  obtain ⟨B, O, hB, hBSubsetO, hnorm, hderImpl, differentiableOnEqExp⟩ := kInProof_3 E w
  obtain ⟨-, -, -, -, hHint_8, hHint_9, hint'⟩ := pairInProof_27
  have hyBImpl : y₀ ∈ B := (hB y₀).2 ⟨1, hHint_8⟩
  have hBBound_8 : z₀ ∈ B := (hB z₀).2 ⟨1, hHint_9⟩
  have elimDistinctLeAtTop : Algebra.adjoin E {y₀} ≤ B := Algebra.adjoin_le (by simpa using hyBImpl)
  have hAdjoinEqAdjoinLe : Algebra.adjoin E {y₀, z₀} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hyBImpl
    · exact hBBound_8)
  have hExteriorPowerIdentity : ∀ b : A, ι b ∈ B := by
    intro b
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι b) (Algebra.subset_adjoin ⟨b, rfl⟩)
    refine hnorm (ι b) ?_ ⟨c, elimDistinctLeAtTop hc, hc0, hAdjoinEqAdjoinLe hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion elimDistinctLeAtTop).toRingHom (RingHom.id _) rfl hi
  have hadj : Algebra.adjoin E (Set.range ι) ≤ B := Algebra.adjoin_le (by
    rintro _ ⟨b, rfl⟩
    exact hExteriorPowerIdentity b)
  let S : Subring E :=
    { carrier := {b | w b ≤ 1}
      mul_mem' := fun {x z} hx hz => by
        show w (x * z) ≤ 1
        rw [map_mul]
        exact (mul_le_mul hx hz (by positivity) zero_le_one).trans_eq (one_mul 1)
      one_mem' := by simp
      add_mem' := fun {x z} hx hz => (w.add_le x z).trans (max_le hx hz)
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simpa using hx }
  have hfac : ∀ i, CoeffCondition_2 (2 * g) (y - algebraMap E E⸨X⸩ (a i)) ∧ LowStepFtopData S (y - algebraMap E E⸨X⸩ (a i)) := by
    intro i
    refine ⟨⟨?_, fun k hk => ?_⟩, fun k => ?_⟩
    · have hk : (-((2 * g : ℕ) : ℤ)) ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, algebraMapIdentity_432,        hHclearHdisc.1]
      simp only [hk, ite_false, sub_zero]
    · have hk' : k ≠ 0 := by omega
      rw [HahnSeries.coeff_sub, algebraMapIdentity_432, hHclearHdisc.2 k hk]
      simp only [hk', ite_false, sub_zero]
    · rw [HahnSeries.coeff_sub, algebraMapIdentity_432]
      refine S.sub_mem (hyWImpl k) ?_
      split_ifs
      · exact haW i
      · exact S.zero_mem
  set P := ∏ i, (y - algebraMap E E⸨X⸩ (a i)) with hP
  have hP0 : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ h => ?_
    have h1 := (hfac i).1.1
    rw [h, HahnSeries.coeff_zero] at h1
    exact zero_ne_one h1
  have hMulEqMatrix_3 : P⁻¹ ∈ B := by
    rw [hP, ← Finset.prod_inv_distrib]
    refine Subalgebra.prod_mem B fun i _ => (hB _).2 ⟨1, ?_⟩
    exact hInv E S (2 * g) _ (hfac i).1 (hfac i).2
  have hLaurentSeriesGt : ∀ x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun b : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (b i).1)), x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, hGenusHcoverAdm]
      exact hderImpl _ (hExteriorPowerIdentity _)
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact B.add_mem hx hz
    | smul c x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact B.mul_mem (hadj c.2) hx
  have logHeightInProof_8 : Ψ η * J ^ m ∈ B := by
    have h := hLaurentSeriesGt _ (hclear Ψ hGenusHcoverAdm)
    have heq : Ψ η * J ^ m = P⁻¹ ^ N * (P ^ N * Ψ η * J ^ m) := by
      rw [inv_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero N hP0), one_mul]
    rw [heq]
    exact B.mul_mem (B.pow_mem hMulEqMatrix_3 N) h
  have naturalInProof_62 : ∀ c : F, Ψ (algebraMap F F⸨X⸩ c) = HahnSeries.C (algebraMap F E c) := by
    intro c
    have h1 := hGenusHcoverAdm ⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩
    have h2 : (⟨algebraMap F F⸨X⸩ c, A.algebraMap_mem c⟩ : A) = algebraMap F A c := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have hHahnSeriesIdentity_9 : ∀ (e : E) (k : ℤ), (HahnSeries.C e : E⸨X⸩).coeff k = if k = 0 then e else 0 := by
    intro e k
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have hO' : ∀ c, algebraMap F F⸨X⸩ c ∈ O.comap Ψ ↔ v c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, naturalInProof_62, ← hvImpl c]
    have hCB : (HahnSeries.C (algebraMap F E c) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E c), fun k => ?_⟩
      simp only [Set.mem_ofPred_eq, hHahnSeriesIdentity_9]
      split_ifs
      · exact le_rfl
      · simp
    rw [hBSubsetO _ hCB]
    constructor
    · intro h
      simpa [hHahnSeriesIdentity_9] using h 0
    · intro h k
      simp only [Set.mem_ofPred_eq, hHahnSeriesIdentity_9]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) hO'
  have hSubfieldEqBy_2 : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro b hb
      show Ψ b ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show b = ((⟨b, hb⟩ : A) : F⸨X⸩) from rfl, hGenusHcoverAdm]
      exact Subfield.subset_closure (hExteriorPowerIdentity _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have hPolynomialIdentity_4 : Ψ q * J ∈ O := by
    have h := differentiableOnEqExp (Ψ u) (hSubfieldEqBy_2 u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have hMulIdentity_11 : Ψ η * J ^ m ∈ O := by
    by_cases hq0Impl : q = 0
    · have h0 : (O.comap Ψ).valuation η = 0 := by
        apply le_antisymm _ zero_le
        simpa [hq0Impl, zero_pow hm.ne'] using hle
      rw [Valuation.zero_iff] at h0
      simp [h0]
    · have polynomialAeval_26 : (O.comap Ψ).valuation q ^ m ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hq0Impl)
      have hdivImpl : η / q ^ m ∈ O.comap Ψ := by
        rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow]
        exact (div_le_one₀ (zero_lt_iff.2 polynomialAeval_26)).2 hle
      rw [ValuationSubring.mem_comap] at hdivImpl
      have hAevalIdentity_58 : Ψ q ≠ 0 := (map_ne_zero Ψ).2 hq0Impl
      have heq : Ψ η * J ^ m = Ψ (η / q ^ m) * (Ψ q * J) ^ m := by
        rw [map_div₀, map_pow, mul_pow]
        field_simp
      rw [heq]
      exact mul_mem hdivImpl (pow_mem hPolynomialIdentity_4 m)
  have hW := (hBSubsetO _ logHeightInProof_8).1 hMulIdentity_11 0
  rw [(hvalImpl m η hplImpl.1).2] at hW
  exact hW

end Arithmetic.MilnorWood.MarkedCurves.ValuationSubringSubfieldDerivation

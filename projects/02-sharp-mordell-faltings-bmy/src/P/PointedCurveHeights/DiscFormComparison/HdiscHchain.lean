import P.PointedCurveHeights.DiscFormComparison.BaseChange

noncomputable section

open NumberField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.DiscFormComparison
open GenusImpl GenusImpl.NormalForms

theorem hdiscHchain : ArithmeticCondition_423 := by
  intro hdiscInProof_3 kInProof_3 F E _ _ _ _ g m A v w ι μ η hg hm hOrderDistinct hvImpl hdisc hplImpl hint
  obtain ⟨Ψ, J, y, z, hGenusHcoverAdm, hchain, hvalImpl, pairInProof_27⟩ := hdiscInProof_3 F E g A w.1 ι μ hg hOrderDistinct hdisc
  obtain ⟨B, O, hB, hBSubsetO, hnorm, hderImpl, differentiableOnEqExp⟩ := kInProof_3 E w
  obtain ⟨-, -, -, -, hyWImpl, hzWImpl, hint'⟩ := pairInProof_27
  have hyBImpl : y ∈ B := (hB y).2 ⟨1, hyWImpl⟩
  have hBBound_8 : z ∈ B := (hB z).2 ⟨1, hzWImpl⟩
  have elimDistinctLeAtTop : Algebra.adjoin E {y} ≤ B := Algebra.adjoin_le (by simpa using hyBImpl)
  have hAdjoinEqAdjoinLe : Algebra.adjoin E {y, z} ≤ B := Algebra.adjoin_le (by
    intro x hx
    rcases hx with rfl | rfl
    · exact hyBImpl
    · exact hBBound_8)
  have hExteriorPowerIdentity : ∀ a : A, ι a ∈ B := by
    intro a
    obtain ⟨hi, c, hc, hc0, hca⟩ := hint' (ι a) (Algebra.subset_adjoin ⟨a, rfl⟩)
    refine hnorm (ι a) ?_ ⟨c, elimDistinctLeAtTop hc, hc0, hAdjoinEqAdjoinLe hca⟩
    exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion elimDistinctLeAtTop).toRingHom (RingHom.id _) rfl hi
  have naturalInProof_62 : ∀ a : F, Ψ (algebraMap F F⸨X⸩ a) = HahnSeries.C (algebraMap F E a) := by
    intro a
    have h1 := hGenusHcoverAdm ⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩
    have h2 : (⟨algebraMap F F⸨X⸩ a, A.algebraMap_mem a⟩ : A) = algebraMap F A a := rfl
    rw [h2, AlgHom.commutes] at h1
    refine h1.trans ?_
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  have hHahnSeriesIdentity_9 : ∀ (e : E) (n : ℤ), (HahnSeries.C e : E⸨X⸩).coeff n = if n = 0 then e else 0 := by
    intro e n
    rw [HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> rfl
  have hO' : ∀ a, algebraMap F F⸨X⸩ a ∈ O.comap Ψ ↔ v a ≤ 1 := by
    intro a
    rw [ValuationSubring.mem_comap, naturalInProof_62, ← hvImpl a]
    have hCB : (HahnSeries.C (algebraMap F E a) : E⸨X⸩) ∈ B := by
      refine (hB _).2 ⟨w (algebraMap F E a), fun n => ?_⟩
      simp only [Set.mem_ofPred_eq, hHahnSeriesIdentity_9]
      split_ifs
      · exact le_rfl
      · simp
    rw [hBSubsetO _ hCB]
    constructor
    · intro h
      simpa [hHahnSeriesIdentity_9] using h 0
    · intro h n
      simp only [Set.mem_ofPred_eq, hHahnSeriesIdentity_9]
      split_ifs
      · exact h
      · simp
  obtain ⟨u, hu, hle⟩ := hint (O.comap Ψ) hO'
  have hSubfieldEqBy_2 : ∀ f ∈ Subfield.closure (A : Set F⸨X⸩), Ψ f ∈ Subfield.closure (B : Set E⸨X⸩) := by
    intro f hf
    have hsub : Subfield.closure (A : Set F⸨X⸩) ≤ (Subfield.closure (B : Set E⸨X⸩)).comap Ψ := by
      rw [Subfield.closure_le]
      intro a ha
      show Ψ a ∈ Subfield.closure (B : Set E⸨X⸩)
      rw [show a = ((⟨a, ha⟩ : A) : F⸨X⸩) from rfl, hGenusHcoverAdm]
      exact Subfield.subset_closure (hExteriorPowerIdentity _)
    exact hsub hf
  set q := LaurentSeries.derivative F u / u with hq
  have hPolynomialIdentity_4 : Ψ q * J ∈ O := by
    have h := differentiableOnEqExp (Ψ u) (hSubfieldEqBy_2 u hu)
    rw [hchain] at h
    convert h using 1
    rw [hq, map_div₀]
    ring
  have hLaurentSeriesGt : ∀ x ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1),
      Ψ x * J ^ m ∈ B := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [map_prod, ← Fin.prod_const, ← Finset.prod_mul_distrib]
      refine Subalgebra.prod_mem B fun i _ => ?_
      rw [← hchain, hGenusHcoverAdm]
      exact hderImpl _ (hExteriorPowerIdentity _)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, add_mul]
      exact B.add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc, hGenusHcoverAdm]
      exact B.mul_mem (hExteriorPowerIdentity a) hx
  have logHeightInProof_8 : Ψ η * J ^ m ∈ B := hLaurentSeriesGt η hplImpl.2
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

end Arithmetic.MilnorWood.DiscFormComparison

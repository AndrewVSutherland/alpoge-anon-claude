import P.ExplicitAbelianVarieties.ThetaConstants.IsCompactDomainCondition
import P.ExplicitAbelianVarieties.SearchProcedure.Below

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M D t : ℕ} {ζ : R} {d : Fin g → Fin g →
    Fin (t + 1)}
  (μ : Fin D → FactorialCarrier (Fin g) M)

theorem mapSumMapPowEq (φ : R →+* S) : φ (piFinsetIcc ζ d μ) = piFinsetIcc (φ ζ) d μ := by
  simp only [piFinsetIcc, map_sum, map_pow]

theorem valueEqZero_303 {i j : Fin g} (h : d i j ≠ d j i) : piFinsetIcc ζ d μ = 0 := by
  refine sum_eq_zero fun v hvImpl => (h (Fin.ext ?_)).elim
  obtain ⟨-, -, hvImpl⟩ := mem_filter.1 hvImpl
  rw [← hvImpl i j, ← hvImpl j i]
  simp only [add_comm]

private noncomputable def kindInProof (v : Fin g → ℤ) : Sym2 (Fin g) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sym2.lift ⟨fun i j => (v i + v j).natAbs ^ 2, fun i j => by
    simp only [add_comm]⟩)

private theorem natAbsIdentity_13 (v : Fin g → ℤ) (i j : Fin g) :
    kindInProof v s(i, j) = (v i + v j).natAbs ^ 2 := rfl

private theorem iffFinsuppInd {m m' : Sym2 (Fin g) →₀ ℕ} :
    m = m' ↔ ∀ i j, m s(i, j) = m' s(i, j) :=
  ⟨fun h _ _ => h ▸ rfl, fun h => Finsupp.ext (Sym2.ind h)⟩

private def box (t : ℕ) (b : FactorialCarrier (Fin g) M) : Finset (Fin g → ℤ) :=
  {v ∈ Fintype.piFinset fun _ : Fin g => Icc (-t : ℤ) t | ∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)}

private theorem xMemIcc_2 {x : ℤ} {t : ℕ} (h : (x + x).natAbs ^ 2 ≤ t) :
    x ∈ Icc (-t : ℤ) t := by
  have := (Nat.le_self_pow two_ne_zero _).trans h
  rw [mem_Icc]
  omega

private theorem mvPowerSeriesIdentity_18 (η : R) (b : FactorialCarrier (Fin g) M) {m : Sym2 (Fin g) →₀ ℕ}
    (hm : ∀ i, m s(i, i) ≤ t) :
    MvPowerSeries.coeff m (mvPowerSeries_10 M η b) = MvPowerSeries.coeff m
      (∑ v ∈ box t b,
        MvPowerSeries.monomial (kindInProof v) (η ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat)) := by
  classical
  simp only [map_sum, MvPowerSeries.coeff_monomial, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [box, mem_filter, Fintype.mem_piFinset, iffFinsuppInd, natAbsIdentity_13]
  exact ⟨fun h => ⟨⟨fun i => xMemIcc_2 (h.2.2 i i ▸ hm i), h.2.1⟩, h.2.2⟩,
    fun h => ⟨fun i => xMemIcc_2 (h.2 i i ▸ Finsupp.le_degree _ m), h.1.2, h.2⟩⟩

private theorem toNatIdentity_5 {ι : Type} {η : R} {N : ℕ} (hN : N ≠ 0) (hη : η ^ N = 1)
    (s : Finset ι)
    (a : ι → ℤ) : ∏ j ∈ s, η ^ (a j % N).toNat = η ^ ((∑ j ∈ s, a j) % N).toNat := by
  have h0 : ∀ x : ℤ, ((x % N).toNat : ℤ) = x % N := fun x =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hN))
  rw [prod_pow_eq_pow_sum]
  refine pow_eq_pow_of_modEq (Int.natCast_modEq_iff.1 ?_) hη
  rw [Nat.cast_sum, h0, Int.ModEq, Int.emod_emod, sum_int_mod s N a]
  simp only [h0]

theorem mvPowerSeriesIdentity_7 (hM : M ≠ 0) (hζ : ζ ^ (2 * M ^ 2) = 1) {n : Sym2 (Fin g) →₀ ℕ}
    (h : ∀ i j, n s(i, j) = d i j) :
    piFinsetIcc ζ d μ = MvPowerSeries.coeff n (∏ j, mvPowerSeries_10 M (ζ ^ 2) (μ j)) := by
  classical
  have finite :
    MvPowerSeries.coeff n (∏ j, mvPowerSeries_10 M (ζ ^ 2) (μ j)) = MvPowerSeries.coeff n (∏ j,
    ∑ v ∈ box t (μ j),
      MvPowerSeries.monomial (kindInProof v) ((ζ ^ 2) ^ ((∑ i,
        v i * ((μ j).2 i : ℕ)) % M ^ 2).toNat)) := by
    rw [MvPowerSeries.coeff_prod, MvPowerSeries.coeff_prod]
    refine sum_congr rfl fun l hl => prod_congr rfl fun j _ => mvPowerSeriesIdentity_18 _ _ fun i => ?_
    have : l j ≤ n := (mem_finsuppAntidiag.1 hl).1 ▸ single_le_sum (fun _ _ => zero_le) (mem_univ j)
    exact (this _).trans ((h i i).trans_le (Nat.lt_succ_iff.1 (d i i).2))
  rw [finite, prod_univ_sum]
  simp only [map_sum, MvPowerSeries.prod_monomial, MvPowerSeries.coeff_monomial, ← sum_filter]
  refine sum_congr ?_ fun v _ => ?_
  · ext v
    simp only [box, mem_filter, Fintype.mem_piFinset, iffFinsuppInd, natAbsIdentity_13, h,
      valuationInteger,
      Finsupp.finsetSum_apply, forall_and, and_assoc, eq_comm]
  · rw [← Nat.cast_pow, toNatIdentity_5 (pow_ne_zero 2 hM) ((pow_mul ζ 2 _).symm.trans hζ),
      ← pow_mul]
    rfl

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

module
public import P.EllipticGaloisImages.LatticeIsogenies.ToAffinePoint

@[expose] public section

namespace Corollaries

private noncomputable def periodPair_34 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma periodPairIffLattice_5 {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (periodPair_34 L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, periodPair_34]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private noncomputable def latticePeriodPair_4 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    L.lattice ≃ (periodPair_34 L hc).lattice where
  toFun l := ⟨l / c, (periodPairIffLattice_5 hc).mpr <| by
    rw [mul_div_cancel₀ _ hc]; exact l.2⟩
  invFun l := ⟨c * l, (periodPairIffLattice_5 hc).mp l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc

private lemma corollariesEq_12 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (l : L.lattice) :
    ((latticePeriodPair_4 L hc l : ℂ)) = l / c := rfl

private lemma periodPairEqPow (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (periodPair_34 L hc).G n = c ^ n * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (latticePeriodPair_4 L hc).tsum_eq, ← tsum_mul_left]
  congr with l
  rw [corollariesEq_12, div_pow, inv_div, div_eq_mul_inv]

private lemma periodPairEqWeierstrassP_2 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (periodPair_34 L hc).weierstrassP z = c ^ 2 * L.weierstrassP (c * z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (latticePeriodPair_4 L hc).tsum_eq,
    ← tsum_mul_left]
  congr with l
  rw [corollariesEq_12]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_pow, one_div_div, one_div_div, mul_sub, div_eq_mul_one_div (c ^ 2),
    div_eq_mul_one_div (c ^ 2) ((l : ℂ) ^ 2)]

private lemma periodPairEqDerivWeierstrassP (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (periodPair_34 L hc).derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (latticePeriodPair_4 L hc).tsum_eq, mul_neg, ← tsum_mul_left]
  congr 1
  congr with l
  rw [corollariesEq_12]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_div_eq_mul_div, mul_comm 2, mul_div_assoc]

theorem latticeEqWeierstrassP (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧ L'.g₂ = c ^ 4 * L.g₂ ∧
      L'.g₃ = c ^ 6 * L.g₃ ∧ ∀ z, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z) ∧
        L'.derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  refine ⟨periodPair_34 L hc, fun z ↦ periodPairIffLattice_5 hc, ?_, ?_,
    fun z ↦ ⟨periodPairEqWeierstrassP_2 L hc z, periodPairEqDerivWeierstrassP L hc z⟩⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, periodPairEqPow]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, periodPairEqPow]
    ring

end Corollaries

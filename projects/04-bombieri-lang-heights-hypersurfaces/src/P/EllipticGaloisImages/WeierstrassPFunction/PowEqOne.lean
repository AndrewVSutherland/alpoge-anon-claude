module
public import P.EllipticGaloisImages.WeierstrassPFunction.LatticeIff
public import P.EllipticGaloisImages.WeierstrassPFunction.ValuationEqOne

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem latticeIff_15 {M : PeriodPair} {m : ℕ} {a : addSubgroupInProof_32 M m} :
    a ∈ addSubgroupAddSubgroup M m ↔ (a : ℂ) ∈ M.lattice :=
  Iff.rfl

private theorem latticeIffAddSubgroupMem (M : PeriodPair) (m : ℕ) (a : addSubgroupInProof_32 M m) :
    m • a ∈ addSubgroupAddSubgroup M m := by
  rw [latticeIff_15]
  have h := a.2
  simp only [addSubgroupInProof_32, AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft] at h
  simpa [nsmul_eq_mul] using h

private theorem powEqOne_40 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hΔ : corollariesInProof_11 M = 1) :
    v ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
  have : ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
    apply Subtype.ext
    have memComplSingletonIff_3 : ((27 : K) : ℂ) = 27 := by norm_cast
    simpa [corollariesInProof_11, memComplSingletonIff_3] using hΔ
  rw [this, map_one]

theorem oneBound_207 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hOneBound_7 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : addSubgroupInProof_32 M m} (ha : (a : ℂ) ∉ M.lattice) :
    v (weierstrassPInProof_5 M K m a) ≤ 1 := by
  exact (latticeIff_7 M K hK hg₂ hg₃).valuationLeOne_14 v h2 hv₂ hOneBound_7 hm
    (latticeIff_15.not.2 ha) (latticeIffAddSubgroupMem M m a)

theorem subEqOne_7 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hOneBound_7 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : corollariesInProof_11 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a b : addSubgroupInProof_32 M m}
    (ha : (a : ℂ) ∉ M.lattice) (hb : (b : ℂ) ∉ M.lattice) (hab : (a : ℂ) - b ∉ M.lattice)
    (hab' : (a : ℂ) + b ∉ M.lattice) : v (weierstrassPInProof_5 M K m a - weierstrassPInProof_5 M K m b) = 1 := by
  refine (latticeIff_7 M K hK hg₂ hg₃).valuationEqOne_32 v h2 hv₂ hOneBound_7
    (powEqOne_40 M K v hg₂ hg₃ hΔ) hm (latticeIff_15.not.2 ha)
    (latticeIff_15.not.2 hb) (latticeIffAddSubgroupMem M m a) (latticeIffAddSubgroupMem M m b) ?_ ?_
  · rw [latticeIff_15]; simpa using hab
  · rw [latticeIff_15]; simpa using hab'

theorem oneIdentity_148 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hOneBound_7 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : corollariesInProof_11 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : addSubgroupInProof_32 M m} (ha : (a : ℂ) ∉ M.lattice)
    (h2aImpl : 2 * (a : ℂ) ∉ M.lattice) : v (derivWeierstrassPInProof_2 M K m a) = 1 := by
  refine (latticeIff_7 M K hK hg₂ hg₃).oneIdentity_166 v h2 hv₂ hOneBound_7
    (powEqOne_40 M K v hg₂ hg₃ hΔ) hm (latticeIff_15.not.2 ha)
    (latticeIffAddSubgroupMem M m a) ?_
  rw [latticeIff_15]; simpa [two_mul] using h2aImpl

theorem powEqOne_27 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hOneBound_7 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : corollariesInProof_11 M = 1) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : addSubgroupInProof_32 M m}
    (ha : (a : ℂ) ∉ M.lattice) (h2aImpl : 2 * (a : ℂ) ∈ M.lattice) :
    v (12 * weierstrassPInProof_5 M K m a ^ 2 - ⟨M.g₂, hg₂⟩) = 1 := by
  refine (latticeIff_7 M K hK hg₂ hg₃).powEqOne_28 v h2 hv₂ hOneBound_7
    (powEqOne_40 M K v hg₂ hg₃ hΔ) (latticeIff_15.not.2 ha) ?_
  rw [latticeIff_15]; simpa [two_mul] using h2aImpl

end Corollaries.LargeModPImage

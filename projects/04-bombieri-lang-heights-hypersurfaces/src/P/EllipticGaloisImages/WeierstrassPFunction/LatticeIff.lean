module
public import P.EllipticGaloisImages.WeierstrassPFunction.DerivWeierstrassP
import P.SerreUniformityBounds.WeierstrassPFunction.DerivWeierstrassPDerivWeierstrass
import P.EllipticGaloisImages.WeierstrassPFunction.HderivHP
import P.EllipticGaloisImages.WeierstrassPFunction.LatticePeriodPair
import P.EllipticGaloisImages.WeierstrassPFunction.LatticeDivTwoNotMemLattice
import P.EllipticGaloisImages.WeierstrassPFunction.LatticeZeroMem
import P.EllipticGaloisImages.WeierstrassPFunction.DifferentiableOnDerivWeierstrass

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal
open Filter Topology

private theorem weierstrassPIdentity_22 (M : PeriodPair) {z : ℂ} (hz : z ∉ M.lattice)
    (h2 : z + z ∉ M.lattice) :
    M.weierstrassP (z + z) =
        ((12 * M.weierstrassP z ^ 2 - M.g₂) / (2 * M.derivWeierstrassP z)) ^ 2 / 4 -
          2 * M.weierstrassP z ∧
      M.derivWeierstrassP (z + z) = -(M.derivWeierstrassP z + (12 * M.weierstrassP z ^ 2 - M.g₂) /
        (2 * M.derivWeierstrassP z) * (M.weierstrassP (z + z) - M.weierstrassP z)) := by
  obtain ⟨hP, hP'⟩ := differentiableOnDerivWeierstrass M z hz
  obtain ⟨hQ, hQ'⟩ := differentiableOnDerivWeierstrass M (z + z) h2
  have hY : M.derivWeierstrassP z ≠ 0 := fun h ↦
    h2 (two_mul z ▸ ((latticeDivTwoNotMemLattice derivWeierstrassPDerivWeierstrass M).2 z hz).1 h)
  have hs := hasDerivAt_iff_tendsto_slope.1 hP
  have hs' := hasDerivAt_iff_tendsto_slope.1 hP'
  have hw : ∀ᶠ w in 𝓝[≠] z, w ∉ M.lattice :=
    nhdsWithin_le_nhds (M.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hNeInProof : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
  have hslImpl : ∀ᶠ w in 𝓝[≠] z, slope M.weierstrassP z w ≠ 0 := hs.eventually_ne hY
  have hgood : ∀ᶠ w in 𝓝[≠] z, w ∉ M.lattice ∧ w ≠ z ∧ M.weierstrassP z ≠ M.weierstrassP w := by
    filter_upwards [hw, hNeInProof, hslImpl] with w h₁ h₂ h₃
    refine ⟨h₁, h₂, fun h ↦ h₃ ?_⟩
    rw [slope_def_field, h, sub_self, zero_div]
  have hl : Tendsto (fun w ↦ derivWeierstrassPWeierstrassP_2 M z w) (𝓝[≠] z)
      (𝓝 ((6 * M.weierstrassP z ^ 2 - M.g₂ / 2) / M.derivWeierstrassP z)) := by
    refine (hs'.div hs hY).congr' ?_
    filter_upwards [hNeInProof] with w hwz
    simp only [Pi.div_apply, slope_def_field, derivWeierstrassPWeierstrassP_2]
    rw [div_div_div_cancel_right₀ (sub_ne_zero.2 hwz), ← neg_div_neg_eq, neg_sub, neg_sub]
  have haddImpl : Tendsto (fun w ↦ z + w) (𝓝[≠] z) (𝓝 (z + z)) :=
    ((continuous_const.add continuous_id).tendsto' z (z + z) rfl).mono_left nhdsWithin_le_nhds
  have hPz : Tendsto M.weierstrassP (𝓝[≠] z) (𝓝 (M.weierstrassP z)) :=
    hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hMvPolynomialEqZero_2 : Tendsto (fun w ↦ M.weierstrassP (z + w)) (𝓝[≠] z) (𝓝 (M.weierstrassP (z + z))) :=
    hQ.continuousAt.tendsto.comp haddImpl
  have hAevalEqZero_2 : Tendsto (fun w ↦ M.derivWeierstrassP (z + w)) (𝓝[≠] z)
      (𝓝 (M.derivWeierstrassP (z + z))) :=
    hQ'.continuousAt.tendsto.comp haddImpl
  have hl' : (12 * M.weierstrassP z ^ 2 - M.g₂) / (2 * M.derivWeierstrassP z) =
      (6 * M.weierstrassP z ^ 2 - M.g₂ / 2) / M.derivWeierstrassP z := by
    field_simp
    ring
  rw [hl']
  have hx : M.weierstrassP (z + z) = ((6 * M.weierstrassP z ^ 2 - M.g₂ / 2) /
      M.derivWeierstrassP z) ^ 2 / 4 - 2 * M.weierstrassP z := by
    have hlim := (((hl.pow 2).div_const 4).sub (tendsto_const_nhds (x := M.weierstrassP z))).sub hPz
    refine (tendsto_nhds_unique (hMvPolynomialEqZero_2.congr' ?_) hlim).trans (by ring)
    filter_upwards [hgood] with w hg
    exact latticePeriodPair derivWeierstrassPDerivWeierstrass differentiableOnDerivWeierstrass
      latticeZeroMem M z w hz hg.1 hg.2.2
  refine ⟨hx, ?_⟩
  have hlim := ((tendsto_const_nhds (x := M.derivWeierstrassP z)).add
    (hl.mul (hMvPolynomialEqZero_2.sub (tendsto_const_nhds (x := M.weierstrassP z))))).neg
  refine tendsto_nhds_unique (hAevalEqZero_2.congr' ?_) hlim
  filter_upwards [hgood] with w hg
  exact hderivHP_2 differentiableOnDerivWeierstrass
    (latticePeriodPair derivWeierstrassPDerivWeierstrass differentiableOnDerivWeierstrass
      latticeZeroMem) M z w hz hg.1 hg.2.2

theorem latticeIff_7 (M : PeriodPair) (K : Subfield ℂ) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) :
    AddSubgroupNegPeriodicPeriodPairData (addSubgroupAddSubgroup M m) (⟨M.g₂, hg₂⟩ : K) ⟨M.g₃, hg₃⟩ (weierstrassPInProof_5 M K m) (derivWeierstrassPInProof_2 M K m) := by
  have hN : ∀ a : addSubgroupInProof_32 M m, a ∈ addSubgroupAddSubgroup M m ↔ (a : ℂ) ∈ M.lattice := fun _ ↦ Iff.rfl
  have hX : ∀ a : addSubgroupInProof_32 M m, a ∉ addSubgroupAddSubgroup M m →
      (weierstrassPInProof_5 M K m a : ℂ) = M.weierstrassP a := fun a ha ↦ by
    simp [weierstrassPInProof_5, (hK a a.2 ((hN a).not.1 ha)).1]
  have hY : ∀ a : addSubgroupInProof_32 M m, a ∉ addSubgroupAddSubgroup M m →
      (derivWeierstrassPInProof_2 M K m a : ℂ) = M.derivWeierstrassP a := fun a ha ↦ by
    simp [derivWeierstrassPInProof_2, (hK a a.2 ((hN a).not.1 ha)).2]
  have hXe : ∀ a b : addSubgroupInProof_32 M m, a ∉ addSubgroupAddSubgroup M m → b ∉ addSubgroupAddSubgroup M m →
      (weierstrassPInProof_5 M K m a = weierstrassPInProof_5 M K m b ↔ M.weierstrassP a = M.weierstrassP b) :=
    fun a b ha hb ↦ by rw [← hX a ha, ← hX b hb, Subtype.ext_iff]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a b hab ↦ ?_, fun a b ha hb hab hNeInProof ↦ ?_,
    fun a ha h2 ↦ ?_, fun a b ha hb he ↦ ?_, fun a ha ↦ ?_⟩
  · apply Subtype.ext
    push_cast [hX a ha, hY a ha]
    exact M.derivWeierstrassP_sq a ((hN a).not.1 ha)
  · have hna : -a ∉ addSubgroupAddSubgroup M m := neg_mem_iff.not.2 ha
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hX _ hna, hX a ha, AddSubgroup.coe_neg, M.weierstrassP_neg]
    · rw [Subfield.coe_neg, hY _ hna, hY a ha, AddSubgroup.coe_neg, M.derivWeierstrassP_neg]
  · have hc : (a : ℂ) = b + ((a - b : addSubgroupInProof_32 M m) : ℂ) := by push_cast; ring
    have hP : M.weierstrassP a = M.weierstrassP b := by
      rw [hc, M.weierstrassP_add_coe b ⟨_, (hN _).1 hab⟩]
    have hQ : M.derivWeierstrassP a = M.derivWeierstrassP b := by
      rw [hc, M.derivWeierstrassP_add_coe b ⟨_, (hN _).1 hab⟩]
    exact ⟨by simp only [weierstrassPInProof_5, hP], by simp only [derivWeierstrassPInProof_2, hQ]⟩
  · have hne' : M.weierstrassP a ≠ M.weierstrassP b := (hXe a b ha hb).not.1 hNeInProof
    have hP := latticePeriodPair derivWeierstrassPDerivWeierstrass differentiableOnDerivWeierstrass
      latticeZeroMem M a b ((hN a).not.1 ha) ((hN b).not.1 hb) hne'
    have hQ := hderivHP_2 differentiableOnDerivWeierstrass
      (latticePeriodPair derivWeierstrassPDerivWeierstrass differentiableOnDerivWeierstrass
        latticeZeroMem) M a b ((hN a).not.1 ha) ((hN b).not.1 hb) hne'
    rw [derivWeierstrassPWeierstrassP_2] at hP hQ
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · push_cast [hX a ha, hX b hb, hX _ hab, hY a ha, hY b hb]
      exact hP
    · push_cast [hX a ha, hX b hb, hX _ hab, hY a ha, hY b hb, hY _ hab]
      exact hQ
  · obtain ⟨hP, hQ⟩ := weierstrassPIdentity_22 M ((hN a).not.1 ha) ((hN _).not.1 h2)
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · push_cast [hX a ha, hX _ h2, hY a ha]
      exact hP
    · push_cast [hX a ha, hX _ h2, hY a ha, hY _ h2]
      exact hQ
  · rw [hN, hN]
    push_cast
    exact (derivWeierstrassPDerivWeierstrass M).2 a ((hN a).not.1 ha) b ((hN b).not.1 hb)
      ((hXe a b ha hb).1 he)
  · rw [hN, AddSubgroup.coe_add, ← two_mul,
      ← (latticeDivTwoNotMemLattice derivWeierstrassPDerivWeierstrass M).2 a ((hN a).not.1 ha), ← hY a ha]
    exact ZeroMemClass.coe_eq_zero.symm

end Corollaries.LargeModPImage

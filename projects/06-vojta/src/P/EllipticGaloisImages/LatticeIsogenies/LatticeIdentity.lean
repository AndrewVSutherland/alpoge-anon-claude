module
public import P.EllipticGaloisImages.FrickeFunctions.WeierstrassPIdentity

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem weierstrassPIdentity_17 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) (x : ℂ) : L.weierstrassP =ᶠ[𝓝[≠] x] L'.weierstrassP := by
  have hm : Meromorphic (L.weierstrassP - L'.weierstrassP) :=
    L.meromorphic_weierstrassP.sub L'.meromorphic_weierstrassP
  have h0 : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [weierstrassPIdentity_13 h₂ h₃] with z hz
    simp [hz]
  have hx : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) x = ⊤ := by
    by_contra hNeInProof
    exact (hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x, hNeInProof⟩ 0) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hx] with z hz
  exact sub_eq_zero.mp hz

private theorem latticeBound_2 {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L'.lattice ≤ L.lattice := by
  intro ω hω
  by_contra hL
  have hordImpl : meromorphicOrderAt L.weierstrassP ω = meromorphicOrderAt L'.weierstrassP ω :=
    meromorphicOrderAt_congr (weierstrassPIdentity_17 h₂ h₃ ω)
  have hnn := (L.analyticOnNhd_weierstrassP ω hL).meromorphicOrderAt_nonneg
  rw [hordImpl, L'.order_weierstrassP ω hω] at hnn
  exact absurd hnn (by decide)

theorem latticeIdentity {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂) (h₃ : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice :=
  le_antisymm (latticeBound_2 h₂.symm h₃.symm) (latticeBound_2 h₂ h₃)

end Corollaries

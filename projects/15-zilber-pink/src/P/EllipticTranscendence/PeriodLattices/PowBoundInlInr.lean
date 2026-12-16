import Mathlib
import P.EllipticTranscendence.PeriodLattices.IdealConditionCondition
import P.EllipticTranscendence.PeriodLattices.BasisLattice
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem coeffIdentity_85 (L : PeriodPair) (c : ℂ) :
    (IsogenyEstimates.TranscendenceMethod.lIdentity L c).coeff 1 = c ^ 2 / 3 - L.g₂ / 4 ∧
      (IsogenyEstimates.TranscendenceMethod.lIdentity L c).coeff 0 = c ^ 3 / 27 - L.g₂ * c / 12 - L.g₃ / 4 := by
  have e : IsogenyEstimates.TranscendenceMethod.lIdentity L c = X ^ 3 + C (3 * (c / 3)) * X ^ 2 +
      C (3 * (c / 3) ^ 2 - L.g₂ / 4) * X +
      C ((c / 3) ^ 3 - (c / 3) * (L.g₂ / 4) - L.g₃ / 4) := by
    simp only [IsogenyEstimates.TranscendenceMethod.lIdentity, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have k : ∀ a b d : ℂ, (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 1 = b ∧
      (X ^ 3 + C a * X ^ 2 + C b * X + C d : ℂ[X]).coeff 0 = d := fun a b d => by
    constructor <;> simp [coeff_X, coeff_C, coeff_X_pow]
  rw [e, (k _ _ _).1, (k _ _ _).2]
  constructor <;> ring

theorem arrIdentityIdentity_5 (σ : ℂ →+* ℂ) (L L' : PeriodPair) (c : ℂ)
    (h : IsogenyEstimates.TranscendenceMethod.lIdentity L' (σ c) = (IsogenyEstimates.TranscendenceMethod.lIdentity L c).map σ) :
    L'.g₂ = σ L.g₂ ∧ L'.g₃ = σ L.g₃ := by
  have h1 := congrArg (fun p : ℂ[X] => p.coeff 1) h
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [coeff_map, (coeffIdentity_85 L c).1, (coeffIdentity_85 L c).2, (coeffIdentity_85 L' (σ c)).1,
    (coeffIdentity_85 L' (σ c)).2, map_sub, map_div₀, map_pow, map_mul, map_ofNat] at h1 h0
  have e2 : L'.g₂ = σ L.g₂ := by linear_combination (-4) * h1
  refine ⟨e2, ?_⟩
  rw [e2] at h0
  linear_combination (-4) * h0

theorem arrIdentityEqAddSubgroup (l : ℂ) (L L' : PeriodPair) (hc : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) (w : ℂ)
    (hL' : LatticeCondition_3 L L' w) :
    IsogenyEstimates.TranscendenceMethod.U.addSubgroupToAffine_2 L L' (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) = AddSubgroup.zmultiples (toAffinePoint_19 L l w) := by
  obtain ⟨haddImpl, hkerImpl, -⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L hc
  have hk : ∀ k : ℤ, toAffinePoint_19 L l ((k : ℂ) * w) = k • toAffinePoint_19 L l w := by
    intro k
    have := map_zsmul (IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.toAffinePoint_21 l L haddImpl) k w
    rw [zsmul_eq_mul] at this
    exact this
  rw [IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityEqLattice l L L' haddImpl]
  ext T
  rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, hk'⟩ := (hL' z).1 hz
    refine ⟨k, ?_⟩
    have e : z = (z - (k : ℂ) * w) + (k : ℂ) * w := by ring
    change k • toAffinePoint_19 L l w = IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) z
    rw [e, haddImpl, (hkerImpl _).2 hk', zero_add]
    exact (hk k).symm
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℂ) * w, (hL' _).2 ⟨k, by simp⟩, ?_⟩
    exact hk k

theorem isOfFinAddOrderInProof_2 (l : ℂ) (L : PeriodPair) (hc : IsogenyEstimates.TranscendenceMethod.lIdentity L (IsogenyEstimates.arrIdentity l) = IsogenyEstimates.f l) (w : ℂ)
    (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) : IsOfFinAddOrder (toAffinePoint_19 L l w) := by
  obtain ⟨haddImpl, hkerImpl, -⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L hc
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨N, hN, ?_⟩
  have := map_nsmul (IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.toAffinePoint_21 l L haddImpl) N w
  rw [nsmul_eq_mul] at this
  change N • IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L (IsogenyEstimates.arrIdentity l) (IsogenyEstimates.weierstrassCurveSubmodule l) w = 0
  rw [← (hkerImpl _).2 hw]
  exact this.symm

theorem hLW : JInvariantUnlikelyIntersections.G.PeriodPairLatticeCondition_8 := by
  intro σ l L Ls hc hs w N hN hw L' hL' w'' hw'' L'' hInlEqBy_2
  have hCardinalIdentity_2 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have hBaseChangeIdentity_2 : Ls.lattice ≤ L''.lattice := fun z hz => (hInlEqBy_2 z).2 ⟨0, by simpa using hz⟩
  have h1 := IsogenyEstimates.TranscendenceMethod.hlengthArrIdentity l L L' hc hCardinalIdentity_2
  have h2 := IsogenyEstimates.TranscendenceMethod.hlengthArrIdentity (σ l) Ls L'' hs hBaseChangeIdentity_2
  rw [arrIdentityEqAddSubgroup l L L' hc w hL'] at h1
  rw [arrIdentityEqAddSubgroup (σ l) Ls L'' hs w'' hInlEqBy_2, hw'', ← AddMonoidHom.map_zmultiples] at h2
  have : Finite (AddSubgroup.zmultiples (toAffinePoint_19 L l w)) :=
    (isOfFinAddOrderInProof_2 l L hc w N hN hw).finite_zmultiples
  have hvImpl := (IsogenyEstimates.F.submoduleAbsurd ℂ ℂ σ l (toAffinePoint_15 σ l) (existsToAffineNonsingular_3 σ l)
    (AddSubgroup.zmultiples (toAffinePoint_19 L l w))).2.2.2.2
  have ha : IsogenyEstimates.arrIdentity (σ l) = σ (IsogenyEstimates.arrIdentity l) := by simp [IsogenyEstimates.arrIdentity]
  refine arrIdentityIdentity_5 σ L' L'' (IsogenyEstimates.arrIdentity l) ?_
  rw [← ha, h2, h1]
  convert hvImpl using 2

end

end JInvariantUnlikelyIntersections.G.FiniteZmultiplesMapZmultiplesTheory

namespace JInvariantUnlikelyIntersections.G

theorem powBoundInlInr : PeriodPairLatticeCondition_8 := FiniteZmultiplesMapZmultiplesTheory.hLW

end JInvariantUnlikelyIntersections.G

import Mathlib
import P.EllipticTranscendence.PeriodLattices.BasisLattice
import P.EllipticTranscendence.PeriodLattices.PeriodPair
import P.EllipticTranscendence.PeriodLattices.PeriodPairDerivWeierstrassP
import P.EllipticTranscendence.PeriodLattices.IsIntegral
import P.EllipticTranscendence.PeriodLattices.ExistsMulMemOfAlgebraMapMemMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory

open Polynomial WeierstrassCurve.Affine IsogenyEstimates.TranscendenceMethod.U

noncomputable section

def periodPair_37 (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem latticeIff_3 (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with hSdef
  have hmemS : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, hvImpl, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hvImpl
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set IsRegularDetCondition := periodPair_37 L N hN
  have hBallMembership : L.lattice ≤ S := le_sup_left
  have hLatticeEqBy_15 : S ≤ IsRegularDetCondition.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [IsRegularDetCondition, periodPair_37]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [IsRegularDetCondition, periodPair_37]
      field_simp
      linear_combination h
  let bbImpl := Submodule.basisOfPidOfLE hLatticeEqBy_15 IsRegularDetCondition.latticeBasis
  have hfSImpl : Module.finrank ℤ S = bbImpl.1 := by
    rw [Module.finrank_eq_card_basis bbImpl.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis bbImpl.2
  have hle2 : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono hLatticeEqBy_15
    rwa [PeriodPair.finrank_lattice] at this
  have hFinrankEqBy_23 : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono hBallMembership
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : bbImpl.1 = 2 := by omega
  let b2Impl : Module.Basis (Fin 2) ℤ S := bbImpl.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((b2Impl.repr s 0 : ℤ) : ℂ) * (b2Impl 0 : ℂ) + ((b2Impl.repr s 1 : ℤ) : ℂ) * (b2Impl 1 : ℂ) := by
    intro s
    have e := b2Impl.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have hspanImpl : ⊤ ≤ Submodule.span ℝ (Set.range ![(b2Impl 0 : ℂ), (b2Impl 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(b2Impl 0 : ℂ), (b2Impl 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (hBallMembership L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (hBallMembership L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(b2Impl 0 : ℂ), (b2Impl 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspanImpl (by simp)
  refine ⟨⟨(b2Impl 0 : ℂ), (b2Impl 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← hmemS]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (b2Impl 0).2) (S.smul_mem n (b2Impl 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨b2Impl.repr ⟨z, hz⟩ 0, b2Impl.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem addSubgroupIdentity_3 (l : ℂ) (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1) (T : (weierstrassCurveSubmodule l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : PeriodPairMatrixPrimData l, Λ.N = N ∧ Λ.traceEqZero 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, hRedIdentity_7, hPeriodPair_5⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_12 l hAlgebraMapNeZero hl1Impl
  obtain ⟨haddImpl, hkerImpl, hsurj⟩ := IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityIffLattice l L1 hPeriodPair_5
  obtain ⟨z0, hz0Impl⟩ := hsurj T
  have hArrIdentityIdentity_2 : ∀ k : ℤ, toAffinePoint_17 L1 (arrIdentity l) (weierstrassCurveSubmodule l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.toAffinePoint_21 l L1 haddImpl) k z0
    rw [zsmul_eq_mul] at this
    rw [← hz0Impl]
    exact this
  have hArrIdentityIdentity_3 : ∀ k : ℕ, toAffinePoint_17 L1 (arrIdentity l) (weierstrassCurveSubmodule l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := hArrIdentityIdentity_2 k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have reflInProof_9 : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← hkerImpl, hArrIdentityIdentity_3, ← hT, addOrderOf_nsmul_eq_zero]
  have hordImpl : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk hLogLeZ_2
    rw [← hkerImpl, hArrIdentityIdentity_3] at hLogLeZ_2
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero hLogLeZ_2)
  obtain ⟨L', hL'⟩ := latticeIff_3 L1 z0 N (by omega) reflInProof_9
  obtain ⟨L2, hPeriodPair_6, hPeriodPair_4⟩ := IsogenyEstimates.TranscendenceMethod.periodPair_22 L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [hPeriodPair_6]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have himgImpl : addSubgroupToAffine_2 L1 L2 (arrIdentity l) (weierstrassCurveSubmodule l) = AddSubgroup.zmultiples T := by
    rw [IsogenyEstimates.TranscendenceMethod.MemLatticePeriodPairTheory.arrIdentityEqLattice l L1 L2 haddImpl]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = toAffinePoint_17 L1 (arrIdentity l) (weierstrassCurveSubmodule l) z
      rw [e1, haddImpl, (hkerImpl _).2 hk, zero_add, hArrIdentityIdentity_2]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, hArrIdentityIdentity_2 k⟩
  obtain ⟨_, _, hSubmonoid, hSubmonoid_3, hSubmonoid_2⟩ := IsogenyEstimates.TranscendenceMethod.submonoidInProof_28
  have hdetImpl : M.det.natAbs = N := by
    rw [← hSubmonoid_3 l L1 L2 M hPeriodPair_5 h0 h1, himgImpl, valuationIdentity, Nat.card_zmultiples, hT]
  have hprim := hSubmonoid_2 L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk hLogLeZ_2 => hdetImpl ▸ hordImpl k hk hLogLeZ_2⟩
  refine ⟨⟨L1, L2, M, hRedIdentity_7, hPeriodPair_4, h0, h1, hprim, hPeriodPair_5⟩, hdetImpl, ?_⟩
  show lIdentity (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (arrIdentity l) = _
  rw [if_neg (by decide), hSubmonoid l L1 L2 hPeriodPair_5 hle, himgImpl]

end

end IsogenyEstimates.TranscendenceMethod.ZmultiplesAddOrderOfTheory

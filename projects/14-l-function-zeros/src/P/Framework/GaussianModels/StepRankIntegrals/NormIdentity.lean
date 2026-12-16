module
public import P.Framework.GaussianModels.StepRankIntegrals.CoordLeWithZero
import P.Framework.GaussianModels.StepRankIntegrals.IntegralEqZero
import P.Framework.GaussianModels.StepRankIntegrals.Isomorphic

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open IsCompleteCAT0

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {f : ColumnFunctional N}

theorem ClosedSubmoduleSystem.relIdentity_66 (T : ClosedSubmoduleSystem) (F G : T.X) (r : ℝ) :
    L2Point.shiftedRelativeRank F G r = (T.rel F.pt.1 (T.scale (-r) G.pt.1)).toReal := by
  rw [T.scale_eq_shift_neg, neg_neg, LatticeSystem.relEqENNReal_2]
  exact (ENNReal.toReal_ofReal (sub_nonneg.2 (RealValuedLattice.strict.monotone inf_le_left))).symm

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x x' : PartitionPath N} {I
    : Finset N}
include hf hp

theorem relIdentity_73 (hx : Q x) (hx' : Q x') (h : PartitionPath.OnCommonChain I x x') (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ := by
  rw [R.relEqENNReal_9 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)

private theorem distIdentity_11 (hx : Q x) (hx' : Q x') (h : PartitionPath.OnCommonChain I x x') {n n' : R.T.X} (e : n.pt.1 = R.U x)
    (e' : n'.pt.1 = R.U x') :
    dist n n' = PartitionPath.entropyProfileDist I x x' * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianPositivePart 1 r) := by
  have d0 : 0 ≤ PartitionPath.entropyProfileDist I x x' := Real.sqrt_nonneg _
  have hd : PartitionPath.entropyProfileDist I x' x = PartitionPath.entropyProfileDist I x x' := by
    unfold PartitionPath.entropyProfileDist; congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring
  have normLeN : ∀ r, n.shiftedRelativeRank n' r + n'.shiftedRelativeRank n r = 2 * gaussianPositivePart (PartitionPath.entropyProfileDist I x x') r := fun r => by
    rw [R.T.relIdentity_66, R.T.relIdentity_66, e, e', R.relIdentity_73 hf hp hx hx' h, R.relIdentity_73 hf hp hx'
        hx h.symm,
      hd, two_mul]
  rw [← Real.sqrt_sq d0, ← Real.sqrt_mul (sq_nonneg _)]
  change √(2 * ∫ r in Set.Ioi (0 : ℝ), (n.shiftedRelativeRank n' r + n'.shiftedRelativeRank n r)) = _
  simp_rw [normLeN]
  rw [MeasureTheory.integral_const_mul, ioiIdentity_2 d0]
  congr 1
  ring

include hQ
theorem relEqNorm (hx : Q x) (c φ : ℝ) :
    (R.T.rel (R.T.scale c (R.U x)) (R.T.scale φ R.T.o)).toReal = gaussianPositivePart x.norm (c - φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have o := R.mem _ hQ.zero
  have e : R.T.scale φ R.T.o = R.T.scale c (R.T.scale (-(c - φ)) (R.U PartitionPath.zero)) := by
    rw [← ClosedSubmoduleSystem.singleEqMul _ _ o, R.U_zero]; congr 1; ring
  rw [e, ClosedSubmoduleSystem.relEqENNReal _ (R.mem x hx) (R.T.scale_mem_C _ _ o), R.relIdentity_73 hf hp hx hQ.zero
      hI.aevalIff_18,
    hI.valuationBoundEqNorm]

private theorem plusTransLeEq (hx : Q x) {ξ finiteIndexInProof : ℝ} (h₀ : 0 < finiteIndexInProof) (le : finiteIndexInProof ≤ ξ) {n n' : R.T.X}
    (e : n.pt.1 = R.U (x.dilate ξ)) (e' : n'.pt.1 = R.U (x.dilate finiteIndexInProof)) : n' = geodesicPoint L2Point.o n (finiteIndexInProof / ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have o : (L2Point.o : R.T.X).pt.1 = R.U PartitionPath.zero := (SubmoduleSystem.Sub.nIdentity _).trans R.U_zero.symm
  have d : ∀ {y : ℝ} {m : R.T.X}, 0 < y → m.pt.1 = R.U (x.dilate y) →
      dist L2Point.o m = y * x.norm * √(4 * ∫ r in Set.Ioi (0 : ℝ), gaussianPositivePart 1
          r) := fun hy em => by
    rw [dist_comm, R.distIdentity_11 hf hp (hQ.scale hx hy) hQ.zero (hI.evalIff hy).aevalIff_18 em o,
      (hI.evalIff hy).valuationBoundEqNorm, (hQ.plus hx).evalIffEqNorm hy]
  refine IsCompleteCAT0.pIdentity ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩ ?_ ?_
  · rw [d h₀ e', d hξ e]; field_simp; rfl
  · rw [R.distIdentity_11 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.evalIff_13 h₀ hξ) e' e,
      hI.valuationBoundEqNorm_2 h₀ hξ, d hξ e, abs_of_nonpos (sub_nonpos.2 le)]
    field_simp; ring_nf; rfl

theorem evalIffBound_2 (hx : Q x) {ξ finiteIndexInProof : ℝ} (h₀ : 0 < finiteIndexInProof) (le : finiteIndexInProof ≤ ξ) (β : ℝ) :
    R.T.o ⊓ R.T.scale (ξ * β) (R.U (x.dilate ξ)) ≤ R.T.scale (finiteIndexInProof * β) (R.U (x.dilate finiteIndexInProof)) := by
  have hξ := h₀.trans_le le
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have mU := R.mem _ (hQ.scale hx hξ)
  have pt := fun {y} (hy : Q y) =>
    R.integralIdentityIdentity_13 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hy
  obtain ⟨n, e, -⟩ := pt (hQ.scale hx hξ)
  obtain ⟨n', e', -⟩ := pt (hQ.scale hx h₀)
  have lub :=
    (L2Point.isLUBGtShift L2Point.o n ⟨div_nonneg h₀.le hξ.le, (div_le_one hξ).2 le⟩).1 ⟨ξ * β, rfl⟩
  rw [← R.plusTransLeEq hQ hf hp hx h₀ le e e'] at lub
  have c : ∀ a (A : R.T.L Unit), ((ShiftLattice.shift a A : R.T.L Unit) : R.T.Sub
      Unit) = R.T.scale (-a) A :=
    fun a A => by rw [R.T.scale_eq_shift_neg, neg_neg]; rfl
  dsimp only at lub
  have key := Subtype.coe_le_coe.2 lub
  rw [Sublattice.coe_inf, c, c, e, e', show (L2Point.o : R.T.X).pt.1 = R.T.o from SubmoduleSystem.Sub.nIdentity _,
    show finiteIndexInProof / ξ * (ξ * β) = finiteIndexInProof * β by field_simp,
    show -(-(1 - finiteIndexInProof / ξ) * (ξ * β)) = (ξ - finiteIndexInProof) * β by field_simp] at key
  have o' := R.T.scale_mem_C (-(finiteIndexInProof * β)) _ o
  have hFiniteIndexIdentity_6 := R.T.scale_mem_C ((ξ - finiteIndexInProof) * β) _ mU
  have := (ClosedSubmoduleSystem.monotoneInProof (finiteIndexInProof * β) ((R.T.C Unit).inf_mem o' hFiniteIndexIdentity_6) (R.mem _ (hQ.scale hx h₀))).2 key
  rwa [ClosedSubmoduleSystem.infMemHSEq _ o' hFiniteIndexIdentity_6, ← ClosedSubmoduleSystem.singleEqMul _ _ o, ← ClosedSubmoduleSystem.singleEqMul _ _ mU, add_neg_cancel,
      ClosedSubmoduleSystem.sIdentity o,
    show finiteIndexInProof * β + (ξ - finiteIndexInProof) * β = ξ * β by ring] at this

theorem normIdentity_23 (hx : Q x) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.T.normLeN (R.T.o ⊓ R.T.scale c (R.U x)) φ = gaussianPositivePart x.norm (c - φ) - gaussianPositivePart x.norm c := by
  have o : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have h0 := R.relEqNorm hQ hf hp hx c 0
  rw [ClosedSubmoduleSystem.sIdentity o, sub_zero] at h0
  rw [← SubmoduleSystem.Sub.nIdentity R.T.o, ClosedSubmoduleSystem.relIdentity_49 (R.T.scale_mem_C _ _ (R.mem x hx)) hφ, SubmoduleSystem.Sub.nIdentity,
    R.relEqNorm hQ hf hp hx, h0]
end ClosedSubUZeroData

end ArithmeticProofFramework

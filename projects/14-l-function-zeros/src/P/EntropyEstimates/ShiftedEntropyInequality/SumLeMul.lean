module

public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.LeTransPushNeg
public import P.EntropyEstimates.ShiftedEntropyInequality.NatDegreeEqAlgebraMap
public import P.BinaryFormInterpolation.RationalMapPullbacks.MonotoneSubmonoidEnd
import P.Framework.PointHyperplaneModels.SL2Representations.OnePointIdentity

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.IndicatorProfiles

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.BinaryForms ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.GaloisConjugateShifts ArtinLSeries.SubalgebraAbsoluteValueCondition

variable {p : ℕ} [Fact p.Prime]

theorem subfieldOnePoint_2 (f g : (ZMod p)[X]) (v : OnePoint (ZMod p)) :
    onePointSubfield_5 f g (onePointEmbedding (K := PrimeFieldClosure p) p v) = onePointEmbedding (K := PrimeFieldClosure p) p (onePoint_4 f g v) ∧
      vAddElimVAdd f g (onePointEmbedding (K := PrimeFieldClosure p) p v) = vAdd v (maxNatDegree f g) (elimVAdd (onePoint_4 f g v) f g) := by
  have hr : ∀ u : OnePoint (ZMod p), onePointEmbedding (K := PrimeFieldClosure p) p u = u.map (algebraMap (ZMod p) (PrimeFieldClosure p)) := fun _ => rfl
  have h1 : onePointSubfield_5 f g (onePointEmbedding (K := PrimeFieldClosure p) p v) = onePointEmbedding (K := PrimeFieldClosure p) p (onePoint_4 f g v) := by
    rw [hr, hr]
    show onePoint_4 (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p)))
        (v.map (algebraMap (ZMod p) (PrimeFieldClosure p))) = (onePoint_4 f g v).map (algebraMap (ZMod p) (PrimeFieldClosure p))
    exact NatDegreeCMulLeOnePointTheory.onePointIdentity_12 (algebraMap (ZMod p) (PrimeFieldClosure p)) f g v
  refine ⟨h1, ?_⟩
  unfold vAddElimVAdd
  rw [h1, hr, hr]
  show vAdd (v.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (maxNatDegree f g) (elimVAdd ((onePoint_4 f g v).map (algebraMap (ZMod p) (PrimeFieldClosure p)))
      (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p)))) = _
  rw [NatDegreeCMulLeOnePointTheory.elimVAddIdentity, NatDegreeCMulLeOnePointTheory.vAddIdentity_7]

theorem sumLeMul_11 (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) {e : ℕ} (he : Odd e) :
    ∃ f g : (ZMod p)[X], IsCoprime f g ∧ 1 ≤ maxNatDegree f g ∧ ∃ c : OnePoint (ZMod p) → ℕ,
      ∑ v ∈ N, c v + maxNatDegree f g ≤ (3 * e - 1) / 2 ∧
      (∀ v ∈ N, e - c v ≠ 0 →
        onePointSubfield_5 f g (onePointEmbedding (K := PrimeFieldClosure p) p v) = onePointEmbedding (K := PrimeFieldClosure p) p v ∧ e - c v ≤ vAddElimVAdd f g (onePointEmbedding (K := PrimeFieldClosure p) p v)) ∧
      ∀ s : SpecAlgebraicClosureCarrier, ∃ t : SpecAlgebraicClosureCarrier, onePointEmbedding (K := PrimeFieldClosure p) p (t.idealInclusion p) = onePointSubfield_5 f g (onePointEmbedding (K := PrimeFieldClosure p) p (s.idealInclusion p)) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨k, rfl⟩ := he
  have hsum : ∑ v ∈ N, (fun _ => 2 * k + 1) v = 2 * ((3 * (2 * k + 1) - 1) / 2) + 1 := by
    simp only [Finset.sum_const, hN, smul_eq_mul]; omega
  have pairInProof_27 : ∀ v ∈ N, ∀ w ∈ N, v ≠ w →
      (3 * (2 * k + 1) - 1) / 2 < (fun _ => 2 * k + 1) v + (fun _ => 2 * k + 1) w := by
    intro v _ w _ _
    show (3 * (2 * k + 1) - 1) / 2 < 2 * k + 1 + (2 * k + 1)
    omega
  obtain ⟨f, g, hfg, h1, hd, c, hc, hvImpl⟩ := ArtinLSeries.SubalgebraAbsoluteValueCondition.natDegreeEqAlgebraMap N hN (fun _ => 2 * k + 1) _ hsum pairInProof_27
  have hAevalIdentity_7 : ∀ x : OnePoint (ZMod p), ∃ t : SpecAlgebraicClosureCarrier, t.idealInclusion p = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe a => exact ⟨some (a.val : ℤ), by simp [SpecAlgebraicClosureCarrier.idealInclusion, ZMod.natCast_zmod_val]⟩
  refine ⟨f, g, hfg, h1, c, by omega, ?_, ?_⟩
  · intro v hNMembership hNeInProof
    obtain ⟨-, hv2Impl⟩ := hvImpl v hNMembership
    obtain ⟨hfix, hordImpl⟩ := hv2Impl (show c v < 2 * k + 1 by omega)
    obtain ⟨hr1, hr2Impl⟩ := subfieldOnePoint_2 f g v
    refine ⟨by rw [hr1, hfix], ?_⟩
    rw [hr2Impl, hfix]
    exact hordImpl
  · intro s
    obtain ⟨t, ht⟩ := hAevalIdentity_7 (onePoint_4 f g (s.idealInclusion p))
    refine ⟨t, ?_⟩
    rw [ht, (subfieldOnePoint_2 f g (s.idealInclusion p)).1]

end ArtinLSeries.IndicatorProfiles

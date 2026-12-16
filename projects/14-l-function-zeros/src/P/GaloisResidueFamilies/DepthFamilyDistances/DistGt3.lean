module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt
public import P.GaloisPrimeEstimates.ScaleParameters.LogBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.DepthLeSqrtOfSqLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem oneStrictBound_22 {m : ℕ} {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) : ∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := by
  obtain ⟨-, -, g, ⟨⟨-, ⟨-, hK, hPowBound_72, hlo, -, hfl, hPowIdentity_14, -⟩⟩, -⟩, -, hdiscInProof_2⟩ := ha
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hScInProof : sc.lo < ((P : ℕ) : ℝ) := by
    have h := (hPowIdentity_14 P hP).1
    rw [hfl]
    exact_mod_cast h
  have hlt : g.β * sc.T < ((P : ℕ) : ℝ) :=
    lt_of_le_of_lt ((le_self_pow₀ logInProof_149 (by omega)).trans hlo) hScInProof
  exact fun τ => ZeroFreeHalfPlane.InvAntiLeMulOfOneLeRightTheory.oneStrictBound_5 (hdiscInProof_2 τ).2.1 hAddBound_15 hK hlt

theorem distGt_3 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (evalFinrankIdentity : FamElimInrDepNilData) :
    sc.ω.EvalGtNcardCondition (1 / 10) fun P => dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) (w.polynomialIdentity P (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W)) ≤
      sc.e + √((radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_6 m a) := by
  classical
  obtain ⟨-, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  have hst : ∀ τ, MeasurableCondition m (a τ) := fun τ => by
    obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := ha
    exact (hdiscInProof_2 τ).1
  obtain ⟨-, -, hM⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hM le_rfl ?_
  intro P hP hQ
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
  have hspImpl := oneStrictBound_22 hc ha hP
  have hE0 := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha hq hX P hP
  rw [← hn] at hE0
  obtain ⟨E, hE1, hE2Impl⟩ := hE0
  set x := R.fractionRingAlgebraMap a q X with hx
  obtain ⟨c0, hc0⟩ : ∃ c0 : (w.A.res P).M.F,
      c0 = boxSum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) (E i) :=
    ⟨_, rfl⟩
  have h1 : dist (w.polynomialIdentity P x) c0 ≤ sc.e := by
    subst hc0
    exact hQ E ⟨hE1, fun α τ' => (hE2Impl α τ').trans (by linarith [sc.valuePos_2] : sc.τ / 4 ≤ sc.τ)⟩
  have hred : w.polynomialIdentity P (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) = evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P) := by
    unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed
    rw [w.polynomialIdentityIdentity_6 hSp, w.polynomialIdentityEqRes_3 hSp]
  have hnB : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) = radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := by
    rw [← hred]; exact (w.polynomialIdentityIdentity_4 hSp _).2
  rw [hred]
  have squarefreeInProof_10 : ∀ i, IsUniformLocal (E i) := fun i => ((iffCardSubmoduleIndep (E := fun i o => E i o)).1 (by convert hE1)).1 i
  have htermImpl : ∀ i : Unit × (L ≃ₐ[ℚ] L),
      -rangeIoi_2 m (a i.2) ≤ conePairing (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) (w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) (E i)) := by
    intro i
    have hMeasurableConditionIdentity_20 : MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) := by rw [hn]; exact hst i.2
    have h := w.derivationInProof.coneLeMatrix P h7 hMeasurableConditionIdentity_20 (squarefreeInProof_10 i) evalFinrankIdentity
    have hENNRealGt : ZeroFreeHalfPlane.Cone.eNNRealLeMetric P (UltrafilterTendstoAtTopRepData.depth sc m).n (a i.2) = rangeIoi_2 m (a i.2) :=
      (ZeroFreeHalfPlane.coneEqRangeIoi w.fueterPolyaConjectureStatement P hMeasurableConditionIdentity_20.1 (hspImpl i.2) le_rfl).trans (by rw [hn])
    rw [hENNRealGt] at h
    exact h.trans_eq (matrixIdentity _ _)
  have hpos : -rangeIoi_6 m a ≤ conePairing c0 (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) := by
    have hsum : ∑ i : Unit × (L ≃ₐ[ℚ] L), -rangeIoi_2 m (a i.2) = -rangeIoi_6 m a := by
      rw [Finset.sum_neg_distrib, Fintype.sum_prod_type]
      simp [rangeIoi_6]
    rw [← hsum]
    subst hc0
    exact ((Finset.sum_le_sum fun i _ => htermImpl i).trans (matrixBound_2 _ Finset.univ _)).trans_eq (matrixIdentity _ _)
  have hnc : radius c0 ≤ radius x + sc.e := by
    have htriImpl := dist_triangle c0 (w.polynomialIdentity P x) 0
    have h1Impl : dist c0 (w.polynomialIdentity P x) ≤ sc.e := (dist_comm _ _).trans_le h1
    have hC0NeDivNeZero : radius c0 = dist c0 0 := rfl
    have hr0 : radius (w.polynomialIdentity P x) = dist (w.polynomialIdentity P x) 0 := rfl
    have hr : radius (w.polynomialIdentity P x) = radius x := (w.polynomialIdentityIdentity_4 hSp _).2
    linarith
  have hdc : dist c0 (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) ≤
      √((radius x + sc.e) ^ 2 + radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_6 m a) := by
    apply Real.le_sqrt_of_sq_le
    rw [integrableOnEqIoi, hnB]
    have h0 := valueNonneg c0
    nlinarith
  calc dist (w.polynomialIdentity P x) (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P))
      ≤ dist (w.polynomialIdentity P x) c0 + dist c0 (evalFinrankIdentity.existsCharZeroIsAlgClosed (w.A.res P)) := dist_triangle _ _ _
    _ ≤ sc.e + √((radius x + sc.e) ^ 2 + radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) ^ 2 + 2 * rangeIoi_6 m a) := add_le_add h1 hdc

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.DepthLeSqrtOfSqLeTheory

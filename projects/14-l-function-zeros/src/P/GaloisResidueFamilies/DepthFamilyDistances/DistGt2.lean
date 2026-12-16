module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistGt2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.LeSqrtOfSqLeResTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem distGt_2 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) :
    sc.ω.EvalGtNcardCondition (1 / 10) fun P => dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) (w.polynomialIdentity P (entropyFiltration w.W Z)) ≤
      sc.e + √((radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + H Z) := by
  obtain ⟨-, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  have hst : ∀ τ, MeasurableCondition m (a τ) := by
    obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := ha
    exact fun τ => (hdiscInProof_2 τ).1
  obtain ⟨-, -, hM⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  rw [hn] at hM
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ hM le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
  obtain ⟨E, hE⟩ := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha hq hX P hP
  have hEImpl : w.ScCondition P m sc.τ E (fun _ => w.submoduleInProof_5 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by linarith [sc.valuePos_2])⟩
  set x := R.fractionRingAlgebraMap a q X with hx
  set c : (w.A.res P).M.F := boxSum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.derivationInProof.coneImpl P m (a i.2) (E i)
    with hCEqAdd
  have h1 : dist (w.polynomialIdentity P x) c ≤ sc.e := hQ E hEImpl
  have hpos : 0 ≤ conePairing c (entropyFiltration (w.A.res P) Z) := by
    classical
    haveI : NeZero ((P : ℕ) ^ m) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [matrixIdentity]
    refine le_trans ?_ (ArithmeticProofFramework.ResidueGeometry.matrixBound_2 _ _ _)
    refine Finset.sum_nonneg fun i _ => ?_
    exact (w.matrixNonneg_9 P (hst i.2) (ZeroFreeHalfPlane.volumeIco (q := fun _ => (P : ℕ) ^ m) (by convert hE.1) i) hZImpl).trans_eq (matrixIdentity _ _)
  rw [w.polynomialIdentityEqRes_2 hSp hZImpl]
  have hAddBound_16 : radius (entropyFiltration (w.A.res P) Z) ^ 2 = H Z := radius_sq_entropyFiltration_eq_entropy hZImpl
  have hr : radius (w.polynomialIdentity P x) = radius x := (w.polynomialIdentityIdentity_4 hSp x).2
  have hnc : radius c ≤ radius x + sc.e := by
    have htriImpl := dist_triangle c (w.polynomialIdentity P x) 0
    have h1Impl : dist c (w.polynomialIdentity P x) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : radius c = dist c 0 := rfl
    have hr0 : radius (w.polynomialIdentity P x) = dist (w.polynomialIdentity P x) 0 := rfl
    linarith
  have hdc : dist c (entropyFiltration (w.A.res P) Z) ≤ √((radius x + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [integrableOnEqIoi]
    have h0 := valueNonneg c
    nlinarith
  calc dist (w.polynomialIdentity P x) (entropyFiltration (w.A.res P) Z)
      ≤ dist (w.polynomialIdentity P x) c + dist c (entropyFiltration (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((radius x + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.LeSqrtOfSqLeResTheory

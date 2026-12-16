module

public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.ResidueConePoints.PrimewiseSpans.DistEqCone

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.LamMatrixCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)
theorem powBoundInProof_168 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) : radius (R.fractionRingAlgebraMap a q X) ≤ sc.T := by
  classical
  obtain ⟨-, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  have hmn : m ≤ sc.n := ha.2.1
  obtain ⟨-, -, g, ⟨-, -, -, hAlgebraMapLeT⟩, -, hdiscInProof_2⟩ := id ha
  obtain ⟨-, -, hDepGtIdentity⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  obtain ⟨P, errInProof_14, hP⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists (UltrafilterTendstoAtTopRepData.depth sc m).ω hDepGtIdentity (by norm_num)
  have hHintIdentity : P ∈ sc.ω.S := errInProof_14
  rw [hn] at hP
  obtain ⟨E, hE⟩ := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha hq hX P hHintIdentity
  have hτ := sc.valuePos_2
  have hEImpl : w.ScCondition P m (UltrafilterTendstoAtTopRepData.depth sc m).τ E (fun _ => w.submoduleInProof_5 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by show sc.τ / 4 ≤ sc.τ; linarith)⟩
  have hd : dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) (w.derivationInProof.lNeCard P m (fun p => a p.2) E) ≤ sc.e := hP E hEImpl
  have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hHintIdentity
  have sqrtLog_7 := w.derivationInProof.sqrtBound_2 P h7 (a := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (ϱ := 1)
    (fun p => (hdiscInProof_2 p.2).1) (fun p μ _ => (hdiscInProof_2 p.2).2.2 0 μ) (E := E) (by convert hE.1)
  have hred : radius (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) = radius (R.fractionRingAlgebraMap a q X) := (w.polynomialIdentityIdentity_4 (hIn hHintIdentity) _).2
  have htriImpl : radius (R.fractionRingAlgebraMap a q X) ≤ sc.e + radius (w.derivationInProof.lNeCard P m (fun p => a p.2) E) := by
    rw [← hred]
    calc radius (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) = dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) 0 := rfl
      _ ≤ dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) (w.derivationInProof.lNeCard P m (fun p => a p.2) E) +
          dist (w.derivationInProof.lNeCard P m (fun p => a p.2) E) 0 := dist_triangle _ _ _
      _ ≤ sc.e + radius (w.derivationInProof.lNeCard P m (fun p => a p.2) E) := add_le_add hd le_rfl
  have hcard : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_prod, Fintype.card_unit, one_mul, w.cardEqFinrank, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hT := sc.tEqLeSelfPowLe
  have hCardEqBy_9 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 25 with h | h
    · linarith
    · have h2 : w.algebraMapInProof ^ 2 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have naturalInProof_35 : (7 : ℝ) ≤ P := by exact_mod_cast h7
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hHintIdentity).2
  have hLogLeS : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hLogEqLogLeLog_21 : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPY
  have hLogBound_54 : (m : ℝ) * Real.log P ≤ sc.T := by
    have hm' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    calc (m : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y :=
          mul_le_mul hm' hLogEqLogLeLog_21 hLogLeS (Nat.cast_nonneg _)
      _ ≤ sc.T := sc.hLogLeT
  have hinImpl : (Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P ≤ (sc.T / 2) ^ 2 := by
    rw [hcard, mul_assoc]
    calc (Fintype.card w.D : ℝ) * (m * Real.log P) ≤ (sc.T / 4) * sc.T :=
          mul_le_mul (by linarith) hLogBound_54 (mul_nonneg (Nat.cast_nonneg _) hLogLeS) (by linarith)
      _ ≤ (sc.T / 2) ^ 2 := by nlinarith
  have hsq : Real.sqrt ((Fintype.card (Unit × (L ≃ₐ[ℚ] L)) : ℝ) * m * Real.log P) ≤ sc.T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hinImpl
  have hC : radius (w.derivationInProof.lNeCard P m (fun p => a p.2) E) ≤ sc.T / 2 := by
    have := sqrtLog_7
    simp only [NNReal.coe_one, one_mul] at this
    exact this.trans hsq
  have he1 : sc.e ≤ 1 := by
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.addLeLog]
  linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.LamMatrixCondition

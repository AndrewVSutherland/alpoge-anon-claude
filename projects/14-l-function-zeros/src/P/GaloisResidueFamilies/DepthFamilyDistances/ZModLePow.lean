module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.ToListSingletonFoldrNilTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}

theorem spanIdentity_121 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (u : Unit → X) :
    boxSum Finset.univ u = u () := by
  simp only [boxSum, Finset.univ_unique, Finset.toList_singleton, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, boxEqTop]

theorem algebraMapMapRingHom {m : ℕ} {a : MeasurableBddAboveCarrier L} (ha : lamInProof w sc c B m a) :
    w.algebraMapInProof ≤ sc.T ∧ w.subalgebraInProof sc.ω ∧ (UltrafilterTendstoAtTopRepData.depth sc m).n = m := by
  obtain ⟨h1, h2, g, hR, -, -⟩ := ha
  obtain ⟨-, -, hPowIdentity_14, hAlgebraMapLeT⟩ := hR
  refine ⟨?_, hPowIdentity_14.subalgebraInProof_10, UltrafilterTendstoAtTopRepData.depthEqM h1 h2⟩
  rcases le_or_gt w.algebraMapInProof 1 with h | h
  · linarith [sc.tEqLeSelfPowLe]
  · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans hAlgebraMapLeT

theorem depthGtSubmodule (R : QuantitativeNeZeroSubmoduleDepthData w sc c B) {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2) (fun _ => w.submoduleInProof_5 1 X) (R.fractionRingAlgebraMap a q X) := by
  have h := R.submoduleZMod_16 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1)
    (by simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.tEqLeSelfPowLe]) (fun _ => ha) (fun _ => hq)
    (fun _ => hX) (fun _ => le_rfl)
  rw [spanIdentity_121] at h
  simpa only [one_smul] using h

theorem zModLePow_3 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ m), w.ScCondition P m (sc.τ / 4) E (fun _ => w.submoduleInProof_5 1 X) := by
  obtain ⟨hcTImpl, hIn, -⟩ := algebraMapMapRingHom ha
  obtain ⟨-, -, g, ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, ⟨-, -, hPowBound_72, hlo, -⟩⟩, -, -, hAlgebraMapLeT⟩, -, -⟩ := ha
  have hPs : P ∈ w.submoduleAddSubmonoid := hIn hP
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hT := sc.tEqLeSelfPowLe
  have hτ := sc.valuePos_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hMulEqLeSelfPow : g.β * sc.T ≤ sc.lo := (le_self_pow₀ logInProof_149 (by omega)).trans hlo
  have hLoNonneg_2 : 0 < sc.lo := by linarith
  have hY0Impl : 0 ≤ sc.Y := hP0.trans hPY
  have hSubringGtMvPolynomial : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 hPY m
  have realInProof_31 : ((P : ℕ) ^ m : ℕ) ≤ q := by
    have h1 : (P : ℝ) ^ m ≤ q := by
      have : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := by
        have hOneLeLo : 1 ≤ sc.lo := by linarith
        nlinarith [pow_nonneg hY0Impl m]
      linarith [hq.1]
    exact_mod_cast h1
  have hUX : IsUniformLocal fun o (_ : Unit) => X o := by
    let e : expIdentity w.D q ≃ (Unit → expIdentity w.D q) :=
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl }
    exact ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hX e
  obtain ⟨E, squarefreeInProof_10, hMaxEqBy⟩ := w.zModGt_4 (ν := Unit) hPs m (q := fun _ => q) q realInProof_31 (fun _ => le_rfl)
    (fun _ => X) hUX
  refine ⟨E, squarefreeInProof_10, fun α τ' => (hMaxEqBy α τ').trans ?_⟩
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hCardEqBy_9 : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 25 with h | h
    · linarith
    · have h2 : w.algebraMapInProof ^ 2 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hMulEqLeCeil_2 : sc.Y ^ m * sc.lo ≤ q := hq.1
  push_cast
  rw [div_le_iff₀ hq0Impl]
  have hSubfieldMembership : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule (by linarith : (0 : ℝ) ≤ g.β)
    rwa [inv_mul_cancel₀ (by linarith)] at this
  have hkeyImpl : 4 * (Fintype.card w.D : ℝ) ≤ sc.τ * sc.lo := by
    have : sc.T ≤ sc.τ * (g.β * sc.T) := by nlinarith
    nlinarith
  have hPowEqLeTrans_37 : 0 ≤ sc.Y ^ m := pow_nonneg hY0Impl m
  calc (Fintype.card w.D : ℝ) * (P : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
        mul_le_mul_of_nonneg_left hSubringGtMvPolynomial (by linarith)
    _ ≤ sc.τ / 4 * (sc.Y ^ m * sc.lo) := by nlinarith
    _ ≤ sc.τ / 4 * q := mul_le_mul_of_nonneg_left hMulEqLeCeil_2 (by linarith)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.ToListSingletonFoldrNilTheory

module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.PowLeMatrix
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisResidueFamilies.DepthFamilyConstruction.DepthGtSubmodule
public import P.GaloisResidueFamilies.DepthFamilyConstruction.UnfoldQuantitative
public import P.GaloisResidueFamilies.DepthFamilyConstruction.QDepth

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem distLePow_2 {m q q' q'' : ℕ} [NeZero q] [NeZero q'] [NeZero q''] {a a' : MeasurableBddAboveCarrier L}
    (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a') (hle : ∀ τ k μ, a τ k μ ≤ a' τ k μ)
    (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q') (hq'' : IntegralIdentityLogCondition w sc m q'') {X : MixedSampleSpace → expIdentity w.D q}
    {Y : MixedSampleSpace → expIdentity w.D q'} {X' : MixedSampleSpace → expIdentity w.D q''} (hXY : IsUniformLocal (pairVariables X Y)) (hX' : IsUniformLocal X') (s : 𝓞 L)
    (hs : s = 1 ∨ s = -1) (h : eventProbability (fun o => w.submoduleInProof_5 1 X' o ≠ w.submoduleInProof_5 1 X o + s * w.submoduleInProof_5 1 Y o) ≤ sc.τ / 8) :
    dist (R.fractionRingAlgebraMap a q'' X' ⊞₂ R.fractionRingAlgebraMap a' q' Y) (R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q' Y) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hm1, hmn, g, hAddLeFoldl, expInProof_153, hon⟩ := ha
  have ha₀ : lamInProof w sc c B m a := ⟨hm1, hmn, g, hAddLeFoldl, expInProof_153, hon⟩
  obtain ⟨-, -, g', -, -, existsBoundOfContinuousOn⟩ := id ha'
  obtain ⟨hX, hY, -⟩ := indepIff.1 hXY
  have hDepthIdentity_3 : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn
  have hx := MulNonposIffHPosTheory.depthGtSubmodule_3 R ha₀ ha' hq'' hq' hX' hY
  have hx' := MulNonposIffHPosTheory.depthGtSubmodule_3 R ha₀ ha' hq hq' hX hY
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, hLoBound_3, -⟩, -, consValFinOne, hAlgebraMapLeT⟩ := hAddLeFoldl
  have hinImpl : w.subalgebraInProof sc.ω := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.subalgebraInProof_10 w consValFinOne
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have algebraMapInProof_150 : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := hd1Impl.trans algebraMapInProof_150
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hcLT : w.algebraMapInProof ≤ sc.T := (le_self_pow₀ hOneLeC_2 (by norm_num : (10 : ℕ) ≠ 0)).trans hAlgebraMapLeT
  have h32 : 32 * w.algebraMapInProof ≤ sc.T := by
    rcases le_or_gt w.algebraMapInProof 2 with h2 | h2
    · linarith
    · have h9Impl : (2 : ℝ) ^ 9 ≤ w.algebraMapInProof ^ 9 := pow_le_pow_left₀ (by norm_num) h2.le 9
      have h10Impl : w.algebraMapInProof ^ 10 = w.algebraMapInProof * w.algebraMapInProof ^ 9 := by ring
      nlinarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : sc.T ≤ g.β := (le_self_pow₀ coefficientNormInProof hc0).trans hPowBound_72
  have filterInProof_54 : 0 < g.β := by linarith
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ hBaseIdentity_4 hc0).trans hLoBound_3
  have hOneLeLo : 1 ≤ sc.lo := hBaseIdentity_4.trans hlo
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hAlgebraMapIdentity_9 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule filterInProof_54.le
    rwa [inv_mul_cancel₀ filterInProof_54.ne'] at this
  have hCardEqBy_45 : (Fintype.card w.D : ℝ) ≤ sc.τ / 32 * sc.lo := by
    have e1 : sc.τ * (g.β * sc.T) ≤ sc.τ * sc.lo := mul_le_mul_of_nonneg_left hlo hτ.le
    have e2 : sc.τ * g.β * (32 * w.algebraMapInProof) ≤ sc.τ * g.β * sc.T :=
      mul_le_mul_of_nonneg_left h32 (by positivity)
    have e3Impl : w.algebraMapInProof ≤ sc.τ * g.β * w.algebraMapInProof := le_mul_of_one_le_left (by linarith) hAlgebraMapIdentity_9
    linarith
  have hLoc : Loc (fun _ : MixedSampleSpace => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hH0 : H (fun _ : MixedSampleSpace => ()) ≤ (UltrafilterTendstoAtTopRepData.depth sc m).T ^ 2 := by
    have : H (fun _ : MixedSampleSpace => ()) = 0 := by simp [H, eventProbability]
    rw [this]
    positivity
  have key := distLePow_12 (sd := UltrafilterTendstoAtTopRepData.depth sc m) hcLT hinImpl hx hx' hLoc hLoc hH0 hH0
    (s := 0) (s' := 0) zero_le_one zero_le_one (η := 0) ?_
  · simp only [RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop] at key
    calc _ ≤ 0 + (UltrafilterTendstoAtTopRepData.depth sc m).e * (UltrafilterTendstoAtTopRepData.depth sc m).T ^ 2 := key
      _ = sc.e * sc.T ^ 2 := by rw [zero_add]; rfl
  intro P hP
  have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hY0Impl : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans hPY
  have hSubringGtMvPolynomial : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY m
  have hPowEqLeTrans_37 : 0 ≤ sc.Y ^ m := pow_nonneg hY0Impl m
  have hQ : sc.Y ^ m * sc.lo ≤ min (q : ℝ) (q' : ℝ) := le_min hq.1 hq'.1
  have hQPos : (0 : ℝ) < ((min q q' : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_min (Nat.pos_of_ne_zero (NeZero.ne q)) (Nat.pos_of_ne_zero (NeZero.ne q')))
  have hPQ : (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ min q q' := by
    rw [hDepthIdentity_3]
    have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ ((min q q' : ℕ) : ℝ) := by
      push_cast
      calc ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := hSubringGtMvPolynomial
        _ ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right hPowEqLeTrans_37 hOneLeLo
        _ ≤ _ := hQ
    exact_mod_cast this
  have hε : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / ((min q q' : ℕ) : ℝ) ≤
      sc.τ / 32 := by
    rw [div_le_iff₀ hQPos, hDepthIdentity_3]
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
          mul_le_mul_of_nonneg_left hSubringGtMvPolynomial (by positivity)
      _ ≤ sc.τ / 32 * sc.lo * sc.Y ^ m := mul_le_mul_of_nonneg_right hCardEqBy_45 hPowEqLeTrans_37
      _ = sc.τ / 32 * (sc.Y ^ m * sc.lo) := by ring
      _ ≤ sc.τ / 32 * min (q : ℝ) (q' : ℝ) := mul_le_mul_of_nonneg_left hQ (by positivity)
  obtain ⟨E', hEImpl⟩ := SmulOnePiFinTwoEquivTheory.existsSubmoduleZMod_9 w hSp (UltrafilterTendstoAtTopRepData.depth sc m).n (min q q') hPQ
    (min_le_left _ _) (min_le_right _ _) hXY
  have hE := SmulOnePiFinTwoEquivTheory.unfoldQuantitative w hSp hEImpl s hs h
  have hA : ∀ i : Fin 2 × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (![a, a'] i.1 i.2) := by
    rintro ⟨i, τ⟩
    rw [hDepthIdentity_3]
    fin_cases i
    · simpa using (hon τ).1
    · simpa using (existsBoundOfContinuousOn τ).1
  have hle' : ∀ τ k μ, ![a, a'] (0 : Fin 2) τ k μ ≤ ![a, a'] (1 : Fin 2) τ k μ := by
    intro τ k μ
    simpa using hle τ k μ
  refine ⟨UpdateApplySysTheory.submoduleZMod_88 (w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n s) E', E',
    ⟨hE.1, fun α τ => (hE.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩,
    ⟨hEImpl.1, fun α τ => (hEImpl.2 α τ).trans (by change _ ≤ sc.τ; linarith)⟩, ?_⟩
  have hcone := UpdateApplySysTheory.spanIdentity_123 w hSp hA hle' hEImpl (w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n s)
  simp only [hcone, dist_self, le_refl]

theorem distLePow_24 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' q'' : ν → ℕ}
    [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] [∀ i, NeZero (q'' i)] {a a' : ν → MeasurableBddAboveCarrier L}
    (hν : 2 * (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, lamInProof w sc c B m (a i)) (ha' : ∀ i, lamInProof w sc c B m (a' i))
    (hle : ∀ i τ k μ, a i τ k μ ≤ a' i τ k μ) (hq : ∀ i, IntegralIdentityLogCondition w sc m (q i)) (hq' : ∀ i, IntegralIdentityLogCondition w sc m (q' i))
    (hq'' : ∀ i, IntegralIdentityLogCondition w sc m (q'' i)) {X : ∀ i, MixedSampleSpace → expIdentity w.D (q i)} {Y : ∀ i, MixedSampleSpace → expIdentity w.D (q' i)}
    {X' : ∀ i, MixedSampleSpace → expIdentity w.D (q'' i)} (hXY : IsUniformLocal (pairVariables (fun o i => X i o) (fun o i => Y i o)))
    (hGt_35 : IsUniformLocal (pairVariables (fun o i => X' i o) (fun o i => Y i o))) (s : ν → 𝓞 L) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ i, eventProbability (fun o => w.submoduleInProof_5 1 (X' i) o ≠ w.submoduleInProof_5 1 (X i) o + s i * w.submoduleInProof_5 1 (Y i) o) ≤ sc.τ / 8) :
    dist ((boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q'' i) (X' i)) ⊞₂ boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a' i) (q' i) (Y i))
      ((boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) (q i) (X i)) ⊞₂ boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a' i) (q' i) (Y i)) ≤
      sc.e * sc.T ^ 2 := by
  exact SmulOneHqTheory.distLePow_24 R hν hc ha ha' hle hq hq' hq'' hXY hGt_35 s hs h

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

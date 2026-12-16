module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyConstruction.PowLeMatrix
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisPrimeEstimates.TelescopingSums.MatrixBound
public import P.ResidueConePoints.ProfileSpans.MatrixEqZero
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ZModLePow
public import P.GaloisResidueFamilies.DepthFamilyConstruction.ZModGtDepth
public import P.GaloisPrimeEstimates.ModulusChanges.ZModGt
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem indepIffIndepGt {κ : Type} [Fintype κ] [DecidableEq κ] {q q' : ℕ} [NeZero q] [NeZero q']
    (X : MixedSampleSpace → expIdentity w.D q') (submoduleExpIdentity_31 : κ → MixedSampleSpace → expIdentity w.D q) (hU : IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_31 k o)) :
    IsUniformLocal (pairVariables X fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) := by
  obtain ⟨hX, hY, hXY⟩ := indepIff.1 hU
  have hs := Indep.mvPolynomialDvdAeval hY hXY.symm fun x : expIdentity w.D q' =>
    Equiv.addRight (fun _ : κ => expIdentity_2 (w.linearIndependentMemSubmodule 1) q (-lieLeNorm (w.linearIndependentMemSubmodule 1) x))
  exact indepIff.2 ⟨hX, hs.1, hs.2.symm⟩

set_option maxHeartbeats 800000 in
theorem toRingHomEqFinrank {κ : Type} [Fintype κ] [DecidableEq κ] {m q q' : ℕ} [NeZero q] [NeZero q'] (S : κ → MeasurableBddAboveCarrier L)
    (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (hS : ∀ k, lamInProof w sc c B m (S k)) (hsum : lamInProof w sc c B m (∑ k, S k))
    (hdisj : ∀ k l, k ≠ l → rangeIoi_5 m (S k) (S l) = 0) (h01Impl : ∀ k τ j μ, S k τ j μ = 0 ∨ S k τ j μ = 1)
    (hcard : (Fintype.card κ : ℝ) ≤ sc.T ^ (1 / 4 : ℝ)) (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m q')
    (hqqImpl : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 8) (X : MixedSampleSpace → expIdentity w.D q') (submoduleExpIdentity_31 : κ → MixedSampleSpace → expIdentity w.D q)
    (hU : IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_31 k o)) :
    IsUniformLocal (pairVariables X fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) ∧
      dist ((boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ⊞₂
          entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o))
        (R.fractionRingAlgebraMap (∑ k, S k) q' X ⊞₂ entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ≤
        sc.e * sc.T ^ 2 * Fintype.card κ ∧
      conePairing (boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k))
               (entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ≤
        sc.e * sc.T ^ 4 * Fintype.card κ := by
  classical
  have hAU := indepIffIndepGt X submoduleExpIdentity_31 hU
  obtain ⟨hX, hBoundedDegreeIdentity, -⟩ := indepIff.1 hU
  have hDepth_3 : ∀ k, IsUniformLocal (submoduleExpIdentity_31 k) := ((iffCardSubmoduleIndep (E := submoduleExpIdentity_31)).1 hBoundedDegreeIdentity).1
  have hLocEqIndepIff_2 : Loc (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) := (indepIff.1 hAU).2.1.1
  have hAZ := (indepIff.1 hAU).2.1
  obtain ⟨hm1, hmn, g, hAddLeFoldl, expInProof_153, -⟩ := id hsum
  have hn : (UltrafilterTendstoAtTopRepData.depth sc m).n = m := UltrafilterTendstoAtTopRepData.depthEqM hm1 hmn
  obtain ⟨-, hT', heImpl, -⟩ := UltrafilterTendstoAtTopRepData.depthIdentity_2 sc m
  have hT := sc.tEqLeSelfPowLe
  have he0 := sc.valuePos
  have inlInProof_57 := sc.valuePos_2
  have hEBound : 0 ≤ sc.e * sc.T ^ 2 := by positivity
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc := w.cardLeAlgebraMap
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hcTImpl : w.algebraMapInProof ≤ (UltrafilterTendstoAtTopRepData.depth sc m).T :=
    (le_self_pow₀ hOneLeC_2 (by norm_num : (10 : ℕ) ≠ 0)).trans hAddLeFoldl.2.2.2
  have hinImpl : w.subalgebraInProof (UltrafilterTendstoAtTopRepData.depth sc m).ω := hAddLeFoldl.2.2.1.subalgebraInProof_10
  have hMulLeOne_3 : (Fintype.card κ : ℝ) ≤ sc.T := hcard.trans (by
    calc sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have zeroRe_2 : H (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) ≤ sc.T ^ 2 := by
    refine (ZeroFreeHalfPlane.logBound_3 hLocEqIndepIff_2).trans ?_
    have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have hcardImpl : Real.log (Fintype.card (κ → expIdentity w.D q)) =
        Fintype.card κ * (Fintype.card w.D * Real.log q) := by
      simp [Fintype.card_fun, ZMod.card, Real.log_pow] <;> ring
    rw [hcardImpl]
    calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log q) ≤ sc.T * sc.T :=
          mul_le_mul hMulLeOne_3 hq.2 (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  have hSt : ∀ k τ, MeasurableCondition m (S k τ) ∧ ∀ j μ, S k τ j μ ≤ 1 := fun k τ => by
    obtain ⟨-, -, _, -, -, hdiscInProof_2⟩ := hS k
    exact ⟨(hdiscInProof_2 τ).1, (hdiscInProof_2 τ).2.2⟩
  have hIsSaturatedIdentity : ∀ i : κ × (L ≃ₐ[ℚ] L), MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (S i.1 i.2) := fun i => by
    rw [hn]; exact (hSt i.1 i.2).1
  have hle : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ ≤ 1 := fun i => (hSt i.1 i.2).2
  have hMapDivIdentity : ∀ i : κ × (L ≃ₐ[ℚ] L), ∀ j μ, S i.1 i.2 j μ = 0 ∨ S i.1 i.2 j μ = 1 := fun i => h01Impl i.1 i.2
  have hT0Impl : lamInProof w sc c B m (0 : MeasurableBddAboveCarrier L) :=
    ⟨hm1, hmn, g, hAddLeFoldl, expInProof_153, fun τ => ⟨ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory.LeDivSelfNonemptyOfSumNeZeroTheory.measurableCondition_3 m,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp⟩⟩
  obtain ⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, hLoBound_3, -⟩ := hAddLeFoldl.1
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans hPowBound_72
  have filterInProof_54 : 0 < g.β := by linarith
  have hAlgebraMapIdentity_9 : 1 ≤ sc.τ * g.β := by
    have := mul_le_mul_of_nonneg_right hArithmeticActionMemSubmodule filterInProof_54.le
    rwa [inv_mul_cancel₀ filterInProof_54.ne'] at this
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := by nlinarith
  have hMulEqLeSelfPow : g.β * sc.T ≤ sc.lo := by
    have := pow_le_pow_right₀ hBaseIdentity_4 hc
    rw [pow_one] at this
    exact this.trans hLoBound_3
  have hCardEqBy_141 : 10 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h10Impl := hAddLeFoldl.2.2.2
    rcases le_or_gt w.algebraMapInProof 10 with h | h
    · nlinarith
    · have h2 : w.algebraMapInProof ^ 2 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
  have hMulEqBy_73 : sc.T ≤ sc.τ * sc.lo := by
    nlinarith [mul_le_mul_of_nonneg_left hMulEqLeSelfPow inlInProof_57.le, mul_le_mul_of_nonneg_right hAlgebraMapIdentity_9 (by linarith : (0 : ℝ) ≤ sc.T)]
  have hOneLeLo : 1 ≤ sc.lo := by linarith
  have hErrBound : ∀ P ∈ sc.ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n : ℕ) : ℝ) / q' ≤
      sc.τ / 10 ∧ (P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n ≤ q' := by
    intro P hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hY : 0 ≤ sc.Y := le_trans (Nat.cast_nonneg _) hPY
    have hSubgroupZModEqSubmodule : 0 ≤ sc.Y ^ m := pow_nonneg hY m
    have hSubringGtMvPolynomial : (P : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hPY m
    have hCastPosIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ m ≤ sc.τ * q' := by
      nlinarith [mul_le_mul_of_nonneg_left hq'.1 inlInProof_57.le, mul_le_mul_of_nonneg_left hMulEqBy_73 hSubgroupZModEqSubmodule,
        mul_le_mul_of_nonneg_left hCardEqBy_141 hSubgroupZModEqSubmodule]
    have h2 : sc.Y ^ m ≤ q' := by nlinarith [mul_le_mul_of_nonneg_left hOneLeLo hSubgroupZModEqSubmodule, hq'.1]
    rw [hn]
    push_cast
    constructor
    · rw [div_le_iff₀ hCastPosIdentity_2]
      nlinarith [mul_le_mul_of_nonneg_left hSubringGtMvPolynomial (by linarith : (0 : ℝ) ≤ Fintype.card w.D)]
    · exact_mod_cast hSubringGtMvPolynomial.trans h2
  have hMulEqLinearCombination : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 8 := by
    rw [div_le_iff₀ hq0Impl]; linarith
  have hx := R.submoduleZMod_16 m S (fun _ => q) submoduleExpIdentity_31 (fun _ => (1 : ℝ≥0)) hMulLeOne_3 hS (fun _ => hq) hDepth_3 (fun _ => le_rfl)
  have hx' := R.submoduleZMod_16 (ν := Unit) m (fun _ => ∑ k, S k) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hsum) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hx0 := R.submoduleZMod_16 (ν := Unit) m (fun _ => (0 : MeasurableBddAboveCarrier L)) (fun _ => q') (fun _ => X) (fun _ => (1 : ℝ≥0))
    (by simp; linarith) (fun _ => hT0Impl) (fun _ => hq') (fun _ => hX) (fun _ => le_rfl)
  have hbUImpl : ∀ y : w.W.M.F, (boxSum (Finset.univ : Finset Unit) fun _ => y) = y := fun y => by simp [boxSum]
  simp only [one_smul] at hx hx' hx0
  rw [hbUImpl] at hx' hx0
  rw [R.zero] at hx0
  have hcoord : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n))
      (ε : ℝ) (V : Unit → MixedSampleSpace → 𝓞 L), w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n ε E' V → IsUniformLocal (fun o i => E' i o) :=
    fun P E' ε V h => by convert h.1 using 2
  have hz : ∀ (P : Nat.Primes) (E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n)),
      IsUniformLocal (fun o i => E' i o) → ∀ i, w.derivationInProof.coneImpl P (UltrafilterTendstoAtTopRepData.depth sc m).n 0 (E' i) = 0 := fun P E' hEImpl i =>
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory.LeDivSelfNonemptyOfSumNeZeroTheory.coneEqZero_4 w.derivationInProof P _ (((iffCardSubmoduleIndep (E := E')).1 hEImpl).1 i)
  have hCardNeZero_3 : Fintype.card κ ≤ 1 → ∀ P ∈ sc.ω.S, ∀ [NeZero ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n)], ∃
      (E' : Unit × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n)),
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n sc.τ E' (fun _ => w.submoduleInProof_5 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o) ∧
      IsUniformLocal (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 i.1) (fun o' => -w.submoduleInProof_5 1 X o') o))) ∧
      w.ScCondition P (UltrafilterTendstoAtTopRepData.depth sc m).n sc.τ
        (fun i o => E' ((), i.2) o + w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n
          (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 i.1) (fun o' => -w.submoduleInProof_5 1 X o') o)))
        (fun k => w.submoduleInProof_5 1 (submoduleExpIdentity_31 k)) := by
    intro h1 P hP _
    have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
    obtain ⟨he1, realInProof_31⟩ := hErrBound P hP
    obtain ⟨E', hZModConditionEqBy, hHA, hJImpl, idealSpan_49⟩ :=
      PushNegIndepTheory.zModLePow_3 w hSp (n := (UltrafilterTendstoAtTopRepData.depth sc m).n) (Or.inr h1) realInProof_31 X submoduleExpIdentity_31 hU
    exact ⟨E', ⟨hZModConditionEqBy.1, fun α τ' => (hZModConditionEqBy.2 α τ').trans (by linarith)⟩, hHA, hJImpl,
      ⟨idealSpan_49.1, fun α τ' => (idealSpan_49.2 α τ').trans (by linarith)⟩⟩
  have hN : radius (boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ≤ Fintype.card κ * (sc.T / 2) := by
    refine (ZeroFreeHalfPlane.Field.QuantitativeImpl.SumMapToListSqrtMulTheory.spanLeCard_3 w _ _).trans ?_
    have h1 : ∀ k, radius (R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ≤ sc.T / 2 := fun k => by
      have h2 := R.powLeCard hc hc2Impl (hS k) hq (hDepth_3 k)
      have h3 : 0 ≤ radius (R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) := dist_nonneg
      nlinarith
    calc ∑ k ∈ Finset.univ, radius (R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ≤ ∑ _k ∈ (Finset.univ : Finset κ), sc.T / 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = Fintype.card κ * (sc.T / 2) := by simp
  have inlInr : radius (0 : w.W.M.F) ≤ Fintype.card κ * (sc.T / 2) := by
    rw [radius, dist_self]; positivity
  have hPowIdentity_159 : 0 ≤ sc.e * sc.T ^ 3 := by positivity
  have hPowEqMulLeMulOfNonnegLeft_22 : sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.T by linarith) hEBound]
  refine ⟨hAU, ?_, ?_⟩
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [boxSum, R.zero]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : dist ((boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o))
            (R.fractionRingAlgebraMap (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 2 := by
            refine distLePow_12 hcTImpl hinImpl hx hx' hLocEqIndepIff_2 hLocEqIndepIff_2 zeroRe_2 zeroRe_2 le_rfl le_rfl ?_
            intro P hP
            have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
            haveI : NeZero ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', hZModConditionEqBy, hHA, hJImpl, idealSpan_49⟩ := hCardNeZero_3 h1 P hP
            refine ⟨_, E', idealSpan_49, hZModConditionEqBy, ?_⟩
            have hc' := AuxInsertEraseTheory.distIdentity_11 w   hSp (fun i => S i.1 i.2) hIsSaturatedIdentity hle hMapDivIdentity (fun k l _ existsDenCast => absurd (Fintype.card_le_one_iff.1 h1 k l) existsDenCast) hAZ E' (hcoord P E' _ _ hZModConditionEqBy)
              hHA (fun i a => w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (a i.1))) hJImpl
            simp only [one_smul, Finset.sum_apply]
            exact (dist_eq_zero.2 hc').le
        simp only [one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        calc _ ≤ 0 + sc.e * sc.T ^ 2 := key
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk hEBound]
    · have key : dist ((boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o))
            (R.fractionRingAlgebraMap (∑ k, S k) q' X ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := by
          refine distLePow_12 hcTImpl hinImpl hx hx' hLocEqIndepIff_2 hLocEqIndepIff_2 zeroRe_2 zeroRe_2 le_rfl le_rfl ?_
          intro P hP
          obtain ⟨E, E', hE, hEImpl, hd, -⟩ :=
            CompHmnTheory.zModGtDepth S hc hS hsum hdisj h01Impl hcard h2 hq hq' hqqImpl X submoduleExpIdentity_31 hU P hP
          refine ⟨E, E', hE, hEImpl, ?_⟩
          simp only [one_smul]
          exact hd
      simp only [one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 2 := key
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hk hEBound]
  · rcases Nat.lt_or_ge (Fintype.card κ) 2 with h2 | h2
    · rcases Nat.eq_zero_or_pos (Fintype.card κ) with h0 | h0
      · haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
        simp [boxSum]
      · have h1 : Fintype.card κ ≤ 1 := by omega
        have key : 0 - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ conePairing ((boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ⊞₂ (0 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ∧
            conePairing ((boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ⊞₂ (0 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
            refine powLeMatrix_22 hcTImpl hinImpl hx hx0 hLocEqIndepIff_2 hLocEqIndepIff_2 zeroRe_2 zeroRe_2 zero_le_one le_rfl hN inlInr ?_
            intro P hP
            have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
            haveI : NeZero ((P : ℕ) ^ (UltrafilterTendstoAtTopRepData.depth sc m).n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
            obtain ⟨E', hZModConditionEqBy, hHA, hJImpl, idealSpan_49⟩ := hCardNeZero_3 h1 P hP
            refine ⟨_, E', idealSpan_49, hZModConditionEqBy, ?_⟩
            have hc' := AuxInsertEraseTheory.matrixEqZero_41     w hSp (fun i => S i.1 i.2) hIsSaturatedIdentity hle hMapDivIdentity (fun k l _ existsDenCast => absurd (Fintype.card_le_one_iff.1 h1 k l) existsDenCast) hAZ E'
              (hcoord P E' _ _ hZModConditionEqBy) hHA (fun i a => w.fractionRingAlgebraMap P (UltrafilterTendstoAtTopRepData.depth sc m).n (i.2 • lieLeNorm (w.linearIndependentMemSubmodule 1) (a i.1))) hJImpl
            simp only [Pi.zero_apply, hz P E' (hcoord P E' _ _ hZModConditionEqBy), ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory.LeDivSelfNonemptyOfSumNeZeroTheory.spanEqZero_6,
              RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity, one_smul]
            erw [RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity]
            exact ⟨hc'.ge, hc'.le⟩
        simp only [RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity, one_smul] at key
        have hk : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h0
        have hfin : Fintype.card κ * (sc.T / 2) + 1 ≤ sc.T * Fintype.card κ := by nlinarith
        calc _ ≤ 0 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
          _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin hPowIdentity_159]
          _ = _ := by ring
    · have key : -(sc.e * sc.T ^ 2) - sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) ≤ conePairing ((boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ⊞₂ (0 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ∧
            conePairing ((boxSum Finset.univ fun k => R.fractionRingAlgebraMap (S k) q (submoduleExpIdentity_31 k)) ⊞₂ (0 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ((0 : w.W.M.F) ⊞₂ (1 : ℝ≥0) • entropyFiltration w.W (fun o k => w.submoduleSubfieldZMod 1 (submoduleExpIdentity_31 k) (fun o' => -w.submoduleInProof_5 1 X o') o)) ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := by
          refine powLeMatrix_22 hcTImpl hinImpl hx hx0 hLocEqIndepIff_2 hLocEqIndepIff_2 zeroRe_2 zeroRe_2 zero_le_one le_rfl hN inlInr ?_
          intro P hP
          obtain ⟨E, E', hE, hEImpl, -, hip⟩ :=
            CompHmnTheory.zModGtDepth S hc hS hsum hdisj h01Impl hcard h2 hq hq' hqqImpl X submoduleExpIdentity_31 hU P hP
          refine ⟨E, E', hE, hEImpl, ?_⟩
          simp only [Pi.zero_apply, hz P E' (hcoord P E' _ _ hEImpl), ZeroFreeHalfPlane.Field.QuantitativeImpl.FoldrConsHconeTheory.HconeSysTheory.LeDivSelfNonemptyOfSumNeZeroTheory.spanEqZero_6,
            RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity, one_smul]
          erw [RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity]
          exact abs_le.1 hip
      simp only [RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop, RadialMetricAction.xIdentity, one_smul] at key
      have hk : (2 : ℝ) ≤ Fintype.card κ := by exact_mod_cast h2
      have hfin : Fintype.card κ * (sc.T / 2) + 2 ≤ sc.T * Fintype.card κ := by nlinarith
      calc _ ≤ sc.e * sc.T ^ 2 + sc.e * sc.T ^ 3 * (Fintype.card κ * (sc.T / 2) + 1) := key.2
        _ ≤ sc.e * sc.T ^ 3 * (sc.T * Fintype.card κ) := by nlinarith [mul_le_mul_of_nonneg_left hfin hPowIdentity_159]
        _ = _ := by ring

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

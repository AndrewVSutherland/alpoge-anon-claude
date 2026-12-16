module

public import P.FrobeniusLocalAnalysis.MixedRadixResidues.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowGt
public import P.GaloisPrimeEstimates.ResidueCoordinates.ZModBound
public import P.GaloisReductionEstimates.RationalPointHeights.BijectiveCast

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ToNatOneValNatCastOfLtTheory

namespace ToNatOneValNatCastOfLtTheory_2

theorem cardBound_292 (E : LocalResolutionData L) {κ : ℕ} (epInProof_3 : E.SubringLamCondition (κ + 2)) :
    (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) ≤ E.sc.τ / 8 := by
  have hcR : κ + 2 ≤ E.matrixInProof_11 := epInProof_3.1
  have hZT : E.Z ^ (κ + 2) ≤ E.sc.T := epInProof_3.2.1
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hW := E.logBound.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hW.2.2.1
  have logInProof_149 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hLogEqBy_2 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo :=
    (pow_le_pow_right₀ logInProof_149 (by omega : 2 ≤ E.matrixInProof_11)).trans hW.2.2.2.1
  have hPowEqLocalResolutionData : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [LocalResolutionData.Υ, Nat.cast_pow]; exact E.hPowBound_9
  have hPowEqBy_196 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) := by
    have h1 : ((E.g.β * E.sc.T) ^ 2) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hLogEqBy_2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ _ := h1.trans hPowEqLocalResolutionData
  have hAlgebraMapIdentity_9 : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
  have filterInProof_54 : 0 < E.g.β := by linarith
  have hLtOfLtOfLeIdentity_6 : (0 : ℝ) < E.Υ := lt_of_lt_of_le (by positivity) hPowEqBy_196
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.mBound) _
    exact_mod_cast (h1.le.trans h2)
  have hLeTransIdentity_87 : E.Z ≤ E.sc.T :=
    (le_self_pow₀ hZ1 (by omega : κ + 2 ≠ 0)).trans hZT
  have hdT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hLeTransIdentity_87
  have hPowEqLeTrans_11 : E.Z ^ κ ≤ E.sc.T := (pow_le_pow_right₀ hZ1 (by omega : κ ≤ κ + 2)).trans hZT
  have hderivPowAt : (8 : ℝ) ≤ E.sc.T := by linarith [E.sc.tEqLeSelfPowLe]
  have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hPowIdentity_527 : (0 : ℝ) ≤ E.Z ^ κ := by positivity
  have key : 8 * ((Fintype.card E.w.D : ℝ) * E.Z ^ κ) ≤ E.sc.τ * E.Υ := by
    have a1 : (Fintype.card E.w.D : ℝ) * E.Z ^ κ ≤ E.sc.T * E.sc.T := mul_le_mul hdT hPowEqLeTrans_11 hPowIdentity_527 (by linarith)
    have a2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.Υ :=
      mul_le_mul hAlgebraMapIdentity_9 hPowEqBy_196 (by positivity) (le_trans (by positivity) hAlgebraMapIdentity_9)
    have a3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by field_simp
    have a4Impl : (1 : ℝ) ≤ E.g.β ^ 3 := one_le_pow₀ hβ
    have ackBound_2 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) a4Impl
    have ackBound_3 : 8 * (E.sc.T * E.sc.T) ≤ E.sc.T ^ 4 := by
      have t2 : (64 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
      have t3Impl := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ E.sc.T ^ 2)
      have univPiFinset : E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 := by ring
      have ltOfLeOfNeSubAddCancel : E.sc.T * E.sc.T = E.sc.T ^ 2 := by ring
      rw [univPiFinset, ltOfLeOfNeSubAddCancel]
      nlinarith
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ hLtOfLtOfLeIdentity_6 (by norm_num)]
  nlinarith

theorem sumIdentity_689 (E : LocalResolutionData L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)
    (hEqInProof_59 : ∀ i j, G i j = 0 ∨ G i j = 1) {mvPolynomialGt_2 : ι → ℕ} [∀ i, NeZero (mvPolynomialGt_2 i)]
    (Y : ι → MixedSampleSpace → expIdentity E.w.D E.top) (X' : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (i : ι) (ω : MixedSampleSpace)
    (h : ∀ c, (Y i ω c).val + ∑ l, mvPolynomialGt_2 l < E.top) :
    E.w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G Y X' i) ω =
      1 * E.w.submoduleInProof_5 1 (Y i) ω + ∑ l, (G i l : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (X' l ω) := by
  have hvalImpl : ∀ c, ((IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G Y X' i ω c).val : ℤ) =
      ((Y i ω c).val : ℤ) + ∑ l, G i l * ((X' l ω c).val : ℤ) := by
    intro c
    have hle : ∑ l, (G i l).toNat * (X' l ω c).val ≤ ∑ l, mvPolynomialGt_2 l := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases hEqInProof_59 i l with hg | hg
      · simp [hg]
      · simp only [hg, Int.toNat_one, one_mul]
        exact (ZMod.val_lt _).le
    have hn : (Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val < E.top := by
      have := h c
      omega
    have hs : IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G Y X' i ω c =
        (((Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val : ℕ) : ZMod E.top) := by
      unfold IsGaloisNeZeroTheory_3.submoduleExpIdentity_13
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases hEqInProof_59 i l with hg | hg <;> simp [hg]
    rw [hs, ZMod.val_natCast_of_lt hn]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases hEqInProof_59 i l with hg | hg <;> simp [hg]
  simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, ZeroFreeHalfPlane.Field.lieLeNorm, hvalImpl, add_smul, Finset.sum_add_distrib, one_mul,
    Finset.sum_smul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, zsmul_eq_mul]

end ToNatOneValNatCastOfLtTheory_2

theorem mulLeTop_2 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (mvPolynomialGt_2 naturalInProof_52 : ι → ℕ) [∀ i, NeZero (mvPolynomialGt_2 i)]
      [∀ i, NeZero (naturalInProof_52 i)] (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (mvPolynomialGt_2 i)) (D : ∀ i, MixedSampleSpace → expIdentity E.w.D (naturalInProof_52 i))
      (H : ι → MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ mvPolynomialGt_2 i) → (∀ i, E.P ^ r ∣ naturalInProof_52 i) → (∀ i, naturalInProof_52 i * E.Υ ≤ mvPolynomialGt_2 i) → (∀ i, mvPolynomialGt_2 i * E.Υ ≤ E.top) →
      IsUniformLocal (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      ∀ i, eventProbability (fun o => E.w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H)
          (fun l => IsGaloisNeZeroTheory_3.computableGtSub (X l) (D l)) i) o ≠
          1 * E.w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (IsGaloisNeZeroTheory_3.computableGtSub (X l) (D l) o)) ≤ E.sc.τ / 8 := by
  intro κ
  refine ⟨κ + 2, ?_⟩
  intro E hE ι _ _ r G mvPolynomialGt_2 naturalInProof_52 _ _ X D H hcard hr hEqInProof_59 hdetImpl hdimLe_2 hdInProof hcardHdimLe hqX hU i
  classical
  have hAddLeFoldl := ToNatOneValNatCastOfLtTheory_2.cardBound_292 E hE
  have presheafInProof_2 := CoeProdMapCoeIdTheory.powGt_28 E r G mvPolynomialGt_2 naturalInProof_52 X D H hr hdetImpl hdInProof hU
  have hL : IsUniformLocal (fun ω i => IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω) := (indepIff.1 presheafInProof_2).1
  have isIntegralInProof_182 : IsUniformLocal (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i) :=
    ((iffCardSubmoduleIndep (E := fun i ω => IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω)).1 hL).1 i
  have hLc : ∀ c : E.w.D, IsUniformLocal (fun ω => IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω c) := fun c =>
    ((iffCardSubmoduleIndep (E := fun c ω => IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω c)).1 isIntegralInProof_182).1 c
  set K : ℕ := ∑ l, mvPolynomialGt_2 l with topInProof_139
  have hMvPolynomialEqK : ∀ ω, (E.w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_13 E G (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H)
      (fun l => IsGaloisNeZeroTheory_3.computableGtSub (X l) (D l)) i) ω ≠
        1 * E.w.submoduleInProof_5 1 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i) ω +
          ∑ l, (G i l : 𝓞 L) * lieLeNorm (E.w.linearIndependentMemSubmodule 1) (IsGaloisNeZeroTheory_3.computableGtSub (X l) (D l) ω)) →
      ∃ c : E.w.D, E.top - K ≤ (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω c).val := by
    intro ω hNeInProof
    by_contra hno
    push_neg at hno
    apply hNeInProof
    refine ToNatOneValNatCastOfLtTheory_2.sumIdentity_689 E G hEqInProof_59 (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H) (fun l => IsGaloisNeZeroTheory_3.computableGtSub (X l) (D l)) i ω
      fun c => ?_
    have := hno c
    omega
  have htop : (0 : ℝ) < E.top := by
    have : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hLtOfLtOfLeIdentity_6 : (0 : ℝ) < E.Υ := by
    have : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hIntermediateFieldEqTop_6 : (K : ℝ) / E.top ≤ E.Z ^ κ / E.Υ := by
    have h1 : (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := by
      have h2 : ∀ l, (mvPolynomialGt_2 l : ℝ) * E.Υ ≤ E.top := fun l => by exact_mod_cast hqX l
      calc (K : ℝ) * E.Υ = ∑ l, (mvPolynomialGt_2 l : ℝ) * E.Υ := by rw [topInProof_139]; push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ _l : ι, (E.top : ℝ) := Finset.sum_le_sum fun l _ => h2 l
        _ = Fintype.card ι * E.top := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ htop hLtOfLtOfLeIdentity_6]
    calc (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := h1
      _ ≤ E.Z ^ κ * E.top := mul_le_mul_of_nonneg_right hcard htop.le
  calc _ ≤ eventProbability (fun ω => ∃ c : E.w.D, E.top - K ≤ (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω c).val) :=
        AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe hMvPolynomialEqK
    _ ≤ ∑ c : E.w.D, eventProbability (fun ω => E.top - K ≤ (IsGaloisNeZeroTheory_3.submoduleExpIdentity_7 E G r D H i ω c).val) :=
        ArtinLSeries.GaloisConjugateShifts.SurjectiveIffBijectiveFilterOrTheory.sumBound_3 _
    _ ≤ ∑ _c : E.w.D, (K : ℝ) / E.top := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (ZeroFreeHalfPlane.MulModMulRightOfPredOrTheory.subBound_8 (hLc c) _).trans ?_
        refine div_le_div_of_nonneg_right ?_ htop.le
        exact_mod_cast (by omega : E.top - (E.top - K) ≤ K)
    _ = (Fintype.card E.w.D : ℝ) * ((K : ℝ) / E.top) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) :=
        mul_le_mul_of_nonneg_left hIntermediateFieldEqTop_6 (Nat.cast_nonneg _)
    _ ≤ E.sc.τ / 8 := hAddLeFoldl

end ToNatOneValNatCastOfLtTheory

end ArtinLSeries.LocalResolutionData

end

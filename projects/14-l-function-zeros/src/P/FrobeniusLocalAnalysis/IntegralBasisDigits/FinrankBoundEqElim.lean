module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ZModCardPi
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ZModTop
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finrankBoundEqZMod_3 (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [LocalResolutionData.finrankBound, expIdentity_2, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, reprIdentity]

theorem rLePow_9 (E : LocalResolutionData L) {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have h : (r : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := hr.trans ((pow_le_pow_right₀ hZ1 (by norm_num)).trans (Nat.le_ceil _))
  exact_mod_cast h

theorem cardBound_141 (E : LocalResolutionData L) (hE : E.SubringLamCondition 1) {m r q : ℕ} (hs : E.NumberFieldCloseLogHeightSetupData m r q) :
    Fintype.card E.w.D * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 32 := by
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) ≤ E.sc.T := by linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hW := E.logBound.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hW.2.2.1
  have hArithmeticActionMemSubmodule : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
  have logInProof_149 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    (le_self_pow₀ logInProof_149 (by have := hE.1; omega)).trans hW.2.2.2.1
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [LocalResolutionData.Υ, Nat.cast_pow]; exact E.hPowBound_9
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast ncardInProof_6
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ (E.P : ℝ) - 1 by linarith) (Fintype.card E.w.D)
    have h1 : (1 : ℝ) + ((E.P : ℝ) - 1) = E.P := by ring
    rw [h1] at hb
    have h2 : (Fintype.card E.w.D : ℝ) ≤ 1 + (Fintype.card E.w.D : ℝ) * ((E.P : ℝ) - 1) := by
      nlinarith [(Nat.cast_nonneg (Fintype.card E.w.D) : (0 : ℝ) ≤ _)]
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    exact h2.trans (hb.trans (E.pow_le.trans hZT))
  have hLoNonneg_2 : 0 ≤ E.sc.lo := le_trans (by linarith) hlo
  have hPowEqPowLePowRight_11 : E.g.β * E.sc.T ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.g.β * E.sc.T ^ 4 ≤ (E.g.β * E.sc.T) ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by norm_num)) (by positivity)
    have a2 : (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
    have a3 : E.sc.lo ^ 4 = (E.sc.lo ^ 2) ^ 2 := by ring
    have a4Impl : (E.sc.lo ^ 2) ^ 2 ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hOneBound_29 2
    linarith
  have filterInProof_54 : 0 < E.g.β := by linarith
  have hkeyImpl : 32 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by
    have b1Impl : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) = E.sc.T ^ 4 := by field_simp
    have b2Impl : E.g.β⁻¹ * (E.g.β * E.sc.T ^ 4) ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
      mul_le_mul hArithmeticActionMemSubmodule hPowEqPowLePowRight_11 (by positivity) (le_trans (by positivity) hArithmeticActionMemSubmodule)
    have b3Impl : 32 * E.sc.T ≤ E.sc.T ^ 4 := by
      have t2 : 32 * E.sc.T ≤ E.sc.T ^ 2 := by
        nlinarith [mul_nonneg hT0Impl (by linarith [E.sc.tEqLeSelfPowLe] : (0 : ℝ) ≤ E.sc.T - 32)]
      exact t2.trans (pow_le_pow_right₀ coefficientNormInProof (by norm_num))
    linarith
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have primeInProof_32 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < E.P) r
  have hq0Impl : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos primeInProof_32 (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) hq
  rw [div_le_iff₀ hq0Impl]
  have inlInProof_57 : 0 ≤ E.sc.τ := le_trans (by positivity) hArithmeticActionMemSubmodule
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) = ((E.P ^ r : ℕ) : ℝ) * (32 * Fintype.card E.w.D) / 32 := by ring
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.τ * (E.Υ : ℝ) ^ 2) / 32 := by gcongr
    _ = E.sc.τ / 32 * (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) := by ring
    _ ≤ E.sc.τ / 32 * q := mul_le_mul_of_nonneg_left hq (by positivity)

theorem liftEqCastSucc : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.NumberFieldCloseLogHeightSetupData m r (q i)) → E.LocalResolutionDataCondition X →
      ∃ elimInProof_4 : ι → MixedSampleSpace → expIdentity E.w.D E.top, E.LocalResolutionDataCondition elimInProof_4 ∧
        ∀ i, eventProbability (fun o => E.finrankBound r (elimInProof_4 i) o ≠ E.finrankBound r (X i) o) ≤ E.sc.τ / 32 := by
  refine ⟨1, fun E hE ι _ _ m r q _ X hr hs hX => ?_⟩
  have hRLePow := rLePow_9 E hr
  have hk : ∀ i, E.P ^ r ≤ q i := fun i =>
    le_trans (le_mul_of_one_le_right (Nat.zero_le _)
      (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne E.Υ)))) (hs i).2.1
  have hX' : IsUniformLocal (fun o i => X i o) := hX
  obtain ⟨Ê, toNNRealInProof_27, aevalInProof_80⟩ := SubtypePiEquivPiLeOfNotLtTheory.expIdentityLeCard_8 (E.P ^ r) q X hk hX'
  have hHX : IsUniformLocal (fun ω => ((fun i => Ê i ω), ())) :=
    ExportDependsOnTheory.submoduleIndep toNNRealInProof_27 (Equiv.prodPUnit (ι → expIdentity E.w.D (E.P ^ r))).symm
  obtain ⟨elimInProof_4, hXs, hres⟩ := ModModDivLtIffLtMulTheory.expIdentityIdentity_4 E r hRLePow Ê (fun _ => ()) hHX
  refine ⟨elimInProof_4, ExportDependsOnTheory.submoduleSubmoduleHA hXs, fun i => ?_⟩
  rw [hres i]
  have h1 : ∀ o, E.finrankBound r (X i) o = fun j => (((X i o j).val : ℤ) : ZMod (E.P ^ r)) :=
    fun o => funext (finrankBoundEqZMod_3 E r (X i) o)
  simp only [h1]
  exact (aevalInProof_80 i).trans (cardBound_141 E hE (hs i))

theorem finrankBoundEqElim (E : LocalResolutionData L) {μ : Type} [Fintype μ] [DecidableEq μ] (G : Matrix (Option μ) (Option μ) ℤ)
    (elimInProof_4 : Option μ → MixedSampleSpace → expIdentity E.w.D E.top) (hG : G = 1 ∨ G = matrixInProof_183 μ) (hX : E.LocalResolutionDataCondition elimInProof_4) :
    E.LocalResolutionDataCondition (fun i ω => ∑ j, G i j • elimInProof_4 j ω) ∧
      ∀ r : ℕ, (r : ℝ) ≤ E.Z ^ 3 → ∀ i, E.finrankBound r (fun ω => ∑ j, G i j • elimInProof_4 j ω) = E.submoduleExpIdentity_6 G r elimInProof_4 i := by
  classical
  let F : (Option μ → expIdentity E.w.D E.top) →+ (Option μ → expIdentity E.w.D E.top) :=
    { toFun := fun x i => ∑ j, G i j • x j
      map_zero' := by funext i; simp
      map_add' := fun x y => by funext i; simp [smul_add, Finset.sum_add_distrib] }
  have hF : Function.Surjective F := by
    rcases hG with rfl | rfl
    · intro y
      refine ⟨y, ?_⟩
      funext i
      simp [F, Matrix.one_apply]
    · intro y
      refine ⟨fun j => match j with
        | none => y none
        | some k => y (some k) - y none, ?_⟩
      funext i
      cases i with
      | none => simp [F, LocalResolutionData.matrixInProof_183, Fintype.sum_option]
      | some k => simp [F, LocalResolutionData.matrixInProof_183, Fintype.sum_option, ite_smul]
  have hX' : IsUniformLocal (fun o i => elimInProof_4 i o) := hX
  refine ⟨IsUniformLocal.comp hX' (cardEqFintypeCardCardSubtype F hF), fun r hr i => ?_⟩
  have hRLePow := rLePow_9 E hr
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hRLePow
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hres : ∀ (Y : MixedSampleSpace → expIdentity E.w.D E.top) (o : MixedSampleSpace) (j : E.w.D), E.finrankBound r Y o j = g (Y o j) := by
    intro Y o j
    show E.finrankBound r Y o j = ZMod.cast (Y o j)
    rw [finrankBoundEqZMod_3, ZMod.cast_eq_val, Int.cast_natCast]
  funext o j
  simp only [hres, LocalResolutionData.submoduleExpIdentity_6, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_2

end

module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.IcoLeCard
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ZModCardPi
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.ResidueConePoints.ProjectiveLinePoints.BinEntropyBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finrankBoundEqZMod_13 (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) :
    E.finrankBound r X o = fun c => (((X o c).val : ℤ) : ZMod (E.P ^ r)) := by
  funext c
  simp only [LocalResolutionData.finrankBound, ZeroFreeHalfPlane.Field.expIdentity_2, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5]
  rw [QuantitativeImpl.PairMemDomUpperData.reprIdentity_5 E.w]

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B :=
  measureReal_mono fun o ho => h o ho

theorem powLeQ_6 (E : LocalResolutionData L) {m r q : ℕ} (hq : E.TopCondition m (2 * r) q) : E.P ^ (2 * r) ≤ q := by
  have h1 := hq.2.1
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
  exact_mod_cast (Nat.le_mul_of_pos_right _ h3).trans (by exact_mod_cast h1)

theorem cardBound_287 (E : LocalResolutionData L) {m r q : ℕ} (hAdm : IntegralIdentityLogCondition E.w E.sc m q) (hq : E.TopCondition m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((2 * r : ℕ) * Real.log (E.P : ℝ)) ≤ E.sc.T := by
  have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
  have h1 : ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ q := by exact_mod_cast powLeQ_6 E hq
  have h2 : Real.log ((E.P ^ (2 * r) : ℕ) : ℝ) ≤ Real.log q :=
    Real.log_le_log (by positivity) h1
  push_cast at h2
  rw [Real.log_pow] at h2
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hAdm.2

theorem logBound_35 (E : LocalResolutionData L) {m r q j : ℕ} (hj : j < r) (hAdm : IntegralIdentityLogCondition E.w E.sc m q)
    (hq : E.TopCondition m (2 * r) q) : Real.log (Fintype.card (expIdentity E.w.D (E.P ^ (j + 1)))) ≤ E.sc.T := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  simp only [ZeroFreeHalfPlane.Field.expIdentity, Fintype.card_fun, ZMod.card]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  refine le_trans ?_ (cardBound_287 E hAdm hq)
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hj' : ((j + 1 : ℕ) : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ 2 * r)
  push_cast at hj'
  push_cast
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj' hl) (by positivity)

theorem cardLePow_2 (k : ℕ) (E : LocalResolutionData L) (hE : E.SubringLamCondition (4 * k + 20)) {m r q : ℕ} (hq : E.TopCondition m (2 * r) q) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hW := E.logBound.1.2
  have logInProof_149 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := hW.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := hW.2.2.2.1
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) logInProof_149
  have hDisjointUnionIdentity : E.sc.T ^ (4 * k + 20) ≤ E.sc.lo := by
    calc E.sc.T ^ (4 * k + 20) ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hcR
      _ ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := pow_le_pow_left₀ (by linarith) (by nlinarith) _
      _ ≤ E.sc.lo := hlo
  have hOneLeLo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ coefficientNormInProof) hDisjointUnionIdentity
  have hOneBound_29 : E.sc.lo ≤ (E.Υ : ℝ) := by
    have := E.hPowBound_9
    simp only [LocalResolutionData.Υ]
    push_cast
    nlinarith
  have hLeTransIdentity_36 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h5 : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
        exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast (E.p.1.P).prop.two_le
      exact this.le.trans (pow_le_pow_left₀ (by norm_num) h2 _)
    exact h5.trans E.pow_le
  have hq' : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 ≤ q := by
    have h1 := hq.2.1
    have hP0 : 0 < E.P := Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right hP0 (by omega)
    have h3 : E.P ^ r * E.Υ ^ 4 ≤ q := le_trans (Nat.mul_le_mul_right _ h2) (by exact_mod_cast h1)
    exact_mod_cast h3
  have primeInProof_32 : (0 : ℝ) < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (Nat.pos_of_ne_zero (Fact.out : E.P.Prime).ne_zero) _
    exact_mod_cast this
  have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ E.Υ := hOneLeLo.trans hOneBound_29
  have hPowIdentity_167 : E.sc.T ^ (4 * k + 20) ≤ (E.Υ : ℝ) ^ 4 :=
    (hDisjointUnionIdentity.trans hOneBound_29).trans (le_self_pow₀ hOneLeIffNeZeroIdentity (by norm_num))
  have hq0Impl : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq'
  rw [div_le_iff₀ hq0Impl]
  have hPowEqPolynomial : (0 : ℝ) < E.sc.T ^ (4 * (k + 3) + 4) := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hPowEqPolynomial]
  have e1 : E.sc.T ^ (4 * k + 20) = E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4 := by
    rw [← pow_add]; ring_nf
  have hcoordEach_2 : E.sc.T ≤ E.sc.T ^ 4 := le_self_pow₀ coefficientNormInProof (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4)
      ≤ E.sc.T * ((E.P ^ r : ℕ) : ℝ) * E.sc.T ^ (4 * (k + 3) + 4) := by gcongr; exact hd.trans hLeTransIdentity_36
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.sc.T ^ (4 * (k + 3) + 4) * E.sc.T ^ 4) := by
        have h := mul_le_mul_of_nonneg_left hcoordEach_2 (mul_pos primeInProof_32 hPowEqPolynomial).le
        linarith [h]
    _ ≤ ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 4 := by rw [← e1]; gcongr
    _ ≤ q := hq'

theorem sqrtBound_3 (k : ℕ) (E : LocalResolutionData L) (hE : E.SubringLamCondition (4 * k + 20)) {B δ : ℝ} (hB0 : 0 ≤ B)
    (hB : B ≤ E.sc.T * (E.A : ℝ) ^ 2) (hValueNonneg : 0 ≤ δ) (hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8) :
    (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  obtain ⟨hcR, hZT, -⟩ := hE
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.tEqLeSelfPowLe]
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hLeTransIdentity_36 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hZT
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) E.logBound.1.2.2.2.1
  have hMatrixNonneg : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hA0Impl : (0 : ℝ) ≤ E.A := E.A.2
  have hsB : Real.sqrt B ≤ E.sc.T * E.A := by
    rw [Real.sqrt_le_left]
    · nlinarith [mul_le_mul_of_nonneg_right coefficientNormInProof (sq_nonneg (E.A : ℝ))]
    · positivity
  have hTBound_4 : δ ≤ E.sc.T := by
    have : (E.sc.T ^ (k + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    linarith
  have h1 : (E.A : ℝ) * δ * (2 * Real.sqrt B + E.A * δ) ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ := by
    have gam_3 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg hA0Impl hValueNonneg
    have : 2 * Real.sqrt B + E.A * δ ≤ 3 * (E.sc.T * E.A) := by nlinarith
    nlinarith
  have ncardInProof_5 : (0 : ℝ) < E.sc.T ^ (k + 3) := by positivity
  have hPowEqPowAdd : (0 : ℝ) < E.Z ^ k := by positivity
  have h2 : 3 * E.sc.T * (E.A : ℝ) ^ 2 * δ ≤ 3 * E.sc.T * (E.A : ℝ) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) :=
    mul_le_mul_of_nonneg_left hδ (by positivity)
  refine h1.trans (h2.trans ?_)
  rw [hMatrixNonneg]
  have hPowEqPowLePowLeft_39 : E.Z ^ (k + 2) ≤ E.sc.T ^ (k + 2) := pow_le_pow_left₀ (by linarith) hLeTransIdentity_36 _
  rw [show 3 * E.sc.T * (E.g.β * E.Z) ^ 2 * ((E.sc.T ^ (k + 3))⁻¹ / 8) =
      E.g.β ^ 2 * (3 * E.sc.T * E.Z ^ 2 / (8 * E.sc.T ^ (k + 3))) by field_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hPowEqPowAdd]
  have e2 : E.sc.T ^ (k + 3) = E.sc.T * E.sc.T ^ (k + 2) := by ring
  have e3Impl : E.Z ^ 2 * E.Z ^ k = E.Z ^ (k + 2) := by ring
  rw [e2]
  nlinarith [hPowEqPowLePowLeft_39, mul_le_mul_of_nonneg_left hPowEqPowLePowLeft_39 (by linarith : (0 : ℝ) ≤ E.sc.T)]

theorem cardLePow_5 (E : LocalResolutionData L) {m r q : ℕ} (σ : ℕ → ℝ) (hσ : Antitone σ) (hA : ∀ j, σ j ≤ E.A)
    (h0 : ∀ j, r ≤ j → σ j = 0) (hAdm : IntegralIdentityLogCondition E.w E.sc m q) (hq : E.TopCondition m (2 * r) q) :
    Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.sc.T * (E.A : ℝ) ^ 2 := by
  have hP1 : 1 ≤ (E.P : ℝ) := by exact_mod_cast (Fact.out : E.P.Prime).one_lt.le
  have hl : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  have hs : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ r * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ _j ∈ Finset.range r, (E.A : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hByIdentity_508 : 0 ≤ σ j := by
            have := hσ (le_of_lt (Finset.mem_range.1 hj))
            rw [h0 r le_rfl] at this
            exact this
          exact pow_le_pow_left₀ hByIdentity_508 (hA j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have ht := cardBound_287 E hAdm hq
  push_cast at ht
  have hx : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r := by positivity
  have he : (Fintype.card E.w.D : ℝ) * (2 * r * Real.log (E.P : ℝ)) =
      2 * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r) := by ring
  have hr : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * r ≤ E.sc.T := by linarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2
      ≤ Fintype.card E.w.D * Real.log (E.P : ℝ) * (r * (E.A : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (Fintype.card E.w.D * Real.log (E.P : ℝ) * r) * (E.A : ℝ) ^ 2 := by ring
    _ ≤ E.sc.T * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hr (by positivity)

theorem icoLeCard_2 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : MixedSampleSpace → expIdentity E.w.D q),
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) → IntegralIdentityLogCondition E.w E.sc m q → E.TopCondition m (2 * r) q →
      IsUniformLocal X →
      radius (E.icoInProof σ r X) ^ 2 ≤
        Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 + E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨4 * k + 20, fun E hE m r q _ σ X hσ hA h0 hAdm hq hX => ?_⟩
  have hP0 : E.P ≠ 0 := (Fact.out : E.P.Prime).ne_zero
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ hP0⟩
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hk : E.P ^ r ≤ q := by
    have h1 := hq.2.1
    have h2 : E.P ^ r ≤ E.P ^ (2 * r) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hP0) (by omega)
    have h3 : 1 ≤ E.Υ ^ 4 := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ hP0))
    exact_mod_cast (h2.trans (Nat.le_mul_of_pos_right _ h3)).trans (by exact_mod_cast h1)
  have hXLeExp : IsUniformLocal fun o (_ : Unit) => X o :=
    IndepIsDenseTheory.equivOfBijective hX (Equiv.funUnique Unit (expIdentity E.w.D q)).symm.bijective
  obtain ⟨Ê, toNNRealInProof_27, hpr⟩ := SubtypePiEquivPiLeOfNotLtTheory.expIdentityLeCard_8 (ι := Unit) (E.P ^ r) (fun _ => q)
    (fun _ => X) (fun _ => hk) hXLeExp
  set V := Ê () with hVdef
  have hV : IsUniformLocal V := ((iffCardSubmoduleIndep (E := Ê)).1 toNNRealInProof_27).1 ()
  set τ : ℝ := (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q with matrixInProof_982
  set τ' : ℝ := (E.sc.T ^ (4 * (k + 3) + 4))⁻¹ with matrixInProof_983
  have inlInProof_57 : 0 ≤ τ := by positivity
  have hdiagInProof : τ ≤ τ' := cardLePow_2 k E hE hq
  have hFinrankBoundEqBy_2 : eventProbability (fun o => E.finrankBound r X o ≠ V o) ≤ τ := by
    refine le_trans (le_of_eq ?_) (hpr ())
    simp only [finrankBoundEqZMod_13 E r X, ne_comm, hVdef]
  have hByIdentity_650 : τ' ≤ 1 / 4 := by
    rw [matrixInProof_983]
    have : (4 : ℝ) ≤ E.sc.T ^ (4 * (k + 3) + 4) :=
      le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set δ := 2 * binEntropyBound (τ + τ') E.sc.T with hAddIdentity_8
  have hfsImpl := BinEntropyEqNegMulLogAddNegMulLogTheory.binEntropyBound_3 (c₁ := k + 3) hTBound_2 inlInProof_57 hdiagInProof matrixInProof_983
  have hValueNonneg : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ : δ ≤ (E.sc.T ^ (k + 3))⁻¹ / 8 := by rw [hAddIdentity_8]; linarith
  have hdist : ∀ j < r, dist (entropyFiltration E.w.W (E.finrankBound (j + 1) X)) (entropyFiltration E.w.W (submoduleExpIdentity_24 E (j + 1) V)) ≤ δ := by
    intro j hj
    have e := finrankBoundIdentity_28 E (Nat.succ_le_of_lt hj) X
    have hlocX : Loc (E.finrankBound (j + 1) X) := by
      have e' : E.finrankBound (j + 1) X = (fun x c => (((x c).val : ℤ) : ZMod (E.P ^ (j + 1)))) ∘ X :=
        funext fun o => finrankBoundEqZMod_13 E (j + 1) X o
      rw [e']
      exact Loc.comp hX.1 _
    have hLocEqInr : Loc (submoduleExpIdentity_24 E (j + 1) V) := Loc.comp hV.1 (fun v c => lowDigits E.P (j + 1) (v c))
    have hFinrankBoundEqBy_4 : eventProbability (fun o => E.finrankBound (j + 1) X o ≠ submoduleExpIdentity_24 E (j + 1) V o) ≤ τ + τ' := by
      refine (unfoldMeasureRealMonoLe_3 fun o ho h => ho ?_).trans (hFinrankBoundEqBy_2.trans (by linarith))
      rw [e]
      unfold submoduleExpIdentity_24
      rw [h]
    exact distLeMul_3 E.w.W hlocX hLocEqInr hFinrankBoundEqBy_4 (by linarith) (logBound_35 E hj hAdm hq)
  have hmainImpl := icoLeCard_3 E σ X V hσ h0 hA hV hValueNonneg hdist
  refine hmainImpl.trans ((add_le_add_iff_left _).2 ?_)
  exact sqrtBound_3 k E hE (by positivity) (cardLePow_5 E σ hσ hA h0 hAdm hq) hValueNonneg hδ

end ArtinLSeries.LocalResolutionData.AntitoneCoeToNNRealTheory

end

import P.PureShimuraVarieties.SymplecticEmbeddings.FromBlocksCondition
import P.SiegelModularVarieties.UniformizingMaps.MaxIdentityConn
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex

theorem factorialDvdPowSelf (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) {g M₁ M₂ : ℕ} (hB : ∀ M, 0 < M → M₁ ∣ M → 4 ∣ M ∧ ∃ 𝒯, Base g M 1 𝒯)
    (hC : ∀ L, 0 < L → M₂ ∣ L → ∀ (σ : ℂ ≃+* ℂ) (k : ℤ),
      σ (ex (1 / (2 * L ^ 2))) = ex (k / (2 * L ^ 2)) → ∀ τ ∈ pNeEval g, ∃ τ' ∈ pNeEval g, ∃ κ : ℂ, κ ≠ 0 ∧
        ∀ y : idealMvPowerSeries_2 g → ℤ, σ (polynomialMvPolynomial τ fun i => (y i : ℚ) / L) = κ * polynomialMvPolynomial τ' fun i => (((ringHomEqSupport g k *ᵥ y) i : ℤ) : ℚ) / L)
    {M : ℕ} (hM : 0 < M) (hd : M₁ * M₂ ∣ M) : FromBlocksMetricCondition g M := by
  intro σ τ hτ
  let Lv : ℕ → ℕ := fun n => M ^ 2 * n.factorial
  have hL : ∀ n, 0 < Lv n := fun n => by positivity
  have hL2 : ∀ n, 0 < 2 * Lv n ^ 2 := fun n => by have := hL n; positivity
  have hML : ∀ n, M ∣ Lv n := fun n => (dvd_pow_self M two_ne_zero).mul_right _
  have hlength : ∀ {a b}, a ≤ b → Lv a ∣ Lv b := fun h => Nat.mul_dvd_mul_left _ (Nat.factorial_dvd_factorial h)
  have hPowIdentity_260 : ∀ {a b}, a ≤ b → 2 * Lv a ^ 2 ∣ 2 * Lv b ^ 2 := fun h =>
    Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (hlength h) 2)
  have hL1Impl : ∀ a, 2 * Lv a ∣ 2 * Lv a ^ 2 := fun a => Nat.mul_dvd_mul_left _ (dvd_pow_self _ two_ne_zero)
  choose k hk using fun n => existsNeZeroNe σ (hL2 n)
  have : ∀ n, ∃ t ∈ pNeEval g, ∃ s : ℂ, s ≠ 0 ∧ ∀ y, (Lv n : ℂ) • y ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) →
      σ (intermediateFieldInProof_2 τ y) = s * intermediateFieldInProof_2 t (matrixInProof_8 (ringHomEqSupport g (k n)) *ᵥ y) := fun n => by
    obtain ⟨t, ht, s, hs, h⟩ := hC (Lv n) (hL n) (((Dvd.intro_left _ rfl).trans hd).trans (hML n)) σ (k n)
      (by exact_mod_cast hk n) τ hτ
    refine ⟨t, ht, s, hs, fun y ⟨m, hm⟩ => ?_⟩
    have := h m
    rwa [divEqInvMulAevalIdentityGt, divEqInvMulAevalIdentityGt, ← matrixIdentity_73, ← mulVec_smul, hm, inv_smul_smul₀ (by exact_mod_cast (hL n).ne')] at this
  choose t ht s hs hvImpl using this
  have : ∀ n, ∃ δ : matrixSymplecticGroup g ℤ, δᵀ * J (Fin g) ℤ * δ = J (Fin g) ℤ ∧ expSym (2 * Lv n) δ 1 ∧
      ∃ κ : ℂ, ∀ y, intermediateFieldInProof_2 (t (n + 1)) y = κ * intermediateFieldInProof_2 (t n) (matrixInProof_8 δ *ᵥ y) := fun n => by
    obtain ⟨-, 𝒯, B⟩ := hB (Lv n) (hL n) (((Dvd.intro _ rfl).trans hd).trans (hML n))
    obtain ⟨k', hk'⟩ := existsNeZeroNe σ.symm (hL2 n)
    have a : ∀ m, n ≤ m → ∀ z, (Lv n : ℂ) • z ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) → σ (intermediateFieldInProof_2 τ (matrixInProof_8 (ringHomEqSupport g k') *ᵥ z)) = s m * intermediateFieldInProof_2 (t m) z :=
      fun m hm z hz => by
        obtain ⟨v, hv', e⟩ := (expSym_30 (hL2 n) (posOfMulPosRightHNEq (hL2 m) (hPowIdentity_260 hm) (hk m)) hk').matrixIdentity_175 dvd_rfl hz
        rw [hvImpl m _ (matrixMemAddSubgroup _ (addSubgroupMembership_3 (hlength hm) hz)), mulVec_mulVec, ← map_mul, e, map_one, one_mulVec,
          (subgroupGtArithmeticAction l1 (ht m)).mapsToIdentity hz hv']
    obtain ⟨γ, hγ, e⟩ := B.sep _ (ht (n + 1)) _ (ht n) ⟨s (n + 1) / s n, div_ne_zero (hs _) (hs _), funext fun c => by
      rw [Pi.smul_apply, spanBoundIdentity_2, spanBoundIdentity_2, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hs n), mul_comm,
        ← a n le_rfl _ (addSubgroupMembership (hL n) _), a (n + 1) n.le_succ _ (addSubgroupMembership (hL n) _)]⟩
    obtain ⟨κ, -, h⟩ := arithmeticActionDistinct l1 l2Impl γ (ht (n + 1)) (aevalIdentityIdentity_15 l1 (B.idealIdentity_2 γ hγ))
    rw [← e] at h
    have hspImpl := SymplecticGroup.mem_iff'.1 γ.2
    rcases B.idealIdentity_2 γ hγ with c | c
    · exact ⟨γ.1, hspImpl, c, κ, h⟩
    · refine ⟨-γ.1, by simpa using hspImpl, subalgebraIffIdeal.2 (by rw [map_neg, subalgebraIffIdeal.1 c]; simp), κ, fun y => ?_⟩
      rw [map_neg, neg_mulVec, equivNegEq, h]
  choose δ d1 d2 κ d3 using this
  let P : ℕ → matrixSymplecticGroup g ℤ := fun n => n.rec 1 fun n p => p * δ n
  have P0 : P 0 = 1 := rfl
  have Ps : ∀ n, P (n + 1) = P n * δ n := fun n => rfl
  have colIdentityMemValuationSubring : ∀ n, (P n)ᵀ * J (Fin g) ℤ * P n = J (Fin g) ℤ ∧ ∃ c : ℂ, ∀ y, intermediateFieldInProof_2 (t n) y = c * intermediateFieldInProof_2 (t 0) (matrixInProof_8 (P n) *ᵥ y) :=
    fun n => by
      induction n with
      | zero => exact ⟨by simp [P0], 1, by simp [P0]⟩
      | succ n ih =>
        obtain ⟨a, c, b⟩ := ih
        refine ⟨?_, κ n * c, fun y => by rw [d3, b, Ps, map_mul, mulVec_mulVec, mul_assoc]⟩
        calc _ = (δ n)ᵀ * ((P n)ᵀ * J (Fin g) ℤ * P n) * δ n := by rw [Ps, transpose_mul]; simp only [mul_assoc]
          _ = _ := by rw [a, d1]
  let v : ℕ → matrixSymplecticGroup g ℤ := fun n => P n * ringHomEqSupport g (k n)
  have v1 : ∀ a b, a ≤ b → expSym (2 * Lv a) (v a) (v b) := fun a b h => by
    have h1 : matrixZMod (2 * Lv a) (P a) = matrixZMod (2 * Lv a) (P b) := by
      induction b, h using Nat.le_induction with
      | base => rfl
      | succ b h ih =>
        rw [Ps, map_mul, ← ih, subalgebraIffIdeal.1 ((d2 b).actionInProof (Nat.mul_dvd_mul_left 2 (hlength h))), map_one, mul_one]
    have h2 := (expSym_20 (g := g) (zModEqB (hL2 a) ((hk a).symm.trans (posOfMulPosRightHNEq (hL2 b) (hPowIdentity_260 h) (hk b))))).actionInProof (hL1Impl a)
    rw [subalgebraIffIdeal, map_mul, map_mul, h1, subalgebraIffIdeal.1 h2]
  have v2 : ∀ n y, (Lv n : ℂ) • y ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) → σ (intermediateFieldInProof_2 τ y) = s 0 * intermediateFieldInProof_2 (t 0) (matrixInProof_8 (v n) *ᵥ y) := fun n => by
    obtain ⟨-, c, b⟩ := colIdentityMemValuationSubring n
    have a : ∀ y, (Lv n : ℂ) • y ∈ addSubgroupInProof_5 (idealMvPowerSeries_2 g) → σ (intermediateFieldInProof_2 τ y) = s n * c * intermediateFieldInProof_2 (t 0) (matrixInProof_8 (v n) *ᵥ y) := fun y hy => by
      rw [hvImpl n y hy, b, mulVec_mulVec, ← map_mul, mul_assoc]
    obtain ⟨-, 𝒯, B⟩ := hB M hM ((Dvd.intro _ rfl).trans hd)
    obtain ⟨T, hT, h0⟩ := B.aevalIdentity_3 τ hτ
    obtain ⟨i, hi⟩ : T.Nonempty := Finset.card_pos.1 (by rw [B.card T hT]; positivity)
    replace h0 := Finset.prod_ne_zero_iff.1 h0 i hi
    rw [spanBoundIdentity_2, ← map_ne_zero σ] at h0
    have hy := addSubgroupMembership hM fun j => ((i j : ℕ) : ℤ)
    obtain ⟨w, hw, e⟩ := (v1 0 n n.zero_le).matrixIdentity_175 (N := M) (by simp [Lv]) hy
    have a1 := hvImpl 0 _ (addSubgroupMembership_3 (hML 0) hy)
    have a2 := a _ (addSubgroupMembership_3 (hML n) hy)
    rw [← one_mul (ringHomEqSupport g (k 0)), ← P0, e, (subgroupGtArithmeticAction l1 (ht 0)).mapsToIdentity (matrixMemAddSubgroup _ hy) hw] at a1
    rw [mul_right_cancel₀ (right_ne_zero_of_mul (a1 ▸ h0)) (a1.symm.trans a2)]
    exact a
  let ixImpl : ℕ → ℕ := fun N => if N = 2 * M ^ 2 then 0 else N
  have i1Impl : ∀ N, 0 < N → N ∣ 2 * Lv (ixImpl N) := fun N hN => by
    simp only [ixImpl]; split_ifs with h
    · simp [h, Lv]
    · exact ((Nat.dvd_factorial hN le_rfl).mul_left _).mul_left _
  refine ⟨t 0, fun N => v (ixImpl N), iffPosOfDvdOfPosCastNeZero.2 ⟨hτ, ht 0, fun N N' a b => ?_, fun N hN => ⟨k (ixImpl N),
    posOfMulPosRightHNEq (hL2 _) ((i1Impl N hN).trans (hL1Impl _)) (hk _), subalgebraIffIdeal.2 (congrArg _ ?_)⟩, s 0, hs 0,
    fun N N' a b y hy => v2 _ y (addSubgroupMembership_3 ?_ hy)⟩, k 0, by simp [ixImpl, v, P0, ringHomEqSupport], ?_⟩
  · rcases le_total (ixImpl N) (ixImpl N') with h | h
    · exact (v1 _ _ h).actionInProof (i1Impl N (Nat.pos_of_dvd_of_pos b a))
    · exact subalgebraIffIdeal.2 (subalgebraIffIdeal.1 ((v1 _ _ h).actionInProof (b.trans (i1Impl N' a)))).symm
  · calc _ = (ringHomEqSupport g (k (ixImpl N)))ᵀ * ((P (ixImpl N))ᵀ * J (Fin g) ℤ * P (ixImpl N)) * ringHomEqSupport g (k (ixImpl N)) := by
          simp only [v, transpose_mul, mul_assoc]
      _ = _ := by rw [(colIdentityMemValuationSubring _).1, spectrumEqRange]
  · exact (dvd_pow_self N two_ne_zero).trans (Nat.dvd_of_mul_dvd_mul_left two_pos (b.trans (i1Impl N' a)))
  · have := posOfMulPosRightHNEq (N := 2 * M ^ 2) (hL2 0) (Dvd.dvd.trans (by simp [Lv]) (hL1Impl 0)) (hk 0)
    exact_mod_cast this


end SiegelModularVarieties.ThetaGaloisAction

namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ballMemBallSelf (j2Impl : NumberFieldIsCMCondition) (coreInProof_16 : LieSubalgebraSubmoduleCondition) (t3Impl : SpanBoundArithmeticActionCondition) (conn : ClosureIsPreconnectedCondition) (powBoundInProof_184 : SubmoduleSubmonoidMatrixCondition_9) {g M : ℕ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hL : MatrixZModCondition g M 𝒯) : MetricBallCondition_5 g M := by
  classical
  rintro τ c₀ ⟨differentiableAtGtTop, hs, t1, ht1Impl, hNeInProof⟩ h0
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (isTranscendenceBasisEqTrdeg (τ t)) = τ t := fun t ht => (j2Impl g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, isTranscendenceBasisEqTrdeg (τ t) ∈ submoduleInProof_11 g := fun t ht => by
    show sym _ ∈ pNeEval g
    rw [hsym t ht]
    exact hs t ht
  have hJImpl : ∀ t ∈ ball (0 : ℂ) 1, castAddNatAdd (isTranscendenceBasisEqTrdeg (τ t)) = ofRealIdentity (τ t) := fun t ht => by
    unfold castAddNatAdd
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => isTranscendenceBasisEqTrdeg (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (differentiableAtGtTop p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (isTranscendenceBasisEqTrdeg (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, hspImpl, hNormalIdentity, logHeightLeFinrank, s, hind, hdim⟩ := powBoundInProof_184 g _ U (fun t => isTranscendenceBasisEqTrdeg (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht1Impl
    exact hNeInProof (by rw [← hsym _ ht1Impl, ← hsym _ hz]; exact congrArg sym this))
  have h3 := t3Impl g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz hNormalIdentity (coreInProof_16 g 𝔫).1 logHeightLeFinrank
  refine ⟨𝔫, ⟨hs 0 hz, hspImpl, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← hJImpl 0 hz]
    exact hNormalIdentity _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← hJImpl 0 hz, ← hJImpl t ht]
    exact (h3 t ht).2.1
  · have h1 := cardLeR s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := cardLeR s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (castAddNatAdd (isTranscendenceBasisEqTrdeg (τ 0))) = normLeSingle (τ 0) := by rw [evalIdentityIdentity_13, castAddNatAdd, hsym 0 hz]
    unfold minpolyIdentity submoduleInProof_2
    rw [← h5]
    beta_reduce at hdim
    omega


end SiegelModularVarieties.SequenceOfBlowupsCondition

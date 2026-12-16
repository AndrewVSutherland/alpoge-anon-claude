import P.EffectiveAbelianVarieties.AlgebraicTorsionValues.MaxLePow
import P.EffectiveAbelianVarieties.UniformTorsionBounds.MkValGt
set_option autoImplicit false
noncomputable section
namespace CanonicalHeights.P.AckAddOneSqLtAckAddThreeAckTwoTheory
open Matrix ChartsAndUniformization ThetaCharacteristics.K TorsionPoints.P.TransposeMulSingleOneDotProductTheory CanonicalHeights.P.TransposeMulTraceMulCycleTheory
open TorsionPoints (adjoinEqA)

theorem maxLePow_15 (d w k a c e e' : ℕ) (hd : 0 < d) (hk : k ≤ w * d) (hb : 1 ≤ a) (he : 9 * (1 + w) * (a + c) ≤ e) (eeImpl : e ≤ e')
    (t : ℝ) (h : 1 ≤ (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0)) :
    (2 * ((w * d : ℕ) : ℝ)) ^ a * ((16 * ((2 * k) ^ c : ℕ) + 1) * max t 0) ≤ (2 * (d : ℝ)) ^ e' * t := by
  simpa using SuccNsmulCastSmulEqNsmulTheory.maxLePow_9 0 d w k a a c e' hd hk le_rfl hb (he.trans eeImpl) t (by simpa using h)

theorem ackBound_6 (m g : ℕ) (hm : 5 ≤ m) : 2 * (8 * g) ≤ ack m g := by
  have h := ack_add_one_sq_lt_ack_add_three 2 g
  rw [ack_two] at h
  exact le_trans (by nlinarith) (h.trans (ack_le_ack hm le_rfl))

theorem adjoinLeSubmodule {E G : Type} [AddCommGroup E] [AddCommGroup G] {Λ : AddSubgroup E} {u : AddSubgroup (E × G)}
    (ker : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (N : E →+ E) (hN : ∀ l ∈ Λ, N l ∈ Λ) {S : Set G}
    (h : ∀ a ∈ S, ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u) (z : E) (a : G)
    (ha : a ∈ AddSubgroup.closure S) (hz : (z, a) ∈ u) : ∃ a' ∈ AddSubgroup.closure S, (N z, a') ∈ u := by
  obtain ⟨w, a', h1, h2, h3⟩ : ∃ z, ∃ a' ∈ AddSubgroup.closure S, (z, a) ∈ u ∧ (N z, a') ∈ u := by
    clear hz
    induction ha using AddSubgroup.closure_induction with
    | mem a ha => exact h a ha
    | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by rw [map_zero]; exact zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      obtain ⟨w, b', k1Impl, k2Impl, k3⟩ := hb
      exact ⟨z + w, a' + b', add_mem h1 k1Impl, add_mem h2 k2Impl, by rw [map_add]; exact add_mem h3 k3⟩
    | neg a _ ha =>
      obtain ⟨z, a', h1, h2, h3⟩ := ha
      exact ⟨-z, -a', neg_mem h1, neg_mem h2, by rw [map_neg]; exact neg_mem h3⟩
  have := add_mem ((ker _).2 (hN _ ((ker (z - w)).1 (by simpa using sub_mem hz h2)))) h3
  exact ⟨a', h1, by simpa using this⟩

theorem traceBound {h : ℕ} {W N : SiegelModularVarieties.Pt h} (hN : ∀ a ∈ ComplexTori.T.addSubgroupInProof h, ∃ a' ∈ ComplexTori.T.addSubgroupInProof h, mapsToIdentity W a' = N *ᵥ mapsToIdentity W a) :
    ∃ y : ZmultiplesCarrier (Fin h) →ₗ[ℚ] ZmultiplesCarrier (Fin h), (∀ a, mapsToIdentity W (existsEncArr (y a)) = N *ᵥ mapsToIdentity W (existsEncArr a)) ∧ ∀ l ∈ submoduleInProof_19 (Fin h), y l ∈ submoduleInProof_19 (Fin h) := by
  have key : ∀ k : SiegelModularVarieties.idealMvPowerSeries_2 h, ∃ m : SiegelModularVarieties.idealMvPowerSeries_2 h → ℤ, (SiegelModularVarieties.matrixInProof_36 W *ᵥ fun i => (m i : ℂ)) = (N * SiegelModularVarieties.matrixInProof_36 W) *ᵥ Pi.single k 1 := fun k => by
    obtain ⟨_, m, e⟩ := hN _ (ComplexTori.T.RingAutSumUpdateOfMemTheory.addSubgroupIff_2.2 (PadicAlgClRingAutTheory.submoduleIff_7.1 (iffSubmodule.2 ⟨Pi.single k 1, rfl⟩)))
    obtain ⟨l, rfl⟩ := ComplexTori.T.RingAutSumUpdateOfMemTheory.addSubgroupIff_2.1 m
    have e1 : weierstrassPIdentity l = fderivEqZero fun i => ((Sum.elim l.2 (-l.1) i : ℤ) : ℝ) := by ext <;> simp [fderivEqZero, weierstrassPIdentity]
    rw [e1, mulVecDotProductGt_4, matrixIdentity_279, mulVec_mulVec] at e
    refine ⟨Sum.elim l.2 (-l.1), Eq.trans ?_ (e.trans ?_)⟩
    · simp only [Complex.ofReal_intCast]
    · congr 1
      ext i
      by_cases q : i = k <;> simp [Pi.single_apply, q]
  choose m hm using key
  have e : SiegelModularVarieties.matrixInProof_36 W * adjoinEqA ℂ (of m)ᵀ = N * SiegelModularVarieties.matrixInProof_36 W := by
    ext i k
    have := congrFun (hm k) i
    rw [mulVec_single_one] at this
    exact this
  refine ⟨valGt (of m)ᵀ, fun a => ?_, valGtMemSubmodule _⟩
  obtain ⟨y, rfl⟩ := co.surjective a
  rw [valGtIdentity, matrixIdentity_279, matrixIdentity_279, mulVec_mulVec, ← e, ← mulVec_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct]

end CanonicalHeights.P.AckAddOneSqLtAckAddThreeAckTwoTheory

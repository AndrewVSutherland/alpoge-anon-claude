module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.GrpOverIdentity
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelEqENNReal
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.MatrixEqPadicValInt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

variable (p : valuationSubringInProof L) {u u' : ∀ (κ : Type) [Fintype κ], (h.A.pl p.1.P).T.Sub (κ × h.D)} {f : ℕ}
  (logIdeal_4 : ClosedBasisPrimesIsoData (h.A.pl p.1.P).T h.ω p.1.P p.1.isPrimeIffEval u f)

def logIdealSub {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : logIdeal_4.T'.Sub κ :=
  logIdeal_4.logIdealSub_2 ((h.A.realize p.1.P (h.e κ S)) ⊓ u κ)

theorem logIdealEqGrpOver_2 {ε : ℕ → 𝓞 L} (hε : IdealSpanCondition_2 p.1.P ε) (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    logIdeal_4.J κ (h.logIdealSub p logIdeal_4 S) = h.A.realize p.1.P (h.e κ S) ⊓ u κ :=
  logIdeal_4.sIdentity_29 (leInfSubmoduleSystem (h.grpOver_3 _ S) (subCondition _ _ (h.extInProof_29 _) hε hu).2)

theorem logIdealMembership {ε : ℕ → 𝓞 L} (hε : IdealSpanCondition_2 p.1.P ε) (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) : h.logIdealSub p logIdeal_4 S ∈ logIdeal_4.T'.C κ := by
  rw [logIdeal_4.castInProof_15, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu S]
  refine ⟨((h.A.pl p.1.P).T.C (κ × h.D)).inf_mem (h.A.isPure_and_localRank_eq_rank _ _).1.1 (hu κ).1, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine ((h.A.pl p.1.P).T.rel_eq_zero_of_le ?_).symm
  calc h.A.realize p.1.P (h.e κ S) ⊓ u κ ≤ u κ := inf_le_right
    _ = (h.A.pl p.1.P).T.scale 0 (u κ) := (ClosedSubmoduleSystem.sIdentity (T := (h.A.pl p.1.P).T) (hu κ).1).symm
    _ ≤ (h.A.pl p.1.P).T.scale (-φ) (u κ) := ClosedSubmoduleSystem.subAddCancelSubNonnegLe (T := (h.A.pl p.1.P).T) (by linarith) (hu κ).1

theorem logIdealEqGrpOver (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    logIdeal_4.J κ (h.logIdealSub p logIdeal_4 S) = h.A.realize p.1.P (h.e κ S) ⊓ u κ := by
  classical
  exact h.logIdealEqGrpOver_2 p logIdeal_4 hε hu S

theorem monotoneLogIdeal (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] : Monotone (h.logIdealSub p logIdeal_4 (κ := κ)) := by
  classical
  intro S S' hMaxIdentity_7
  apply (logIdeal_4.J κ).le_iff_le.1
  rw [h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu]
  exact inf_le_inf_right _ ((h.A.realize _).monotone (OrderHomClass.mono _ hMaxIdentity_7))

theorem logIdealIdentity_4 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    logIdeal_4.T'.IsPure (h.logIdealSub p logIdeal_4 S) ∧ logIdeal_4.T'.localRank (h.logIdealSub p logIdeal_4 S) = FiniteMassSubmoduleSystem.rank S := by
  classical
  have hT : (h.A.pl p.1.P).T.SubmoduleSystemSubCondition p.1.P := h.extInProof_29 p.1.P
  have hm := h.logIdealMembership p logIdeal_4 hε hu S
  have hupImpl : (h.A.pl p.1.P).T.IsPure (u κ) := (subCondition (h.A.pl p.1.P).T h.ω hT hε hu).1
  have hB := (h.A.isPure_and_localRank_eq_rank p.1.P (h.e κ S)).1
  have hBuImpl : (h.A.pl p.1.P).T.IsPure (h.A.realize p.1.P (h.e κ S) ⊓ u κ) := hB.degreeOfLeN hupImpl
  have hY : logIdeal_4.T'.IsPure (h.logIdealSub p logIdeal_4 S) := by
    refine ⟨hm, ?_, fun r hr => ?_⟩
    · apply (logIdeal_4.J κ).le_iff_le.1
      rw [h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, logIdeal_4.carrierInProof_7]
      exact inf_le_right
    · apply (logIdeal_4.J κ).injective
      rw [logIdeal_4.sIdentityKeyEq_2, logIdeal_4.powMemMul_3 r _ hm, logIdeal_4.powMemMul_3 r _ (ClosedSubmoduleSystem.hSSIdentityMem (T := logIdeal_4.T') (ι := κ)), logIdeal_4.carrierInProof_7,
        h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, ← hupImpl.2.2 r hr, ← inf_assoc, inf_right_idem, hBuImpl.2.2 r hr]
  refine ⟨hY, ?_⟩
  have hf : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hcard
    have hsub : Subsingleton (𝓞 L ⧸ p.1.isPrimeIffEval) := (Nat.card_eq_one_iff_unique.1 hcard).1
    have h1 : (1 : 𝓞 L) ∈ p.1.isPrimeIffEval := (Ideal.Quotient.subsingleton_iff.1 hsub) ▸ Submodule.mem_top
    change (1 : 𝓞 L) ∈ RingHom.ker p.1.ι at h1
    exact one_ne_zero ((map_one p.1.ι).symm.trans (RingHom.mem_ker.1 h1))
  have hlg : 0 ≤ FiniteMassSubmoduleSystem.rank S := by
    have := FiniteMassSubmoduleSystem.strictMono_rank.monotone (bot_le : (⊥ : h.W.M.Sub κ) ≤ S)
    rwa [FiniteMassSubmoduleSystem.rank_bot] at this
  have hrel := logIdeal_4.hRelIdentity_3 (h.logIdealSub p logIdeal_4 S) (logIdeal_4.T'.scale 1 (logIdeal_4.T'.o.pow κ))
  rw [h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, logIdeal_4.powMemMul_3 1 _ (ClosedSubmoduleSystem.hSSIdentityMem (T := logIdeal_4.T') (ι := κ)), logIdeal_4.carrierInProof_7,
    AbsNormNeZeroIffExistsPrimeAddTheory.relEqENNReal_25 h p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard S,
    ENNReal.ofReal_mul (Nat.cast_nonneg f), ENNReal.ofReal_natCast] at hrel
  have rEqZero : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf
  have hY' := (ENNReal.mul_right_inj rEqZero (ENNReal.natCast_ne_top f)).1 hrel
  show (logIdeal_4.T'.rel (h.logIdealSub p logIdeal_4 S) (logIdeal_4.T'.scale 1 (logIdeal_4.T'.o.pow κ))).toReal = FiniteMassSubmoduleSystem.rank S
  rw [← hY', ENNReal.toReal_ofReal hlg]

theorem logIdealIdentity_6 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ)
    (S' : h.W.M.Sub κ') :
    h.logIdealSub p logIdeal_4 (S ⊓ S'.comap (toF t)) =
      h.logIdealSub p logIdeal_4 S ⊓ logIdeal_4.iso κ (((logIdeal_4.iso κ').symm (h.logIdealSub p logIdeal_4 S')).comap t) := by
  classical
  apply (logIdeal_4.J κ).injective
  rw [logIdeal_4.sIdentityKeyEq_2, logIdeal_4.matrixSub_10, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu,
    map_inf, h.comapSubmoduleIdentity_30, h.A.realize_inf_comap]
  unfold subInProof_70
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_3]
  have huc : u κ ≤ (u κ').comap (idealMemAdjoin h.ω t) :=
    SubmoduleSystem.Sub.comapSubmoduleIff.1 (isPrimeLe _ _ (h.extInProof_29 _) hε hu t)
  exact le_antisymm
    (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
      (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans huc)))
    (le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right))

theorem logIdealIdentity_5 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.logIdealSub p logIdeal_4 (S.directSum S' : h.W.M.Sub (κ ⊕ κ')) = (h.logIdealSub p logIdeal_4 S).directSum (h.logIdealSub p logIdeal_4 S') := by
  classical
  have htop : h.logIdealSub p logIdeal_4 (⊤ : h.W.M.Sub (κ ⊕ κ')) = logIdeal_4.T'.o.pow (κ ⊕ κ') := by
    apply (logIdeal_4.J _).injective
    rw [h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, logIdeal_4.carrierInProof_7, map_top, h.A.subIdentity_2]
    exact inf_eq_right.2 (subCondition (h.A.pl p.1.P).T h.ω (h.extInProof_29 p.1.P) hε hu).1.2.1
  have hsplit : (S.directSum S' : h.W.M.Sub (κ ⊕ κ')) =
      ⊤ ⊓ S.comap (toF (selImpl (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) ⊓
        S'.comap (toF (selImpl (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) := by
    rw [top_inf_eq, SubmoduleSystem.Sub.directSumSubmodulesEqComap, toF, toF, mulVecLinInProof_2, mulVecLinInProof_2]
  have hc1 : logIdeal_4.iso (κ ⊕ κ') (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).comap (selImpl (𝓞 L) (Sum.inl : κ → κ ⊕ κ'))) =
      (h.logIdealSub p logIdeal_4 S).comap (selImpl ℤ (Sum.inl : κ → κ ⊕ κ')) := by
    rw [← mulVecLinInProof_2 (Int.castRingHom (𝓞 L)), ← toidealMvPowerSeries, logIdeal_4.matrixSub_5, OrderIso.apply_symm_apply]
  have hc2Impl : logIdeal_4.iso (κ ⊕ κ') (((logIdeal_4.iso κ').symm (h.logIdealSub p logIdeal_4 S')).comap (selImpl (𝓞 L) (Sum.inr : κ' → κ ⊕ κ'))) =
      (h.logIdealSub p logIdeal_4 S').comap (selImpl ℤ (Sum.inr : κ' → κ ⊕ κ')) := by
    rw [← mulVecLinInProof_2 (Int.castRingHom (𝓞 L)), ← toidealMvPowerSeries, logIdeal_4.matrixSub_5, OrderIso.apply_symm_apply]
  have hpo := ((h.logIdealIdentity_4 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard S).1.directSumSubmodules
    (h.logIdealIdentity_4 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard S').1).1
  rw [hsplit, h.logIdealIdentity_6 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard, h.logIdealIdentity_6 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard,
    htop, hc1, hc2Impl, inf_assoc, ← SubmoduleSystem.Sub.directSumSubmodulesEqComap]
  exact inf_eq_right.2 hpo.2.1

theorem logIdealBound_8 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    logIdeal_4.iso κ' (((logIdeal_4.iso κ).symm (h.logIdealSub p logIdeal_4 S)).map t) ≤ h.logIdealSub p logIdeal_4 (S.map (toF t)) := by
  classical
  apply (logIdeal_4.J κ').le_iff_le.1
  rw [logIdeal_4.matrixSub_4, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.toFEqMatrix]
  unfold subInProof_33
  exact le_inf ((SubmoduleSystem.Sub.monoIdentity _ inf_le_left).trans (h.A.map_realize_le _ _ _))
    ((SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (isPrimeLe _ _ (h.extInProof_29 _) hε hu t))

theorem appEqLogIdeal_2 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) (a : logIdeal_4.T'.Action (renamingGroup MixedAlphabetIndex))
    (ha : ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ], ∀ S ∈ logIdeal_4.T'.C κ, logIdeal_4.J κ (a.app g S) = (h.A.localAct p.1.P).app g (logIdeal_4.J κ S))
    (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) :
    a.app g (h.logIdealSub p logIdeal_4 S) = h.logIdealSub p logIdeal_4 ((h.W.act.hom g).app κ S) := by
  classical
  have hm := h.logIdealMembership p logIdeal_4 hε hu S
  apply (logIdeal_4.J κ).injective
  rw [ha g _ hm, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu,
    (h.A.localAct p.1.P).degreeOfLeN g (h.A.isPure_and_localRank_eq_rank _ _).1.1 (hu κ).1, h.A.localAct_realize, ← h.eqvInProof_3,
    appIdentity_28 _ _ (h.extInProof_29 _) hε hu]

theorem logIdealIdentity_3 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) (U U' : h.W.M.Sub Unit) (hU : U ∈ h.W.stepSubspaces) (hU' : U' ∈ h.W.stepSubspaces) :
    h.logIdealSub p logIdeal_4 (U ⊔ U') = h.logIdealSub p logIdeal_4 U ⊔ h.logIdealSub p logIdeal_4 U' := by
  classical
  apply (logIdeal_4.J Unit).injective
  rw [logIdeal_4.sIdentityKeyEq, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, h.logIdealEqGrpOver_2 p logIdeal_4 hε hu, map_sup,
    h.grpOverIdentity_17 p.1.P hU hU']
  exact supAssocSupEqRightEq _ _ (h.extInProof_29 _) hε hu hu' _ _ (h.A.isPure_and_localRank_eq_rank _ _).1.1 (h.grpOver_3 _ _)
    (h.A.isPure_and_localRank_eq_rank _ _).1.2.1 (h.A.isPure_and_localRank_eq_rank _ _).1.1 (h.grpOver_3 _ _) (h.A.isPure_and_localRank_eq_rank _ _).1.2.1

def coneInProof_2 (ε : ℕ → 𝓞 L) (hε : IdealSpanCondition_2 p.1.P ε) (hSubMemPow : ∀ N : ℕ, ε N - 1 ∈ p.1.isPrimeIffEval ^ N)
    (hε0 : ∀ (N : ℕ) (idealInProof_68 : Ideal (𝓞 L)), idealInProof_68.IsPrime → ((p.1.P : ℕ) : 𝓞 L) ∈ idealInProof_68 → idealInProof_68 ≠ p.1.isPrimeIffEval →
      ε N ∈ idealInProof_68 ^ N)
    (hu : SubCondition (h.A.pl p.1.P).T h.ω ε u) (hu' : SubCondition (h.A.pl p.1.P).T h.ω (fun N => 1 - ε N) u')
    (hcard : Nat.card (𝓞 L ⧸ p.1.isPrimeIffEval) = (p.1.P : ℕ) ^ f) : PairCondition L (𝓞 L) h.W.M p.1.P p.1.isPrimeIffEval where
  inj := IsFractionRing.injective (𝓞 L) L
  matrixIdentity_7 := h.W.mass
  T := logIdeal_4.T'
  isoInProof := logIdeal_4.isoInProof
  iso := logIdeal_4.iso
  hRelIdentity_4 := logIdeal_4.hRelIdentity_4
  iso_map := logIdeal_4.iso_map
  matrixSub_5 := logIdeal_4.matrixSub_5
  subInProof_101 := logIdeal_4.subInProof_101
  matrixInProof_159 := logIdeal_4.matrixInProof_159
  matrixInProof_308 := logIdeal_4.matrixInProof_308
  powMembership_5 := logIdeal_4.powMembership_5
  matrixInProof_312 := logIdeal_4.matrixInProof_312
  matrixInProof_271 := logIdeal_4.matrixInProof_271
  val := logIdeal_4.val
  algebraMapInProof_8 := logIdeal_4.algebraMapInProof_8
  hOneIdentity_6 := logIdeal_4.hOneIdentity_6
  scalar := logIdeal_4.scalar
  grpOver {κ} _ := ⟨h.logIdealSub p logIdeal_4, h.monotoneLogIdeal p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard⟩
  hGrpOverIdentity S := h.logIdealIdentity_4 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard S
  subInProof_17 S S' := h.logIdealIdentity_5 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard S S'
  grpOverIdentity t S S' := h.logIdealIdentity_6 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard t S S'
  toLinearMapIdentity t S := h.logIdealBound_8 p logIdeal_4 ε hε hSubMemPow hε0 hu hu' hcard t S

end Ext

end ZeroFreeHalfPlane.Field

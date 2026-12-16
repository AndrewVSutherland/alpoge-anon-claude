module
public import P.GaloisPrimeEstimates.TruncatedTowers.Trunc
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace PrimesSubmoduleZModTopData

theorem subLeDist_16 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) (y : L2Filtration 𝔏) {n n' : v.T.toLatticeSystem.X}
    (hn : v.integralIdentity n = 0) (hn' : v.integralIdentity n' = 0) : |v.b y n - v.b y n'| ≤ radius y.shiftByNegFirstMoment * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.natAbsEqMul 0 0 y m
    simpa [RadialMetricAction.valueEqZero_3] using this
  have h := (v.integralIdentityIdentity y 0).2.2.2.2 n n' hn hn'
  simpa [h0, L2Filtration.valueEqZero_42, RadialMetricAction.radius] using h

theorem subLeDist_15 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) (y y' : L2Filtration 𝔏) {n : v.T.toLatticeSystem.X}
    (hn : v.integralIdentity n = 0) : |v.b y n - v.b y' n| ≤ dist y.shiftByNegFirstMoment y'.shiftByNegFirstMoment * dist n L2Point.o := by
  have h := (v.integralIdentityIdentity y y').2.2.2.2 n L2Point.o hn v.integralIdentityEqZero
  simpa [v.valueEqZero_16] using h

theorem logBound_181 {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := binEntropyBound_2 hZImpl c₀
  have hp0 : 0 ≤ eventProbability (fun ω => Z ω ≠ c₀) := by unfold eventProbability; positivity
  have hp1 := ExportDependsOnTheory.oneBound_8 (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := eventProbability fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end PrimesSubmoduleZModTopData

theorem matrixBound_93 (w : PairMemDomUpperData) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : MixedSampleSpace → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : mixedRenamingGroup) (pB pXImpl J₀ : w.A.M.F) (β : ℝ≥0) {T τ hMulBound_35 hIntegralBoundIdentity K : ℝ}
    (hτ : eventProbability (fun ω => moveVar γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (hJImpl : (β : ℝ) * conePairing (entropyFiltration w.A.toGaussianGeometry V) J₀ - K ≤ conePairing (entropyFiltration w.A.toGaussianGeometry V) (β • pB))
    (hbig : dist ((w.A.pl ℓ).isUnitIffEval (β • pB)) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) ≤ hMulBound_35)
    (hshift : dist ((w.A.pl ℓ).isUnitIffEval (β • (γ • pXImpl))) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) ≤ hIntegralBoundIdentity) :
    (β : ℝ) * conePairing (entropyFiltration w.A.toGaussianGeometry V) J₀ - (K + √T * (hMulBound_35 + hIntegralBoundIdentity) + 2 * binEntropyBound τ T * (β * radius pXImpl)) ≤
      (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry Y') ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have spanUniv_33 : ∀ {Z : MixedSampleSpace → Γ}, Loc Z → (entropyFiltration w.A.toGaussianGeometry Z).firstMoment = 0 := fun hZImpl => (w.A.toGaussianGeometry.normIdentity (setoidKer hZImpl)).1
  have sqrtLog_7 : ∀ {Z : MixedSampleSpace → Γ}, Loc Z → radius (entropyFiltration w.A.toGaussianGeometry Z).shiftByNegFirstMoment ≤ √T := by
    intro Z hZImpl
    have h1 : radius (entropyFiltration w.A.toGaussianGeometry Z).shiftByNegFirstMoment ^ 2 = H Z := by rw [L2Filtration.powIdentity_3 hm, spanUniv_33 hZImpl, radius_sq_entropyFiltration_eq_entropy hZImpl]; ring
    have h2 := PrimesSubmoduleZModTopData.logBound_181 hZImpl
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (valueNonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ hMulBound_35 := le_trans dist_nonneg hbig
  have hS : 0 ≤ hIntegralBoundIdentity := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).integralIdentity ((w.A.pl ℓ).isUnitIffEval (β • pB)) = 0 := ((w.A.pl ℓ).integralIdentityIdentity (β • pB) 0).2.1
  have hv2Impl : (w.A.pl ℓ).integralIdentity ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) = 0 := ((w.A.pl ℓ).integralIdentityIdentity (β • pXImpl) 0).2.1
  have hOneIdentity_14 : (w.A.pl ℓ).integralIdentity ((w.A.pl ℓ).isUnitIffEval (β • (γ • pXImpl))) = 0 := ((w.A.pl ℓ).integralIdentityIdentity (β • (γ • pXImpl)) 0).2.1
  have s2 : conePairing (entropyFiltration w.A.toGaussianGeometry V) (β • pB) ≤ (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pB)) := by
    have h := ((w.A.pl ℓ).matrixEqDist (entropyFiltration w.A.toGaussianGeometry V) (β • pB)).1
    rw [L2Filtration.matrixIdentity_23 hm, spanUniv_33 hV, zero_mul, sub_zero] at h
    exact h
  have s3Impl : (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pB)) ≤ (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) + √T * hMulBound_35 := by
    have h := PrimesSubmoduleZModTopData.subLeDist_16 (w.A.pl ℓ) (entropyFiltration w.A.toGaussianGeometry V) hv1 hv2Impl
    have h' : radius (entropyFiltration w.A.toGaussianGeometry V).shiftByNegFirstMoment * dist ((w.A.pl ℓ).isUnitIffEval (β • pB)) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) ≤ √T * hMulBound_35 :=
      mul_le_mul (sqrtLog_7 hV) hbig dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pB)) - (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)))]
  have s4Impl : (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) = (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) ((w.A.pl ℓ).isUnitIffEval (β • (γ • pXImpl))) := by
    have e1 := (w.A.placeEq ℓ γ (β • pXImpl) (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl))).2
    have e2 : w.A.toGaussianGeometry.actFiltration γ (entropyFiltration w.A.toGaussianGeometry V) = entropyFiltration w.A.toGaussianGeometry (moveVar γ V) := by rw [← w.A.toGaussianGeometry.arithmeticActionLeftMulMatrix]; exact locIdentity γ hV
    have e3Impl : γ • ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) = (w.A.pl ℓ).isUnitIffEval (β • (γ • pXImpl)) := by
      rw [← (w.A.placeEq ℓ γ (β • pXImpl) (entropyFiltration w.A.toGaussianGeometry V) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl))).1, w.A.toGaussianGeometry.subgroupEquivNatAbsEq, ← w.A.toGaussianGeometry.arithmeticActionLeftMulMatrix]
    rw [← e1, e2, e3Impl]
  have cardGt : (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) ((w.A.pl ℓ).isUnitIffEval (β • (γ • pXImpl))) ≤ (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) + √T * hIntegralBoundIdentity := by
    have h := PrimesSubmoduleZModTopData.subLeDist_16 (w.A.pl ℓ) (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) hOneIdentity_14 hv2Impl
    have h' : radius (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)).shiftByNegFirstMoment * dist ((w.A.pl ℓ).isUnitIffEval (β • (γ • pXImpl))) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) ≤ √T * hIntegralBoundIdentity :=
      mul_le_mul (sqrtLog_7 (hV.locInProof γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) ((w.A.pl ℓ).isUnitIffEval (β • (γ • pXImpl))) - (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)))]
  have synthInstanceCheckSynthOrder : (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) ≤ (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry Y') ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) + 2 * binEntropyBound τ T * (β * radius pXImpl) := by
    have h := PrimesSubmoduleZModTopData.subLeDist_15 (w.A.pl ℓ) (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) (entropyFiltration w.A.toGaussianGeometry Y') hv2Impl
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)).shiftByNegFirstMoment (entropyFiltration w.A.toGaussianGeometry Y').shiftByNegFirstMoment ≤ 2 * binEntropyBound τ T :=
      le_trans (L2Filtration.distBound_2 hm _ _) (distLeMul_3 w.A.toGaussianGeometry (hV.locInProof γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) L2Point.o ≤ β * radius pXImpl := by
      rw [(w.A.pl ℓ).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3]
      have h1 := L2Filtration.powIdentity_3 hm pXImpl
      have h2 : radius pXImpl.shiftByNegFirstMoment ≤ radius pXImpl :=
        (sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg pXImpl.firstMoment])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * binEntropyBound τ T := by unfold binEntropyBound; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry (moveVar γ V)) ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)) - (w.A.pl ℓ).b (entropyFiltration w.A.toGaussianGeometry Y') ((w.A.pl ℓ).isUnitIffEval (β • pXImpl)))]
  linarith

namespace PrimesSubmoduleZModTopData

theorem submoduleGtUnpairPair (L : PrimesSubmoduleZModTopData) (hn0Impl : 0 < L.n) (j : ℕ) :
    IsDeterminedBy (L.submoduleInProof_125 j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.unpairPair i ω, L.ZcImpl i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have hZImpl : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [submoduleInProof_125, lieLeNorm, hZImpl]
  | succ j ih => simp only [submoduleInProof_125, lieLeNorm, hX (L.n - (j + 1)) (by omega), ih]

theorem factorialBoundNonneg (L : PrimesSubmoduleZModTopData) (hn0Impl : 0 < L.n) (x : MixedSampleSpace) : 0 ≤ L.factorialBound 0 x ∧ L.factorialBound 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.factorialBound 0 x = ((((lieLeNorm (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.submoduleInProof_125 m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.submoduleInProof_125 (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem submoduleEqFactorialBound_2 (L : PrimesSubmoduleZModTopData) (hn0Impl : 0 < L.n) (x : MixedSampleSpace) :
    ((submoduleInProof_2 (L.M 0) (L.factorialBound 0) x).val : ℤ) = L.factorialBound 0 x := by
  obtain ⟨h0, h1⟩ := L.factorialBoundNonneg hn0Impl x
  unfold submoduleInProof_2
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end PrimesSubmoduleZModTopData

namespace PrimesSubmoduleZModTopData

theorem matrixLeToNNReal (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {Lp : ℕ} (t : TowerConstantsImpl g Lp) (L : PrimesSubmoduleZModTopData)
    {G₀ e₀ ε₀ : ℝ} (submoduleSubmoduleZMod : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.submoduleInProof_18 k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (Jm : ∀ r k, w.NeZeroSubmoduleZModDigitsData sc.ω (L.M k) sc.n (t.trunc r).of_applyInProof G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (hn0Impl : 0 < L.n) (gc : ℕ → mixedRenamingGroup)
    (Yc : ℕ → MixedSampleSpace → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (hLocGt : ∀ j < L.N, eventProbability (fun ω => moveVar (gc j) (fun ω => L.factorialBound 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ lieLeNorm (Yc j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (locInProof_69 : ∀ j < L.N, Loc (Yc j))
    {hMulBound_35 hIntegralBoundIdentity κ : ℝ} (hκ : 0 ≤ κ)
    (hbig : dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.spanRange_11 w (fun r => (t.trunc r).of_applyInProof) Jm))
      ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) ≤ hMulBound_35)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • (gc j • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)))
        ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) ≤ hIntegralBoundIdentity)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
      (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((Jm (L.n - k) k).Y (submoduleInProof_2 (L.M k) (L.factorialBound k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
          (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((Jm L.n 0).Y (submoduleInProof_2 (L.M 0) (L.factorialBound 0))) -
        (g.β * (L.n * κ) + √sc.T * (hMulBound_35 + hIntegralBoundIdentity) +
          2 * binEntropyBound (((L.n : ℝ) + 2) / L.u) sc.T * g.β * radius (L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) ≤
      (w.A.pl L.q₀).b (entropyFiltration w.A.toGaussianGeometry fun ω =>
          (((Yc j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).isUnitIffEval (g.β.toNNReal • L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.hValuePos.le
  have hq0Impl : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.factorialBound 0) := Loc.rootSharpMordellConjecture L.valuationIdentity_2.1 (L.submoduleGtUnpairPair hn0Impl (L.n - 0))
  have hV : Loc (fun ω => (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((Yc j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (locInProof_69 j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : eventProbability (fun ω => moveVar (gc j) (fun ω => (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((Yc j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) (hLocGt j hj)
    intro ω hNeInProof heq
    apply hNeInProof
    simp only [moveVar, Function.comp, lieLeNorm] at heq ⊢
    have ha := L.submoduleEqFactorialBound_2 hn0Impl ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (submoduleInProof_2 (L.M 0) (L.factorialBound 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (Yc j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have hLogBound_63 : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq0Impl)
    have hLqNonneg : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have hJImpl : ((g.β.toNNReal : ℝ≥0) : ℝ) * conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
      (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((Jm L.n 0).Y (submoduleInProof_2 (L.M 0) (L.factorialBound 0))) - g.β * (L.n * κ) ≤
      conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
      (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.spanRange_11 w (fun r => (t.trunc r).of_applyInProof) Jm) := by
    rw [RadialMetricAction.matrixIdentity_2, hβ]
    have hsum := matrixBound_2 (entropyFiltration w.A.toGaussianGeometry fun ω =>
      (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (Jm (L.n - k) k).Y (submoduleInProof_2 (L.M k) (L.factorialBound k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hn0Impl)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
        (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((Jm (L.n - k) k).Y (submoduleInProof_2 (L.M k) (L.factorialBound k)))) (-κ) (fun k hk => by
        obtain ⟨hk0Impl, hknImpl⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero hk0Impl) (Finset.mem_range.1 hknImpl))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have hrestImpl : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have hmainImpl : conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
        (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((Jm L.n 0).Y (submoduleInProof_2 (L.M 0) (L.factorialBound 0))) - L.n * κ ≤
        conePairing (entropyFiltration w.A.toGaussianGeometry fun ω =>
        (((submoduleInProof_2 (L.M 0) (L.factorialBound 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.spanRange_11 w (fun r => (t.trunc r).of_applyInProof) Jm) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left hmainImpl g.hValuePos.le
    linarith
  have key := matrixBound_93 w L.q₀ hV hY (gc j) (L.spanRange_11 w (fun r => (t.trunc r).of_applyInProof) Jm)
    (L.toAffinePoint_7 w (fun r => (t.trunc r).of_applyInProof) submoduleSubmoduleZMod) ((Jm L.n 0).Y (submoduleInProof_2 (L.M 0) (L.factorialBound 0))) g.β.toNNReal hτ hu
    hLogBound_63 hJImpl hbig (hshift j hj)
  rw [hβ] at key
  linarith

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane

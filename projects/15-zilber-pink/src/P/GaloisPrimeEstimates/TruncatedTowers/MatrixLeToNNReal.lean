module
public import P.GaloisPrimeEstimates.PrimeDigitElements.SpanRange
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal2
import P.GaloisGeometryBaseChange.IntegralBasisCoordinates.AlgebraMapPos
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_93 (w : PairMemDomUpperData L) (p : valuationSubringInProof L) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : MixedSampleSpace → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : mixedRenamingGroup) (pB pXImpl J₀ : w.W.M.F) (β : ℝ≥0) {T τ hMulBound_35 hIntegralBoundIdentity K : ℝ}
    (hτ : eventProbability (fun o => moveVar γ V o ≠ Y' o) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (hJImpl : (β : ℝ) * conePairing (entropyFiltration w.W V) J₀ - K ≤ conePairing (entropyFiltration w.W V) (β • pB))
    (hbig : dist ((w.surjectiveIffValuation p).isUnitIffEval (β • pB)) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) ≤ hMulBound_35)
    (hshift : dist ((w.surjectiveIffValuation p).isUnitIffEval (β • (γ • pXImpl))) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) ≤ hIntegralBoundIdentity) :
    (β : ℝ) * conePairing (entropyFiltration w.W V) J₀ - (K + √T * (hMulBound_35 + hIntegralBoundIdentity) + 2 * binEntropyBound τ T * (β * radius pXImpl)) ≤
      (w.surjectiveIffValuation p).b (entropyFiltration w.W Y') ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) := by
  have hm : ArithmeticProofFramework.totalRank (w.W.M.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans w.W.mass
  have hLogIdentity_3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have spanUniv_33 : ∀ {Z : MixedSampleSpace → Γ}, Loc Z → (entropyFiltration w.W Z).firstMoment = 0 := fun hZImpl => (w.W.normIdentity (setoidKer hZImpl)).1
  have sqrtLog_7 : ∀ {Z : MixedSampleSpace → Γ}, Loc Z → radius (entropyFiltration w.W Z).shiftByNegFirstMoment ≤ √T := by
    intro Z hZImpl
    have h1 : radius (entropyFiltration w.W Z).shiftByNegFirstMoment ^ 2 = H Z := by rw [L2Filtration.powIdentity_3 hm, spanUniv_33 hZImpl, radius_sq_entropyFiltration_eq_entropy hZImpl]; ring
    have h2 := ZeroFreeHalfPlane.PrimesSubmoduleZModTopData.logBound_181 hZImpl
    rw [← Real.sqrt_sq (valueNonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hv1 : (w.surjectiveIffValuation p).integralIdentity ((w.surjectiveIffValuation p).isUnitIffEval (β • pB)) = 0 := ((w.surjectiveIffValuation p).integralIdentityIdentity (β • pB) 0).2.1
  have hv2Impl : (w.surjectiveIffValuation p).integralIdentity ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) = 0 := ((w.surjectiveIffValuation p).integralIdentityIdentity (β • pXImpl) 0).2.1
  have hOneIdentity_14 : (w.surjectiveIffValuation p).integralIdentity ((w.surjectiveIffValuation p).isUnitIffEval (β • (γ • pXImpl))) = 0 :=
    ((w.surjectiveIffValuation p).integralIdentityIdentity (β • (γ • pXImpl)) 0).2.1
  have s2 : conePairing (entropyFiltration w.W V) (β • pB) ≤ (w.surjectiveIffValuation p).b (entropyFiltration w.W V) ((w.surjectiveIffValuation p).isUnitIffEval (β • pB)) := by
    have h := ((w.surjectiveIffValuation p).matrixEqDist (entropyFiltration w.W V) (β • pB)).1
    rw [L2Filtration.matrixIdentity_23 hm, spanUniv_33 hV, zero_mul, sub_zero] at h
    exact h
  have s3Impl : (w.surjectiveIffValuation p).b (entropyFiltration w.W V) ((w.surjectiveIffValuation p).isUnitIffEval (β • pB)) ≤
      (w.surjectiveIffValuation p).b (entropyFiltration w.W V) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) + √T * hMulBound_35 := by
    have h := ZeroFreeHalfPlane.PrimesSubmoduleZModTopData.subLeDist_16 (w.surjectiveIffValuation p) (entropyFiltration w.W V) hv1 hv2Impl
    have h' : radius (entropyFiltration w.W V).shiftByNegFirstMoment * dist ((w.surjectiveIffValuation p).isUnitIffEval (β • pB)) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) ≤ √T * hMulBound_35 :=
      mul_le_mul (sqrtLog_7 hV) hbig dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.surjectiveIffValuation p).b (entropyFiltration w.W V) ((w.surjectiveIffValuation p).isUnitIffEval (β • pB)) -
      (w.surjectiveIffValuation p).b (entropyFiltration w.W V) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)))]
  have s4Impl : (w.surjectiveIffValuation p).b (entropyFiltration w.W V) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) =
      (w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar γ V)) ((w.surjectiveIffValuation p).isUnitIffEval (β • (γ • pXImpl))) := by
    have e2 : w.W.actFiltration γ (entropyFiltration w.W V) = entropyFiltration w.W (moveVar γ V) := by rw [← GaussianGeometry.arithmeticActionLeftMulMatrix]; exact locIdentity γ hV
    have e3Impl : (w.aevalEqValuationSubring p).shiftBoundSubtype γ ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) = (w.surjectiveIffValuation p).isUnitIffEval (β • (γ • pXImpl)) := by
      rw [← w.toSubmoduleMaskElimMaskData.artinLSeriesEq p γ, w.W.subgroupEquivNatAbsEq, ← GaussianGeometry.arithmeticActionLeftMulMatrix]
    rw [← w.toSubmoduleMaskElimMaskData.sumCongrEq p γ (entropyFiltration w.W V), e2, e3Impl]
  have cardGt : (w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar γ V)) ((w.surjectiveIffValuation p).isUnitIffEval (β • (γ • pXImpl))) ≤
      (w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar γ V)) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) + √T * hIntegralBoundIdentity := by
    have h := ZeroFreeHalfPlane.PrimesSubmoduleZModTopData.subLeDist_16 (w.surjectiveIffValuation p) (entropyFiltration w.W (moveVar γ V)) hOneIdentity_14 hv2Impl
    have h' : radius (entropyFiltration w.W (moveVar γ V)).shiftByNegFirstMoment * dist ((w.surjectiveIffValuation p).isUnitIffEval (β • (γ • pXImpl))) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) ≤
        √T * hIntegralBoundIdentity := mul_le_mul (sqrtLog_7 (hV.locInProof γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar γ V)) ((w.surjectiveIffValuation p).isUnitIffEval (β • (γ • pXImpl))) -
      (w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar γ V)) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)))]
  have synthInstanceCheckSynthOrder : (w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar γ V)) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) ≤
      (w.surjectiveIffValuation p).b (entropyFiltration w.W Y') ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) + 2 * binEntropyBound τ T * (β * radius pXImpl) := by
    have h := ZeroFreeHalfPlane.PrimesSubmoduleZModTopData.subLeDist_15 (w.surjectiveIffValuation p) (entropyFiltration w.W (moveVar γ V)) (entropyFiltration w.W Y') hv2Impl
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (entropyFiltration w.W (moveVar γ V)).shiftByNegFirstMoment (entropyFiltration w.W Y').shiftByNegFirstMoment ≤ 2 * binEntropyBound τ T :=
      le_trans (L2Filtration.distBound_2 hm _ _) (distLeMul_3 w.W (hV.locInProof γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) L2Point.o ≤ β * radius pXImpl := by
      rw [(w.surjectiveIffValuation p).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3]
      have h1 := L2Filtration.powIdentity_3 hm pXImpl
      have h2 : radius pXImpl.shiftByNegFirstMoment ≤ radius pXImpl :=
        (sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1 (by rw [h1]; nlinarith [sq_nonneg pXImpl.firstMoment])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * binEntropyBound τ T := by unfold binEntropyBound; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.surjectiveIffValuation p).b (entropyFiltration w.W (moveVar γ V)) ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)) -
      (w.surjectiveIffValuation p).b (entropyFiltration w.W Y') ((w.surjectiveIffValuation p).isUnitIffEval (β • pXImpl)))]
  have hB : 0 ≤ hMulBound_35 := le_trans dist_nonneg hbig
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl

namespace ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem submoduleGtUnpairPair (G : BasisPrimesNeZeroData b c) (hn0Impl : 0 < G.n) (j : ℕ) :
    IsDeterminedBy (G.submoduleInProof_125 j) fun o => ((fun k : Fin G.n => G.X k o), G.Z o, G.R o,
      fun i : Fin G.N => (G.unpairPair i o, G.ZcImpl i o)) := by
  intro o o' h
  have hX : ∀ k (hk : k < G.n), G.X k o = G.X k o' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have hZImpl : G.Z o = G.Z o' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [submoduleInProof_125, hZImpl]
  | succ j ih => simp only [submoduleInProof_125, hX (G.n - (j + 1)) (by omega), ih]

theorem matrixLeToNNReal (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (p₀ : valuationSubringInProof L) {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ : ℝ}
    (G : BasisPrimesNeZeroData (w.linearIndependentMemSubmodule 1) w.algebraMapInProof) (C : MvPolynomialReflMoveIntegerCases g sc.n G.n τ₀ τ₁ ϑ) {G₀ e₀ ε₀ : ℝ}
    (submoduleSubmoduleZMod : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.submoduleInProof_18 k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (Jm : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.NeZeroSubmoduleZModDigitsData sc.ω τ' (G.M k) sc.n (C.S r τ').of_applyInProof G₀ G₀ e₀ sc.τ ε₀)
    (hn0Impl : 0 < G.n) (N₀ : ℕ) [NeZero N₀] {realInProof_90 : ℝ} (gc : ℕ → mixedRenamingGroup) (Yc : ℕ → MixedSampleSpace → expIdentity w.D N₀)
    (hLocGt : ∀ j < G.N, eventProbability (fun o => moveVar (gc j) (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o)) o ≠ Yc j o) ≤ realInProof_90)
    (locInProof_69 : ∀ j < G.N, Loc (Yc j))
    {hMulBound_35 hIntegralBoundIdentity κ : ℝ} (hκ : 0 ≤ κ)
    (hbig : dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂
        G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)))
      ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤ hMulBound_35)
    (hshift : ∀ j < G.N,
      dist ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • (gc j • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)))
        ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤ hIntegralBoundIdentity)
    (hpos : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
        ((Jm (G.n - k) k τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M k) (G.factorialBound k o)))
    (hT : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc.T)
    (hu : realInProof_90 ≤ 1 / 2) :
    ∀ j < G.N,
      g.β * conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
          (boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) -
        (g.β * (G.n * (Fintype.card w.D : ℝ) * κ) + √sc.T * (hMulBound_35 + hIntegralBoundIdentity) +
          2 * binEntropyBound realInProof_90 sc.T * g.β *
            radius (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) ≤
      (w.surjectiveIffValuation p₀).b (entropyFiltration w.W (Yc j))
        ((w.surjectiveIffValuation p₀).isUnitIffEval (g.β.toNNReal • G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.hValuePos.le
  have hloc : Loc (G.factorialBound 0) := Loc.rootSharpMordellConjecture G.valuationIdentity_2.1 (G.submoduleGtUnpairPair hn0Impl (G.n - 0))
  have hV : Loc (fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o)) := hloc.comp (expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀)
  have hLogBound_63 : Real.log 2 + Real.log (Fintype.card (expIdentity w.D N₀)) ≤ sc.T := by
    have hc : Fintype.card (expIdentity w.D N₀) = N₀ ^ Fintype.card w.D := by
      simp [expIdentity, Fintype.card_fun, ZMod.card]
    rw [hc, Nat.cast_pow, Real.log_pow]
    linarith
  have hMem_20 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [SubmoduleMaskElimMaskData.cardEqFinrank_3 w.toSubmoduleMaskElimMaskData, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L]
  have hcard : ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) ≤
      G.n * Fintype.card w.D := by
    rw [Finset.card_product, Finset.card_univ, Nat.cast_mul, hMem_20]
    have h1 : ((Finset.range G.n \ {0}).card : ℝ) ≤ G.n := by
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_range _).le
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hJImpl : ((g.β.toNNReal : ℝ≥0) : ℝ) * conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
      (boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) -
      g.β * (G.n * (Fintype.card w.D : ℝ) * κ) ≤
      conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
        (g.β.toNNReal • (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂
          G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)) := by
    rw [RadialMetricAction.matrixIdentity_2, hβ]
    have h1 := matrixBound (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
      (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm) (G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)
    have h2 : ∑ mulZeroInProof_2 ∈ (Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
        conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
          ((Jm (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M mulZeroInProof_2.1) (G.factorialBound mulZeroInProof_2.1 o)) ≤
        conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o)) (G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm) :=
      matrixBound_2 _ _ _
    have h3 := Finset.card_nsmul_le_sum ((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
      (fun mulZeroInProof_2 => conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
        ((Jm (G.n - mulZeroInProof_2.1) mulZeroInProof_2.1 mulZeroInProof_2.2).Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M mulZeroInProof_2.1) (G.factorialBound mulZeroInProof_2.1 o))) (-κ)
      (fun mulZeroInProof_2 hk => by
        obtain ⟨hk1Impl, -⟩ := Finset.mem_product.1 hk
        obtain ⟨hknImpl, hk0Impl⟩ := Finset.mem_sdiff.1 hk1Impl
        exact hpos mulZeroInProof_2.1 (Nat.pos_of_ne_zero (by simpa using hk0Impl)) (Finset.mem_range.1 hknImpl) mulZeroInProof_2.2)
    rw [nsmul_eq_mul] at h3
    have hk : -((G.n : ℝ) * (Fintype.card w.D : ℝ) * κ) ≤
        ((((Finset.range G.n \ {0}) ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))).card : ℕ) : ℝ) * -κ := by
      nlinarith
    have htop : G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm =
        boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o) := rfl
    rw [htop] at h1
    have hmainImpl : conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
        (boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) -
        G.n * (Fintype.card w.D : ℝ) * κ ≤
        conePairing (entropyFiltration w.W fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) N₀ (G.factorialBound 0 o))
          ((boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o)) ⊞₂
            G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm) := by
      linarith
    rw [htop]
    have := mul_le_mul_of_nonneg_left hmainImpl g.hValuePos.le
    rw [mul_sub] at this
    linarith
  have key := ZeroFreeHalfPlane.Field.QuantitativeImpl.matrixBound_93 w p₀ hV (locInProof_69 j hj) (gc j)
    (G.spanUniv_24 w (fun r τ' => (C.S r τ').of_applyInProof) Jm ⊞₂ G.spanRange_17 w (fun r τ' => (C.S r τ').of_applyInProof) Jm)
    (G.toAffinePoint_7 w (fun r τ' => (C.S r τ').of_applyInProof) submoduleSubmoduleZMod)
    (boxSum Finset.univ fun τ' => (Jm G.n 0 τ').Y fun o => expIdentity_2 (w.linearIndependentMemSubmodule 1) (G.M 0) (G.factorialBound 0 o))
    g.β.toNNReal (hLocGt j hj) hu hLogBound_63 hJImpl hbig (hshift j hj)
  rw [hβ] at key
  linarith

end ZeroFreeHalfPlane.Field.BasisPrimesNeZeroData

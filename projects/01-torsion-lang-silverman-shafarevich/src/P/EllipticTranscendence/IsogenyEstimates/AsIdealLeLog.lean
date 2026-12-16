import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.CoreEqOne
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleCharZeroCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleFinrankCondition
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleToAffine
import P.EllipticTranscendence.IsogenyEstimates.SubmoduleFoldr
import P.EllipticTranscendence.IsogenyEstimates.IdealValuationSubring
import P.EllipticTranscendence.IsogenyEstimates.TwoTorsionPolynomial
import P.EllipticTranscendence.IsogenyEstimates.IdealBound
import P.EllipticTranscendence.IsogenyEstimates.AbsNorm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.F.MapZmultiplesCardZmultiplesTheory

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem coreEqOne_2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (hAevalEqPow : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.numberFieldHeightOneSpectrum w (m : F) = 1 := by
  obtain ⟨_, _, _, frameInProof_4, hMap_10, _⟩ := IsogenyEstimates.G.idealBound_9 F w
  refine le_antisymm (frameInProof_4 m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((hMap_10 p hp hAevalEqPow).2 m).mp ((frameInProof_4 m).2.mpr hlt)

theorem asIdealMembership_3 {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (finsuppStrictBound : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.numberFieldHeightOneSpectrum w (φ x) = Core.numberFieldHeightOneSpectrum finsuppStrictBound x ^ c) (p : ℕ) (hAevalEqPow : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ finsuppStrictBound.asIdeal := by
  obtain ⟨_, _, _, frameInProof_4, _, _⟩ := IsogenyEstimates.G.idealBound_9 F w
  obtain ⟨_, _, _, frameInProof_8, _, _⟩ := IsogenyEstimates.G.idealBound_9 E finsuppStrictBound
  have h1 : Core.numberFieldHeightOneSpectrum w (p : F) < 1 := by
    have := ((frameInProof_4 (p : ℤ)).2).mp (by simpa using hAevalEqPow)
    simpa using this
  have h2 : Core.numberFieldHeightOneSpectrum finsuppStrictBound (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra hgeImpl
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hgeImpl)))
  have := ((frameInProof_8 (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem asIdealLeLog_2 (hdInProof : G.ValuationNumberFieldCondition)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (y0Impl : Fin 5 → E) (lL x1 y1Impl : L) (h : (weierstrassCurveSubmodule lL).toAffine.Nonsingular x1 y1Impl)
    (N : ℕ) (hN : 5 ≤ N) (hordImpl : addOrderOf (Point.some x1 y1Impl h) = N)
    (hy : ∀ i, ι (y0Impl i) = elimGt lL (AddSubgroup.zmultiples (Point.some x1 y1Impl h)) i)
    (p : ℕ) (hp : p.Prime) (hMulDivisibility : ¬ p ∣ 6 * N) (intermediateFieldMatrix : ℕ) (hMp : intermediateFieldMatrix < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (hAevalEqPow : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : CoreCondition w lL (s lL)) (hinImpl : ∀ a : L, Core.numberFieldHeightOneSpectrum w a ≤ 1 → Core.numberFieldHeightOneSpectrum w (s a - a) < 1) :
    ∃ finsuppStrictBound : HeightOneSpectrum (𝓞 (LtImpl ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (LtImpl ι ((s : L →+* L).comp ι))) ∈ finsuppStrictBound.asIdeal ∧
      Real.log p ≤ Real.log (Core.numberFieldHeightOneSpectrum finsuppStrictBound (LtImpl.right ι ((s : L →+* L).comp ι) (y0Impl 0) -
        LtImpl.left ι ((s : L →+* L).comp ι) (y0Impl 0)))⁻¹ ∧
      ∀ k ≤ intermediateFieldMatrix, Core.TaylorExpansionImpl finsuppStrictBound (fun i => LtImpl.left ι ((s : L →+* L).comp ι) (y0Impl i))
        (fun i => LtImpl.right ι ((s : L →+* L).comp ι) (y0Impl i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := IsogenyEstimates.C.submoduleToAffine L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 y1Impl h
  have hordS : addOrderOf (Point.some (φ x1) (φ y1Impl) h') = N := by
    rw [← hm', addOrderOf_injective m hm, hordImpl]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 y1Impl h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hordImpl]; omega)
  have hvs : ∀ i, elimGt (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ y1Impl) h')) i =
      φ (elimGt lL (AddSubgroup.zmultiples (Point.some x1 y1Impl h)) i) := by
    intro i
    have := (IsogenyEstimates.F.submoduleSubmoduleAbsurd L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 y1Impl h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have hZmultiples : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ h6Impl =>
    hMulDivisibility (by exact_mod_cast h6Impl)
  have coreInProof_93 : Core.numberFieldHeightOneSpectrum w (2 * (N : L)) = 1 := by
    have := coreEqOne_2 w p hp hAevalEqPow (2 * N) (fun hd => hMulDivisibility (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.numberFieldHeightOneSpectrum w 3 = 1 := by
    have := coreEqOne_2 w p hp hAevalEqPow 3 (fun hd => hMulDivisibility (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ intermediateFieldMatrix, Core.numberFieldHeightOneSpectrum w (k.factorial : L) = 1 := by
    intro k hk
    have := coreEqOne_2 w p hp hAevalEqPow (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.numberFieldHeightOneSpectrum w lL = 1 := hcong.2.1
  have h1l : Core.numberFieldHeightOneSpectrum w (1 - lL) = 1 := hcong.2.2.1
  have hslImpl : Core.numberFieldHeightOneSpectrum w (φ lL) = 1 := coreEqOne w hl (hcong.2.2.2 : Core.numberFieldHeightOneSpectrum w (φ lL - lL) < 1)
  have hCoreIdentity_39 : Core.numberFieldHeightOneSpectrum w (1 - s lL) = 1 := by
    refine coreEqOne w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, coreIdentity_11]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := IsogenyEstimates.G.idealBound_9 L w
  have hint := IsogenyEstimates.C.submoduleFoldr L O lL N (by omega) ((hO _).2.mpr coreInProof_93) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 y1Impl h) (by rw [← hordImpl]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.numberFieldHeightOneSpectrum w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.numberFieldHeightOneSpectrum w y1Impl ≤ 1 := (hO y1Impl).1.mp hint.2
  have wittVector_119 : ∀ k ≤ intermediateFieldMatrix, Core.TaylorExpansionImpl w (elimGt lL (AddSubgroup.zmultiples (Point.some x1 y1Impl h)))
      (elimGt (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ y1Impl) h'))) k := fun k hk =>
    IsogenyEstimates.L.zmultiplesInProof L w N k lL x1 y1Impl (φ lL) (φ x1) (φ y1Impl) h h' hN hordImpl hordS coreInProof_93 h3 (hfac k hk)
      hl h1l hslImpl hCoreIdentity_39 (hinImpl x1 hx1) (hinImpl y1Impl hy1) hs'
  obtain ⟨finsuppStrictBound, c, hc, hwc⟩ := hdInProof (LtImpl ι τ) L (algebraMap (LtImpl ι τ) L) w
  have nonnegativeGt : (fun i => algebraMap (LtImpl ι τ) L (LtImpl.left ι τ (y0Impl i))) =
      elimGt lL (AddSubgroup.zmultiples (Point.some x1 y1Impl h)) := funext hy
  have hCardIdentity_5 : (fun i => algebraMap (LtImpl ι τ) L (LtImpl.right ι τ (y0Impl i))) =
      elimGt (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ y1Impl) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have hT0Impl : ∀ k ≤ intermediateFieldMatrix, Core.TaylorExpansionImpl finsuppStrictBound (fun i => LtImpl.left ι τ (y0Impl i)) (fun i => LtImpl.right ι τ (y0Impl i)) k :=
    fun k hk => IsogenyEstimates.G.neCore (LtImpl ι τ) L (algebraMap (LtImpl ι τ) L) w finsuppStrictBound c hc hwc _ _ k
      (by rw [nonnegativeGt, hCardIdentity_5]; exact wittVector_119 k hk)
  have hmem := asIdealMembership_3 (algebraMap (LtImpl ι τ) L) w finsuppStrictBound c hc hwc p hAevalEqPow
  refine ⟨finsuppStrictBound, hmem, ?_, hT0Impl⟩
  set t := LtImpl.right ι τ (y0Impl 0) - LtImpl.left ι τ (y0Impl 0) with ht
  have hlt : Core.numberFieldHeightOneSpectrum finsuppStrictBound t < 1 := (hT0Impl 0 (Nat.zero_le _)).2.2.1
  have hZeroMulDistinct : ι (y0Impl 0) = lL := by rw [hy 0]; rfl
  have ht0Impl : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (LtImpl ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (LtImpl ι τ) L (LtImpl.right ι τ (y0Impl 0)) = s lL := by
      rw [← hZeroMulDistinct]; rfl
    have e2 : algebraMap (LtImpl ι τ) L (LtImpl.left ι τ (y0Impl 0)) = lL := hZeroMulDistinct
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, frameInProof_3, _, hMap_12, _⟩ := IsogenyEstimates.G.idealBound_9 (LtImpl ι τ) finsuppStrictBound
  have coprimeCard := (hMap_12 p hp hmem).1
  have hNormEqLtOfLeOfLt := frameInProof_3 t hlt
  have hpos : 0 < Core.numberFieldHeightOneSpectrum finsuppStrictBound t := AbsoluteValue.pos _ ht0Impl
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNt : (Ideal.absNorm finsuppStrictBound.asIdeal : ℝ) ≤ (Core.numberFieldHeightOneSpectrum finsuppStrictBound t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact hNormEqLtOfLeOfLt
  exact Real.log_le_log hp0 (coprimeCard.trans hNt)

end

end IsogenyEstimates.F.MapZmultiplesCardZmultiplesTheory

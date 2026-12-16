import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulNonsingInvCancelLeftDetSmul
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.PosLinMonLinData
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.ForallImpCoe5
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.PowIffMul
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MemDetGcongr
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_5 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.e2 (n deltaInProof_3)) localPriority := hEqInProof_47
local instance (priority := 500) PureShimuraBounds.SizeBounds.localPriority_9 {Sₜ localPriority} {carrierInProof_24 : Type} {realInProof_111 : carrierInProof_24 → ℝ} {n : carrierInProof_24 → ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => delta% PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.PullBindCondition realInProof_111 fun deltaInProof_3 => PureShimura.InvariantKernel.U.eeImpl (n deltaInProof_3)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_9 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.e2 n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.e2 n)) localPriority := hEqInProof_47
local instance PureShimuraBounds.SizeBounds.instSubring_17 {Sₜ localPriority} {n : ℕ} [hEqInProof_47 : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (delta% PureShimura.InvariantKernel.U.eeImpl n)) localPriority] : PureShimuraBounds.SizeBounds.Bd Sₜ (PureShimuraBounds.SizeBounds.subringInProof_5 (PureShimura.InvariantKernel.U.eeImpl n)) localPriority := hEqInProof_47
set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.subInProof_13
open Matrix PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimura.InvariantKernel.U PureShimura.FixedLocusForms.Bc Submodule
open GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory (subalgebraMatrix memConnectedComponentInMemMem mvPolynomialIffMatrix derivationRatFunc_2)
open W (TrdegOverCondition_2 matrixInProof_6 aevalIff_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition matrixInProof_7 SecNilIsNilpotentSecData submoduleAddSubmonoid subgroupRingAut subgroupInProof_4 submoduleResidueField)
open N.A (matrixInProof_56 AddSubgroupIsOpenDifferentiableOn matrixIdentity_39)
open N.endInProof (mvPolynomialIff matrixGtEval idealIdentity_4)
open NormedSpace (exp)
open scoped N.endInProof
theorem matrixEqPow_26 (addBound_3 : F.LieSubmoduleCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (w : MvPolynomialTopCondition_8) (h : MvPolynomialTopCondition_13) {D₀ H₀ : Dt} {t₀ φ₀ matrixInProof_953 c₀ q} (Y : MulNeZeroMapMulCondition D₀ H₀ t₀ φ₀ matrixInProof_953 c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : IsStarProjectionCondition D₀) (n : ℕ) : PureShimuraBounds.SizeBounds.matrixInProof_7 ((PureShimuraBounds.SizeBounds.subringInProof_5 D₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 t₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 H₀).depGt ((PureShimuraBounds.SizeBounds.subringInProof_5 φ₀).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 n))))) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 34) PureShimuraBounds.SizeBounds.subringInProof_5 fun k => ∀ W D ι l, SubringLamCondition n W D → PrimeMatrixCondition D₀ D ι W W → submoduleZModEqCol ι l t₀ → ∃ H φ ψ ι',
      StarIdentityConstantCoeffCondition n (W ^ k) D H l φ ψ (matrixInProof_4 ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ PrimeMatrixCondition H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ TrdegOverCondition_2 D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.mvPolynomialNeAeval b s₀)).elim⟩
  obtain ⟨⟨hDelta, hDelta_2⟩, ⟨M, d₀⟩, ⟨R, z⟩, deltaInProof_3⟩ := PureShimuraBounds.W.OfNatLeRelIndexTheory.numMemSpan Y tt s₀
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨c3Impl, h⟩, ofNatCond, w⟩ := deltaInProof_3 _ (.inl rfl) h₀, deltaInProof_3 _ (.inr rfl) Y.evalIdentity_12, yMemMatrix_2 h n, matrixSubring_11 w n
  obtain ⟨i, localPriority, i1Impl, i2Impl⟩ : ∃ i : ℕ, PureShimuraBounds.SizeBounds.RelativeInequalityAt (PureShimuraBounds.SizeBounds.subringInProof_5 (max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) (3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R))))) (PureShimuraBounds.SizeBounds.subringInProof_5 i) 0 ∧
    (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, .differentiableOnGtEval le_rfl, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (c3Impl + 1) * (ofNatCond + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, p3Impl⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := submoduleZModEqCol.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, y0Impl, evalDistinct⟩ := matrixIdentity_91 Y tt b xl ⟨p1, p2⟩ addBound_3 sp
  obtain ⟨Λ, e, toAffinePoint⟩ := subalgebraIdentity_2 Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm y0Impl evalDistinct
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := powBoundInProof_29 (b := 0) t le_rfl W.zero_le
  have submoduleInProof_59 : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (measureInProof_14 t le_rfl)
  have dl := impDenIdentity a3 ((u _).trans (powBoundInProof_305 (j := i) t (by omega)))
  have dp := impDenIdentity (sat _ _ _ p3Impl) ((u _).trans (powBoundInProof_305 (j := i) t (by omega)))
  have detMatrix := impDenIdentity (sat _ _ _ (e ▸ denIdentity b.1 d₀)) (((Nat.mul_le_mul_left W (measureInProof_14 t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (powBoundInProof_305 (j := i) t (by omega)))
  have w2Impl := (inv_le_iff_one_le_mul₀ Y.q0).1 (i1Impl.2.trans submoduleInProof_59)
  have zzImpl : matrixInProof_4 ι *ᵥ c₀ ∈ span ℝ (ZsImpl D l (W ^ i)) := (span_le (p := comap (matrixInProof_4 ι).mulVecLin (span ℝ (ZsImpl D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, mvPolynomialInProof, k1Impl, d⟩ := existsSubringMemBot b.1
    have a3 := matrixMembership_22 tt b xl a1
    have m := Y.zModIff memConnectedComponentInMemMem
    have v := matrixEqMul_21 s₀ o.2.1 b (matrixInProof_4 φ₀ *ᵥ H₀.y₀ + c₀) (cardIdentity_2 a)
    have m' := (addBound_2 (b.2.2.2.1 _ m.1)).valueNonneg_12 (matrixInProof_4 ι *ᵥ cardIdentity_2 a)
    rw [matrixIdentity_37, matrixIdentity_37, idealIdentityLieZeroEq (v := cardIdentity_2 a) (a1.2 _ m.2)] at v
    change matrixInProof_4 ι *ᵥ isAdicCompleteIdeal (zeroLocusGt a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 mvPolynomialInProof.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg isAdicCompleteIdeal e).trans
      ((mapZsmulCastSmulEqZsmulEq _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (matrixIdentity_8 ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((idealIdentityLieZeroEq ((smul_mem _ (k : ℝ) a3).2 _ ((matrixIdentity_242 xl.1 _).trans (congrArg _ m.2)))).symm.trans (matrixIdentity_39 _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (forallFinTwoSignIdentityMap o.starIdentity (powBoundInProof_67 o.starIdentity k.cast_nonneg ((Nat.cast_le.2 k1Impl).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (valuationIdentity_7 s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (forallFinTwoSignIdentityMap o.starIdentity (powBoundInProof_40 o.1 o.starIdentity) (powBoundInProof_40 le_rfl o.starIdentity) R.cast_nonneg)))) m').trans (idealBound o.starIdentity (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace submoduleInProof_59 := i1Impl.1.trans submoduleInProof_59
  rw [pow_mul]
  generalize W ^ i = W at o submoduleInProof_59 dl dp detMatrix w2Impl zzImpl
  obtain ⟨x, m, polynomialMvPolynomial⟩ := h W D l _ o Λ.i dl (MulNeZeroMapMulCondition.zModIff Λ memConnectedComponentInMemMem)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow c3Impl.succ_ne_zero W)) polynomialMvPolynomial
  obtain ⟨y, m', rfl⟩ := MulNeZeroMapMulCondition.surjectiveMulVec Λ m.1 m.2
  obtain ⟨k, mvPolynomialInProof, totalDegreeIffEval⟩ := MulNeZeroMapMulCondition.totalDegreeIffEval Λ dp w2Impl m'
  have w1Impl := Nat.le_self_pow (by omega : 3 + (c3Impl + 1) * (ofNatCond + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have supportEqUpdate := (metricStrictBound hn (o.2.2.2.trans w1Impl) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (c3Impl + 1), ← smul_mem_iff _ mvPolynomialInProof, ← MulNeZeroMapMulCondition.residueIffSub Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact totalDegreeIffEval _ v a) (apply_mem_span_image_of_mem_span (k • (matrixInProof_4 ψ).mulVecLin)
      (topLeSpan B (mem_top (x := matrixInProof_4 φ *ᵥ u))))).trans
    (Nat.cast_le.2 (powBoundInProof_305 (o.2.2.2.trans w1Impl) (Nat.le_succ _)))
  replace w1Impl := w1Impl.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono w1Impl, ⟨hn, Λ.S.hom.1, supportEqUpdate, o.2.2.2.trans w1Impl⟩, d1, sat _ _, impDenIdentity dp w1Impl, impDenIdentity dl w1Impl,
    submoduleInProof_59.trans (Nat.cast_le.2 w1Impl), w2Impl.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w1Impl) Y.q0.le), spanBound_9 w1Impl zzImpl⟩, e,
    toAffinePoint _ _ (impDenIdentity detMatrix w1Impl) supportEqUpdate⟩
theorem mulNonsingInvCancelLeftDetSmul_2 (addBound_3 : F.LieSubmoduleCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (w : MvPolynomialTopCondition_8) (z : MatrixSubringCondition) (cn : MvPolynomialTopCondition_30) (h : MvPolynomialTopCondition_13) : SubsemiringDepMatrixCondition_6 := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.isKillingDistinct
  have Y : MulNeZeroMapMulCondition D₀ H₀ t₀ φ₀ ((q • isKillingDistinct H₀.L ℚ)⁻¹ * (φ₀ᵀ * isKillingDistinct D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (detNeZero H₀.mem)).isUnit)⟩
  have hDelta := (PureShimuraBounds.W.OfNatLeRelIndexTheory.numMemSpan Y tt s₀).1.1
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, c3Impl, c⟩ := matrixEqPow_26 addBound_3 sp w h Y tt s₀ n, powIffMul_2 w h cn n, matrixSubring_5 w z n
  refine ⟨(2 * c1 + 1) * (c2 + c3Impl + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := aIdentity_21 i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := denDvdMul (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : submoduleZModEqCol (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (mvPolynomialIdentity.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + c3Impl + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + c3Impl + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (powBoundInProof_305 (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (powBoundInProof_305 (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨impDenIdentity r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (mulEqSubsemiringDep Y tt e' xl).1, impDenIdentity I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, primrecGtUnpair, wittVector⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans primrecGtUnpair⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (wittVector _ (by omega))⟩, fun γ m e => (I.finrankBound (v.1 m) e).imp fun _ a =>
      ⟨a.2, (arithmeticActionIdentity_9 _ _).trans (I.subEqMul (v.1 m) e)⟩, k⟩
  obtain ⟨u1, primrecGtUnpair, wittVector⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => impGcongrSubset (a (impGcongrSubset s primrecGtUnpair)) (wittVector _ (by omega)))
    fun a s => impGcongrSubset (a (impGcongrSubset s primrecGtUnpair)) (wittVector _ (by omega))
end PureShimura.FixedLocusForms.subInProof_13

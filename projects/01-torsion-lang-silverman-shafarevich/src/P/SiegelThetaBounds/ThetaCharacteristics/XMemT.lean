import P.MumfordTateHeights.SymplecticBlockEmbeddings.LieToR
import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory
open Matrix Complex SiegelModularVarieties.colIdentityMemValuationSubring
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelModularVarieties.MumfordTateBounds (idealMvPowerSeries_3 MvPolynomialIdealCondition MinpolyIdentitySubDepCondition SubDepLieCondition PlaceSubmoduleCondition)

theorem addIdentity_1275 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A + B) = derivationInProof A + derivationInProof B := by ext i j; simp [derivationInProof]
theorem subIdentity_203 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A - B) = derivationInProof A - derivationInProof B := by ext i j; simp [derivationInProof]
theorem matrixMapApplyEq_4 (n : ℤ) (A : matrixSymplecticGroup g ℤ) : derivationInProof (n • A) = (n : ℚ) • derivationInProof A := by
  ext i j; simp only [derivationInProof, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toRIdentity_5 (A B : matrixSymplecticGroup g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toRMemSubmodule_2 {𝔩 : Lie g} {A : matrixSymplecticGroup g ℚ} (h : A ∈ 𝔩) : toR A ∈ submoduleInProof_2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem toREqTrace_2 (A : matrixSymplecticGroup g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem traceIdentity_42 (A : matrixSymplecticGroup g ℤ) : (derivationInProof A).trace = (A.trace : ℤ) := by simp [derivationInProof, Matrix.trace]
theorem traceIdentity_97 (N : ℕ) (A : matrixSymplecticGroup g ℤ) : (fractionRingAlgebraMap N A).trace = (A.trace : ℤ) := by simp [fractionRingAlgebraMap, Matrix.trace]
theorem finsuppAntidiagIffDegree_2 {τ : Pt g} {Y : matrixSymplecticGroup g ℝ} : Y ∈ normLeSingle τ ↔ ofRealIdentity τ * Y + Y * ofRealIdentity τ = 0 := Iff.rfl

theorem toRIdentity_21 (l1 : coefficientNormImpl) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (logLeMul : ModelSequenceOfBlowupsCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) {𝔥 𝔩 : Lie g} {τ : Pt g}
    (a : SubDepLieCondition 𝔥 τ) (hl : PlaceSubmoduleCondition 𝔩 τ) {C : matrixSymplecticGroup g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    ofRealIdentity τ * toR C = toR C * ofRealIdentity τ := by
  have NumberFieldIsCMCondition := ((l1 g).1 τ a.1.1).1
  have am := ((logLeMul g).2.2.2.2 τ a.1.1).1
  have b1Impl : ∀ Z ∈ submoduleInProof_2 𝔥, Z * toR C - toR C * Z ∈ submoduleInProof_2 (subDep τ) := fun Z hZImpl => by
    induction hZImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := toRMemSubmodule_2 (a.2 A hA C hC)
      rwa [toRIdentity_5, toRIdentity_2, toRIdentity_2] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have b2Impl : ofRealIdentity τ * toR C - toR C * ofRealIdentity τ ∈ submoduleInProof_2 𝔩 := by
    refine (((dimInProof_3 g _ τ ((dimInProof_5 g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨b1Impl _ a.1.2.2, finsuppAntidiagIffDegree_2.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), NumberFieldIsCMCondition]; noncomm_ring
  have o' : ∀ Z ∈ submoduleInProof_2 𝔩, (toR C * Z).trace = 0 := fun Z hZImpl => by
    induction hZImpl using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (toRIdentity_2 C A)).symm.trans (by rw [toREqTrace_2, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((addBound_3 g 𝔩 τ hl.1.1).2.1 _ b2Impl fun Z hZImpl => ?_)
  induction hZImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem coreCondition_42 {D N : ℕ} (h : 0 < D) {A B : matrixSymplecticGroup g ℤ} (c : CoreCondition (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    CoreCondition N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem inlInrSrc (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (c0 : addSubgroupToAffine) (g2 : idealMvPowerSeries_3) (continuousLinearMapInProof : MvPolynomialIdealCondition)
    (impLieMem : MinpolyIdentitySubDepCondition) {σ : ℂ ≃+* ℂ} {τ : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (mk : SrcTgtCoreConditionToRData σ τ τ u)
    (h4 : CoreCondition 4 (u 4) 1 ∨ CoreCondition 4 (u 4) (-1)) {𝔥 : Lie g} (a : SubDepLieCondition 𝔥 τ) : SupportMonomialCondition u 𝔥 𝔥 := by
  intro N inlInr_2 A hA
  obtain ⟨𝔩, hl⟩ := (impLieMem g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((logLeMul g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, D0Impl, hD⟩ := (addBound_3 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have eCImpl : derivationInProof ((D : ℤ) • A - B) = (D : ℚ) • derivationInProof A - derivationInProof B := by rw [subIdentity_203, matrixMapApplyEq_4, Int.cast_natCast]
  have maxInProof_6 : derivationInProof ((D : ℤ) • A - B) ∈ 𝔥 := eCImpl ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have mvPolynomialBound : CoreCondition (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := toRIdentity_21 l1 addBound_3 dimInProof_3 logLeMul dimInProof_5 a hl maxInProof_6 (eCImpl ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', cBImpl⟩ := (continuousLinearMapInProof g σ τ u _ mk p).2 𝔩 hl B hB
  replace cBImpl : CoreCondition (D * N) _ _ := cBImpl
  have c1 : CoreCondition (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [matrixIff] at cBImpl mvPolynomialBound ⊢
    rw [add_mul, map_add, ← cBImpl, ← mvPolynomialBound, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := matrixIffMulAssoc (coreCondition_2 _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := coreCondition (Dvd.intro N rfl) (coreCondition_3 (matrixIffMulAssoc c1 (coreCondition_2 _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have cardInProof_2 : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : derivationInProof (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := addIdentity_1275 B' _ ▸ add_mem (le hB') maxInProof_6
    rw [cardInProof_2, matrixMapApplyEq_4] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [cardInProof_2, smul_mul_assoc] at c1
    have co := mk.zModIdentity N (D * N) p (Dvd.intro_left D rfl)
    exact coreCondition_3 (matrixIffMulAssoc co (coreCondition_2 _ A))
      (coreCondition_3 (coreCondition_42 D0Impl c1) (matrixIffMulAssoc (coreCondition_2 _ _) (coreCondition_4 co)))

theorem traceIdentity_75 {𝔥 : Lie g} {D : ℕ} {v : DerivationConstLinOrdCases g ℤ} (p : AddSubmonoidFormIsHomogeneousData 𝔥 D v) (A : matrixSymplecticGroup g ℤ) {Y : matrixSymplecticGroup g ℤ} (h : derivationInProof Y ∈ 𝔥) :
    (eNNRealIdentity v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← mulIdentity_12, ← mulIdentity_12, traceIdentity_42, traceIdentity_42, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem coreCondition_43 {N : ℕ} (v : DerivationConstLinOrdCases g ℤ) {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition N A B) : CoreCondition N (eNNRealIdentity v A) (eNNRealIdentity v B) := fun i j => by
  simp only [eNNRealIdentity, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem coreCondition_49 {u u' : ℕ → matrixSymplecticGroup g ℤ} (zModIdentity : ∀ N N', 0 < N' → N ∣ N' → CoreCondition N (u N) (u N'))
    (inv : ∀ N, 0 < N → CoreCondition N (u' N * u N) 1 ∧ CoreCondition N (u N * u' N) 1) {𝔥 lieInProof_140 : Lie g} (k : SupportMonomialCondition u 𝔥 lieInProof_140)
    (k' : SupportMonomialCondition u' lieInProof_140 𝔥) {D : ℕ} {v v' : DerivationConstLinOrdCases g ℤ} (p : AddSubmonoidFormIsHomogeneousData 𝔥 D v) (p' : AddSubmonoidFormIsHomogeneousData lieInProof_140 D v') {N : ℕ} (inlInr_2 : 0 < N)
    {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition N (u N * A) (B * u N)) : CoreCondition N (u N * eNNRealIdentity v A) (eNNRealIdentity v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 inlInr_2
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := zModIdentity N _ q d
  obtain ⟨i1Impl, i2Impl⟩ := inv _ q
  obtain ⟨E, hE, subalgebraMatrixOfReal⟩ := k _ q (eNNRealIdentity v A) (p.2 A).1
  have k2Impl := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have cBImpl : CoreCondition N (U * A * U') B := by
    have a := matrixIff.1 h
    have b := matrixIff.1 (coreCondition d i2Impl)
    rw [matrixIff] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : derivationInProof (E - eNNRealIdentity v' (U * A * U')) ∈ lieInProof_140 := subIdentity_203 E _ ▸ sub_mem hE (p'.2 _).1
  have matrixInProof_81 : CoreCondition N E (eNNRealIdentity v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', ratFunc_6⟩ := k2Impl _ (p'.2 (single j i 1)).1
    have t1 := traceIdentity_75 p' (single j i 1) mZ
    have t2 := traceIdentity_75 p' (U * A * U') (p'.2 (single j i 1)).1
    have t3Impl := traceIdentity_75 p A hY'
    generalize eNNRealIdentity v' (single j i 1) = Y at *
    have univPiFinset : ((D * N : ℕ) : ℤ) ∣ (Y * (E - eNNRealIdentity v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : matrixSymplecticGroup g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← traceIdentity_97, ← traceIdentity_97, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, matrixIff.1 ratFunc_6, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', matrixIff.1 i1Impl, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * eNNRealIdentity v A * U' * Y).trace : ℤ) := by
        rw [← traceIdentity_97, ← traceIdentity_97, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', matrixIff.1 subalgebraMatrixOfReal, map_mul, mul_assoc _ (fractionRingAlgebraMap _ U),
          ← map_mul _ U, matrixIff.1 i2Impl, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, t3Impl, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at univPiFinset
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) univPiFinset
  exact coreCondition_3 (matrixIffMulAssoc co (coreCondition_2 _ _)) (coreCondition_3 (coreCondition d subalgebraMatrixOfReal)
    (matrixIffMulAssoc (coreCondition_3 matrixInProof_81 (coreCondition_43 v' cBImpl)) (coreCondition_4 co)))

theorem xMemT (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (addBound_3 : LieSubmoduleCondition) (dimInProof_3 : LieSubmoduleSubmoduleCondition) (dimInProof_5 : LieSubmoduleSubmoduleCondition_3) (c0 : addSubgroupToAffine) (g2 : idealMvPowerSeries_3) (continuousLinearMapInProof : MvPolynomialIdealCondition)
    (impLieMem : MinpolyIdentitySubDepCondition) {σ : ℂ ≃+* ℂ} {τ : Pt g} {u : ℕ → matrixSymplecticGroup g ℤ} (mk : SrcTgtCoreConditionToRData σ τ τ u)
    (h4 : CoreCondition 4 (u 4) 1 ∨ CoreCondition 4 (u 4) (-1)) {𝔥 : Lie g} (a : SubDepLieCondition 𝔥 τ) {D : ℕ} {v : DerivationConstLinOrdCases g ℤ} (p : AddSubmonoidFormIsHomogeneousData 𝔥 D v)
    {N : ℕ} (inlInr_2 : 0 < N) {A B : matrixSymplecticGroup g ℤ} (h : CoreCondition N (u N * A) (B * u N)) :
    CoreCondition N (u N * eNNRealIdentity v A) (eNNRealIdentity v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine coreCondition_49 mk.zModIdentity (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (inlInrSrc l1 logLeMul addBound_3 dimInProof_3 dimInProof_5 c0 g2 continuousLinearMapInProof impLieMem mk h4 a)
    (inlInrSrc l1 logLeMul addBound_3 dimInProof_3 dimInProof_5 c0 g2 continuousLinearMapInProof impLieMem mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p inlInr_2 h
  all_goals
    have e := matrixIff.1 (hu 4 (by norm_num)).1
    rw [matrixIff] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory

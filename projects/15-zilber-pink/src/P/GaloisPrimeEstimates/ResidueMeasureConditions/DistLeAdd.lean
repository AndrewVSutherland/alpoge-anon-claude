module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisReductionEstimates.RationalPointHeights.BoundedDegreeMembership
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd4
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.DistLeAdd2
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ZModLeSubmodule
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L) {sc : UltrafilterTendstoAtTopRepData} {β : L ≃ₐ[ℚ] L}

private theorem algebraMapNonneg_5 {G : ℝ} (hd1Impl : (1 : ℝ) ≤ Fintype.card w.D) (hsq : 1 ≤ √G) :
    0 ≤ w.algebraMapInProof * (√G + 1) :=
  mul_nonneg (le_trans (by norm_num) (le_trans hd1Impl w.cardLeAlgebraMap)) (by linarith)

private theorem algebraMapBound_17 {G : ℝ} (hd1Impl : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    w.algebraMapInProof * (√G + 1) ≤ 3000 * w.algebraMapInProof * G := by
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := le_trans (by norm_num) (le_trans hd1Impl w.cardLeAlgebraMap)
  have hsG : √G ≤ G := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hb : √G + 1 ≤ 3000 * G := by linarith
  have := mul_le_mul_of_nonneg_left hb hAlgebraMapNonneg
  linarith

private theorem gLeAlgebraMap {G : ℝ} (hd1Impl : (1 : ℝ) ≤ Fintype.card w.D) (hG : 100 ≤ G) :
    G ≤ 3000 * w.algebraMapInProof * G := by
  have hOneLeC_2 : 1 ≤ w.algebraMapInProof := le_trans hd1Impl w.cardLeAlgebraMap
  nlinarith

theorem PairMemDomUpperData.AtTopMeasureCondition.distLeMul_9 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    (hc : w.algebraMapInProof ≤ sc.T) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinitePlaceInProof : Δ → 𝓞 L)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * univSup_2 (w.linearIndependentMemSubmodule β) (infinitePlaceInProof c) ≤ sc.τ * q / 4) :
    dist (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) ⊞₂ entropyFiltration w.W Z) (J.Y X ⊞₂ entropyFiltration w.W Z) ≤ 50 * sc.e := by
  have hω : w.subalgebraInProof sc.ω := J.subalgebraInProof_10
  have hX' : IsUniformLocal (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) :=
    (Indep.mvPolynomialDvdAeval hX hXZ fun c => Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule β) q (infinitePlaceInProof c))).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z))) ⊞₂ w.polynomialIdentity P (entropyFiltration w.W Z))
        (w.polynomialIdentity P (J.Y X) ⊞₂ w.polynomialIdentity P (entropyFiltration w.W Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    obtain ⟨E, squarefreeInProof_10, hEZ, hE, hEImpl⟩ := zModLeDist w hX hXZ infinitePlaceInProof hκ hSp sc.n
    have hmqImpl : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]
      push_cast
      have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      have differentiableOnBall_3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) hSumMemRange) hd1Impl
      linarith only [hSumMemRange, J.hat, differentiableOnBall_3]
    have idealSpan_49 : w.DigitsCondition P sc.n sc.τ E (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) := ⟨squarefreeInProof_10, by linarith⟩
    have hZModConditionEqBy : w.DigitsCondition P sc.n sc.τ (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o)))
        (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z) o)) := by
      refine ⟨(Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEZ fun c => Equiv.addRight (w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof c))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ hZModConditionEqBy
    have d₂ := h₂ _ idealSpan_49
    have hcone : w.derivationInProof.coneImpl P sc.n a (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ⊞₂
        entropyFiltration (w.A.res P) Z = w.derivationInProof.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) Z := by
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
      simp only [PairMemDomUpperData.derivationInProof]
      rw [← (w.core P).rangeStepEq hZImpl]
      erw [← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun c => w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof c)) J.of_applyInProof
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) squarefreeInProof_10 hEZ
      simpa only [one_smul] using this
    rw [w.polynomialIdentityEqRes_2 hSp hZImpl]
    calc dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z) (w.polynomialIdentity P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z)
        ≤ dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.derivationInProof.coneImpl P sc.n a (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ⊞₂ entropyFiltration (w.A.res P) Z) +
          dist (w.derivationInProof.coneImpl P sc.n a (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.polynomialIdentity P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (distBound _ _ _ _) ?_) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hF0 : (entropyFiltration w.W Z).firstMoment = 0 := (w.W.normIdentity (setoidKer hZImpl)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hZImpl hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have key := w.distLeAdd_2 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (algebraMapNonneg_5 w hd1Impl hsq) (algebraMapBound_17 w hd1Impl hG) hDepGtIdentity
  linarith

theorem PairMemDomUpperData.AtTopMeasureCondition.distLePow_2 {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    (hc : w.algebraMapInProof ≤ sc.T) (J' : w.AtTopMeasureCondition sc β q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : MixedSampleSpace → expIdentity w.D q}
    {Y' : MixedSampleSpace → expIdentity w.D q'} (hXY : IsUniformLocal (pairVariables X Y')) (hq : (Fintype.card w.D : ℝ) * q' ≤ sc.τ * q / 4) :
    dist (J.Y (w.submoduleSubfieldZMod β X (w.submoduleInProof_5 β Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  have hω : w.subalgebraInProof sc.ω := J.subalgebraInProof_10
  obtain ⟨hX, hY, hIndepIff⟩ := indepIff.1 hXY
  have hX' : IsUniformLocal (w.submoduleSubfieldZMod β X (w.submoduleInProof_5 β Y')) :=
    (Indep.mvPolynomialDvdAeval hX hIndepIff fun c => Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule β) q (lieLeNorm (w.linearIndependentMemSubmodule β) c))).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hConstantCoeffEqZero_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (w.submoduleInProof_5 β Y'))) ⊞₂ w.polynomialIdentity P (J'.Y Y'))
        (w.polynomialIdentity P (J.Y X) ⊞₂ w.polynomialIdentity P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    have n₃ : sc.ω.EvalGtNcardCondition sc.e _ := J'.names Y' hY
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
    have differentiableOnBall_3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
      le_mul_of_one_le_left (le_trans (by positivity) hSumMemRange) hd1Impl
    obtain ⟨E, hEInProof_18, hEE, hE, hSubmoduleDistinct, hsum⟩ := zModLeSubmodule w (β := β) hXY hSp sc.n
    obtain ⟨squarefreeInProof_10, hIndepIff_2, hEi⟩ := indepIff.1 hEE
    have hmqImpl : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]; push_cast; linarith only [hSumMemRange, J.hat, differentiableOnBall_3]
    have hPowEqBy_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hConstantCoeffEqZero_2]; push_cast; linarith only [hSumMemRange, J'.hat, differentiableOnBall_3]
    have hqqImpl : (Fintype.card w.D : ℝ) * q' / q ≤ sc.τ / 4 := by rw [div_le_iff₀ hq0Impl]; linarith
    have d₁ := h₁ (fun o => E o + hEInProof_18 o)
      ⟨(Indep.mvPolynomialDvdAeval hIndepIff_2 hEi.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨squarefreeInProof_10, by linarith⟩
    have d₃ := h₃ hEInProof_18 ⟨hIndepIff_2, by linarith⟩
    have hcone : w.derivationInProof.coneImpl P sc.n a (fun o => E o + hEInProof_18 o) ⊞₂ w.derivationInProof.coneImpl P sc.n a' hEInProof_18 =
        w.derivationInProof.coneImpl P sc.n a E ⊞₂ w.derivationInProof.coneImpl P sc.n a' hEInProof_18 := by
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
      simp only [PairMemDomUpperData.derivationInProof]
      erw [← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_4 (w.sys P h7) J.of_applyInProof J'.of_applyInProof 0 (fun m μ _ => by simpa using ha m μ) 1 1 hEE
      simpa using this
    calc dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (w.submoduleInProof_5 β Y'))) ⊞₂ w.polynomialIdentity P (J'.Y Y'))
          (w.polynomialIdentity P (J.Y X) ⊞₂ w.polynomialIdentity P (J'.Y Y'))
        ≤ dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (w.submoduleInProof_5 β Y'))) ⊞₂ w.polynomialIdentity P (J'.Y Y'))
            (w.derivationInProof.coneImpl P sc.n a (fun o => E o + hEInProof_18 o) ⊞₂ w.derivationInProof.coneImpl P sc.n a' hEInProof_18) +
          dist (w.derivationInProof.coneImpl P sc.n a (fun o => E o + hEInProof_18 o) ⊞₂ w.derivationInProof.coneImpl P sc.n a' hEInProof_18)
            (w.polynomialIdentity P (J.Y X) ⊞₂ w.polynomialIdentity P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (distBound _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (distBound _ _ _ _) ?_
          exact add_le_add ((dist_comm _ _).trans_le d₂) ((dist_comm _ _).trans_le d₃)
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have logSc : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.distLeAdd_2 sc hω hc (J.approx _ hX') (J.approx X hX) (J'.topInProof_2 Y' hY).eNNRealLeBall
    (J'.approx Y' hY) (by linarith) (by linarith) (by linarith) (gLeAlgebraMap w hd1Impl hG) hDepGtIdentity
  linarith

theorem PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc β q a)
    (hc : w.algebraMapInProof ≤ sc.T) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hXZ : Indep X Z) (hH : H Z ≤ sc.G) (infinitePlaceInProof : Δ → 𝓞 L) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4)
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * univSup_2 (w.linearIndependentMemSubmodule β) (infinitePlaceInProof c) ≤ τ₀ * q) :
    dist (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) ⊞₂ entropyFiltration w.W Z) (J.Y X ⊞₂ entropyFiltration w.W Z) ≤
      50 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hω : w.subalgebraInProof sc.ω := J.subalgebraInProof_10
  have hX' : IsUniformLocal (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) :=
    (Indep.mvPolynomialDvdAeval hX hXZ fun c => Equiv.addRight (expIdentity_2 (w.linearIndependentMemSubmodule β) q (infinitePlaceInProof c))).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith)]; linarith)
  have hτ1 : sc.τ ≤ 1 / 100 := by
    have h1 : sc.e / sc.T ≤ 1 / 100 := by
      rw [div_le_iff₀ (by linarith)]; linarith only [he1, hT]
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
    linarith [sc.hPowBound_2]
  have hAddEqSqrtNonneg : 0 ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  by_cases hε : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2
  swap
  ·
    push_neg at hε
    have hn₁ := PairMemDomUpperData.AtTopMeasureCondition.filterLeB w J hX'
    have hn₂ := PairMemDomUpperData.AtTopMeasureCondition.filterLeB w J hX
    have hd : dist (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) ⊞₂ entropyFiltration w.W Z) (J.Y X ⊞₂ entropyFiltration w.W Z) ≤ 4 * √sc.T := by
      refine le_trans (distBound _ _ _ _) ?_
      erw [dist_self]; rw [add_zero]
      refine le_trans (dist_triangle _ 0 _) ?_
      rw [dist_comm 0]
      change radius _ + radius _ ≤ _
      linarith
    have hSubMemPow : 2 * τ₀ + 2 * sc.τ ≤ 1 := by linarith
    have submoduleDep_17 : 0 ≤ Real.binEntropy (2 * τ₀ + 2 * sc.τ) := Real.binEntropy_nonneg (by linarith) hSubMemPow
    have hs : √(sc.T / 4) ≤ binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T :=
      Real.sqrt_le_sqrt (by nlinarith only [submoduleDep_17, hε, hT])
    have hSBound_4 : √(sc.T / 4) = √sc.T / 2 := by
      rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hsTImpl : 0 ≤ √sc.T := Real.sqrt_nonneg _
    linarith
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z))) ⊞₂ w.polynomialIdentity P (entropyFiltration w.W Z))
        (w.polynomialIdentity P (J.Y X) ⊞₂ w.polynomialIdentity P (entropyFiltration w.W Z)) ≤
          2 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hSp : P ∈ w.submoduleAddSubmonoid := hω hP
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    obtain ⟨E, squarefreeInProof_10, hEZ, hE, hEImpl⟩ := zModLeDist w hX hXZ infinitePlaceInProof hκ hSp sc.n
    obtain ⟨E'', hE''⟩ := w.zModLePow hSp (n := sc.n) hX'
    have hmqImpl : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]; push_cast
      have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      have differentiableOnBall_3 : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n :=
        le_mul_of_one_le_left (le_trans (by positivity) hSumMemRange) hd1Impl
      linarith only [hSumMemRange, J.hat, differentiableOnBall_3]
    have hCardEqBy_12 : τ₀ * q / q = τ₀ := by field_simp
    rw [hCardEqBy_12] at hEImpl
    have hInfinitePlaceIdentity : IsUniformLocal (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) :=
      (Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEZ fun c => Equiv.addRight (w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof c))).1
    have d₁ := h₁ E'' ⟨hE''.1, by linarith [hE''.2]⟩
    have d₂ := h₂ E ⟨squarefreeInProof_10, by linarith⟩
    have hcone : w.derivationInProof.coneImpl P sc.n a (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ⊞₂
        entropyFiltration (w.A.res P) Z = w.derivationInProof.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) Z := by
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
      simp only [PairMemDomUpperData.derivationInProof]
      rw [← (w.core P).rangeStepEq hZImpl]
      erw [← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun c => w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof c)) J.of_applyInProof
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) squarefreeInProof_10 hEZ
      simpa only [one_smul] using this
    have hp : eventProbability (fun o => E'' o - (E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o)) ≠
        w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) o))
      have : eventProbability (fun o => E'' o - (E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ≠ 0) ≤
          eventProbability (fun o => E'' o ≠ w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) o)) +
            eventProbability (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o)) ≠ w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) o)) :=
        AbsSubLeExpectEqSumDivCardTheory.addBound_5 (fun o h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [hE''.2]
    have hEBound_3 : eventProbability (fun o => E'' o ≠ w.fractionRingAlgebraMap P sc.n (w.submoduleInProof_5 β (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z)) o)) ≤
        (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q := hE''.2
    have logInProof_153 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hLogLeS : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hPY
      have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.hLogLeT, mul_le_mul_of_nonneg_left hLogLeS hn0Impl]
    have hLogIdentity_28 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun o => E'' o - (E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o)))) ≤
        Real.binEntropy (eventProbability fun o => E'' o - (E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ≠ 0) +
          (eventProbability fun o => E'' o - (E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      binEntropyBound_2 (AbsSubLeExpectEqSumDivCardTheory.locGt hE''.1.1 hInfinitePlaceIdentity.1 (fun a b => a - b)) 0
    have hp0 := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 (fun o => E'' o - (E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ≠ 0)
    have submoduleDep_17 : Real.binEntropy (eventProbability fun o => E'' o - (E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp logInProof_153 hLogIdentity_28 (by linarith)
    have hmodImpl : dist (w.derivationInProof.coneImpl P sc.n a E'')
        (w.derivationInProof.coneImpl P sc.n a (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o)))) ≤
        4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [ZeroFreeHalfPlane.PairMemDomUpperData.coneImpl, dif_pos h7]
      simp only [PairMemDomUpperData.derivationInProof]
      erw [(w.core P).isometryInProof.dist_eq]
      refine le_trans (ZeroFreeHalfPlane.Cone.distLeMul_5 (w.sys P h7) J.of_applyInProof (ϱ := 1) (fun μ _ => J.le_one 0 μ)
        hE''.1 hInfinitePlaceIdentity) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [w.polynomialIdentityEqRes_2 hSp hZImpl]
    calc dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z) (w.polynomialIdentity P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z)
        ≤ dist (w.polynomialIdentity P (J.Y (w.submoduleSubfieldZMod β X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.derivationInProof.coneImpl P sc.n a E'' ⊞₂ entropyFiltration (w.A.res P) Z) +
          dist (w.derivationInProof.coneImpl P sc.n a E'' ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.derivationInProof.coneImpl P sc.n a (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ⊞₂ entropyFiltration (w.A.res P) Z) +
          dist (w.derivationInProof.coneImpl P sc.n a (fun o => E o + w.fractionRingAlgebraMap P sc.n (infinitePlaceInProof (Z o))) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.polynomialIdentity P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (distBound _ _ _ _) ?_) (le_trans (distBound _ _ _ _) ?_)) ?_
          · erw [dist_self]; exact add_le_add d₁ le_rfl
          · erw [dist_self]; exact add_le_add hmodImpl le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            erw [dist_self]; exact add_le_add ((dist_comm _ _).trans_le d₂) le_rfl
      _ = 2 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have hF0 : (entropyFiltration w.W Z).firstMoment = 0 := (w.W.normIdentity (setoidKer hZImpl)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hZImpl hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have key := w.distLeAdd_2 sc hω hc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _))
    (algebraMapNonneg_5 w hd1Impl hsq) (algebraMapBound_17 w hd1Impl hG) hDepGtIdentity
  linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl

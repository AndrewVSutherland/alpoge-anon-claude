module
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd3
public import P.GaloisPrimeEstimates.ScaleParameters.ZModLeSubmodule
public import P.ResidueConePoints.ProfileSpans.SpanRangeIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData}

theorem PairMemDomUpperData.AtTopMeasureCondition.distLeMul_9 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a) {X : MixedSampleSpace → ZMod q}
    (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hXZ : Indep X Z) (hH : H Z ≤ sc.G)
    (infinitePlaceInProof : Δ → ℤ) (hκ : ∀ c, |(infinitePlaceInProof c : ℝ)| ≤ sc.τ * q / 4) :
    dist (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (J.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ 50 * sc.e := by
  have hX' : IsUniformLocal (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) :=
    (Indep.mvPolynomialDvdAeval hX hXZ fun c => Equiv.addRight ((infinitePlaceInProof c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry Z))
        (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry Z)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    obtain ⟨E, squarefreeInProof_10, hEZ, hE, hEImpl⟩ := zModLeDist hX hXZ infinitePlaceInProof hκ ((P : ℕ) ^ sc.n)
    have hmqImpl : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]
      push_cast
      have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      linarith only [hSumMemRange, J.hat]
    have idealSpan_49 : ZModCondition_2 sc.τ E (lieLeNorm X) := ⟨squarefreeInProof_10, by linarith⟩
    have hZModConditionEqBy : ZModCondition_2 sc.τ (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) (lieLeNorm (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) := by
      refine ⟨(Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEZ fun c => Equiv.addRight ((infinitePlaceInProof c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1, ?_⟩
      have h4 : sc.τ * q / 4 / q = sc.τ / 4 := by field_simp
      linarith
    have d₁ := h₁ _ hZModConditionEqBy
    have d₂ := h₂ _ idealSpan_49
    have hcone : w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        entropyFiltration (w.A.res P) Z = w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) Z := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).rangeStepEq hZImpl, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun c => ((infinitePlaceInProof c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.of_applyInProof
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) squarefreeInProof_10 hEZ
      simpa only [one_smul] using this
    rw [resIdentity_4 P hZImpl]
    calc dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z) (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z)
        ≤ dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ entropyFiltration (w.A.res P) Z) +
          dist (w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z) := dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (distBound _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have hF0 : (entropyFiltration w.A.toGaussianGeometry Z).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hZImpl)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hZImpl hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.distLeAdd_2 sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDepGtIdentity
  linarith

theorem PairMemDomUpperData.AtTopMeasureCondition.distLePow_2 {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    (J' : w.AtTopMeasureCondition sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : MixedSampleSpace → ZMod q} {Y' : MixedSampleSpace → ZMod q'}
    (hXY : IsUniformLocal (pairVariables X Y')) (hq : (q' : ℝ) ≤ sc.τ * q / 4) :
    dist (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 50 * sc.e := by
  obtain ⟨hX, hY, hIndepIff⟩ := indepIff.1 hXY
  have hX' : IsUniformLocal (mvPolynomialPolynomial_2 X (lieLeNorm Y')) :=
    (Indep.mvPolynomialDvdAeval hX hIndepIff fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hConstantCoeffEqZero_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hDepGtIdentity : sc.ω.EvalGtNcardCondition (1 / 2) fun P =>
      dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
        (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y')) ≤ 4 * sc.e := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    have n₃ : sc.ω.EvalGtNcardCondition sc.e _ := J'.names Y' hY
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂) n₃)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
    obtain ⟨E, hEInProof_18, hEE, hE, hSubmoduleDistinct, hsum⟩ := zModLeSubmodule hXY ((P : ℕ) ^ sc.n)
    obtain ⟨squarefreeInProof_10, hIndepIff_2, hEi⟩ := indepIff.1 hEE
    have hmqImpl : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]; push_cast; linarith only [hSumMemRange, J.hat]
    have hPowEqBy_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hConstantCoeffEqZero_2]; push_cast; linarith only [hSumMemRange, J'.hat]
    have hqqImpl : (q' : ℝ) / q ≤ sc.τ / 4 := by rw [div_le_iff₀ hq0Impl]; linarith
    have d₁ := h₁ (fun ω => E ω + hEInProof_18 ω)
      ⟨(Indep.mvPolynomialDvdAeval hIndepIff_2 hEi.symm fun c => Equiv.addLeft c).1, by linarith⟩
    have d₂ := h₂ E ⟨squarefreeInProof_10, by linarith⟩
    have d₃ := h₃ hEInProof_18 ⟨hIndepIff_2, by linarith⟩
    have hcone : w.coneImpl P sc.n a (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a' hEInProof_18 =
        w.coneImpl P sc.n a E ⊞₂ w.coneImpl P sc.n a' hEInProof_18 := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_4 (w.sys P h7) J.of_applyInProof J'.of_applyInProof 0 (fun m μ _ => by simpa using ha m μ) 1 1 hEE
      simpa using this
    calc dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
          (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
        ≤ dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (lieLeNorm Y'))) ⊞₂ w.A.reduceFiltration P (J'.Y Y'))
            (w.coneImpl P sc.n a (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a' hEInProof_18) +
          dist (w.coneImpl P sc.n a (fun ω => E ω + hEInProof_18 ω) ⊞₂ w.coneImpl P sc.n a' hEInProof_18)
            (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ (sc.e + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (distBound _ _ _ _) (add_le_add d₁ d₃)) ?_
          rw [hcone]
          refine le_trans (distBound _ _ _ _) ?_
          rw [dist_comm (w.coneImpl P sc.n a E), dist_comm (w.coneImpl P sc.n a' hEInProof_18)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have he : 0 < sc.e := sc.valuePos
  have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one (by linarith [sc.tEqLeSelfPowLe])]; linarith [sc.tEqLeSelfPowLe])
  have logSc : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [he1, hG, he]
  have key := w.distLeAdd_2 sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) hDepGtIdentity
  linarith

theorem PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (infinitePlaceInProof : Δ → ℤ) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(infinitePlaceInProof c : ℝ)| ≤ τ₀ * q) :
    dist (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (J.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤
      50 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hX' : IsUniformLocal (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) :=
    (Indep.mvPolynomialDvdAeval hX hXZ fun c => Equiv.addRight ((infinitePlaceInProof c : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.valuePos_2
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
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
    have hd : dist (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (J.Y X ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤
        4 * √sc.T := by
      refine le_trans (distBound _ _ _ _) ?_
      rw [dist_self, add_zero]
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
      dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry Z))
        (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (entropyFiltration w.A.toGaussianGeometry Z)) ≤
          2 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
    have n₁ : sc.ω.EvalGtNcardCondition sc.e _ := J.names _ hX'
    have n₂ : sc.ω.EvalGtNcardCondition sc.e _ := J.names X hX
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω n₁ n₂)
      (by linarith [le_trans sc.addLeLog (one_div_le_one_div_of_le (by norm_num) sc.tEqLeSelfPowLe)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    obtain ⟨E, squarefreeInProof_10, hEZ, hE, hEImpl⟩ := zModLeDist hX hXZ infinitePlaceInProof hκ ((P : ℕ) ^ sc.n)
    obtain ⟨E'', hE''⟩ := zModLePow (m := ((P : ℕ) ^ sc.n)) hX'
    have hmqImpl : ((((P : ℕ) ^ sc.n) : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hq0Impl]; push_cast
      have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
      linarith only [hSumMemRange, J.hat]
    have hCardEqBy_12 : τ₀ * q / q = τ₀ := by field_simp
    rw [hCardEqBy_12] at hEImpl
    have hInfinitePlaceIdentity : IsUniformLocal (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) :=
      (Indep.mvPolynomialDvdAeval squarefreeInProof_10 hEZ fun c => Equiv.addRight ((infinitePlaceInProof c : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have d₁ := h₁ E'' ⟨hE''.1, by linarith [hE''.2]⟩
    have d₂ := h₂ E ⟨squarefreeInProof_10, by linarith⟩
    have hcone : w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        entropyFiltration (w.A.res P) Z = w.coneImpl P sc.n a E ⊞₂ entropyFiltration (w.A.res P) Z := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).rangeStepEq hZImpl, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun c => ((infinitePlaceInProof c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.of_applyInProof
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) squarefreeInProof_10 hEZ
      simpa only [one_smul] using this
    have hp : eventProbability (fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤ 2 * τ₀ + 2 * sc.τ := by
      have h0 := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠
        submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ω)
      have : eventProbability (fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
          eventProbability (fun ω => E'' ω ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ω) +
            eventProbability (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) ≠ submoduleInProof_2 ((P : ℕ) ^ sc.n) (lieLeNorm (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ω) :=
        AbsSubLeExpectEqSumDivCardTheory.addBound_5 (fun ω h1 h2 h3 => h3 (by push_neg at h1 h2; rw [h1, h2, sub_self]))
      linarith [hE''.2]
    have logInProof_153 : Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hLogLeS : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hPY
      have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
      linarith only [sc.hLogLeT, mul_le_mul_of_nonneg_left hLogLeS hn0Impl]
    have hLogIdentity_28 : 0 ≤ Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hH : H (fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (eventProbability fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) +
          (eventProbability fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) *
            Real.log (Fintype.card (ZMod ((P : ℕ) ^ sc.n))) :=
      binEntropyBound_2 (AbsSubLeExpectEqSumDivCardTheory.locGt hE''.1.1 hInfinitePlaceIdentity.1 (fun a b => a - b)) 0
    have hp0 := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 (fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0)
    have submoduleDep_17 : Real.binEntropy (eventProbability fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ≠ 0) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩ ⟨by linarith, by linarith⟩ hp
    have hmul := mul_le_mul hp logInProof_153 hLogIdentity_28 (by linarith)
    have hmodImpl : dist (w.coneImpl P sc.n a E'') (w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [(w.core P).isometryInProof.dist_eq]
      refine le_trans (ZeroFreeHalfPlane.Cone.distLeMul_5 (w.sys P h7) J.of_applyInProof (ϱ := 1) (fun μ _ => J.le_one 0 μ) hE''.1 hInfinitePlaceIdentity) ?_
      simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
    rw [resIdentity_4 P hZImpl]
    calc dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z) (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z)
        ≤ dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ entropyFiltration (w.A.res P) Z) (w.coneImpl P sc.n a E'' ⊞₂ entropyFiltration (w.A.res P) Z) +
          dist (w.coneImpl P sc.n a E'' ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ entropyFiltration (w.A.res P) Z) +
          dist (w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ entropyFiltration (w.A.res P) Z)
            (w.A.reduceFiltration P (J.Y X) ⊞₂ entropyFiltration (w.A.res P) Z) := dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add (le_trans (distBound _ _ _ _) ?_) (le_trans (distBound _ _ _ _) ?_)) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [dist_self]; exact add_le_add hmodImpl le_rfl
          · rw [hcone]
            refine le_trans (distBound _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.tEqLeSelfPowLe sc.maxBound
  have hF0 : (entropyFiltration w.A.toGaussianGeometry Z).firstMoment = 0 := (w.A.toGaussianGeometry.normIdentity (setoidKer hZImpl)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have hSquarefreeIdentity : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := algebraMapInProof_9 w hZImpl hsq he he1 (by rw [hSquarefreeIdentity]; exact hH)
  rw [hSquarefreeIdentity] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.distLeAdd_2 sc (J.approx _ hX') (J.approx X hX) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDepGtIdentity
  linarith

end ZeroFreeHalfPlane

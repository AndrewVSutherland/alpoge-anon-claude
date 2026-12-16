module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
import P.GaloisPrimeEstimates.ScaleParameters.DistLeAdd2
import P.ResidueConePoints.PrimewiseSpans.DistLeLog
import P.ResidueBoxFamilies.FamilyClosenessBounds.XIdentity
import P.ResidueBoxFamilies.FamilyOperations.Restrict

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.ResNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData}

private theorem distLeAdd_62 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc q a)
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hXZ : Indep X Z)
    (hH : H Z ≤ sc.G) (infinitePlaceInProof : Δ → ℤ) {τ₀ : ℝ} (isSymmInProof_32 : τ₀ ≤ 1 / 4) (hκ : ∀ c, |(infinitePlaceInProof c : ℝ)| ≤ τ₀ * q) {ϱ : ℝ≥0} (hLamBound_3 : ϱ ≤ 1) (realInProof_140 : ∀ μ, a 0 μ ≤ ϱ) :
    dist (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) ⊞₂ ϱ • entropyFiltration w.A.toGaussianGeometry Z) (J.Y X ⊞₂ ϱ • entropyFiltration w.A.toGaussianGeometry Z) ≤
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
    have hd : dist (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z)) ⊞₂ ϱ • entropyFiltration w.A.toGaussianGeometry Z) (J.Y X ⊞₂ ϱ • entropyFiltration w.A.toGaussianGeometry Z) ≤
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
      dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ w.A.reduceFiltration P (ϱ • entropyFiltration w.A.toGaussianGeometry Z))
        (w.A.reduceFiltration P (J.Y X) ⊞₂ w.A.reduceFiltration P (ϱ • entropyFiltration w.A.toGaussianGeometry Z)) ≤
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
        ϱ • entropyFiltration (w.A.res P) Z = w.coneImpl P sc.n a E ⊞₂ ϱ • entropyFiltration (w.A.res P) Z := by
      simp only [PairMemDomUpperData.coneImpl, dif_pos h7]
      rw [← (w.core P).rangeStepEq hZImpl, ← (w.core P).isometryDistEqEq, ← (w.core P).coneIdentityMatrixEq, ← (w.core P).coneIdentityMatrixEq]
      congr 1
      have := ZeroFreeHalfPlane.Cone.spanRangeIdentity_3 (w.sys P h7) (fun c => ((infinitePlaceInProof c : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.of_applyInProof
        (ϱ := ϱ) (fun μ _ => realInProof_140 μ) squarefreeInProof_10 hEZ
      exact this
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
      refine le_trans (ZeroFreeHalfPlane.Cone.distLeMul_5 (w.sys P h7) J.of_applyInProof (ϱ := ϱ) (fun μ _ => realInProof_140 μ) hE''.1 hInfinitePlaceIdentity) ?_
      have hs := Real.sqrt_le_sqrt (show H (fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)))) ≤
        Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T by linarith)
      have hValueNonneg_57 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast hLamBound_3
      have hs0 := Real.sqrt_nonneg (H fun ω => E'' ω - (E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
      have hValueNonneg_43 : (0 : ℝ) ≤ ϱ := ϱ.coe_nonneg
      unfold binEntropyBound
      nlinarith
    rw [w.A.resIdentity, resIdentity_4 P hZImpl]
    calc dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z) (w.A.reduceFiltration P (J.Y X) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z)
        ≤ dist (w.A.reduceFiltration P (J.Y (mvPolynomialPolynomial_2 X (infinitePlaceInProof ∘ Z))) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z) (w.coneImpl P sc.n a E'' ⊞₂ ϱ • entropyFiltration (w.A.res P) Z) +
          dist (w.coneImpl P sc.n a E'' ⊞₂ ϱ • entropyFiltration (w.A.res P) Z)
            (w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z) +
          dist (w.coneImpl P sc.n a (fun ω => E ω + ((infinitePlaceInProof (Z ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z)
            (w.A.reduceFiltration P (J.Y X) ⊞₂ ϱ • entropyFiltration (w.A.res P) Z) := dist_triangle4 _ _ _ _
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
  have hValueNonneg_57 : (ϱ : ℝ) ≤ 1 := by exact_mod_cast hLamBound_3
  have hMonoIdentity_13 := PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul w hFa ϱ) (mul_le_of_le_one_left (by positivity) hValueNonneg_57)
    (mul_le_of_le_one_left (by positivity) hValueNonneg_57) (mul_le_of_le_one_left he.le hValueNonneg_57)
  have hPolynomialDistinct_6 : (ϱ • entropyFiltration w.A.toGaussianGeometry Z).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hF0, mul_zero]
  have key := w.distLeAdd_2 sc (J.approx _ hX') (J.approx X hX) hPolynomialDistinct_6 hMonoIdentity_13
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) hDepGtIdentity
  linarith

private theorem binEntropyBound_3 {x T : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ x) (hx : x ≤ 4 / T ^ 4) :
    binEntropyBound x T ≤ 4 / (T * √T) := by
  have hT0Impl : 0 < T := by linarith
  have hcoordEach_2 : 0 < T ^ 4 := pow_pos hT0Impl 4
  have coefficientNormMvPolynomial : 0 < T ^ 3 := pow_pos hT0Impl 3
  have hx1 : x ≤ 1 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 4
    exact hx.trans (by rw [div_le_one hcoordEach_2]; norm_num at h; linarith)
  have hb := binEntropyLePow h0 hx1
  have ltTransPolynomialIdentityLt : x ^ ((3 : ℝ) / 4) ≤ 3 / T ^ 3 := by
    have h1 := Real.rpow_le_rpow h0 hx (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [Real.div_rpow (by norm_num) hcoordEach_2.le] at h1
    have h2 : (T ^ 4 : ℝ) ^ ((3 : ℝ) / 4) = T ^ 3 := by
      rw [← Real.rpow_natCast T 4, ← Real.rpow_mul hT0Impl.le]
      norm_num
    have h3 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 3 := by
      have h4 : ((4 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have h5 : 0 ≤ (4 : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hc
      push_neg at hc
      have h6Impl := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
      rw [h4] at h6Impl
      norm_num at h6Impl
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right h3 coefficientNormMvPolynomial.le)
  have hxTImpl : x * T ≤ 4 / T ^ 3 := by
    have hTne : T ≠ 0 := hT0Impl.ne'
    calc x * T ≤ 4 / T ^ 4 * T := mul_le_mul_of_nonneg_right hx hT0Impl.le
      _ = 4 / T ^ 3 := by field_simp
  have hs : (4 / (T * √T)) ^ 2 = 16 / T ^ 3 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hT0Impl.le]
    ring
  have hsum : Real.binEntropy x + x * T ≤ (4 / (T * √T)) ^ 2 := by
    rw [hs]
    have e1 : 3 * (3 / T ^ 3) = 9 / T ^ 3 := by ring
    have e2 : 9 / T ^ 3 + 4 / T ^ 3 ≤ 16 / T ^ 3 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) coefficientNormMvPolynomial.le
    nlinarith
  unfold binEntropyBound
  calc √(Real.binEntropy x + x * T) ≤ √((4 / (T * √T)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 / (T * √T) := Real.sqrt_sq (div_nonneg (by norm_num) (mul_nonneg hT0Impl.le (Real.sqrt_nonneg _)))

theorem distBound_188 (hT : TendstoNhdsCondition sc) {Q : ℕ} [NeZero Q] (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (J : w.AtTopMeasureCondition sc Q a) {θ : ℝ≥0} (hLe_117 : ∀ m μ, a m μ ≤ θ) {A : MixedSampleSpace → ZMod Q}
    (hA : IsUniformLocal A) {Δ : Type} [Fintype Δ] {β : MixedSampleSpace → Δ} (hβ : Loc β) (indepInProof_49 : Indep A β)
    (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q) :
    dist (J.Y (mvPolynomialPolynomial_2 A (κ ∘ β)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry β) (J.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry β) ≤
      oneInProof sc 1 := by
  have hT0Impl : 0 < sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hTBound_2 : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have he := sc.valuePos
  have hScEqLeTrans_2 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  obtain ⟨s, hs_defImpl⟩ : ∃ s : ℝ, s = sc.T ^ ((1 : ℝ) / 6) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs_defImpl]; exact Real.rpow_nonneg hT0Impl.le _
  have hSumUnivSixIdentity : s ^ 6 = sc.T := by
    rw [hs_defImpl, ← Real.rpow_mul_natCast hT0Impl.le]
    norm_num
  have hTransLeIdentity_2 : 100 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have h := pow_lt_pow_left₀ hlt hs0 (by norm_num : (6 : ℕ) ≠ 0)
    rw [hSumUnivSixIdentity] at h
    have : (100 : ℝ) ^ 6 = 10 ^ 12 := by norm_num
    linarith
  have hSqrtPosIdentity : 0 < s := by linarith
  have hNNRealEqBy : √sc.T = s ^ 3 := by
    rw [← hSumUnivSixIdentity, show s ^ 6 = (s ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hErrBound : oneInProof sc 1 = (s ^ 2)⁻¹ := by
    unfold oneInProof
    rw [pow_one, Real.rpow_neg hT0Impl.le]
    congr 1
    rw [hs_defImpl, ← Real.rpow_mul_natCast hT0Impl.le]
    norm_num
  have hExpEqBy_11 : sc.e ≤ (s ^ 9)⁻¹ := by
    have memComplSingletonIff : sc.T ^ (-20 : ℝ) = (s ^ 120)⁻¹ := by
      rw [Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hSumUnivSixIdentity, ← pow_mul]
    have h := hT.2.2
    rw [memComplSingletonIff] at h
    exact h.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num)))
  obtain ⟨τ₀, hEInProof_28⟩ : ∃ τ₀ : ℝ, τ₀ = 1 / sc.T ^ 4 := ⟨_, rfl⟩
  have hcoordEach_2 : 0 < sc.T ^ 4 := pow_pos hT0Impl 4
  have hValueNonneg_50 : 0 ≤ τ₀ := by rw [hEInProof_28]; positivity
  have hκ' : ∀ d, |(κ d : ℝ)| ≤ τ₀ * Q := fun d => by
    have h := hκ d
    rw [hEInProof_28, one_div, ← div_eq_inv_mul, le_div_iff₀ hcoordEach_2]
    linarith
  have isSymmInProof_32 : τ₀ ≤ 1 / 4 := by
    rw [hEInProof_28]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hTBound_2 4
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by norm_num at h; linarith)
  have hx : 2 * τ₀ + 2 * sc.τ ≤ 4 / sc.T ^ 4 := by
    have hτ := sc.hPowBound_2
    have he1 : sc.e ≤ 1 := le_trans sc.addLeLog (by rw [div_le_one hT0Impl]; linarith)
    have h1 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 4 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ he.le he1) hcoordEach_2.le
    have h2 : 2 * (1 / sc.T ^ 4) + 2 * (1 / sc.T ^ 4) = 4 / sc.T ^ 4 := by ring
    rw [hEInProof_28]
    linarith
  have hf := binEntropyBound_3 hTBound_2 (by linarith [sc.valuePos_2]) hx
  have distInProof_12 : 50 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T ≤ 130 * (s ^ 9)⁻¹ := by
    have h : 4 / (sc.T * √sc.T) = 4 * (s ^ 9)⁻¹ := by
      rw [hNNRealEqBy, ← hSumUnivSixIdentity, ← pow_add]
      ring
    rw [h] at hf
    linarith
  have hHImpl : H β ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    exact hH.trans h
  have hHG : H β ≤ sc.G := hHImpl.trans sc.maxBound
  have hA' : IsUniformLocal (mvPolynomialPolynomial_2 A (κ ∘ β)) := (Indep.mvPolynomialDvdAeval hA indepInProof_49 fun c => Equiv.addRight ((κ c : ℤ) : ZMod Q)).1
  have hinv : ∀ k : ℕ, (s ^ k)⁻¹ = s⁻¹ ^ k := fun k => (inv_pow s k).symm
  have hu0 : 0 < s⁻¹ := inv_pos.2 hSqrtPosIdentity
  have hu : s⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hTransLeIdentity_2
  rw [hErrBound]
  rcases le_or_gt θ 1 with hθ | hθ
  · have h := distLeAdd_62 J hA hβ indepInProof_49 hHG κ isSymmInProof_32 hκ' hθ (fun μ => hLe_117 0 μ)
    have h7 : 130 * s⁻¹ ^ 7 ≤ 1 := by
      have := pow_le_pow_left₀ hu0.le hu 7
      nlinarith
    have key : 130 * (s ^ 9)⁻¹ ≤ (s ^ 2)⁻¹ := by
      rw [hinv, hinv]
      have h2 := pow_pos hu0 2
      calc 130 * s⁻¹ ^ 9 = (130 * s⁻¹ ^ 7) * s⁻¹ ^ 2 := by ring
        _ ≤ 1 * s⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h7 h2.le
        _ = s⁻¹ ^ 2 := one_mul _
    linarith
  · have h1 := PairMemDomUpperData.AtTopMeasureCondition.distLeAdd_4 w J hA hβ indepInProof_49 hHG κ isSymmInProof_32 hκ'
    have hn : |radius (J.Y (mvPolynomialPolynomial_2 A (κ ∘ β))) ^ 2 - radius (J.Y A) ^ 2| ≤ 0 := by
      rw [show radius (J.Y (mvPolynomialPolynomial_2 A (κ ∘ β))) = radius (J.Y A) from ArtinLSeries.FamilyOperations.hXEqvEq J.toNeZeroSubmoduleZModDigitsData.toFamImpl _ _ hA' hA]
      simp
    have hr := ArtinLSeries.MatrixDimDimData.distLeSqrt_4 w.A.toGaussianGeometry hβ hA.1 indepInProof_49 (J.mean _ hA') (J.mean _ hA)
      (matrixCondition_4 w.A.prod (J.mean _ hA)) (J.fix _ hA) hHImpl (PairMemDomUpperData.AtTopMeasureCondition.filterLeB w J hA')
      (PairMemDomUpperData.AtTopMeasureCondition.filterLeB w J hA) h1 hn hθ.le
    rw [hNNRealEqBy] at hr
    have markedIdealWithBoundarySame_5 : 0 ≤ 50 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T := by
      have := Real.sqrt_nonneg (Real.binEntropy (2 * τ₀ + 2 * sc.τ) + (2 * τ₀ + 2 * sc.τ) * sc.T)
      unfold binEntropyBound
      linarith
    have h3 : 4 * (50 * sc.e + 20 * binEntropyBound (2 * τ₀ + 2 * sc.τ) sc.T) * s ^ 3 ≤ 520 * s⁻¹ ^ 6 := by
      have h := mul_le_mul_of_nonneg_right distInProof_12 (by positivity : (0 : ℝ) ≤ 4 * s ^ 3)
      have e1 : 130 * (s ^ 9)⁻¹ * (4 * s ^ 3) = 520 * s⁻¹ ^ 6 := by
        rw [hinv]
        field_simp
        ring
      nlinarith
    have h4 : 520 * s⁻¹ ^ 6 ≤ (s⁻¹ ^ 2) ^ 2 := by
      have h2 : 520 * s⁻¹ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ hu0.le hu 2
        nlinarith
      have h5 := pow_pos hu0 4
      calc 520 * s⁻¹ ^ 6 = (520 * s⁻¹ ^ 2) * s⁻¹ ^ 4 := by ring
        _ ≤ 1 * s⁻¹ ^ 4 := mul_le_mul_of_nonneg_right h2 h5.le
        _ = (s⁻¹ ^ 2) ^ 2 := by ring
    rw [hinv]
    have hsq : dist (J.Y (mvPolynomialPolynomial_2 A (κ ∘ β)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry β) (J.Y A ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry β) ^ 2 ≤
        (s⁻¹ ^ 2) ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (pow_pos hu0 2).le two_ne_zero).1 hsq

end ArtinLSeries.ResidueFamilyEstimates.ResNeZeroTheory

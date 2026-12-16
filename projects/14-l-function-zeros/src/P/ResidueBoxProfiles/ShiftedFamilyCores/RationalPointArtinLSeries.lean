module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.RationalPointApproximation.RationalPointSteps.SupportMonomialLeDist2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ExistsInfinitePrimesHinnerTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem lBound_5 (L : ℝ) : ∃ ω : TotalDegreeRegularCondition, L ≤ ω.Λ := by
  set Λ : ℝ := max L 1 with hΛ
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈Real.exp Λ⌉₊ + 7)
  have hValueNonneg_41 : 7 ≤ p := by omega
  have hpe : Real.exp Λ ≤ p := by
    have h1 : Real.exp Λ ≤ (⌈Real.exp Λ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈Real.exp Λ⌉₊ ≤ p)
    linarith
  have differentiableOnEqExp : Λ ≤ Real.log p := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) hpe
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨TotalDegreeRegularCondition.mk {P} (fun Q => if Q = P then 1 else 0) Λ hValueNonneg_23 ?_ ?_ ?_ ?_ ?_, le_max_left _ _⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact hValueNonneg_41
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    simp only [↓reduceIte]
    rw [le_div_iff₀ hValueNonneg_23, one_mul]
    exact differentiableOnEqExp

private theorem isRatLeMul_2 (ω : TotalDegreeRegularCondition) {S R₀ B₀ : ℝ} {N : ℕ} (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ ω.Λ)
    (hR₀ : 0 ≤ R₀) (hB₀ : 0 ≤ B₀) (hRS : R₀ ≤ S) (hBS : B₀ ≤ S) (realInProof_33 : (N : ℝ) * (R₀ + 1 / S) ≤ S)
    (hNsubH : (N : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤ S)
    {σ : Type} (u : σ → w.A.M.F) :
    ∀ l : List σ, l.length ≤ N → (∀ i ∈ l, IsRat w.d (u i) R₀ B₀) →
      ∃ z, IsRat w.d z (l.length * (R₀ + 1 / S))
          (l.length * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S)) ∧
        dist z ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (1 / S) := by
  have hS0 : 0 < S := by linarith
  have hValueNonneg : 0 ≤ 1 / S := by positivity
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have differentiableOnEqExp : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hPowEqRpowPosOfPos : 0 ≤ R₀ + 1 / S := by linarith
  have hH0 : 0 ≤ B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, by simpa using IsRat.aevalIff w.bGt, by simp⟩
  | cons a l ih =>
    intro hlen hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons] at hlen ⊢
    have hl' : ∀ i ∈ l, IsRat w.d (u i) R₀ B₀ := fun i hi => hl i (List.mem_cons_of_mem a hi)
    obtain ⟨z, hz, hd⟩ := ih (by omega) hl'
    have hMulEqUnfold_2 : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    have indepInProof_39 : (l.length : ℝ) * (R₀ + 1 / S) ≤ N * (R₀ + 1 / S) :=
      mul_le_mul_of_nonneg_right (by linarith) hPowEqRpowPosOfPos
    have logDiscr_22 : (l.length : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤
        N * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) :=
      mul_le_mul_of_nonneg_right (by linarith) hH0
    obtain ⟨z', hz', hd', -⟩ := isRatLeDist w.bGt ω hS le_rfl hδ1 hRS (indepInProof_39.trans realInProof_33) hBS
      (logDiscr_22.trans hNsubH) hΛ (hl a List.mem_cons_self) hz
    refine ⟨z', hz'.mono ?_ ?_, ?_⟩
    · push_cast; linarith
    · have key : 10 ^ 4 * (R₀ + l.length * (R₀ + 1 / S) + 1) * Real.log S ≤
          10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by
        apply mul_le_mul_of_nonneg_right _ differentiableOnEqExp; linarith
      push_cast; linarith
    · calc dist z' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist z' (u a ⊞₂ z) + dist (u a ⊞₂ z) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ 1 / S + (dist (u a) (u a) + dist z ((l.map u).foldr (· ⊞₂ ·) 0)) :=
          add_le_add hd' (distBound _ _ _ _)
        _ ≤ ((l.length + 1 : ℕ) : ℝ) * (1 / S) := by push_cast; simp only [dist_self]; linarith

private theorem distLeMul_75 {σ : Type} (u v : σ → w.A.M.F) {e : ℝ} :
    ∀ l : List σ, (∀ i ∈ l, dist (u i) (v i) ≤ e) →
      dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * e := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    calc _ ≤ dist (u a) (v a) + dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) :=
          distBound _ _ _ _
      _ ≤ ((l.length + 1 : ℕ) : ℝ) * e := by push_cast; linarith

private theorem spanEqToList {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    boxSum s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl

theorem rationalPointArtinLSeries {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    FamilyOperations.RationalPointInProof (ArtinLSeries.ShiftedCoefficientFamilies.famZMod ρ₀ J) (sc.T ^ (1 / 100 : ℝ) * sc.G) (sc.T ^ (1 / 100 : ℝ) * sc.G ^ 2) (2 / sc.T ^ 2) := by
  intro X hX
  obtain ⟨hPowEqBy, -, hEBound⟩ := hscImpl
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with hGdef
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hXIdentity_2
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have hk0Impl : 0 ≤ k := Real.rpow_nonneg hT0Impl.le _
  have ncardInProof_5 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hTBound_2 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hMulEqMulLeMul : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) hPowEqBy (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear hPowEqBy
  have hk1Impl : 1 ≤ k := le_trans (by norm_num) hMulEqMulLeMul
  have hkT : k ≤ sc.T := by rw [ncardInProof_5]; exact le_self_pow₀ hk1Impl (by norm_num)
  have hIndepGt : sc.T ≤ G := sc.maxBound
  have hKMembership_2 : k ≤ G := hkT.trans hIndepGt
  have hG1Impl : 1 ≤ G := hk1Impl.trans hKMembership_2
  have hG0Impl : 0 < G := by linarith
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := fun α => ZeroFreeHalfPlane.volumeIco (X := fun α o => X o α) hX α
  choose y hy distInProof_13 using fun α => (J α).approx _ (hHyx_2 α)
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) with hc
  have hTotalDegreeLePow : ∀ α, (c α : ℝ) ≤ k := fun α => by
    have : (((r - (α.2 : ℕ) : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le _ _
    simp only [hc, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hu : ∀ α, IsRat w.d (c α • y α) (k * G) (k * G) := fun α =>
    (IsRat.isRatInProof (hy α) (c α)).mono (mul_le_mul_of_nonneg_right (hTotalDegreeLePow α) hG0Impl.le)
      (mul_le_mul_of_nonneg_right (hTotalDegreeLePow α) hG0Impl.le)
  have huv : ∀ α, dist (c α • y α) (c α • (J α).Y (fun o => X o α)) ≤ k * sc.e := fun α => by
    rw [ArithmeticProofFramework.RadialMetricAction.dist_smul_eq_mul]
    exact mul_le_mul (hTotalDegreeLePow α) (distInProof_13 α) dist_nonneg hk0Impl
  set S : ℝ := k ^ 10 * G ^ 2 with hS
  have hPowEqLeSelfPow_5 : (10 : ℝ) ^ 50 ≤ k ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) hMulEqMulLeMul 10
    rw [← pow_mul] at this; exact this
  have hG2Impl : G ≤ G ^ 2 := le_self_pow₀ hG1Impl two_ne_zero
  have hS1 : k ^ 10 ≤ S := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ hG1Impl : (1 : ℝ) ≤ G ^ 2) (pow_nonneg hk0Impl 10)
    rw [hS]; linarith
  have hSBound_3 : 100 ≤ S := le_trans (by norm_num) (hPowEqLeSelfPow_5.trans hS1)
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have hValueNonneg : 0 ≤ 1 / S := by positivity
  have he0 := sc.valuePos
  have hMulLeOne_5 : sc.e * sc.T ≤ 1 := (le_div_iff₀ hT0Impl).1 sc.addLeLog
  have hk2Impl : k ^ 2 ≤ k ^ 10 := pow_le_pow_right₀ hk1Impl (by norm_num)
  have hOrderBound : (10 : ℝ) ^ 40 ≤ k ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hMulEqMulLeMul 8
    rw [← pow_mul] at this; exact this
  have hKBound_2 : 2 * k ^ 2 ≤ k ^ 10 := by
    have e1 : k ^ 10 = k ^ 8 * k ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right hOrderBound (pow_nonneg hk0Impl 2)
    rw [e1]; linarith [pow_nonneg hk0Impl 2]
  have hPowEqPowLtOne_3 : 5 * 10 ^ 5 * k ^ 3 ≤ k ^ 10 := by
    have dualCondition_5 : (10 : ℝ) ^ 35 ≤ k ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num) hMulEqMulLeMul 7
      rw [← pow_mul] at this; exact this
    have e1 : k ^ 10 = k ^ 7 * k ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right dualCondition_5 (pow_nonneg hk0Impl 3)
    rw [e1]; linarith [pow_nonneg hk0Impl 3]
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have hPowEqPowLePowRight_90 : k ^ 5 ≤ sc.T := by rw [ncardInProof_5]; exact pow_le_pow_right₀ hk1Impl (by norm_num)
    have castHomIdentity : k ^ 5 * sc.e ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_90 he0.le
      rw [mul_comm sc.T] at this; linarith
    have logSc : G * k ^ 5 ≤ G / sc.e := by
      rw [le_div_iff₀ he0]
      calc G * k ^ 5 * sc.e = G * (k ^ 5 * sc.e) := by ring
        _ ≤ G * 1 := mul_le_mul_of_nonneg_left castHomIdentity hG0Impl.le
        _ = G := mul_one G
    calc S ^ 10 = (G * k ^ 5) ^ 20 := by rw [hS]; ring
      _ ≤ (G / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) logSc 20
      _ ≤ sc.ω.Λ := sc.hPowBound
  have hMulIdentity_190 : 0 ≤ k * G := by positivity
  have hRS : k * G ≤ S := by
    rw [hS]; exact mul_le_mul (le_self_pow₀ hk1Impl (by norm_num)) hG2Impl hG0Impl.le (pow_nonneg hk0Impl 10)
  have hinner : (N : ℝ) * (k * G + 1 / S) ≤ 2 * k ^ 2 * G := by
    have h1 : k * G + 1 / S ≤ 2 * (k * G) := by
      have := one_le_mul_of_one_le_of_one_le hk1Impl hG1Impl
      linarith
    calc (N : ℝ) * (k * G + 1 / S) ≤ k * (2 * (k * G)) := mul_le_mul hnm h1 (by positivity) hk0Impl
      _ = 2 * k ^ 2 * G := by ring
  have hFinitePlaceIdentity_4 : (N : ℝ) * (k * G + 1 / S) ≤ k ^ 10 * G :=
    hinner.trans (mul_le_mul_of_nonneg_right hKBound_2 hG0Impl.le)
  have realInProof_33 : (N : ℝ) * (k * G + 1 / S) ≤ S :=
    hFinitePlaceIdentity_4.trans (by rw [hS]; exact mul_le_mul_of_nonneg_left hG2Impl (pow_nonneg hk0Impl 10))
  have hLogBound_40 : Real.log S ≤ 12 * G := by
    have hSLeSubmoduleCompletion : S ≤ G ^ 12 := by
      have := pow_le_pow_left₀ hk0Impl hKMembership_2 10
      calc S = k ^ 10 * G ^ 2 := hS
        _ ≤ G ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 12 := by ring
    calc Real.log S ≤ Real.log (G ^ 12) := Real.log_le_log hS0 hSLeSubmoduleCompletion
      _ = 12 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * G := by linarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have dirInProof_12 : (N : ℝ) * (k * G + 1 / S) + k * G + 1 ≤ 4 * k ^ 2 * G := by
    have h1 : k * G ≤ k ^ 2 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ hk1Impl two_ne_zero) hG0Impl.le
    have h2 : 1 ≤ k ^ 2 * G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk1Impl) hG1Impl
    linarith
  have boundedDegree_138 : k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
      5 * 10 ^ 5 * k ^ 2 * G ^ 2 := by
    have h1 : 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
        10 ^ 4 * (4 * k ^ 2 * G) * (12 * G) :=
      mul_le_mul (by linarith) hLogBound_40 hLogNonneg (by positivity)
    have h2 : k * G ≤ k ^ 2 * G ^ 2 :=
      mul_le_mul (le_self_pow₀ hk1Impl two_ne_zero) hG2Impl hG0Impl.le (pow_nonneg hk0Impl 2)
    have e1 : (10 : ℝ) ^ 4 * (4 * k ^ 2 * G) * (12 * G) = 480000 * (k ^ 2 * G ^ 2) := by ring
    have e2 : (5 : ℝ) * 10 ^ 5 * k ^ 2 * G ^ 2 = 500000 * (k ^ 2 * G ^ 2) := by ring
    rw [e2]; linarith
  have hNsubH : (N : ℝ) * (k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S) ≤
      k ^ 10 * G ^ 2 := by
    calc _ ≤ k * (5 * 10 ^ 5 * k ^ 2 * G ^ 2) := mul_le_mul hnm boundedDegree_138 (by positivity) hk0Impl
      _ = 5 * 10 ^ 5 * k ^ 3 * G ^ 2 := by ring
      _ ≤ k ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right hPowEqPowLtOne_3 (by positivity)
  have hlen : (Finset.univ : Finset (Φ × Fin (r + 1))).toList.length = N := by
    rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨z, hz, distMvPolynomial⟩ := isRatLeMul_2 sc.ω hSBound_3 hΛ hMulIdentity_190 hMulIdentity_190 hRS hRS realInProof_33 hNsubH (fun α => c α • y α)
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList hlen.le (fun i _ => hu i)
  have hRangeNotMem := distLeMul_75 (fun α => c α • y α) (fun α => c α • (J α).Y (fun o => X o α))
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList (fun i _ => huv i)
  rw [hlen] at hz distMvPolynomial hRangeNotMem
  have hY : (ArtinLSeries.ShiftedCoefficientFamilies.famZMod ρ₀ J).Y X =
      ((Finset.univ : Finset (Φ × Fin (r + 1))).toList.map
        (fun α => c α • (J α).Y (fun o => X o α))).foldr (· ⊞₂ ·) 0 := rfl
  refine ⟨z, hz.mono ?_ ?_, ?_⟩
  · rw [hTBound_2]; exact hFinitePlaceIdentity_4
  · rw [hTBound_2]; exact hNsubH
  · rw [hY]
    refine (dist_triangle _ _ _).trans ((add_le_add distMvPolynomial hRangeNotMem).trans ?_)
    have hPowEqBy_285 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h := hEBound
      rw [Real.rpow_neg hT0Impl.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have hPowEqLeTrans_4 : 0 < sc.T ^ 20 := by positivity
      calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h hPowEqLeTrans_4.le
        _ = 1 := inv_mul_cancel₀ hPowEqLeTrans_4.ne'
    have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
    have hA : (N : ℝ) * (1 / S) * sc.T ^ 2 ≤ 1 := by
      have hPowEqPowLePowLeft_34 : sc.T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
      have cardInProof_125 : (N : ℝ) * sc.T ^ 2 ≤ k * G ^ 2 := mul_le_mul hnm hPowEqPowLePowLeft_34 (by positivity) hk0Impl
      have hkS : k * G ^ 2 ≤ S := by
        rw [hS]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hk1Impl (by norm_num)) (by positivity)
      calc (N : ℝ) * (1 / S) * sc.T ^ 2 = (N * sc.T ^ 2) / S := by ring
        _ ≤ S / S := div_le_div_of_nonneg_right (cardInProof_125.trans hkS) hS0.le
        _ = 1 := div_self hS0.ne'
    have hB : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ 1 := by
      have hPowEqPowLePowRight_80 : k ^ 2 ≤ sc.T := by rw [ncardInProof_5]; exact pow_le_pow_right₀ hk1Impl (by norm_num)
      have h1 : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ k ^ 2 * sc.e * sc.T ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ k * sc.e))
          (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        calc _ ≤ k * (k * sc.e) * sc.T ^ 2 := this
          _ = _ := by ring
      have h2 : k ^ 2 * sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by
        have := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_80 (by positivity : (0 : ℝ) ≤ sc.e * sc.T ^ 2)
        calc k ^ 2 * sc.e * sc.T ^ 2 = k ^ 2 * (sc.e * sc.T ^ 2) := by ring
          _ ≤ sc.T * (sc.e * sc.T ^ 2) := this
          _ = _ := by ring
      have h3 : sc.e * sc.T ^ 3 ≤ sc.e * sc.T ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) he0.le
      linarith
    rw [le_div_iff₀ (by positivity), add_mul]
    linarith

end ArtinLSeries.ExistsInfinitePrimesHinnerTheory


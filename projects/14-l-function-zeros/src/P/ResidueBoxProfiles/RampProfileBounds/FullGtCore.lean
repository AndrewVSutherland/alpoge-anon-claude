module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueConePoints.ProfileLinks.InsertUnionFoldr
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}


private theorem aevalIdentityEqZ_6 {R : Type*} [CommRing R] {r : ℕ} (Z : Fin (r + 1) → R) : aevalIdentity_6 (0 : R) Z = Z := by
  have h : matrixInProof_53 r (0 : R) = 1 := by
    ext i l
    simp only [matrixInProof_53, Matrix.one_apply]
    by_cases hilImpl : i = l
    · subst hilImpl; simp
    · simp only [hilImpl, ite_false]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hilImpl) with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]
  simp only [aevalIdentity_6, h, Matrix.one_mulVec]

private theorem coreEqSpan_2 (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, MeasurableCondition n (a' α)) {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal E) :
    (w.core P).evalEqZero_2 (coreInProof_5 P n (fun φ l => a' (φ, l)) E (some 0)) =
      boxSum Finset.univ fun α => w.coneImpl P n (a' α) (fun o => E o α) := by
  simp only [PairMemDomUpperData.coneImpl, h7, coreInProof_5, coneRev, coneAevalIdentity, Int.cast_zero, aevalIdentityEqZ_6, ZeroFreeHalfPlane.Cone.lNeCard, dite_true]
  rw [← Core.spanIdentity_10]
  congr 1
  have hHyx := evalAddMonoidHomZMod (E := fun α o => E o α) hE
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (cardZModGt (E := fun α o => E o α) hE)
    (x := fun α => spanRange (w.sys P h7) n (a' α) (fun o => E o α))
    fun α => ⟨(ZeroFreeHalfPlane.Cone.spanRange_4 (w.sys P h7) (ha α)).isCentered _ (hHyx α),
      (ZeroFreeHalfPlane.Cone.spanRange_4 (w.sys P h7) (ha α)).eqv.aevalEqU (hHyx α)⟩
  rw [← Finset.univ_product_univ, ZeroFreeHalfPlane.Cone.FoldrConsFoldrTheory.spanIdentity_37 hK _ _ hmem]

private theorem mulLePow_95 {G k T c' N' S L H : ℝ} (hG : 100 ≤ G) (hKMembership_2 : k ≤ G) (hT0Impl : 0 ≤ T)
    (hIndepGt : T ≤ G) (hc' : c' ≤ k) (hN1 : 1 ≤ N') (hN' : N' ≤ 2 * k) (hS : S = N' * (G + 2))
    (hL : L ≤ 2 * S * T ^ 2) (hL0Impl : 0 ≤ L) (hH : H = N' * G + 2000 * N' * S * L) :
    c' * (2 * S) ≤ G ^ 4 ∧ c' * H ≤ G ^ 30 ∧ 8 * S * N' ^ 3 * H * T ^ 3 ≤ G ^ 20 := by
  have hG0Impl : 0 ≤ G := by linarith
  have inlInr : 0 ≤ N' := by linarith
  have hMulBound_25 : N' ≤ 2 * G := by linarith
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have mvPolynomialInProof_11 : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc N' * (G + 2) ≤ (2 * G) * (2 * G) := mul_le_mul hMulBound_25 (by linarith) (by linarith) (by linarith)
      _ = 4 * G ^ 2 := by ring
  have hT2Impl : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl hIndepGt 2
  have frameInProof_29 : L ≤ 8 * G ^ 4 := by
    calc L ≤ 2 * S * T ^ 2 := hL
      _ ≤ 2 * (4 * G ^ 2) * G ^ 2 := by gcongr
      _ = 8 * G ^ 4 := by ring
  have hG2Impl : G ≤ G ^ 2 := by nlinarith
  have inlInProof_58 : ∀ m : ℕ, 1 ≤ G ^ m := fun m => one_le_pow₀ (by linarith)
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have hPowEqBy_638 : H ≤ 128002 * G ^ 7 := by
    rw [hH]
    have h1 : N' * G ≤ 2 * G * G := mul_le_mul_of_nonneg_right hMulBound_25 hG0Impl
    have h2 : 2000 * N' * S * L ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 4) := by gcongr
    have h3 : G * G ≤ G ^ 7 := by
      have : G ^ 7 = G * G * G ^ 5 := by ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) (inlInProof_58 5)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc c' * (2 * S) ≤ G * (2 * (4 * G ^ 2)) := mul_le_mul (hc'.trans hKMembership_2) (by linarith) (by positivity) hG0Impl
      _ = 8 * G ^ 3 := by ring
      _ ≤ G * G ^ 3 := by gcongr; linarith
      _ = G ^ 4 := by ring
  · calc c' * H ≤ G * (128002 * G ^ 7) := mul_le_mul (hc'.trans hKMembership_2) hPowEqBy_638 hH0 hG0Impl
      _ = 128002 * G ^ 8 := by ring
      _ ≤ G ^ 22 * G ^ 8 := by
          gcongr
          calc (128002 : ℝ) ≤ 100 ^ 22 := by norm_num
            _ ≤ G ^ 22 := pow_le_pow_left₀ (by norm_num) hG 22
      _ = G ^ 30 := by ring
  · have hPowBound_4 : N' ^ 3 ≤ (2 * G) ^ 3 := pow_le_pow_left₀ inlInr hMulBound_25 3
    have coefficientNormMvPolynomial : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hT0Impl hIndepGt 3
    calc 8 * S * N' ^ 3 * H * T ^ 3 ≤ 8 * (4 * G ^ 2) * (2 * G) ^ 3 * (128002 * G ^ 7) * G ^ 3 := by gcongr
      _ = 32768512 * G ^ 15 := by ring
      _ ≤ G ^ 5 * G ^ 15 := by
          gcongr
          calc (32768512 : ℝ) ≤ 100 ^ 5 := by norm_num
            _ ≤ G ^ 5 := pow_le_pow_left₀ (by norm_num) hG 5
      _ = G ^ 20 := by ring

theorem fullGtCore {sc : UltrafilterTendstoAtTopRepData} (hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc) (q₀ : ℕ) [NeZero q₀] (c' : ℝ≥0)
    (hc' : (c' : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {a' : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst' : ∀ α, MeasurableCondition sc.n (a' α)) (ha' : ∀ α m μ, a' α m μ ≤ 1) (J' : ∀ α, w.AtTopMeasureCondition sc q₀ (a' α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq₀ : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀) (hlq : ∀ _ : Φ × Fin (r + 1), Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    FullImpl.ArithmeticSearchHeightsCondition sc (sc.τ / sc.T) (FamImpl.smul c' (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (fun P E => c' • coreInProof_5 P sc.n (fun φ l => a' (φ, l)) E (some 0)) (ResidueFamilyEstimates.oneInProof sc 6) ∧
    FamilyOperations.RationalPointInProof (FamImpl.smul c' (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  obtain ⟨hPowEqBy, -, hEBound⟩ := hscImpl
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.tEqLeSelfPowLe
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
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
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hKMembership_2 : k ≤ sc.G := hkT.trans hIndepGt
  have hScEqLeTrans : (100 : ℝ) ≤ sc.G := sc.tEqLeSelfPowLe.trans hIndepGt
  have hG0Impl : 0 < sc.G := by linarith
  have hG1Impl : 1 ≤ sc.G := by linarith
  have hPowIdentity_189 : 50 * k ^ 11 ≤ sc.T := by
    rw [ncardInProof_5]
    have h1 : (50 : ℝ) ≤ k ^ 989 := (by linarith : (50 : ℝ) ≤ k).trans (le_self_pow₀ hk1Impl (by norm_num))
    calc 50 * k ^ 11 ≤ k ^ 989 * k ^ 11 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 1000 := by ring
  set u : ℝ := 1 / sc.T with hu
  have hu0 : 0 < u := by positivity
  have hTuImpl : sc.T * u = 1 := by rw [hu]; field_simp
  have he0 := sc.valuePos
  have heuImpl : sc.e ≤ u ^ 2 := by
    rw [Real.rpow_neg hT0Impl.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hEBound
    rw [hu, div_pow, one_pow, one_div]
    exact hEBound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num)))
  have hku : 50 * k ^ 11 * u ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hPowIdentity_189 hu0.le
    linarith
  have hPowEqLeSelfPow_54 : k ≤ k ^ 11 := le_self_pow₀ hk1Impl (by norm_num)
  have hMulIdentity_216 : 50 * k * u ≤ 1 := by nlinarith
  have hk2Impl : k ^ 2 ≤ k ^ 11 := pow_le_pow_right₀ hk1Impl (by norm_num)
  have hPowIdentity_878 : 50 * k ^ 2 * u ≤ 1 := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have hErrBound : (k ^ 10)⁻¹ ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [← hTBound_2, ← Real.rpow_neg hT0Impl.le]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowEqBy_412 : 2 * k * u ≤ (k ^ 10)⁻¹ := by
    have hPowEqLeSelfPow_5 : 0 < k ^ 10 := by positivity
    rw [le_inv_comm₀ (by positivity) hPowEqLeSelfPow_5]
    · rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
      nlinarith
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hXIdentity_2
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * k := by push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ((N + 1 : ℕ) : ℝ) * (sc.G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2) := ⟨_, rfl⟩
  have hL0Impl : 0 ≤ Real.log (2 * S / u ^ 2) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    have : u ^ 2 ≤ 1 := pow_le_one₀ hu0.le hu1
    have : 1 ≤ S := by rw [hS]; nlinarith
    linarith
  have hL : Real.log (2 * S / u ^ 2) ≤ 2 * S * sc.T ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * S / u ^ 2)
    have h2 : 2 * S / u ^ 2 = 2 * S * sc.T ^ 2 := by rw [hu]; field_simp
    linarith
  obtain ⟨realInProof_33, hNsubH, realInProof_92⟩ := mulLePow_95 hScEqLeTrans hKMembership_2 hT0Impl.le hIndepGt hc' hN1 hN2 hS hL hL0Impl hH
  have hΛ : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * (((N + 1 : ℕ) : ℝ) * sc.G +
      2000 * ((N + 1 : ℕ) : ℝ) * S * Real.log (2 * S / u ^ 2)) / u ^ 3 ≤ sc.ω.Λ := by
    rw [← hH]
    refine le_trans ?_ sc.hPowBound
    have h3 : 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H / u ^ 3 = 8 * S * ((N + 1 : ℕ) : ℝ) ^ 3 * H * sc.T ^ 3 := by
      rw [hu]; field_simp
    rw [h3]
    refine realInProof_92.trans (pow_le_pow_left₀ hG0Impl.le ?_ 20)
    rw [le_div_iff₀ he0]
    have : sc.e ≤ 1 := heuImpl.trans (pow_le_one₀ hu0.le hu1)
    exact (mul_le_mul_of_nonneg_left this hG0Impl.le).trans (le_of_eq (mul_one _))
  have key : ∀ X : MixedSampleSpace → Φ × Fin (r + 1) → ZMod q₀, IsUniformLocal X →
      w.IsHomogeneousSubalgebraCondition (boxSum Finset.univ fun α => (J' α).Y fun o => X o α) (2 * S) H (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ∧
      sc.ω.EvalGtNcardCondition u fun P => dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J' α).Y fun o => X o α))
        (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J' α).Y fun o => X o α)) ≤ 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u := by
    intro X hX
    have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := fun α => evalAddMonoidHomZMod (E := fun α o => X o α) hX α
    have hx : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), w.IsHomogeneousSubalgebraCondition ((J' α).Y fun o => X o α) sc.G sc.G (u ^ 2) :=
      fun α _ => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (w := w) ((J' α).approx _ (hHyx_2 α)) le_rfl le_rfl heuImpl
    obtain ⟨hLamMembership, hOrderOfEqP⟩ := w.spanGtDist Finset.univ (N := N + 1) (by rw [Finset.card_univ]; omega) (by omega)
      (fun α => (J' α).Y fun o => X o α) (fun _ => 1) sc.ω (fun α _ => (J' α).mean _ (hHyx_2 α)) hx
      (fun _ _ => le_rfl) hG1Impl hG0Impl.le (by positivity) (pow_le_one₀ hu0.le hu1) hu0 hS hΛ
    simp only [one_smul] at hLamMembership hOrderOfEqP
    rw [← hH] at hLamMembership
    exact ⟨hLamMembership, hOrderOfEqP⟩
  refine ⟨?_, ?_⟩
  · intro X hX
    have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := fun α => evalAddMonoidHomZMod (E := fun α o => X o α) hX α
    obtain ⟨-, hOrderOfEqP⟩ := key X hX
    have hCardEqStep := TotalDegreeRegularCondition.inductionOnEmptyMem sc.ω (Finset.univ : Finset (Φ × Fin (r + 1))) (fun _ => sc.e)
      (fun α P => ∀ E : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), ZModCondition_2 sc.τ E (lieLeNorm fun o => X o α) →
        dist (w.A.reduceFiltration P ((J' α).Y fun o => X o α)) (w.coneImpl P sc.n (a' α) E) ≤ sc.e)
      fun α _ => (J' α).names _ (hHyx_2 α)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hCardEqStep
    have integerInProof_15 : (N : ℝ) ≤ k := hnm
    have hSmoothHypersurfacesEqIdx : (N : ℝ) * sc.e + u ≤ ResidueFamilyEstimates.oneInProof sc 6 := by
      refine le_trans ?_ (hPowEqBy_412.trans hErrBound)
      have h1 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul integerInProof_15 heuImpl he0.le hk0Impl
      have h2 : u ^ 2 ≤ u := pow_le_of_le_one hu0.le hu1 (by norm_num)
      have h3 : k * u ^ 2 ≤ k * u := mul_le_mul_of_nonneg_left h2 hk0Impl
      have h4 : u ≤ k * u := le_mul_of_one_le_left hu0.le hk1Impl
      linarith
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sc.ω hCardEqStep hOrderOfEqP) hSmoothHypersurfacesEqIdx ?_
    rintro P hP ⟨hn, hm⟩ E hE hEX
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP
    have hHyx := evalAddMonoidHomZMod (E := fun α o => E o α) hE
    change dist (w.A.reduceFiltration P (c' • boxSum Finset.univ fun α => (J' α).Y fun o => X o α))
      ((w.core P).evalEqZero_2 (c' • coreInProof_5 P sc.n (fun φ l => a' (φ, l)) E (some 0))) ≤ ResidueFamilyEstimates.oneInProof sc 6
    rw [ArithmeticGaussianGeometry.resIdentity, Core.isometryDistEqEq, coreEqSpan_2 P h7 sc.n hst' hE, RadialMetricAction.distIdentity]
    have hd : dist (w.A.reduceFiltration P (boxSum Finset.univ fun α => (J' α).Y fun o => X o α))
        (boxSum Finset.univ fun α => w.coneImpl P sc.n (a' α) (fun o => E o α)) ≤
        (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e := by
      refine (dist_triangle _ (boxSum Finset.univ fun α => w.A.reduceFiltration P ((J' α).Y fun o => X o α)) _).trans
        (add_le_add hm ((distBound_7 _ _ _).trans ?_))
      calc ∑ α ∈ Finset.univ, dist (w.A.reduceFiltration P ((J' α).Y fun o => X o α)) (w.coneImpl P sc.n (a' α) (fun o => E o α))
          ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.e := by
            gcongr with α hα
            exact hn α (Finset.mem_univ α) _ ⟨hHyx α, (hEX α).trans (div_le_self sc.valuePos_2.le coefficientNormInProof)⟩
        _ = N * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX2 : (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 + u) + N * sc.e ≤ 2 * u := by
      have h1 : 20 * ((N + 1 : ℕ) : ℝ) * u ^ 2 ≤ 20 * (2 * k) * u ^ 2 := by gcongr
      have h2 : (N : ℝ) * sc.e ≤ k * u ^ 2 := mul_le_mul integerInProof_15 heuImpl he0.le hk0Impl
      have h5 : 50 * (k * u ^ 2) ≤ u := by
        calc 50 * (k * u ^ 2) = (50 * k * u) * u := by ring
          _ ≤ 1 * u := mul_le_mul_of_nonneg_right hMulIdentity_216 hu0.le
          _ = u := one_mul u
      have h6Impl : 20 * (2 * k) * u ^ 2 = 40 * (k * u ^ 2) := by ring
      linarith
    calc (c' : ℝ) * dist _ _ ≤ k * (2 * u) :=
          mul_le_mul hc' (hd.trans hX2) dist_nonneg hk0Impl
      _ = 2 * k * u := by ring
      _ ≤ ResidueFamilyEstimates.oneInProof sc 6 := hPowEqBy_412.trans hErrBound
  · intro X hX
    obtain ⟨hLamMembership, -⟩ := key X hX
    have h := PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul w hLamMembership c'
    change w.IsHomogeneousSubalgebraCondition (c' • boxSum Finset.univ fun α => (J' α).Y fun o => X o α) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T)
    refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono (w := w) h realInProof_33 hNsubH ?_
    rw [← hu]
    calc (c' : ℝ) * (20 * ((N + 1 : ℕ) : ℝ) * u ^ 2) ≤ k * (20 * (2 * k) * u ^ 2) := by gcongr
      _ = 40 * k ^ 2 * u * u := by ring
      _ ≤ 1 * u := by
          apply mul_le_mul_of_nonneg_right _ hu0.le
          linarith
      _ = u := one_mul u

end ArtinLSeries.ShiftedCoefficientFamilies.MeasureTheoryBigOperatorsTheory_2

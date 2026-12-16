module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition
public import P.DiophantineApplications.RationalDistanceHeights.IsFractionRingDivSurjective

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Polynomial AbcStatement Arithmetic.V.EffectiveForm HeightOneSpectrumIsDedekindDomainTheory

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem univLeNatDegree [DecidableEq F] {n : ℕ} {P : F[X]} (hP : P ≠ 0)
    {v : Fin n → F} (hvImpl : Function.Injective v) :
    (Finset.univ.filter fun i ↦ P.eval (v i) = 0).card ≤ P.natDegree := by
  rw [← Finset.card_image_of_injective _ hvImpl]
  refine card_le_degree_of_subset_roots fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
  exact (mem_roots hP).2 (Finset.mem_filter.1 hi).2

omit [NumberField F] in
private theorem evalNeZero_52 {P : F[X]} (hP : P ≠ 0)
    (hdegImpl : P.natDegree ≤ 10) {v : Fin 20 → F} (hvImpl : Function.Injective v) :
    ∃ e : Fin 3 ↪ Fin 20, ∀ k, P.eval (v (e k)) ≠ 0 := by
  classical
  have hzeroImpl := univLeNatDegree hP hvImpl
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 20))) fun i ↦ P.eval (v i) = 0
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hNeInProof_9 : 3 ≤ (Finset.univ.filter fun i ↦ ¬P.eval (v i) = 0).card := by omega
  obtain ⟨t, htsImpl, hcard⟩ := Finset.exists_subset_card_eq hNeInProof_9
  refine ⟨(t.orderEmbOfFin hcard).toEmbedding, fun k ↦ ?_⟩
  exact (Finset.mem_filter.1 (htsImpl (t.orderEmbOfFin_mem hcard k))).2

private theorem abcStatementLeAdd (oneLeExpExp : NumberFieldAevalCondition) {P : F[X]} (hP : P ≠ 0)
    (hdegImpl : P.natDegree ≤ 10) {b : ℕ} (hb : OpensCondition b P) {w : F} (hw : P.eval w = 0) :
    ht w ≤ (2 * (10 + 1) * b + 1 : ℕ) := by
  have h := oneLeExpExp F F P 10 b w hP hdegImpl hb.2 (by rw [coe_aeval_eq_eval]; exact hw)
  exact_mod_cast h

omit [NumberField F] in
private theorem evalEqCoeff_23 {A B : F[X]} (hA : A.natDegree ≤ 1)
    (hB : B.natDegree ≤ 1) (z w : F) :
    evalInProof_4 A B z w = corollariesInProof_104 (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) z w := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA, eq_X_add_C_of_natDegree_le_one hB]
  simp only [evalInProof_4, corollariesInProof_104, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem addLePow_107 {G : ℕ → ℕ} (h : ValuationCondition G) (g : ℕ) :
    G^[2] g ≤ G^[5] g ∧ G^[4] g ≤ G^[5] g ∧ 2 * (10 + 1) * G^[3] g + 1 ≤ G^[5] g := by
  have h₃ : 1000 ≤ G^[3] g := h.up (h.powBoundInProof_7 g) (by norm_num)
  have h₄ : 2 * (10 + 1) * G^[3] g ≤ G^[4] g := h.mulLeMax (by omega) le_rfl
  have h₁ : 1 ≤ G^[4] g := h.up (show 1 ≤ G^[3] g by omega) (by norm_num)
  exact ⟨h.powLeSize (by norm_num) le_rfl, h.powLeSize (by norm_num) le_rfl, h.add_memInProof h₄ h₁⟩

theorem liftCondition_174 : LiftCondition_182 := by
  classical
  intro G G' hG oneLeExpExp hint hPolynomialMembership hquot hdivImpl hValuedStrictBound g F _ _ τ T p hF hT hp hpT hpg
  have hDerivativeIdentity_2 : g ≤ G g := (hG.1.valuationStrictBound_2 g).le
  have liftInProof_38 : G g ≤ G (G g) := (hG.1.valuationStrictBound_2 _).le
  obtain ⟨hN₂, hOneBound_54, hLogBound⟩ := addLePow_107 hG.1 g
  have hCoreEqBy : ∀ i, ht (τ (p i)) ≤ g := fun i ↦ by rw [isFractionRingDivSurjective F τ]; exact hpg i
  have hInjectiveIdentity_6 : Function.Injective fun i ↦ τ (p i) := τ.injective.comp hp
  obtain ⟨A, B, hAB, gam_3, hBd, hAb, hBBound_6, hL⟩ := hint g F p (fun i ↦ τ (p i)) hpg hCoreEqBy
  have hA : A ≠ 0 := by
    rintro rfl
    have hB := hAB.resolve_left (not_not.2 rfl)
    have h := univLeNatDegree hB hInjectiveIdentity_6
    rw [Finset.filter_true_of_mem fun i _ ↦ by simpa [evalInProof_4] using hL i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨A', B', hAD, hBD, hunit⟩ := extract_gcd A B
  have hMaxBound_2 : (gcd A B).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize fun h ↦ hA ((gcd_eq_zero_iff A B).1 h).1
  have hcop : IsCoprime A' B' := (gcd_isUnit_iff_isRelPrime.1 hunit).isCoprime
  generalize gcd A B = D at hAD hBD hMaxBound_2
  subst hAD hBD
  obtain ⟨hD0, hMatrixNeHA_2⟩ := mul_ne_zero_iff.1 hA
  have hNatDegreeEqNatDegreeMul : D.natDegree + A'.natDegree ≤ 10 := by rw [← natDegree_mul hD0 hMatrixNeHA_2]; exact gam_3
  have hDb : OpensCondition (G^[2] g) D := hdivImpl (G g) F _ D hA hAb hMaxBound_2 (dvd_mul_right D A')
  have hOpensConditionEqMono : OpensCondition (G^[3] g) A' := hValuedStrictBound (G^[2] g) F D A' hD0 hDb (hAb.mono liftInProof_38)
  have hOpensConditionEqMono_3 : OpensCondition (G^[3] g) B' := hValuedStrictBound (G^[2] g) F D B' hD0 hDb (hBBound_6.mono liftInProof_38)
  have hfac : ∀ z w, evalInProof_4 (D * A') (D * B') z w = D.eval w * evalInProof_4 A' B' z w := by
    intro z w
    simp only [evalInProof_4, eval_mul]
    ring
  have hcast : ((G^[5] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hG.le le_rfl (by norm_num)
  have hoff : ∀ z ∈ T, evalInProof_4 (D * A') (D * B') z (τ z) ≠ 0 → ht z ≤ G^[5] g := by
    intro z hz hLz
    refine (hPolynomialMembership (G g) F τ T p _ _ (hF.mono hDerivativeIdentity_2) hT hp hpT
      (fun i ↦ (hpg i).trans (by exact_mod_cast hDerivativeIdentity_2)) gam_3 hBd hAb hBBound_6 hL z hz hLz).trans ?_
    exact_mod_cast hN₂
  have hNatDegreeOpensCondition : ∀ {P : F[X]} (z : F), P ≠ 0 → P.natDegree ≤ 10 → OpensCondition (G^[3] g) P →
      P.eval (τ z) = 0 → ht z ≤ G^[5] g := by
    intro P z hP hdegImpl hPb hz
    rw [← isFractionRingDivSurjective F τ z]
    exact (abcStatementLeAdd oneLeExpExp hP hdegImpl hPb hz).trans (by exact_mod_cast hLogBound)
  have hOpensConditionEqMono_2 : OpensCondition (G^[3] g) D := hDb.mono (hG.1.valuationStrictBound_2 _).le
  by_cases hdegImpl : A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1
  · right
    refine ⟨A'.coeff 1, A'.coeff 0, B'.coeff 1, B'.coeff 0, ?_, ?_, fun z hz hc ↦ ?_⟩
    · by_contra h
      simp only [ne_eq, not_or, not_not] at h
      apply hMatrixNeHA_2
      rw [eq_X_add_C_of_natDegree_le_one hdegImpl.1, h.1, h.2.1]
      simp
    · obtain ⟨e, he⟩ := evalNeZero_52 hD0 (by omega) hInjectiveIdentity_6
      refine ⟨e, fun k ↦ ?_⟩
      have h := hL (e k)
      rw [hfac, evalEqCoeff_23 hdegImpl.1 hdegImpl.2] at h
      exact (mul_eq_zero.1 h).resolve_left (he k)
    · refine le_trans ?_ hcast
      by_cases hLz : evalInProof_4 (D * A') (D * B') z (τ z) = 0
      · rw [hfac, evalEqCoeff_23 hdegImpl.1 hdegImpl.2] at hLz
        exact hNatDegreeOpensCondition z hD0 (by omega) hOpensConditionEqMono_2 ((mul_eq_zero.1 hLz).resolve_right hc)
      · exact hoff z hz hLz
  · left
    intro z hz
    refine le_trans ?_ hcast
    by_cases hLz : evalInProof_4 (D * A') (D * B') z (τ z) = 0
    swap
    · exact hoff z hz hLz
    rw [hfac] at hLz
    by_cases hDz : D.eval (τ z) = 0
    · exact hNatDegreeOpensCondition z hD0 (by omega) hOpensConditionEqMono_2 hDz
    by_cases mvPolynomialCastRingHom_6 : A'.eval (τ z) = 0
    · exact hNatDegreeOpensCondition z hMatrixNeHA_2 (by omega) hOpensConditionEqMono mvPolynomialCastRingHom_6
    have hL' := (mul_eq_zero.1 hLz).resolve_left hDz
    have hq := hquot (G^[3] g) F A' B' hOpensConditionEqMono hOpensConditionEqMono_3 hcop (τ z) mvPolynomialCastRingHom_6
    have hZcLeLog_2 : B'.eval (τ z) / A'.eval (τ z) = -z := by
      rw [div_eq_iff mvPolynomialCastRingHom_6]
      simp only [evalInProof_4] at hL'
      linear_combination hL'
    rw [hZcLeLog_2, unfoldLogHeightEq_2, isFractionRingDivSurjective F τ] at hq
    have h2 : 2 ≤ max A'.natDegree B'.natDegree :=
      (not_and_or.1 hdegImpl).elim (fun h ↦ le_max_of_le_left (by omega))
        fun h ↦ le_max_of_le_right (by omega)
    have h2' : (2 : ℝ) * ht z ≤ (max A'.natDegree B'.natDegree : ℕ) * ht z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (valueNonneg_2 z)
    have h4 : ((G (G^[3] g) : ℕ) : ℝ) ≤ G^[5] g := by exact_mod_cast hOneBound_54
    linarith

end Corollaries.EffectiveNumberFieldBounds

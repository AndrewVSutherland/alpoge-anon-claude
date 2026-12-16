import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularOptimalSubvarieties

open MvPolynomial MaxSynthPendingDepthDifferentiableTheory

namespace D

theorem hpInProof {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} {K : MvPolynomialSubringCondition c} {S : ℕ} {L : List (submoduleInProof_4 ι)}
    {g : submoduleInProof_4 ι} {Λ : Finset ι} {T : ℝ} {P P' : Finset (ι → ℝ)} (h : CardSubMembershipCondition K S L g Λ T P) (h' : P' ⊆ P) :
    CardSubMembershipCondition K S L g Λ T P' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => ⟨(h.2.2.2.2 p (h' hp)).1, (h.2.2.2.2 p (h' hp)).2.1,
    fun p' hp' => (h.2.2.2.2 p (h' hp)).2.2 p' (h' hp')⟩⟩

theorem notCoeffVarsEqEmptyIffEqC {ι : Type} {d : ℕ} {P : Finset (ι → ℝ)} (hP : P.Nonempty) : ¬ MvPolynomialTotalDegreeCondition_21 d ∅ P := by
  rintro ⟨G, h0, -, h1, h2⟩
  obtain ⟨p, hp⟩ := hP
  have h3 : G = C (G.coeff 0) :=
    vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem fun i hi => Finset.notMem_empty _ (h1 i hi))
  have h4 := h2 p hp
  rw [h3, eval_C] at h4
  exact h0 (by rw [h3, h4, C_0])

open Classical in
theorem algebraicIndependentGtIdeal {ι : Type} [DecidableEq ι] (Λ : Finset ι) (d : ℕ) (κ B : ℝ) (hκ : 1 ≤ κ) (hB : 0 ≤ B)
    (Q : Finset (ι → ℝ) → Prop) (hQ : ∀ P P', Q P → P' ⊆ P → Q P')
    (step : ∀ P J, Q P → J ⊆ Λ → (∀ j ∈ Λ, j ∉ J → MvPolynomialTotalDegreeCondition_21 d (insert j J) P) → P.Nonempty →
      ∃ P', CardSubmoduleCondition_3 κ P P' ∧ (MvPolynomialTotalDegreeCondition_21 d J P' ∨ (P'.card : ℝ) ≤ B)) (m : ℕ) :
    ∀ P, Q P → (Λ.powerset.filter fun J => ¬ MvPolynomialTotalDegreeCondition_21 d J P).card ≤ m → (P.card : ℝ) ≤ κ ^ m * B := by
  induction m with
  | zero =>
    intro P _ hm
    rcases P.eq_empty_or_nonempty with rfl | hP
    · simpa using hB
    · have h0 : 0 < (Λ.powerset.filter fun J => ¬ MvPolynomialTotalDegreeCondition_21 d J P).card :=
        Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Λ, notCoeffVarsEqEmptyIffEqC (d := d) hP⟩⟩
      omega
  | succ m ih =>
    intro P hP hm
    have padicAlgCl_21 : 0 ≤ κ := by linarith
    rcases P.eq_empty_or_nonempty with rfl | hNeInProof
    · simpa using mul_nonneg (pow_nonneg padicAlgCl_21 _) hB
    obtain ⟨J, hJImpl, hmax⟩ := Finset.exists_max_image (Λ.powerset.filter fun J => ¬ MvPolynomialTotalDegreeCondition_21 d J P)
      Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Λ, notCoeffVarsEqEmptyIffEqC hNeInProof⟩⟩
    have hMemPowersetIdentity := Finset.mem_powerset.1 (Finset.mem_filter.1 hJImpl).1
    obtain ⟨P', ⟨h1, h2⟩, h3⟩ := step P J hP hMemPowersetIdentity (fun j hj hj' => by
      by_contra hno
      have h4 := hmax _ (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset hj hMemPowersetIdentity), hno⟩)
      rw [Finset.card_insert_of_notMem hj'] at h4
      omega) hNeInProof
    refine h2.trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ padicAlgCl_21
    rcases h3 with h3 | h3
    · refine ih P' (hQ P P' hP h1) (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ⟨?_, ?_⟩) hm))
      · intro J' hJ'
        refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hJ').1, ?_⟩
        rintro ⟨G, a, b, c, e⟩
        exact (Finset.mem_filter.1 hJ').2 ⟨G, a, b, c, fun p hp => e p (h1 hp)⟩
      · exact fun h => (Finset.mem_filter.1 (h hJImpl)).2 h3
    · exact h3.trans (le_mul_of_one_le_left hB (one_le_pow₀ hκ))

end D

theorem inrSummableExpSummable (al : MaxSynthPendingDepthDifferentiableTheory.CharZeroFamCondition) (coeffEqSupport : SubmodulePiecewiseCondition) (low : SubringSubCondition_3) : SubmoduleCardCondition_6 := by
  classical
  intro c K ι _ _ S L g Λ T P hD
  obtain ⟨hOutInProof, hι, -⟩ := K.out hD.1
  have hT := hD.2.2.1
  have s4Impl := (al.2.2 0 0 S S).2.2 hOutInProof
  have p0 : 0 < 2 ^ S := by positivity
  have e1 : S ≤ 8 * S ^ 3 * 2 ^ S :=
    le_trans (le_trans (Nat.le_self_pow (by norm_num) S) (Nat.le_mul_of_pos_left _ (by norm_num)))
      (Nat.le_mul_of_pos_right _ p0)
  have e2 : 8 * S ^ 3 * 2 ^ S ≤ 2 ^ (2 * S) := by
    rw [two_mul S, pow_add]
    refine Nat.mul_le_mul_right _ (le_trans ?_ s4Impl)
    rw [pow_succ' S 3]
    exact Nat.mul_le_mul_right _ (by omega)
  have y1Impl : 2 ^ S ≤ iteratedTower (Λ.card + c + 8) S := (al.2.2 1 _ S S).2.1 (by omega) le_rfl
  have y2 : iteratedTower (c + 1) S ≤ iteratedTower (Λ.card + c + 8) S := (al.2.2 _ _ S S).2.1 (by omega) le_rfl
  have hRLeY : 2 ^ 2 ^ iteratedTower (Λ.card + c + 8) S ≤ iteratedTower (Λ.card + c + 11) S :=
    (al.2.2 (Λ.card + c + 8 + 1 + 1) _ S S).2.1 (by omega) le_rfl
  have maxInProof : 16 ≤ iteratedTower (Λ.card + c + 8) S := (al.2.2 0 _ 16 S).2.1 (by omega) hOutInProof
  have ofRealInv := (al.2.2 0 0 _ S).2.2 maxInProof
  have h := D.algebraicIndependentGtIdeal Λ ((2 * (8 * S ^ 3 * 2 ^ S)) ^ S)
    (iteratedTower (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / (8 * S ^ 3 * 2 ^ S : ℕ))) (iteratedTower (c + 1) S)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast le_trans p0 y1Impl)
      (Real.one_le_rpow hT (by positivity))) (by positivity) (CardSubMembershipCondition K S L g Λ T)
    (fun _ _ a b => D.hpInProof a b) (fun P J a b e f => by
      obtain ⟨P', h1, h2⟩ := low c K ι S _ L g Λ J T P a e1 e2 b e f
      refine ⟨P', h1, h2.imp_right ?_⟩
      rintro ⟨p', h3, h4⟩
      exact_mod_cast coeffEqSupport c K ι S L g Λ T P' (D.hpInProof a h1.1) p' h3 h4) (2 ^ S) P hD
    ((Finset.card_filter_le _ _).trans (by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) ((Finset.card_le_univ Λ).trans hι)))
  refine h.trans ?_
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have e3Impl : (T ^ (8 * (S : ℝ) ^ 2 / (8 * S ^ 3 * 2 ^ S : ℕ))) ^ 2 ^ S = T ^ (1 / (S : ℝ)) := by
    rw [← Real.rpow_mul_natCast (by linarith)]
    congr 1
    push_cast
    field_simp
  rw [mul_pow, e3Impl, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
  generalize iteratedTower (Λ.card + c + 8) S = Y at y1Impl y2 hRLeY maxInProof ofRealInv
  have h5 : Y ^ 2 ^ S * iteratedTower (c + 1) S ≤ 2 ^ 2 ^ Y :=
    calc Y ^ 2 ^ S * iteratedTower (c + 1) S ≤ Y ^ Y * Y :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) y1Impl) y2
      _ = Y ^ (Y + 1) := (pow_succ _ _).symm
      _ ≤ (2 ^ Y) ^ (Y + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (Y * (Y + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) (le_trans (by
          have h6Impl : Y + 1 ≤ Y ^ 3 := by
            have : 16 * 16 ≤ Y * Y := Nat.mul_le_mul maxInProof maxInProof
            nlinarith
          rw [pow_succ' Y 3]
          exact Nat.mul_le_mul_left _ h6Impl) ofRealInv)
  exact_mod_cast h5.trans hRLeY

end ModularOptimalSubvarieties

import P.AbcPolynomialMethod.NullSpaceVanishing.EvalDistinctCardCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.CardConstantSizeCCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace DivLeDivOfNonnegLeftHQTheory

theorem valueEqZero_128 : intLogHeight 0 = 0 := by simp [intLogHeight]

theorem logBound_44 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    intLogHeight (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have hALeB : (a:ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1:ℝ) ≤ ((B:ℝ) + 2) * (k + 1) := by nlinarith
  have differentiableOnEqExp : 0 ≤ Real.log (((B:ℝ) + 2) * (k + 1)) := Real.log_nonneg h1
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B:ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg a)]
    nlinarith
  have h2 : intLogHeight (a : ℤ) ≤ Real.log (((B:ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
  nlinarith

theorem valueEqZero_23 (h11Impl : ConstantSizeCIntermediateField) {k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    (24 : ℝ) ≤ constantSizeC k ∧ 2 / (constantSizeC k : ℝ) ≤ eCImpl k / k ∧ eCImpl k / k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((gBImpl d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k := by
  obtain ⟨-, -, -, -, hg, -, hlast⟩ := h11Impl k s hk hs
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hR1 : (1:ℝ) ≤ constantSizeC k := by exact_mod_cast oneLeConstantSizeC k
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : eCImpl k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold eCImpl; ring
  have logInProof_152 : 0 ≤ Real.log (constantSizeC k : ℝ) := Real.log_nonneg hR1
  have hLogIdentity_3 : 0 ≤ Real.log ((k:ℝ) + 1) := Real.log_nonneg (by linarith)
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have h2 : 2 ≤ (constantSizeC k : ℝ) / (12 * (k:ℝ) ^ 3) := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ k) logInProof_152, mul_nonneg (by linarith : (0:ℝ) ≤ k) hLogIdentity_3]
  have zModCastHom_3 : 24 * (k:ℝ) ^ 3 ≤ constantSizeC k := by rw [le_div_iff₀ hpos] at h2; linarith
  refine ⟨by nlinarith, ?_, ?_, (hg d n hd hn).2.1⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith

theorem aevalEqCoeff {t R J : ℝ} (hJImpl : 0 ≤ J) (ht : 1 / R ≤ t) : intLogHeight 0 ≤ (t - 1 / R) * J := by
  rw [valueEqZero_128]; exact mul_nonneg (by linarith) hJImpl

theorem hasDerivAtGtAeval {a τ t e R J : ℝ} (hJImpl : 0 ≤ J) (ha : a ≤ τ * J) (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J := by
  have h := mul_le_mul_of_nonneg_right (show τ ≤ t - 1 / R by linarith) hJImpl
  linarith

theorem arrIdentity {a t R J : ℝ} (ht : t = 1) (hJImpl : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJImpl
  nlinarith

theorem mulBoundInProof_16 {a t R J : ℝ} (ht : t = 1) (hJImpl : 0 ≤ J) (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h := mul_le_mul_of_nonneg_right h1 hJImpl
  nlinarith

theorem mulLeAck {a L t τ e R J : ℝ} (ha : a ≤ L) (hL : L + 2 ≤ e * R) (ht : τ + e ≤ t) (hτ : 0 ≤ τ)
    (he : 2 / R ≤ e) (hR : 0 < R) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  have hr : 0 < 1 / R := by positivity
  have h2 : 2 * (1 / R) ≤ e := by rw [show 2 * (1 / R) = 2 / R by ring]; exact he
  have h1 : 0 ≤ e - 1 / R := by linarith
  have h3 : (e - 1 / R) * R ≤ (t - 1 / R) * J := mul_le_mul (by linarith) hRLeJ hR.le (by linarith)
  have h4 : (e - 1 / R) * R = e * R - 1 := by rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne']
  linarith

theorem a4Impl {a t L Q' R J e : ℝ} (ht : t = 1) (ha : a ≤ J / Q' + L) (hQ' : R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hRLeJ : R ≤ J) : a ≤ (t - 1 / R) * J := by
  subst ht
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have h1 : J / Q' ≤ J / R := div_le_div_of_nonneg_left hJ0Impl hIdealEqPosOfNeZero hQ'
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Impl (by norm_num) hR
  have h3 : e * R ≤ R / 12 := by nlinarith
  have h4 : (1 - 1 / R) * J = J - J / R := by ring
  rw [h4]; linarith

theorem submoduleInProof_50 {Q J : ℝ} (hJImpl : 0 ≤ J) : Q * intLogHeight 0 ≤ J := by rw [valueEqZero_128, mul_zero]; exact hJImpl

theorem intermediateFieldBound {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hR : 0 < R) (hJImpl : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left (ha.trans h1) hQ
  nlinarith

theorem valuationBound_18 {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L) (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R)
    (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12) (hJImpl : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have hJ0Impl : 0 ≤ J := by nlinarith
  have hLtOfLtOfLeIdentity_12 : 0 < Q' := by nlinarith
  have h1 : Q / Q' ≤ 1 / R := by rw [div_le_div_iff₀ hLtOfLtOfLeIdentity_12 hIdealEqPosOfNeZero]; nlinarith
  have h1Impl : Q * (J / Q') ≤ J / R := by
    have := mul_le_mul_of_nonneg_right h1 hJ0Impl
    calc Q * (J / Q') = Q / Q' * J := by ring
      _ ≤ 1 / R * J := this
      _ = J / R := by ring
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJ0Impl (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 hQ
  have h5 := mul_le_mul_of_nonneg_left ha hQ
  have h6Impl : Q * R ≤ J := by nlinarith
  nlinarith

end DivLeDivOfNonnegLeftHQTheory

open DivLeDivOfNonnegLeftHQTheory in
theorem cardConstantSizeC_2 : CardMvPolynomialCondition_18 := by
  intro mulNegOfNegOfPos h11Impl ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg Q J z ρ u g τ γ x hJImpl hH hA hMvPolynomialEqK
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivIdentity, hL⟩ := valueEqZero_23 h11Impl (d := Fintype.card ι) (n := n) hk dvdRflAlg c1 ofNatCond_2
  have hIdealEqPosOfNeZero : (0:ℝ) < constantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ J := by exact_mod_cast hJImpl
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (constantSizeC k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Impl : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (constantSizeC k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (constantSizeC k : ℝ) ≤ 2 / (constantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have hConstantSizeCIdentity : (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; nlinarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQPos : 0 < (Q + 1) * constantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)
  obtain ⟨hz, hρ, hu⟩ := hH
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ intLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hIdealEqBy
    linarith [(hz l).1]
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (constantSizeC k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inlInProof_57 m]
  have htT : ∀ l, 1 / (constantSizeC k : ℝ) ≤ (subgroupInProof_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (constantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (traceEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBImpl (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change intLogHeight (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l) ≤ ((subgroupInProof_14 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact aevalEqCoeff hJ0Impl (htT _)
    · exact aevalEqCoeff hJ0Impl (htT _)
    · exact aevalEqCoeff hJ0Impl (htT _)
    · exact aevalEqCoeff hJ0Impl (htT _)
    · exact aevalEqCoeff hJ0Impl (htT _)
    · exact hasDerivAtGtAeval hJ0Impl (hz m).1 (hA2 m).1 he1
    · exact aevalEqCoeff hJ0Impl (htT _)
    · exact arrIdentity NNReal.coe_one hJ0Impl ((hu j j.2).1 f).2.2.2 hHQQ_5
    · by_cases hji : j ≤ i
      · have hvImpl : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = z m :=
          if_pos hji
        rw [hvImpl]; exact hasDerivAtGtAeval hJ0Impl (hz m).1 (hA2 m).1 he1
      · have hvImpl : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hvImpl]; exact aevalEqCoeff hJ0Impl (htT _)
    · exact aevalEqCoeff hJ0Impl (htT _)
    · exact mulLeAck (logBound_44 k (hgp gp m)) hL (hA2 m).1 (inlInProof_57 m) he2Impl hIdealEqPosOfNeZero hRLeJ
    · exact a4Impl NNReal.coe_one (mulNegOfNegOfPos ι k _ (gBImpl (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPos
        (hgp gp) (hρ c).1) hConstantSizeCIdentity hHQQ_5 hL hOneDivIdentity hRLeJ
    · exact a4Impl NNReal.coe_one (mulNegOfNegOfPos ι k _ (gBImpl (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPos
        (hgp gp) ((hu j j.2).1 f).1) hConstantSizeCIdentity hHQQ_5 hL hOneDivIdentity hRLeJ
    · by_cases hji : j ≤ i
      · have hvImpl : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hvImpl]; exact mulLeAck (logBound_44 k (hgp gp m)) hL (hA2 m).1 (inlInProof_57 m) he2Impl hIdealEqPosOfNeZero hRLeJ
      · have hvImpl : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        rw [hvImpl]; exact aevalEqCoeff hJ0Impl (htT _)
    · exact aevalEqCoeff hJ0Impl (htT _)
  · intro v hvImpl l
    change (Q : ℝ) * intLogHeight (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l) ≤ J
    rcases v with _ | i | ⟨i, gp⟩
    · exact submoduleInProof_50 hJ0Impl
    · exact absurd rfl (hvImpl i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivIdentity hIdealEqPosOfNeZero hJ'
      · exact valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBImpl (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1 hQPos
          (hgp gp) (hρ c).1) hAddEqLeRfl hHQQ_5 hL hOneDivIdentity hJ'
      · exact valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBImpl (Fintype.card ι) n k s) J (u j f) (fun m => (gp m : ℕ)) c1 hQPos
          (hgp gp) ((hu j j.2).1 f).1) hAddEqLeRfl hHQQ_5 hL hOneDivIdentity hJ'
      · by_cases hji : j ≤ i
        · have hvImpl : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
              ((gp m : ℕ) : ℤ) := if_pos hji
          rw [hvImpl]; exact intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivIdentity hIdealEqPosOfNeZero hJ'
        · have hvImpl : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
            if_neg hji
          rw [hvImpl]; exact submoduleInProof_50 hJ0Impl
      · exact submoduleInProof_50 hJ0Impl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupInProof_25 κ x i l = subgroupInProof_14 (κ := κ) x l ∨ (subgroupInProof_25 κ x i l = 0 ∧ eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l = 0)
    unfold subgroupInProof_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupInProof_10]) hl
      · exact absurd (by simp [subgroupInProof_10]) hl
      · exact absurd (by simp [subgroupInProof_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupInProof_10, h])
        exact if_neg hji
      · exact absurd (by simp [subgroupInProof_10]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hpf
      have hfi : x.2.2.2 i f = true := (List.mem_filter.1 hf).2
      have hf' := (hu i i.2).1 f
      have hinImpl := hMvPolynomialEqK i f hfi
      rw [le_div_iff₀ hIdealEqBy] at hinImpl
      change 0 < eval z (u i f) ∧ J / (constantSizeC k : ℝ) ≤ intLogHeight (eval z (u i f)) ∧
        2 * intLogHeight (eval z (u i f)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC k : ℝ)) * J
      refine ⟨hf'.2.2.1, ?_, mulBoundInProof_16 NNReal.coe_one hJ0Impl hf'.2.2.2 hHQQ_5⟩
      have : J / (constantSizeC k : ℝ) = 1 / (constantSizeC k : ℝ) * J := by ring
      rw [this]; exact hinImpl
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hu i i.2).2.1 hab) (List.Nodup.filter _ (Finset.nodup_toList _))

end Arithmetic.ConstantTuple

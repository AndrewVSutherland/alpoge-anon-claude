module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition7
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights5
public import P.FaltingsHeightBounds.ThetaMapInjectivity.CexpIdentityTsumMulLeft
public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeights

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

private lemma symplecticGroupMembership_7 {g : ℕ} (L : ℕ) (hL : 0 < L) :
    ∃ R : Finset (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ),
      (∀ ρ ∈ R, ρ ∈ symplecticGroup (Fin g) ℤ) ∧
      ∀ γ ∈ symplecticGroup (Fin g) ℤ, ∃ ρ ∈ R, ArithmeticAbelianHeightsCondition_3 L (ρ * γ) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  set red := (Int.castRingHom (ZMod L)).mapMatrix (m := Fin g ⊕ Fin g) with hred
  let pick : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod L) →
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := fun m =>
    if h : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m then h.choose else 0
  refine ⟨(Finset.univ.filter fun m => ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = m).image pick,
    ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hρ
    have h := (Finset.mem_filter.1 hm).2
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec.1
  · intro γ hγ
    let γi : symplecticGroup (Fin g) ℤ := (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹
    have hinv : (γi : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 := by
      exact congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))
    have hex : ∃ ρ ∈ symplecticGroup (Fin g) ℤ, red ρ = red γi := ⟨γi, γi.2, rfl⟩
    refine ⟨pick (red γi), Finset.mem_image.2 ⟨red γi, Finset.mem_filter.2
      ⟨Finset.mem_univ _, hex⟩, rfl⟩, ?_⟩
    have hMonomialIdentity : red (pick (red γi)) = red γi := by
      simp only [pick, hex, ↓reduceDIte]
      exact hex.choose_spec.2
    have hzeroImpl : red (pick (red γi) * γ - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hMonomialIdentity, ← map_mul, hinv, map_one, sub_self]
    intro i j
    have := congrFun (congrFun hzeroImpl i) j
    simp only [hred, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
      eq_intCast] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 this

private lemma siegel_3 {g : ℕ} {c : ℝ} (hc : 0 < c)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hs : τ.IsSymm) (hr : MinCondition c τ) : SiegelImpl τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [Matrix.map_apply, star_trivial]
    rw [hs.apply i j]
  · intro x hx
    simp only [star_trivial]
    obtain ⟨h1, -, h3, -⟩ := hr
    have key := h3 x
    have hpos : 0 < c * ∑ i, (τ i i).im * x i ^ 2 := by
      apply mul_pos hc
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun i => (τ i i).im * x i ^ 2)
        (fun i _ => mul_nonneg (hc.le.trans (h1 i)) (sq_nonneg _)) (Finset.mem_univ k))
      exact mul_pos (hc.trans_le (h1 k)) (by simpa using sq_pos_of_ne_zero hk)
    linarith

private lemma isCompactBound_5 {g : ℕ} {c : ℝ} (hc : 0 < c) (B : ℝ) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ MinCondition c τ ∧ ∑ i, (τ i i).im ≤ B} := by
  have hNormLeX : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have hclImpl : IsClosed {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ MinCondition c τ ∧ ∑ i, (τ i i).im ≤ B} := by
    simp only [MinCondition, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))) ?_)
    · exact isClosed_eq continuous_id.matrix_transpose continuous_id
    · exact isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (hNormLeX i i))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (hNormLeX i j)).abs)
        ((Complex.continuous_im.comp (hNormLeX i i)).min (Complex.continuous_im.comp (hNormLeX j j)))
    · exact isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (hNormLeX i i)).mul continuous_const))
        (continuous_const.dotProduct
          ((continuous_id.matrix_map Complex.continuous_im).matrix_mulVec continuous_const))
    · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (hNormLeX i j)).abs continuous_const
    · exact isClosed_le (continuous_finsetSum _ fun i _ => Complex.continuous_im.comp (hNormLeX i i))
        continuous_const
  refine (isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
    isCompact_closedBall (0 : ℂ) (1 / 2 + |B| / c)).of_isClosed_subset hclImpl ?_
  rintro τ ⟨-, ⟨h1, h2, -, h4⟩, htrImpl⟩ i - j -
  rw [Metric.mem_closedBall, dist_zero_right]
  have hdiag : ∀ k, (τ k k).im ≤ |B| := by
    intro k
    refine le_trans ?_ (htrImpl.trans (le_abs_self B))
    exact Finset.single_le_sum (f := fun i => (τ i i).im)
      (fun i _ => hc.le.trans (h1 i)) (Finset.mem_univ k)
  have himImpl : |(τ i j).im| ≤ |B| / c := by
    rw [le_div_iff₀ hc, mul_comm]
    exact (h2 i j).trans ((min_le_left _ _).trans (hdiag i))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h4 i j) himImpl)


private lemma continuousOnMatrix_2 {g : ℕ} (hA : MatrixSymplecticGroupCondition)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    ContinuousOn (matrixInProof_70 γ) {τ : Matrix (Fin g) (Fin g) ℂ | SiegelImpl τ} := by
  intro τ hτ
  have hdetImpl : IsUnit (matrixInProof_79 γ τ).det := (hA g γ hγ τ hτ).1
  have hnum : Continuous (matrixInProof_98 γ) := by
    unfold matrixInProof_98
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hden : Continuous (matrixInProof_79 γ) := by
    unfold matrixInProof_79
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hinv : ContinuousAt (fun σ => (matrixInProof_79 γ σ)⁻¹) τ := by
    have h1 : ContinuousAt Ring.inverse (matrixInProof_79 γ τ).det := by
      have := NormedRing.inverse_continuousAt hdetImpl.unit
      rwa [IsUnit.unit_spec] at this
    exact (continuousAt_matrix_inv _ h1).comp hden.continuousAt
  have : ContinuousAt (matrixInProof_70 γ) τ := by
    unfold matrixInProof_70
    exact hnum.continuousAt.mul hinv
  exact this.continuousWithinAt


private lemma normPos_3 {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} (hS : IsCompact S) {F : X → ι → ℂ} (hF : ContinuousOn F S)
    (hNeInProof : ∀ x ∈ S, F x ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ S, m ≤ ‖F x‖ := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  obtain ⟨x₀, hx₀, hminImpl⟩ := hS.exists_isMinOn h (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F x₀‖, norm_pos_iff.2 (hNeInProof x₀ hx₀), fun x hx => hminImpl hx⟩

private lemma evalEqProd_3 {g M : ℕ} (x : CharZeroDerivationRankGermData g M → ℂ)
    (T : Finset (CharZeroDerivationRankGermData g M)) : eval x (mvPolynomialInProof_24 T) = ∏ c ∈ T, x c := by
  simp [mvPolynomialInProof_24]

private lemma matrixLeB {g M : ℕ} (hA : MatrixSymplecticGroupCondition)
    (hTr : SymplecticGroupToEmbeddingCondition) (hM2 : 2 ∣ M) (hM : 0 < M) {c C δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → MinCondition c τ →
      (∃ c' : CharZeroDerivationRankGermData g M, δ ≤ ‖expInProof M τ c'‖) ∧
      (∀ c' : CharZeroDerivationRankGermData g M, ‖expInProof M τ c'‖ ≤ C) ∧
      ∀ T : Finset (CharZeroDerivationRankGermData g M), BijOnCondition M T →
        ‖eval (expInProof_4 M τ) (mvPolynomialInProof_24 T)‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)))
    {v : CharZeroDerivationRankGermData g M → ℂ} {T : Finset (CharZeroDerivationRankGermData g M)}
    (hT : BijOnCondition M T) (hvImpl : eval v (mvPolynomialInProof_24 T) ≠ 0) :
    ∃ B : ℝ, ∃ O ∈ nhds v, ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (s : ℂ)
      (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), SiegelImpl τ' →
      γ ∈ symplecticGroup (Fin g) ℤ → MinCondition c (matrixInProof_70 γ τ') →
      s • expInProof_4 M τ' ∈ O → ∑ i, ((matrixInProof_70 γ τ') i i).im ≤ B := by
  set n := T.card with hn
  rw [evalEqProd_3] at hvImpl
  have hInvPosIdentity_2 : 0 < ‖∏ c ∈ T, v c‖ := norm_pos_iff.2 hvImpl
  set η : ℝ := ‖∏ c ∈ T, v c‖ / (2 * (‖v‖ ^ n + 1)) with antidiagonalTupleInProof_5
  have hη : 0 < η := by positivity
  refine ⟨-Real.log (η * δ ^ n / C) / δ,
    {x | η * ‖x‖ ^ n < ‖∏ c ∈ T, x c‖}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) (by fun_prop)
    · show η * ‖v‖ ^ n < ‖∏ c ∈ T, v c‖
      rw [antidiagonalTupleInProof_5, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h1 : 0 ≤ ‖v‖ ^ n := by positivity
      nlinarith
  · intro τ' s γ hτ' hγ hred hO
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, norm_mul, norm_smul, mul_pow, norm_prod] at hO
    rw [← hn] at hO
    have hs : 0 < ‖s‖ ^ n := by
      rcases (pow_nonneg (norm_nonneg s) n).lt_or_eq with h | h
      · exact h
      · rw [← h] at hO; simp at hO
    have hmainImpl : η * ‖expInProof_4 M τ'‖ ^ n < ∏ c ∈ T, ‖expInProof_4 M τ' c‖ := by
      have : ‖s‖ ^ n * (η * ‖expInProof_4 M τ'‖ ^ n) < ‖s‖ ^ n * ∏ c ∈ T, ‖expInProof_4 M τ' c‖ := by
        calc ‖s‖ ^ n * (η * ‖expInProof_4 M τ'‖ ^ n)
            = η * (‖s‖ ^ n * ‖expInProof_4 M τ'‖ ^ n) := by ring
          _ < _ := hO
      exact lt_of_mul_lt_mul_left this hs.le
    obtain ⟨π, ζ, hζ, numberFieldHouse_2, hform⟩ := hTr g M hM2 γ hγ
    obtain ⟨s₀, A, N, hs₀, -, hθ⟩ := hform τ' hτ'
    have hValuePos_26 : ∀ c, expInProof_4 M (matrixInProof_70 γ τ') (π c) =
        s₀ * ζ c * expInProof_4 M τ' c := by
      intro c
      have := hθ 0 c
      simpa [expInProof_4, expInProof, mulVec_zero] using this
    have hIsPrimitiveRootEqPowOfCoprime : ∀ c, ‖ζ c‖ = 1 := fun c =>
      Complex.norm_eq_one_of_pow_eq_one (hζ c) (by positivity)
    have hnorm : ∀ c, ‖expInProof_4 M (matrixInProof_70 γ τ') (π c)‖ =
        ‖s₀‖ * ‖expInProof_4 M τ' c‖ := by
      intro c; rw [hValuePos_26, norm_mul, norm_mul, hIsPrimitiveRootEqPowOfCoprime, mul_one]
    have hsigImpl := (hA g γ hγ τ' hτ').2.1
    obtain ⟨⟨c', hc'⟩, -, hOpens⟩ := hdec _ hsigImpl hred
    have hχ' := hOpens _ (numberFieldHouse_2 T hT)
    rw [evalEqProd_3, Finset.prod_map, norm_prod] at hχ'
    simp only [Equiv.toEmbedding_apply] at hχ'
    rw [Finset.prod_congr rfl (fun c _ => hnorm c), Finset.prod_mul_distrib, Finset.prod_const,
      ← hn] at hχ'
    have hPowEqLeSelfPow_2 : δ ≤ ‖s₀‖ * ‖expInProof_4 M τ'‖ := by
      have h1 : ‖expInProof M (matrixInProof_70 γ τ') c'‖ =
          ‖s₀‖ * ‖expInProof_4 M τ' (π.symm c')‖ := by
        have := hnorm (π.symm c')
        rwa [Equiv.apply_symm_apply] at this
      calc δ ≤ _ := hc'
        _ = _ := h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (norm_nonneg _)
    have hSupportHouseEqBy : δ ^ n ≤ (‖s₀‖ * ‖expInProof_4 M τ'‖) ^ n := pow_le_pow_left₀ hδ.le hPowEqLeSelfPow_2 n
    have hNormEqPowPos : 0 < ‖s₀‖ ^ n := pow_pos (norm_pos_iff.2 hs₀) n
    have hchain : η * δ ^ n < C * Real.exp (-(δ * ∑ i, ((matrixInProof_70 γ τ') i i).im)) := by
      calc η * δ ^ n ≤ η * (‖s₀‖ ^ n * ‖expInProof_4 M τ'‖ ^ n) := by
            rw [← mul_pow]; exact mul_le_mul_of_nonneg_left hSupportHouseEqBy hη.le
        _ = ‖s₀‖ ^ n * (η * ‖expInProof_4 M τ'‖ ^ n) := by ring
        _ < ‖s₀‖ ^ n * ∏ c ∈ T, ‖expInProof_4 M τ' c‖ := mul_lt_mul_of_pos_left hmainImpl hNormEqPowPos
        _ ≤ _ := hχ'
    have hCPos : 0 < C := by
      by_contra h
      replace h := not_lt.1 h
      have : C * Real.exp (-(δ * ∑ i, ((matrixInProof_70 γ τ') i i).im)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      have : 0 < η * δ ^ n := by positivity
      linarith
    have hq : 0 < η * δ ^ n / C := by positivity
    have hlt : η * δ ^ n / C < Real.exp (-(δ * ∑ i, ((matrixInProof_70 γ τ') i i).im)) := by
      rw [div_lt_iff₀ hCPos]; linarith
    have differentiableOnEqExp := (Real.log_lt_iff_lt_exp hq).2 hlt
    rw [le_div_iff₀ hδ]
    linarith

private def mulLtMulOfPosRight {g M : ℕ} (K : ℕ) (hK : 0 < K) (c : CharZeroDerivationRankGermData g M) :
    CharZeroDerivationRankGermData g (M * K) :=
  (fun j => ⟨(c.1 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.1 j).2 hK⟩,
    fun j => ⟨(c.2 j : ℕ) * K, Nat.mul_lt_mul_of_pos_right (c.2 j).2 hK⟩)

private lemma mulIdentity_686 {g M K : ℕ} (hK : 0 < K)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g M) :
    expInProof_2 (M * K) τ z (mulLtMulOfPosRight K hK c) = expInProof_2 M τ z c := by
  have key : ∀ x : ℕ, ((x * K : ℕ) : ℂ) / ((M * K : ℕ) : ℂ) = (x : ℂ) / (M : ℂ) := by
    intro x
    have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    push_cast
    rw [mul_div_mul_right _ _ hK']
  simp only [expInProof_2, mulLtMulOfPosRight, key]

private lemma mulDivCancelLeft {g M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (c c' : CharZeroDerivationRankGermData g M) :
    ArithmeticAbelianHeightsCondition_10 (M * K) M (mulLtMulOfPosRight K hK c) (mulLtMulOfPosRight K hK c') := by
  intro j
  rw [Nat.mul_div_cancel_left K hM]
  simp only [mulLtMulOfPosRight]
  exact ⟨⟨((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ), by push_cast; ring⟩,
    ⟨((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ), by push_cast; ring⟩⟩

private lemma matrixDistinct_7 {g M : ℕ}
    (symplecticGroupInProof_21 : MatrixSymplecticGroupCondition_5) (hA : MatrixSymplecticGroupCondition)
    (hNZ : MatrixSiegelCondition_3) (hM : 0 < M) (hM2 : 2 ∣ M) :
    ∃ L : ℕ, 0 < L ∧ ∀ δ ∈ symplecticGroup (Fin g) ℤ, ArithmeticAbelianHeightsCondition_3 L δ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ A : Matrix (Fin g) (Fin g) ℂ,
        ∀ z : Fin g → ℂ, ∃ μ : ℂ, μ ≠ 0 ∧
          expInProof_9 M (matrixInProof_70 δ τ) (A *ᵥ z) =
            μ • expInProof_9 M τ z := by
  have hLeOfDvdIdentity_3 : 2 ≤ M := Nat.le_of_dvd hM hM2
  obtain ⟨K, hK, hKM⟩ := symplecticGroupInProof_21 g M hLeOfDvdIdentity_3
  refine ⟨M * K * M, by positivity, fun δ hδ hcong τ hτ => ?_⟩
  obtain ⟨ε, hInfinitePlace, hCardEqBy_64⟩ := hKM (M * K) (by positivity) (dvd_mul_left K M) (dvd_mul_right M K)
    δ hδ hcong
  obtain ⟨A, h, -, hθ⟩ := hCardEqBy_64 τ hτ
  let c₀ : CharZeroDerivationRankGermData g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  refine ⟨A, fun z => ?_⟩
  have periodPair : expInProof_9 M (matrixInProof_70 δ τ) (A *ᵥ z) =
      (h z * ε (mulLtMulOfPosRight K hK c₀)) • expInProof_9 M τ z := by
    funext c
    simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
    rw [← mulIdentity_686 hK, ← mulIdentity_686 hK τ z c,
      hInfinitePlace (mulLtMulOfPosRight K hK c₀) (mulLtMulOfPosRight K hK c)
        (mulDivCancelLeft hM hK c₀ c)]
    exact hθ z (mulLtMulOfPosRight K hK c)
  refine ⟨h z * ε (mulLtMulOfPosRight K hK c₀), fun h0 => ?_, periodPair⟩
  apply hNZ g M (matrixInProof_70 δ τ) (A *ᵥ z) hM hM2 (hA g δ hδ τ hτ).2.1
  rw [periodPair, h0, zero_smul]

private lemma addIdentity_599 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    (z : Fin g → ℂ) : ∃ a b : Fin g → ℝ,
      z = τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) := by
  set Y := τ.map Complex.im with hAlgebraMapEqAeval
  have hY : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).mp hτ.2.isUnit
  set a : Fin g → ℝ := Y⁻¹ *ᵥ fun j => (z j).im with hAEqAdd_2
  have ha : Y *ᵥ a = fun j => (z j).im := by
    rw [hAEqAdd_2, mulVec_mulVec, mul_nonsing_inv _ hY, one_mulVec]
  refine ⟨a, fun j => (z j).re - ∑ k, (τ j k).re * a k, ?_⟩
  funext i
  apply Complex.ext
  · simp [mulVec, dotProduct, Complex.re_sum]
  · have := congrFun ha i
    simp only [hAlgebraMapEqAeval, mulVec, dotProduct, Matrix.map_apply] at this
    simp [mulVec, dotProduct, Complex.im_sum, this]

private lemma iccNeAdd {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) (z : Fin g → ℂ) :
    ∃ a b : Fin g → ℝ, (∀ j, a j ∈ Set.Icc (0 : ℝ) M) ∧ (∀ j, b j ∈ Set.Icc (0 : ℝ) M) ∧
      ∃ μ : ℂ, μ ≠ 0 ∧ expInProof_9 M τ z =
        μ • expInProof_9 M τ (τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ)) := by
  obtain ⟨a₀, b₀, hz⟩ := addIdentity_599 hτ z
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have prodMulDistribHprod : ∀ x : ℝ, x - M * ⌊x / M⌋ ∈ Set.Icc (0 : ℝ) M := by
    intro x
    have h1 := Int.floor_le (x / M)
    have h2 := Int.lt_floor_add_one (x / M)
    rw [le_div_iff₀ hM'] at h1
    rw [div_lt_iff₀ hM'] at h2
    constructor <;> nlinarith
  set p : Fin g → ℤ := fun j => ⌊a₀ j / M⌋ with hp
  set q : Fin g → ℤ := fun j => ⌊b₀ j / M⌋ with hq
  set a : Fin g → ℝ := fun j => a₀ j - M * p j with ha
  set b : Fin g → ℝ := fun j => b₀ j - M * q j with hb
  set w : Fin g → ℂ := τ *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
  set P : Fin g → ℤ := fun j => (M : ℤ) * p j with hP
  set Q : Fin g → ℤ := fun j => (M : ℤ) * q j with hQ
  have hzw : z = w + toAffinePoint_3 τ P Q := by
    rw [hz]
    funext i
    simp only [hw, toAffinePoint_3, ha, hb, hP, hQ, mulVec, dotProduct, Pi.add_apply]
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨a, b, fun j => prodMulDistribHprod _, fun j => prodMulDistribHprod _,
    Complex.exp (-(Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (P j : ℂ))) -
      2 * Real.pi * I * ((fun j => (P j : ℂ)) ⬝ᵥ w)), Complex.exp_ne_zero _, ?_⟩
  funext c
  simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
  rw [hzw, cexpIdentityTsumMulLeft g M τ w P Q c hτ.1]
  congr 1
  have h1 : (fun j => (P j : ℂ)) ⬝ᵥ (fun j => w j + ((c.2 j : ℕ) : ℂ) / M) =
      (fun j => (P j : ℂ)) ⬝ᵥ w + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hP]
    push_cast
    field_simp
  have h2 : (fun j => ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ (fun j => (Q j : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hQ]
    push_cast
    field_simp
  rw [h1, h2, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(∑ j, p j * ((c.2 j : ℕ) : ℤ)) + ∑ j, ((c.1 j : ℕ) : ℤ) * q j, ?_⟩
  push_cast
  ring



private lemma normBoundInProof_68 {ι : Type*} [Fintype ι] {s : ℂ} {v : ι → ℂ} {m N : ℝ}
    (hm : 0 < m) (hvImpl : m ≤ ‖v‖) (h : ‖s • v‖ ≤ N) : ‖s‖ ≤ N / m := by
  rw [norm_smul] at h
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg s]

private lemma normLeElim_2 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖s • expInProof_4 M τ‖ ≤ ‖elimInProof_13 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (elimInProof_13 M τ z s r) (Sum.inl c)

private lemma normLeElim {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s r : ℂ) :
    ‖r • expInProof_9 M τ z‖ ≤ ‖elimInProof_13 M τ z s r‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c =>
    norm_le_pi_norm (elimInProof_13 M τ z s r) (Sum.inr c)

theorem dvdTransDvdMulRight (symplecticGroupInProof_19 : ContinuousOnMatrixCondition)
    (symplecticGroupInProof_21 : MatrixSymplecticGroupCondition_5) (hNZ : MatrixSiegelCondition_3) :
    MatrixSiegelCondition_153 := by
  have hA : MatrixSymplecticGroupCondition := castToBlocks_2
  have hRed : MatrixSiegelCondition_8 := arithmeticAbelianHeights_122 castToBlocks_2
    tupleSortSucc eqZeroOrPosOneMem minLtMin_2
  intro g
  obtain ⟨c, hc, hred⟩ := hRed g
  obtain ⟨M₁, hM₁⟩ := expTsumNonneg g c hc
  refine ⟨4 * (M₁ + 1), by positivity, fun M hM hdivImpl τ z₀ hτ _ => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdivImpl
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have hLeMaxLeftIdentity_2 : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdivImpl
    omega
  obtain ⟨C, δ, hδ, hdec⟩ := hM₁ M hLeMaxLeftIdentity_2
  obtain ⟨T, hT, hχ⟩ := selUniv g M hM h4 τ hτ
  obtain ⟨B, O₁, withBoundary_2, hB⟩ :=
    matrixLeB hA arithmeticAbelianHeights_17 h2 hM hδ hdec hT hχ
  obtain ⟨L, hL, complexInProof_16⟩ := matrixDistinct_7 (g := g) symplecticGroupInProof_21 hA hNZ hM h2
  obtain ⟨R, hSymplecticGroup_8, hSymplecticGroup_6⟩ := symplecticGroupMembership_7 (g := g) L hL
  set S₀ := {σ : Matrix (Fin g) (Fin g) ℂ | σ.IsSymm ∧ MinCondition c σ ∧
    ∑ i, (σ i i).im ≤ B} with symplecticGroupInProof_22
  have hCardIdentity_4 : IsCompact S₀ := isCompactBound_5 hc B
  have hSiegelIdentity_5 : ∀ σ ∈ S₀, SiegelImpl σ := fun σ hσ => siegel_3 hc hσ.1 hσ.2.1
  set matrixInProof_991 := ⋃ ρ ∈ R, matrixInProof_70 ρ '' S₀ with matrixInProof_996
  have hIsCompactEqIsCompactBiUnion : IsCompact matrixInProof_991 := R.isCompact_biUnion fun ρ hρ =>
    hCardIdentity_4.image_of_continuousOn ((continuousOnMatrix_2 hA (hSymplecticGroup_8 ρ hρ)).mono hSiegelIdentity_5)
  have hSiegelEqBy_3 : ∀ σ ∈ matrixInProof_991, SiegelImpl σ := by
    intro σ hσ
    obtain ⟨ρ, hρ, σ₀, hValuationGt, rfl⟩ := Set.mem_iUnion₂.1 hσ
    exact (hA g ρ (hSymplecticGroup_8 ρ hρ) σ₀ (hSiegelIdentity_5 σ₀ hValuationGt)).2.1
  set subgroupElim : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) :=
    (fun q : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℝ) × (Fin g → ℝ) =>
      (q.1, q.1 *ᵥ (fun j => (q.2.1 j : ℂ)) + fun j => (q.2.2 j : ℂ))) ''
      (matrixInProof_991 ×ˢ (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M) ×ˢ
        (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) M)) with univIcc_2
  have hExpEqExpLeExp_2 : IsCompact subgroupElim := by
    refine (hIsCompactEqIsCompactBiUnion.prod ((isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_Icc))).image ?_
    refine continuous_fst.prodMk ((continuous_fst.matrix_mulVec ?_).add ?_)
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact continuous_pi fun j => Complex.continuous_ofReal.comp
        ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  have hSubgroupElimEqBy : subgroupElim ⊆ {p | SiegelImpl p.1} := by
    rintro _ ⟨q, ⟨hq, -, -⟩, rfl⟩
    exact hSiegelEqBy_3 _ hq
  have hvalImpl : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      elimInProof_13 M p.1 p.2 1 1) {p | SiegelImpl p.1} :=
    (symplecticGroupInProof_19 g M).comp (by fun_prop : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (p.1, p.2, (1 : ℂ),   (1 : ℂ))).continuousOn fun p hp => hp
  have hF₁ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      expInProof_4 M p.1) subgroupElim :=
    ((continuous_pi fun c => continuous_apply (Sum.inl c)).comp_continuousOn
      (hvalImpl.mono hSubgroupElimEqBy)).congr fun p _ => by funext c; simp [elimInProof_13]
  have hF₂ : ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      expInProof_9 M p.1 p.2) subgroupElim :=
    ((continuous_pi fun c => continuous_apply (Sum.inr c)).comp_continuousOn
      (hvalImpl.mono hSubgroupElimEqBy)).congr fun p _ => by funext c; simp [elimInProof_13, expInProof_9]
  obtain ⟨m₁, hm₁, hNormPos_2⟩ := normPos_3 hExpEqExpLeExp_2 hF₁ fun p hp =>
    hNZ g M p.1 0 hM h2 (hSubgroupElimEqBy hp)
  obtain ⟨m₂, hm₂, hNormPos⟩ := normPos_3 hExpEqExpLeExp_2 hF₂ fun p hp =>
    hNZ g M p.1 p.2 hM h2 (hSubgroupElimEqBy hp)
  set p₀ := elimInProof_14 M τ z₀ with hp₀
  refine ⟨(fun q : (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)) × ℂ × ℂ =>
      (q.1.1, q.1.2, q.2.1, q.2.2)) '' (subgroupElim ×ˢ (Metric.closedBall 0 ((‖p₀‖ + 1) / m₁) ×ˢ
        Metric.closedBall 0 ((‖p₀‖ + 1) / m₂))), ?_, ?_,
    {x | (fun c => x (Sum.inl c)) ∈ O₁} ∩ Metric.ball p₀ 1, ?_, ?_⟩
  · exact (hExpEqExpLeExp_2.prod (isCompact_closedBall _ _ |>.prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    exact hSubgroupElimEqBy hq
  · refine Filter.inter_mem ?_ (Metric.ball_mem_nhds _ one_pos)
    exact (continuous_pi fun c => continuous_apply (Sum.inl c)).continuousAt.preimage_mem_nhds
      withBoundary_2
  · intro τ' z s r hτ' hx
    have h1 : s • expInProof_4 M τ' ∈ O₁ := hx.1
    have hxn : ‖elimInProof_13 M τ' z s r‖ < ‖p₀‖ + 1 := norm_lt_of_mem_ball hx.2
    obtain ⟨γ₀, linkInProof_2, hSymplecticGroup_7⟩ := hred τ' hτ'
    have hBMemSubmoduleDep := hB τ' s γ₀ hτ' linkInProof_2 hSymplecticGroup_7 h1
    have hMatrixIdentity_63 : matrixInProof_70 γ₀ τ' ∈ S₀ :=
      ⟨(hA g γ₀ linkInProof_2 τ' hτ').2.1.1, hSymplecticGroup_7, hBMemSubmoduleDep⟩
    obtain ⟨ρ, hRStrictBound, hcong⟩ := hSymplecticGroup_6 γ₀ linkInProof_2
    have hSymplecticGroupEqMulMem : ρ * γ₀ ∈ symplecticGroup (Fin g) ℤ := mul_mem (hSymplecticGroup_8 ρ hRStrictBound) linkInProof_2
    have hact : matrixInProof_70 (ρ * γ₀) τ' = matrixInProof_70 ρ (matrixInProof_70 γ₀ τ') :=
      (hA g γ₀ linkInProof_2 τ' hτ').2.2 ρ (hSymplecticGroup_8 ρ hRStrictBound)
    have hMatrixEqBy_7 : matrixInProof_70 (ρ * γ₀) τ' ∈ matrixInProof_991 := by
      rw [hact]
      exact Set.mem_iUnion₂.2 ⟨ρ, hRStrictBound, _, hMatrixIdentity_63, rfl⟩
    obtain ⟨A, mvPolynomialCastRingHom_6⟩ := complexInProof_16 (ρ * γ₀) hSymplecticGroupEqMulMem hcong τ' hτ'
    obtain ⟨μ₀, hμ₀, hValuePos_26⟩ := mvPolynomialCastRingHom_6 0
    obtain ⟨μ₁, hμ₁, hElimCexpEqBy⟩ := mvPolynomialCastRingHom_6 z
    rw [mulVec_zero] at hValuePos_26
    obtain ⟨a, b, ha, hb, μ₂, hμ₂, prodMulDistribHprod⟩ := iccNeAdd hM (hSiegelEqBy_3 _ hMatrixEqBy_7) (A *ᵥ z)
    set τ'' := matrixInProof_70 (ρ * γ₀) τ' with isSymmInProof_33
    set w : Fin g → ℂ := τ'' *ᵥ (fun j => (a j : ℂ)) + fun j => (b j : ℂ) with hw
    have hwK : (τ'', w) ∈ subgroupElim := ⟨(τ'', a, b), ⟨hMatrixEqBy_7, fun j _ => ha j, fun j _ => hb j⟩, rfl⟩
    have heq : elimInProof_13 M τ'' w (s * μ₀⁻¹) (r * μ₁⁻¹ * μ₂) = elimInProof_13 M τ' z s r := by
      funext x
      rcases x with c | c
      · have e := congrFun hValuePos_26 c
        simp only [expInProof_9, Pi.smul_apply, smul_eq_mul] at e
        simp only [elimInProof_13, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, expInProof_4,
          expInProof, e]
        field_simp
      · have e := congrFun hElimCexpEqBy c
        have e' := congrFun prodMulDistribHprod c
        simp only [expInProof_9, Pi.smul_apply, smul_eq_mul] at e e'
        simp only [elimInProof_13, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc (r * μ₁⁻¹), ← e', e]
        field_simp
    refine ⟨(τ'', w, s * μ₀⁻¹, r * μ₁⁻¹ * μ₂), ⟨((τ'', w), s * μ₀⁻¹, r * μ₁⁻¹ * μ₂),
      ⟨hwK, ?_, ?_⟩, rfl⟩, heq⟩
    · rw [mem_closedBall_zero_iff]
      refine normBoundInProof_68 hm₁ (hNormPos_2 _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact normLeElim_2 τ'' w _ _
    · rw [mem_closedBall_zero_iff]
      refine normBoundInProof_68 hm₂ (hNormPos _ hwK) (le_trans ?_ hxn.le)
      rw [← heq]
      exact normLeElim τ'' w _ _

end Arithmetic.AbelianHeights

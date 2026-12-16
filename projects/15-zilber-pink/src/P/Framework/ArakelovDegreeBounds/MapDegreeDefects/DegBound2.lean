module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.LogSum

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace MatrixDegreeCalculus
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem matrixEqAdd_9 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    logRowSupportCost (fromRows g g') = logRowSupportCost g + logRowSupportCost g' := by
  rw [logRowSupportCost, Fintype.sum_sum_type]
  rfl

theorem cardBound_11 {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    logRowSupportCost g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold logRowSupportCost
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem logBound_147 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ lamBinEntropy m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEntropy]
  · unfold lamBinEntropy
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem logBound_132 (m : ℕ) : m * Real.log 2 ≤ lamBinEntropy m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEntropy]
  · exact logBound_147 two_pos (by norm_cast; omega)

theorem logBound_122 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (maxEntryNatAbs g) ≤ Real.log q := by
  rcases (maxEntryNatAbs g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A) {S S' : A.M.Sub ι}

theorem integralIdentityLeLog_2 [DecidableEq ι] (hS : A.IsStepGenerated S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.integralMapDegreeDefect S g ≤ FiniteMassSubmoduleSystem.rank S * Real.log q + logRowSupportCost g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have hkerImpl : restrictedKernel g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    rw [← submoduleSystemIdentity_8 s g S, hs, idealEqRingHom hc' (t := 1) (by rw [MatrixDegreeCalculus.matrixIdentity_148, MatrixDegreeCalculus.oneIdentity_8]) S,
      SubmoduleSystem.Sub.comapIffValuation_4, inf_bot_eq]
    exact bot_inf_eq _
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [hkerImpl, degEqZero]
  linarith [d.rationalImage g S hS hinj, mul_le_mul_of_nonneg_left (logBound_122 hq) (FiniteMassSubmoduleSystem.valueNonneg_5 S)]

theorem integralIdentityLeCard {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsStepGenerated X) :
    d.integralMapDegreeDefect X (projLeftMatrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold ArakelovDegree.integralMapDegreeDefect
  rw [matrixEqEvalDistinct, d.directSum _ _ (SubmoduleSystem.GeneratedBy.bot ι) (comapSubmoduleSub _ hX), degEqZero, zero_add]
  linarith [d.cut X hX]

theorem integralIdentityEqLog (hS : A.IsStepGenerated S) {q : ℤ} (hq : q ≠ 0) :
    d.integralMapDegreeDefect S (q • inclRightMatrix κ ι) = FiniteMassSubmoduleSystem.rank S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (inclRightMatrix κ ι)ᵀ * inclRightMatrix κ ι = 1 := by
    ext i j
    simp [inclRightMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [integralIdentityIdentity_3 d hS hq, integralIdentityEqDeg d hsplit, evalDistinctEqBot, d.directSum _ _ (SubmoduleSystem.GeneratedBy.bot κ) hS, degEqZero]
  simp [directSumSubspace, FiniteMassSubmoduleSystem.rank_directSum, FiniteMassSubmoduleSystem.rank_bot]

theorem integralIdentityLeEvalDistinct (hS : A.IsStepGenerated S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.integralMapDegreeDefect S t ≤ FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log q + 2 * lamBinEntropy (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := integralIdentityEqDet d hS (projLeftMatrix κ ι) g
  rw [show projLeftMatrix κ ι * g = t by ext k i; simp [g, projLeftMatrix, Matrix.mul_apply]] at hmul
  have hkerImpl : d.integralMapDegreeDefect (restrictedKernel t S) g = FiniteMassSubmoduleSystem.rank (restrictedKernel t S) * Real.log q := by
    rw [integralIdentityIdentity_7 d (t' := (q : ℤ) • inclRightMatrix κ ι), integralIdentityEqLog d (subSubmoduleSystem t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (SubmoduleSystem.Sub.subIff_3.1 (SubmoduleSystem.Sub.iffIff.1 hx).2)
      refine SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.2 (SubmoduleSystem.Sub.subIff_3.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, arithmeticActionEqSum, inclRightMatrix, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S)
  have hrows := cardBound_11 (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have hv2Impl := integralIdentityLeCard d (subInProof_16 (intMatrixCast ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows hv2Impl
  linarith [integralIdentityLeLog_2 d hS hq' hs hg, logBound_132 (Fintype.card ι + Fintype.card κ),
    logBound_147 (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

theorem degBoundInProof [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.deg S + d.deg S' + A.globalImageDefect (fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have hX : A.IsStepGenerated (directSumSubspace S S') := SubmoduleSystem.GeneratedBy.directSumSubmodules hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  have hsuImpl : s * u = 1 := by
    simp [s, u, fromBlocks_multiply, ← fromBlocks_one]
  have hinj : Function.Injective u.mulVec := fun v w h => by
    simpa [mulVec_mulVec, hsuImpl] using congrArg (s *ᵥ ·) h
  have hpu : projLeftMatrix ι ι * u = fromCols 1 1 := by
    ext i (j | j) <;> simp [u, projLeftMatrix, Matrix.mul_apply]
  have himgImpl := d.rationalImage u _ hX hinj
  rw [globalImageDefect_eq_zero_of_leftInverse hsuImpl, d.directSum _ _ hS hS'] at himgImpl
  have hsup := mul_le_mul_of_nonneg_left (logBound_122 (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;>
      simp [u, h]) (FiniteMassSubmoduleSystem.valueNonneg_5 (directSumSubspace S S'))
  have hrows := cardBound_11 (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have hCutEqMin := d.cut _ (subInProof_16 (intMatrixCast ℚ u) hX)
  have hUnfoldIdentity := globalImageDefect_comp_add_restrictedKernel d hX (projLeftMatrix ι ι) u
  rw [hpu, globalImageDefect_eq_zero_of_leftInverse hsuImpl, globalImageDefect_eq_zero_of_leftInverse hsuImpl, add_zero, add_zero] at hUnfoldIdentity
  have himageInProof : firstProjection (rationalImage u (directSumSubspace S S')) = S ⊔ S' := by
    unfold firstProjection rationalImage directSumSubspace
    rw [SubmoduleSystem.Sub.hIdentity, ← MatrixDegreeCalculus.castIdentity_3, hpu, MatrixDegreeCalculus.matrixIdentity_118, MatrixDegreeCalculus.oneIdentity_8, SubmoduleSystem.Sub.directSumSubmodulesIdentity,
      SubmoduleSystem.Sub.matrixEqS, SubmoduleSystem.Sub.matrixEqS]
  have hact : ∀ x, arithmeticAction A.M.W (intMatrixCast ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i))
      fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, arithmeticActionEqSum, Fintype.sum_sum_type, Matrix.one_apply]
  have hflatImpl : flat (rationalImage u (directSumSubspace S S')) = S ⊓ S' := by
    refine SubmoduleSystem.Sub.aEqB fun y => ?_
    simp only [flat, rationalImage, directSumSubspace, SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.specIffTop, SubmoduleSystem.Sub.iffIff, SubmoduleSystem.Sub.directSumSubmodulesIffInl,
      arithmeticActionCastRingHom, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, himageInProof, hflatImpl] at hrows hCutEqMin hsup
  have h6Impl : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num),
      ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [mul_le_mul_of_nonneg_left h6Impl (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end MatrixDegreeCalculus
end ArithmeticProofFramework

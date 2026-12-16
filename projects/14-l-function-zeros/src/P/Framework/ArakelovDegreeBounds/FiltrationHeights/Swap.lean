module

public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddBound
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace FromColsCardSumTheory
open ArithmeticGaussianGeometry SubmoduleSystem.Sub Matrix
variable {A : ArithmeticGaussianGeometry} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

private theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (y : ι → A.M.W) :
    arithmeticAction A.M.W (reindexMatrix ℚ e) y = fun k => y (e.symm k) := by
  funext k
  rw [arithmeticActionEqSum, Finset.sum_eq_single (e.symm k)
    (fun i _ h => by simp [reindexMatrix, Equiv.apply_eq_iff_eq_symm_apply, h]) (by simp)]
  simp [reindexMatrix]

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  refine SubmoduleSystem.Sub.specIffTop.trans ⟨?_, fun h => ⟨_, h, by rw [arithmeticActionIdentity_15]; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [arithmeticActionIdentity_15] using hy
theorem iffEquivIdentity {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 :=
  BinaryForms.iffEquivIdentity U x
omit [Fintype ι] [Fintype ι'] in
theorem elimEqX {W : Type} (x : ι ⊕ ι' → W) :
    Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | i) <;> rfl
abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := reindexSubspace (Equiv.sumComm ι ι') X

theorem swapIdentity_2 (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (directSumSubspace S S') = directSumSubspace S' S := by
  ext x
  simp only [swap, iffSub, directSumSubmodulesIffInl]
  exact and_comm
theorem swapEqSubmoduleSystem (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥) =
      directSumSubspace S' S ⊓ SubmoduleSystem.Sub.comap (fromCols t' t) ⊥ := by
  ext x
  simp only [swap, iffSub, subMatrixEq, Submodule.mem_inf, directSumSubmodulesIffInl, submoduleSystemIffArithmeticAction, subEqBot_3,
    Submodule.mem_bot, arithmeticActionIdentity_6]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨h₂, h₁⟩, by rwa [add_comm]⟩
theorem submoduleSystemSub_6 {S : A.M.Sub ι} (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) :
    A.IsStepGenerated (S ⊓ SubmoduleSystem.Sub.comap t ⊥) :=
  submoduleSystemInf hS (comapSubmoduleSub t subInProof_21)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem fromBlocksInProof_3 {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ}
    {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : StepLogCondition_2 a N) (hb : StepLogCondition_2 b N) (hc : StepLogCondition_2 c N) (he : StepLogCondition_2 e N) :
    StepLogCondition_2 (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]
omit [Fintype ι] [Fintype κ] in
theorem matrixInProof_303 : StepLogCondition_2 (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp
omit [Fintype ι] in
theorem matrixInProof_246 [DecidableEq ι] : StepLogCondition_2 (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
theorem matrixSmulApply {g : Matrix κ ι ℚ} {N : ℝ} (hg : StepLogCondition_2 g N) (x : ℚ) :
    StepLogCondition_2 (x • g) (|(x : ℝ)| * N) := fun k i => by
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)
omit [Fintype ι] [Fintype κ] in
theorem fromColsInProof {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : StepLogCondition_2 g N) (h : N ≤ N') : StepLogCondition_2 g N' :=
  fun k i => (hg k i).trans h
theorem valuePos_66 {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : StepLogCondition_2 g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ StepLogCondition_2 g x := by
  obtain ⟨q, hq, hNatDegreeBound⟩ := exists_rat_btwn hN
  by_cases hNeInProof : Nonempty (κ × ι)
  · obtain ⟨p, -, hp⟩ := Finset.univ.exists_max_image (fun p : κ × ι => |g p.1 p.2|)
      (Finset.univ_nonempty_iff.2 hNeInProof)
    refine ⟨max q |g p.1 p.2|, lt_max_of_lt_left (by exact_mod_cast hq), ?_, fun k i => ?_⟩
    · push_cast
      exact max_le hNatDegreeBound.le (hg p.1 p.2)
    · push_cast
      exact le_max_of_le_right (by exact_mod_cast hp (k, i) (Finset.mem_univ _))
  · exact ⟨q, by exact_mod_cast hq, hNatDegreeBound.le, fun k i => (hNeInProof ⟨(k, i)⟩).elim⟩
theorem logBound_161 (m : ℕ) : m * Real.log 2 ≤ lamBinEntropy m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lamBinEntropy]
  unfold lamBinEntropy
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
theorem cardBound_11 (g : Matrix ι ι ℤ) : logRowSupportCost g ≤ lamBinEntropy (Fintype.card ι) := by
  unfold logRowSupportCost lamBinEntropy
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (2 * Fintype.card ι)) fun k _ => ?_).trans
    (by rw [Finset.card_univ, nsmul_eq_mul])
  have h₁ : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have h₂ : ∀ s : Finset ι, (1 + s.card : ℝ) ≤ 2 * Fintype.card ι := fun s => by
    have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast s.card_le_univ
    linarith
  exact Real.log_le_log (by positivity) (h₂ _)
theorem logBound_428 {g : Matrix κ ι ℚ} (hg : StepLogCondition_2 g 1) :
    Real.log (maxEntryNatAbs (matrixInProof_195 g)) ≤ Real.log (denMatrix g) := by
  have hle : maxEntryNatAbs (matrixInProof_195 g) ≤ denMatrix g := Finset.sup_le fun p _ => by
    have e : ((matrixInProof_195 g p.1 p.2 : ℤ) : ℝ) = denMatrix g * g p.1 p.2 := by
      exact_mod_cast congrFun (congrFun (matrixEqDenMatrix g) p.1) p.2
    have : (((matrixInProof_195 g p.1 p.2).natAbs : ℕ) : ℝ) ≤ denMatrix g := by
      rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _ _)
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (maxEntryNatAbs (matrixInProof_195 g)) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hle)
variable (d : ArakelovDegree A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem cardBound_107 [DecidableEq ι] (hS : A.IsStepGenerated S) {g s : Matrix ι ι ℚ} (hs : s * g = 1)
    (hg : StepLogCondition_2 g 1) :
    d.rationalMapDegreeDefect S g ≤ lamBinEntropy (Fintype.card ι) := by
  have hc : (denMatrix g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (valuePos_34 g).ne'
  have hu := matrixEqDenMatrix g
  have hK : S ⊓ SubmoduleSystem.Sub.comap g ⊥ = ⊥ := eq_bot_iff.2 fun x hx => by
    have h := congrArg (arithmeticAction A.M.W s) ((Submodule.mem_bot ℚ).1 (submoduleSystemIffArithmeticAction.1 hx.2))
    rw [arithmeticActionIdentity_4, hs, arithmeticActionEqEval, map_zero] at h
    exact (Submodule.mem_bot ℚ).2 h
  have hinj : Function.Injective (matrixInProof_195 g).mulVec := fun v w hvw => by
    have h₀ : (matrixInProof_195 g).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have h₁ : intMatrixCast ℚ (matrixInProof_195 g) *ᵥ (Int.cast ∘ (v - w)) = 0 := funext fun k => by
      have := RingHom.map_mulVec (Int.castRingHom ℚ) (matrixInProof_195 g) (v - w) k
      rw [h₀, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [hu, Matrix.smul_mulVec, smul_eq_zero_iff_right hc] at h₁
    have h₂ := congrArg (s *ᵥ ·) h₁
    simp only [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, Matrix.mulVec_zero] at h₂
    funext i
    simpa [sub_eq_zero] using congrFun h₂ i
  have himgImpl := d.rationalImage (matrixInProof_195 g) S hS hinj
  have hlg := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker g S
  rw [hK, FiniteMassSubmoduleSystem.rank_bot, add_zero] at hlg
  have differentiableOnEqExp := mul_le_mul_of_nonneg_left (logBound_428 hg) (FiniteMassSubmoduleSystem.valueNonneg_5 S)
  have hrows := cardBound_11 (matrixInProof_195 g)
  rw [ArakelovDegree.rationalMapDegreeDefect, ArakelovDegree.integralMapDegreeDefect, ArithmeticGaussianGeometry.restrictedKernel, ArithmeticGaussianGeometry.rationalImage, hu, comapSubmoduleIdentity_6 hc.isUnit, hK,
    d.degEqZero, smulMemMapSmulEq hc.isUnit, ← hlg]
  rw [ArithmeticGaussianGeometry.rationalImage, hu, smulMemMapSmulEq hc.isUnit] at himgImpl
  linarith
private theorem matrixIdentity_379 [DecidableEq ι] :
    intMatrixCast ℚ (projLeftMatrix ι ι') = fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ) := by
  ext i (j | j)
  · by_cases h : i = j
    · subst h
      simp [projLeftMatrix]
    · simp [projLeftMatrix, Matrix.one_apply, h, Ne.symm h]
  · simp [projLeftMatrix]
private theorem arithmeticActionCastRingHom (y : ι' → A.M.W) :
    arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι ι')) y = Sum.elim (0 : ι → A.M.W) y := by
  funext j
  rcases j with i | k
  · simp [arithmeticActionEqSum, inclRightMatrix]
  · rw [arithmeticActionEqSum, Finset.sum_eq_single k (fun k' _ h => by simp [inclRightMatrix, Ne.symm h]) (by simp)]
    simp [inclRightMatrix]
theorem matrixLeCard [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsStepGenerated X) :
    d.rationalMapDegreeDefect X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤
      lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  have hk : ArithmeticGaussianGeometry.restrictedKernel (projLeftMatrix ι ι') X = directSumSubspace ⊥ (ArithmeticGaussianGeometry.flat X) := by
    ext x
    simp only [ArithmeticGaussianGeometry.restrictedKernel, ArithmeticGaussianGeometry.flat, matrixIdentity_379, subMatrixEq, Submodule.mem_inf, submoduleSystemIffArithmeticAction, directSumSubmodulesIffInl,
      subEqBot_3, Submodule.mem_bot, arithmeticActionIdentity_6, arithmeticActionEqEval, arithmeticActionEqZero, add_zero, arithmeticActionCastRingHom]
    constructor
    · rintro ⟨hx, h₀⟩
      exact ⟨h₀, by rwa [← h₀, elimEqX]⟩
    · rintro ⟨h₀, hx⟩
      rw [← h₀, elimEqX] at hx
      exact ⟨hx, h₀⟩
  have hCutEqMin := d.cut X hX
  have h₂ := logBound_161 (Fintype.card (ι ⊕ ι'))
  rw [Fintype.card_sum] at hCutEqMin h₂
  rw [← matrixIdentity_379, d.integralIdentityIdentity_4 hX, ArakelovDegree.integralMapDegreeDefect, hk, d.directSum _ _ subInProof_21 (comapSubmoduleSub _ hX),
    d.degEqZero]
  have hs : ArithmeticGaussianGeometry.rationalImage (projLeftMatrix ι ι') X = ArithmeticGaussianGeometry.firstProjection X := rfl
  rw [hs]
  push_cast at hCutEqMin h₂
  linarith
theorem swapEqFromCols {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsStepGenerated X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.rationalMapDegreeDefect (swap X) (fromCols t' t) = d.rationalMapDegreeDefect X (fromCols t t') := by
  have h : (fromCols t t').submatrix (Equiv.refl κ).symm (Equiv.sumComm ι ι').symm =
      fromCols t' t := by
    ext k (j | j) <;> rfl
  rw [← h]
  exact d.submatrixIdentity_6 _ _ hX _
theorem fromColsLeCard [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.IsStepGenerated X) :
    d.rationalMapDegreeDefect X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤
      lamBinEntropy (Fintype.card ι + Fintype.card ι') := by
  rw [← swapEqFromCols d hX, Nat.add_comm]
  exact matrixLeCard d (subInProof_16 _ hX)

theorem fromColsEqSubmoduleSystem [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols t t') = d.rationalMapDegreeDefect S' t' -
      d.rationalMapDegreeDefect (directSumSubspace S S' ⊓ SubmoduleSystem.Sub.comap (fromCols t t') ⊥)
        (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← swapEqFromCols d (submoduleSystemDirectSumSubmodules hS hS'), swapIdentity_2, d.matrixEqSubmoduleSystem hS' hS t' t h, ← swapEqSubmoduleSystem,
    swapEqFromCols d (submoduleSystemSub_6 (submoduleSystemDirectSumSubmodules hS hS') _)]
private theorem fromColsIdentity_9 (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t' : Matrix κ ι' ℚ) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rationalMapDegreeDefect S' t' := by
  have h := d.matrixEqAdd_5 hS hS' (0 : Matrix Empty ι ℚ) t'
  rw [d.valueEqZero_62 hS (matrixEqBot S), zero_add] at h
  rw [← h]
  refine Eq.trans ?_ (d.submatrixIdentity_6 (Equiv.refl _) (Equiv.emptySum Empty κ) (submoduleSystemDirectSumSubmodules hS hS') _)
  congr 1
  · ext x
    rw [iffSub]
    rfl
theorem fromColsEqZero [DecidableEq ι'] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  rw [fromColsIdentity_9 d hS hS', d.matrixEqZero_11 hS']
theorem fromColsEqZero_2 [DecidableEq ι] (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← swapEqFromCols d (submoduleSystemDirectSumSubmodules hS hS'), swapIdentity_2, fromColsIdentity_9 d hS' hS, d.matrixEqZero_11 hS]
theorem mulEqSub_3 [DecidableEq ι] (hS : A.IsStepGenerated S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ SubmoduleSystem.Sub.comap (p * g) ⊥ ≤ SubmoduleSystem.Sub.comap (g - 1) ⊥) :
    d.rationalMapDegreeDefect S (p * g) = d.rationalMapDegreeDefect S g + d.rationalMapDegreeDefect (S.map g : A.M.Sub ι) p := by
  have hK := submoduleSystemSub_6 hS (p * g)
  have := d.submoduleSystemEqSub_2 hS p g
  rwa [d.huSubmoduleSystemEq hK h, d.matrixEqZero_11 hK, add_zero] at this
theorem fromColsIdentity (hS : A.IsStepGenerated S) (hS' : A.IsStepGenerated S') (t' : Matrix κ ι' ℚ) :
    d.rationalMapDegreeDefect (directSumSubspace S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.rationalMapDegreeDefect S' t' :=
  fromColsIdentity_9 d hS hS' t'
theorem fromRowsIdentity_3 (hS : A.IsStepGenerated S) (t : Matrix κ ι ℚ) :
    d.rationalMapDegreeDefect S (fromRows t (0 : Matrix κ' ι ℚ)) = d.rationalMapDegreeDefect S t := by
  have h := d.matrixEqAdd_5 hS (subInProof_21 (ι := Empty)) t (0 : Matrix κ' Empty ℚ)
  rw [d.valueEqZero_62 subInProof_21 (subEqBot_2 _), add_zero] at h
  rw [← h, ← d.submatrixIdentity_6 (Equiv.sumEmpty ι Empty).symm (Equiv.refl _) hS]
  congr 1
  · ext x
    have h₀ : (fun k : Empty => x (.inr k)) ∈ (⊥ : A.M.Sub Empty).1 :=
      (Submodule.mem_bot ℚ).2 (funext fun k => k.elim)
    rw [iffSub, directSumSubmodulesIffInl]
    exact (and_iff_left h₀).symm
  · ext (k | k) (j | j) <;> first | exact j.elim | simp
end FromColsCardSumTheory
end ArithmeticProofFramework

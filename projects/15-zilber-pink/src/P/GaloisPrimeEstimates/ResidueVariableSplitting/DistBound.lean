module
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

variable {K : Type} [Field K] (W : GaussianGeometry K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j}

theorem nodupIdentity {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} [DecidableEq σ]
    (u : σ → X) {i j : σ} (hij : i ≠ j) (hu : ∀ k, k ≠ i → k ≠ j → u k = 0) :
    ∀ l : List σ, l.Nodup →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if i ∈ l then u i else 0) ⊞₂ (if j ∈ l then u j else 0)
  | [], _ => by simp
  | a :: t, hl => by
    have ha : a ∉ t := (List.nodup_cons.1 hl).1
    have ih := nodupIdentity u hij hu t (List.nodup_cons.1 hl).2
    simp only [List.map_cons, List.foldr_cons, List.mem_cons]
    rw [ih]
    by_cases hai : a = i
    · subst hai
      have hjaImpl : j ≠ a := Ne.symm hij
      simp [ha, hjaImpl]
    · by_cases haj : a = j
      · subst haj
        have hia : i ≠ a := Ne.symm hai
        simp only [ha, hia, false_or, if_false, true_or, if_true, boxEqTop]
        exact boxMidIdentityEq _ _
      · have hia : i ≠ a := Ne.symm hai
        have hjaImpl : j ≠ a := Ne.symm haj
        simp [hu a hai haj, hia, hjaImpl]

theorem spanEqSum (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) {κ : Type} (s : Finset κ) (τ : κ → ι → ℝ≥0) :
    boxSum s (fun i => normLeBoundedContinuousFunction W Z (τ i)) = normLeBoundedContinuousFunction W Z (∑ i ∈ s, τ i) := by
  have h0 : normLeBoundedContinuousFunction W Z 0 = 0 := by simpa using spanIdentitySmulApplyEq W (Z := Z) (0 : ℝ≥0) (0 : ι → ℝ≥0)
  have key : ∀ l : List κ, (l.map fun i => normLeBoundedContinuousFunction W Z (τ i)).foldr (· ⊞₂ ·) 0 = normLeBoundedContinuousFunction W Z (l.map τ).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a t ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih, addIdentity_48 W hK hZImpl hL]
  unfold boxSum
  rw [key]
  congr 1
  exact Finset.sum_map_toList s τ

theorem singleIdentity_33 [DecidableEq ι] (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) {i j : ι} (hij : i ≠ j) :
    entropyFiltration W (pairVariables (Z i) (Z j)) = normLeBoundedContinuousFunction W Z (Pi.single i 1 + Pi.single j 1) := by
  have hR : normLeBoundedContinuousFunction W Z (Pi.single i 1 + Pi.single j 1) = entropyFiltration W (Z i) ⊞₂ entropyFiltration W (Z j) := by
    unfold normLeBoundedContinuousFunction boxSum
    rw [nodupIdentity _ hij ?_ _ (Finset.nodup_toList _)]
    · simp [Pi.single_apply, hij, Ne.symm hij]
    · intro k hki hkj
      simp [Pi.single_apply, hki, hkj]
  rw [hR]
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  have key := (entropyFiltration_pair_and_orthogonal_of_indep (W := W) (indepInProof (hDepPos_3 i) (hDepPos_3 j) (hd hij))).1
  have hvImpl : moveVar g (pairVariables (Z i) (Z j)) = pairVariables (moveVar g (Z i)) (moveVar g (Z j)) := rfl
  rw [← hvImpl, ← locIdentity g ((hL i).evalEqZero (hL j)), ← locIdentity g (hL i), ← locIdentity g (hL j), ← isometrySmulLipschitzWithEq] at key
  exact MulAction.injective g key

theorem singleIdentity_15 [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (hZImpl : MutuallyIndependent Z) (hL : ∀ j, Loc (Z j)) {κ : Type} [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    entropyFiltration W (fun ω k => Z (e k) ω) = normLeBoundedContinuousFunction W Z (∑ k, Pi.single (e k) 1) := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  have hLogBound_48 : ∀ j, Loc (moveVar g (Z j)) := fun j => (hL j).locInProof g
  have hY : MutuallyIndependent fun j => moveVar g (Z j) := ExportDependsOnTheory.keyInductionOn hDepPos_3 hd
  have hYLeS : MutuallyIndependent fun k => moveVar g (Z (e k)) :=
    ExportDependsOnTheory.keyInductionOn (fun k => hDepPos_3 (e k)) fun a b hab => hd (he.ne hab)
  have binaryPolynomialLam : entropyFiltration W (fun ω k => moveVar g (Z (e k)) ω) =
      normLeBoundedContinuousFunction W (fun j => moveVar g (Z j)) (∑ k, Pi.single (e k) 1) := by
    rw [← spanEqSum W hK hY hLogBound_48 Finset.univ,
      show entropyFiltration W (fun ω k => moveVar g (Z (e k)) ω) = normLeBoundedContinuousFunction W (fun k => moveVar g (Z (e k))) 1 from
        (yIdentity W hYLeS fun k => hLogBound_48 (e k)).symm]
    simp only [singleIdentity_17]
    unfold normLeBoundedContinuousFunction
    simp
  have logHeightInProof_10 : entropyFiltration W (fun ω k => moveVar g (Z (e k)) ω) = g • entropyFiltration W (fun ω k => Z (e k) ω) :=
    (locIdentity g (Loc.productSubmodules fun k => hL (e k))).symm
  have hMatrixGt_2 : ∀ t : ι → ℝ≥0, normLeBoundedContinuousFunction W (fun j => moveVar g (Z j)) t = g • normLeBoundedContinuousFunction W Z t := by
    intro t
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext j
    rw [smul_comm, locIdentity g (hL j)]
  refine MulAction.injective g ?_
  show g • _ = g • _
  rw [← logHeightInProof_10, ← hMatrixGt_2]
  exact binaryPolynomialLam

theorem distBound_105 (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) {Z' : ∀ j, MixedSampleSpace → Γ j} (hZZ : MutuallyIndependent fun j => pairVariables (Z j) (Z' j)) (hL : ∀ j, Loc (Z j))
    (hL' : ∀ j, Loc (Z' j)) (t : ι → ℝ≥0) :
    dist (normLeBoundedContinuousFunction W Z t) (normLeBoundedContinuousFunction W Z' t) ^ 2 ≤ ∑ j, (t j : ℝ) ^ 2 * dist (entropyFiltration W (Z j)) (entropyFiltration W (Z' j)) ^ 2 := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZZ.pairwiseGtDisjoint
  have h1 : ∀ j, DependsOn (moveVar g (Z j)) (I j : Set MixedAlphabetIndex) := fun j _ _ h => congrArg Prod.fst (hDepPos_3 j h)
  have h2 : ∀ j, DependsOn (moveVar g (Z' j)) (I j : Set MixedAlphabetIndex) := fun j _ _ h => congrArg Prod.snd (hDepPos_3 j h)
  have hLogBound_48 : ∀ j, Loc (moveVar g (Z j)) := fun j => (hL j).locInProof g
  have hLogIdentity_44 : ∀ j, Loc (moveVar g (Z' j)) := fun j => (hL' j).locInProof g
  have hBallMembership_6 : MutuallyIndependent fun j => moveVar g (Z j) := ExportDependsOnTheory.keyInductionOn h1 hd
  have hMulEqMatrix_6 : MutuallyIndependent fun j => moveVar g (Z' j) := ExportDependsOnTheory.keyInductionOn h2 hd
  have hMatrixGt_2 : ∀ V : ∀ j, MixedSampleSpace → Γ j, (∀ j, Loc (V j)) → normLeBoundedContinuousFunction W (fun j => moveVar g (V j)) t = g • normLeBoundedContinuousFunction W V t := by
    intro V hV
    unfold normLeBoundedContinuousFunction
    rw [spanIdentity_2]
    congr 1
    funext j
    rw [smul_comm, locIdentity g (hV j)]
  have hF : ∀ j, dist (entropyFiltration W (Z j)) (entropyFiltration W (Z' j)) = dist (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j))) := by
    intro j
    rw [← locIdentity g (hL j), ← locIdentity g (hL' j), _root_.dist_smul]
  rw [← _root_.dist_smul g (normLeBoundedContinuousFunction W Z t) (normLeBoundedContinuousFunction W Z' t), ← hMatrixGt_2 Z hL, ← hMatrixGt_2 Z' hL']
  simp only [hF]
  have hPowIdentity_9 : ∀ j, (t j : ℝ) * conePairing (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j))) ≤
      conePairing (entropyFiltration W (moveVar g (Z j))) (normLeBoundedContinuousFunction W (fun j => moveVar g (Z' j)) t) := by
    intro j
    have hsum : ∑ k, conePairing (entropyFiltration W (moveVar g (Z j))) (t k • entropyFiltration W (moveVar g (Z' k))) =
        (t j : ℝ) * conePairing (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j))) := by
      rw [Finset.sum_eq_single j]
      · rw [matrixIdentity_2]
      · intro k _ hkj
        rw [matrixIdentity_2, (entropyFiltration_pair_and_orthogonal_of_indep (W := W) (indepInProof (h1 j) (h2 k) (hd (Ne.symm hkj)))).2, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [← hsum]
    unfold normLeBoundedContinuousFunction
    exact matrixBound_2 _ _ _
  have hab : ∑ j, (t j : ℝ) ^ 2 * conePairing (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j))) ≤
      conePairing (normLeBoundedContinuousFunction W (fun j => moveVar g (Z j)) t) (normLeBoundedContinuousFunction W (fun j => moveVar g (Z' j)) t) := by
    have hb : ∑ j, conePairing (normLeBoundedContinuousFunction W (fun j => moveVar g (Z' j)) t) (t j • entropyFiltration W (moveVar g (Z j))) ≤
        conePairing (normLeBoundedContinuousFunction W (fun j => moveVar g (Z' j)) t) (normLeBoundedContinuousFunction W (fun j => moveVar g (Z j)) t) := by
      conv_rhs => rw [show normLeBoundedContinuousFunction W (fun j => moveVar g (Z j)) t =
        boxSum Finset.univ (fun j => t j • entropyFiltration W (moveVar g (Z j))) from rfl]
      exact matrixBound_2 _ _ _
    calc ∑ j, (t j : ℝ) ^ 2 * conePairing (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j)))
        = ∑ j, (t j : ℝ) * ((t j : ℝ) * conePairing (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j)))) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j, (t j : ℝ) * conePairing (entropyFiltration W (moveVar g (Z j))) (normLeBoundedContinuousFunction W (fun j => moveVar g (Z' j)) t) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hPowIdentity_9 j) (t j).2
      _ = ∑ j, conePairing (normLeBoundedContinuousFunction W (fun j => moveVar g (Z' j)) t) (t j • entropyFiltration W (moveVar g (Z j))) :=
          Finset.sum_congr rfl fun j _ => by rw [matrixIdentity_2, matrixIdentity]
      _ ≤ _ := hb
      _ = _ := matrixIdentity _ _
  have hna : radius (normLeBoundedContinuousFunction W (fun j => moveVar g (Z j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (moveVar g (Z j)) := by
    rw [← matrixEqPow, matrixEqAdd W hK hBallMembership_6 hLogBound_48]
  have hnb : radius (normLeBoundedContinuousFunction W (fun j => moveVar g (Z' j)) t) ^ 2 = ∑ j, (t j : ℝ) * t j * H (moveVar g (Z' j)) := by
    rw [← matrixEqPow, matrixEqAdd W hK hMulEqMatrix_6 hLogIdentity_44]
  have hr : ∀ j, (t j : ℝ) ^ 2 * dist (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j))) ^ 2 =
      (t j : ℝ) * t j * H (moveVar g (Z j)) + (t j : ℝ) * t j * H (moveVar g (Z' j)) -
        2 * ((t j : ℝ) ^ 2 * conePairing (entropyFiltration W (moveVar g (Z j))) (entropyFiltration W (moveVar g (Z' j)))) := by
    intro j
    rw [integrableOnEqIoi, radius_sq_entropyFiltration_eq_entropy (hLogBound_48 j), radius_sq_entropyFiltration_eq_entropy (hLogIdentity_44 j)]
    ring
  rw [integrableOnEqIoi, hna, hnb, Finset.sum_congr rfl fun j _ => hr j, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hab]

end ZeroFreeHalfPlane

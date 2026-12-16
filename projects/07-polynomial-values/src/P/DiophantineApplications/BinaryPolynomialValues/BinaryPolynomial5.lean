module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

namespace RootMultiplicityPosDegreeOfRenameTheory

def binaryPolynomial_44 : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := renameEquiv ℚ (Equiv.swap 0 1)

lemma binaryPolynomialIdentity_3 (z : ℚ × ℚ) : finsuppEqAdd binaryPolynomial_44 z = (z.2, z.1) := by
  simp [finsuppEqAdd, binaryPolynomial_44, ev]

lemma binaryPolynomialEqZero_2 : finsuppEqAdd binaryPolynomial_44 0 = 0 := by
  simp [binaryPolynomialIdentity_3]

lemma binaryPolynomialEqF_2 (f : BinaryPolynomial) : binaryPolynomial_44 (binaryPolynomial_44 f) = f := by
  simp only [binaryPolynomial_44, renameEquiv_apply, rename_rename]
  convert rename_id_apply f
  ext i
  simp

lemma binaryPolynomialEqTotalDegree (f : BinaryPolynomial) : (binaryPolynomial_44 f).totalDegree = f.totalDegree := by
  refine le_antisymm (totalDegree_rename_le _ _) ?_
  have h := totalDegree_rename_le (Equiv.swap (0 : Fin 2) 1) (binaryPolynomial_44 f)
  rwa [show rename (Equiv.swap (0 : Fin 2) 1) (binaryPolynomial_44 f) = f from binaryPolynomialEqF_2 f] at h

lemma binaryPolynomialEqDegreeOf (f : BinaryPolynomial) : (binaryPolynomial_44 f).degreeOf 0 = f.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
  simpa [binaryPolynomial_44] using h

lemma supportEqHeight (m : Fin 2 →₀ ℕ) : (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma totalDegreeInProof_4 {f : BinaryPolynomial} (hf : f ≠ 0) : PosTopCardEventuallyCurryIffData f 1 f.totalDegree := by
  refine ⟨fun m hm => ?_, ?_⟩
  · have h := le_totalDegree hm
    rw [supportEqHeight] at h
    simp only [wt, mul_one]
    exact_mod_cast h
  · have hNeInProof : f.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, support_eq_empty])
    obtain ⟨m, hm, h⟩ := Finset.exists_mem_eq_sup f.support hNeInProof (fun s => s.sum fun _ e => e)
    refine ⟨m, hm, ?_⟩
    rw [totalDegree, h, supportEqHeight]
    simp [wt]

lemma gNeZero_4 {g : BinaryPolynomial} {lam μ : ℚ} (h : PosTopCardEventuallyCurryIffData g lam μ) : g ≠ 0 := by
  rintro rfl
  obtain ⟨m, hm, -⟩ := h.2
  simp at hm

lemma mulIff_57 {z : ℚ × ℚ} {κ c : ℝ} :
    z ∈ SubDegLowFlagData 1 κ c ↔ 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * z.2 ∧ c < z.2 := by
  simp [SubDegLowFlagData]

lemma mulIff_64 {z : ℚ × ℚ} {a κ c : ℝ} :
    z ∈ TopIdentitySignIdentityCondition 1 a κ c ↔ |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < z.2 := by
  simp [TopIdentitySignIdentityCondition]

lemma binaryPolynomial_22 {f : BinaryPolynomial} (h : f.degreeOf 1 ≤ 1) : PrimeNeZeroCondition f arithmeticAbelianHeights_3 := by
  refine ⟨binaryPolynomial_44, 0, binaryPolynomialEqZero_2, by rw [binaryPolynomialEqDegreeOf]; exact h,
    fun c hc => ⟨0, fun t ht => ?_⟩⟩
  rw [binaryPolynomialIdentity_3]
  exact ⟨hc.le, ht.le⟩

lemma minSubsetUnion {lam : ℚ} {a κ κ' c c' : ℝ} (hκ : κ ≤ κ') (hc : c' ≤ c) (hc0 : 0 ≤ c) :
    TopIdentitySignIdentityCondition lam a κ c ⊆ TopIdentitySignIdentityCondition lam a κ' c' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg (by linarith) _)),
    hc.trans_lt h2⟩

lemma inductionOnEmptyMem_4 (hL : BinaryPolynomialCondition) (f : BinaryPolynomial) {ι : Type*} (R : Finset ι) (T : ι → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, IsHomogeneousEvalCondition_2 f (T a)) : IsHomogeneousEvalCondition_2 f (⋃ a ∈ R, T a) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    exact (hL f).1 _ _ (by simp) ((hL f).2.2 0).1
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma existsInfinitePlaceLam (hL : BinaryPolynomialCondition) (f : BinaryPolynomial) (lam : ℚ) (R : Finset ℝ)
    (h : ∀ a ∈ R, AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (IsHomogeneousEvalCondition_2 f)) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ a ∈ R, IsHomogeneousEvalCondition_2 f (TopIdentitySignIdentityCondition lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨κ, c, hκ, hc, hs⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨hBsInProof_2, caImpl, hLtInProof_12, hca, hA⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min κ hBsInProof_2, max c caImpl, lt_min hκ hLtInProof_12, lt_max_of_lt_left hc, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact (hL f).1 _ _ (minSubsetUnion (min_le_right _ _) (le_max_right _ _)
        (le_max_of_le_right hca.le)) hA
    · exact (hL f).1 _ _ (minSubsetUnion (min_le_left _ _) (le_max_left _ _)
        (le_max_of_le_left hc.le)) (hs b hb)

end RootMultiplicityPosDegreeOfRenameTheory

open RootMultiplicityPosDegreeOfRenameTheory in
theorem inrDegreeOf : FamQuantitativeCondition_3 := by
  intro hL hA hM hT hS onePosInl_2 f hf
  by_cases hspImpl : ArithmeticActionCondition f arithmeticAbelianHeights_3
  · exact Or.inr hspImpl
  left
  by_cases hd : f.degreeOf 1 ≤ 1
  · exact absurd (Or.inl (binaryPolynomial_22 hd)) hspImpl
  have hd2Impl : 2 ≤ f.degreeOf 1 := by omega
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have htop : PosTopCardEventuallyCurryIffData f 1 (f.totalDegree : ℚ) := totalDegreeInProof_4 rEqZero
  obtain ⟨realInProof_50, c1, hOneStrictBound_3, hc1, h1⟩ : AtTopHQCondition (SubDegLowFlagData 1) (IsHomogeneousEvalCondition_2 f) := by
    have hsub : AtTopHQCondition (SubDegLowFlagData 1) (· ⊆ arithmeticAbelianHeights_3) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mulIff_57] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      exact ⟨hz.1.le, by exact_mod_cast h0⟩⟩
    rcases onePosInl_2 f 1 rEqZero one_pos arithmeticAbelianHeights_3 hsub (Or.inl ⟨hf, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd h hspImpl
    · exact absurd ⟨hf, le_rfl⟩ h.1
  obtain ⟨hPowEqMulLeMulLeft, c2, hCardBound_13, hc2Impl, h2⟩ : AtTopHQCondition (SubDegLowFlagData 1) (IsHomogeneousEvalCondition_2 (binaryPolynomial_44 f)) := by
    have hg0 : binaryPolynomial_44 f ≠ 0 := by
      intro h
      exact rEqZero (by simpa using congrArg binaryPolynomial_44.symm h)
    have hgd : 3 ≤ (binaryPolynomial_44 f).totalDegree := by rwa [binaryPolynomialEqTotalDegree]
    have hsub : AtTopHQCondition (SubDegLowFlagData 1) (· ⊆ finsuppEqAdd binaryPolynomial_44 ⁻¹' arithmeticAbelianHeights_3) := ⟨1, 1, one_pos, one_pos, fun z hz => by
      rw [mulIff_57] at hz
      have h0 : (0 : ℝ) ≤ z.2 := by linarith [hz.2.2]
      rw [Set.mem_preimage, binaryPolynomialIdentity_3]
      exact ⟨by exact_mod_cast h0, hz.1.le⟩⟩
    rcases onePosInl_2 _ 1 hg0 one_pos _ hsub (Or.inl ⟨hgd, le_rfl⟩) with h | h | h
    · exact h
    · exact absurd ((hT binaryPolynomial_44 f arithmeticAbelianHeights_3 binaryPolynomialEqZero_2).2.2.2.2.2.1 h) hspImpl
    · exact absurd ⟨hgd, le_rfl⟩ h.1
  have h2' : IsHomogeneousEvalCondition_2 f (finsuppEqAdd binaryPolynomial_44 '' SubDegLowFlagData 1 hPowEqMulLeMulLeft c2) :=
    (hT binaryPolynomial_44 f (SubDegLowFlagData 1 hPowEqMulLeMulLeft c2) binaryPolynomialEqZero_2).2.2.2.2.2.2
      (fun z => ⟨(z.2, z.1), by simp [binaryPolynomialIdentity_3]⟩) h2
  set p := (cardGt_3 f 1 (f.totalDegree : ℚ)).map (algebraMap ℚ ℝ)
  set R := p.roots.toFinset.filter (fun a => 0 < a ∧ 0 < finInf f 1 (f.totalDegree : ℚ) a) with hR
  have hNsmulMemIdentity : ∀ a : ℝ, 0 < a → 0 < finInf f 1 (f.totalDegree : ℚ) a → a ∈ R := by
    intro a ha hm
    have hm' := hm
    simp only [finInf] at hm'
    rw [Polynomial.rootMultiplicity_pos'] at hm'
    rw [hR, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots']
    exact ⟨hm', ha, hm⟩
  have hByIdentity_544 : ∀ a ∈ R, AtTopHQCondition (TopIdentitySignIdentityCondition 1 a) (IsHomogeneousEvalCondition_2 f) := by
    intro a ha
    obtain ⟨-, ha0, hm⟩ := Finset.mem_filter.1 ha
    have hsub : AtTopHQCondition (TopIdentitySignIdentityCondition 1 a) (· ⊆ arithmeticAbelianHeights_3) := ⟨a / 2, 1, by positivity, one_pos, fun z hz => by
      rw [mulIff_64] at hz
      have h' := (abs_le.1 hz.1).1
      have hvImpl : (0 : ℝ) < z.2 := by linarith [hz.2]
      have hav : 0 < a / 2 * (z.2 : ℝ) := by positivity
      have hu : (0 : ℝ) ≤ z.1 := by linarith
      exact ⟨by exact_mod_cast hu, by exact_mod_cast hvImpl.le⟩⟩
    rcases hS f 1 _ a arithmeticAbelianHeights_3 htop one_pos ha0 hm hsub hf hd2Impl (Or.inl le_rfl)
      (fun g n ν hg hn _ _ => onePosInl_2 g n (gNeZero_4 hg) (by exact_mod_cast hn)) with h | h
    · exact h
    · exact absurd h hspImpl
  obtain ⟨hMulEqLeMulOfPosRight, c3Impl, leMulOfPosLeft_2, hc3, h3⟩ := existsInfinitePlaceLam hL f 1 R hByIdentity_544
  have h3Impl : IsHomogeneousEvalCondition_2 f (⋃ a ∈ R, TopIdentitySignIdentityCondition 1 a hMulEqLeMulOfPosRight c3Impl) := inductionOnEmptyMem_4 hL f R _ h3
  set A : ℚ := (⌈1 / hPowEqMulLeMulLeft⌉₊ : ℚ) with hAEqAdd
  have hA1 : 1 / hPowEqMulLeMulLeft ≤ (A : ℝ) := by
    rw [hAEqAdd, Rat.cast_natCast]
    exact Nat.le_ceil _
  have hA0Impl : (0 : ℝ) ≤ A := by
    rw [hAEqAdd, Rat.cast_natCast]
    positivity
  have hκ : 0 < min realInProof_50 hMulEqLeMulOfPosRight := lt_min hOneStrictBound_3 leMulOfPosLeft_2
  obtain ⟨ofNatCond, hc4Impl, hdom⟩ := hA f 1 _ (min realInProof_50 hMulEqLeMulOfPosRight) A htop one_pos hκ
  have h4 : IsHomogeneousEvalCondition_2 f
      (SubDegLowFlagData 1 A ofNatCond \ (SubDegLowFlagData 1 (min realInProof_50 hMulEqLeMulOfPosRight) ofNatCond ∪ TopIdentityCondition f 1 f.totalDegree (min realInProof_50 hMulEqLeMulOfPosRight) ofNatCond)) := by
    refine hM f _ hdom (fun z hz => ?_) hf hd2Impl (Or.inr ⟨A, fun z hz => ?_⟩)
    · have hz' := mulIff_57.1 hz.1
      have hvImpl : (0 : ℝ) < z.2 := by linarith [hz'.2.2]
      exact ⟨hz'.1, by exact_mod_cast hvImpl⟩
    · have hz' := (mulIff_57.1 hz.1).2.1
      exact_mod_cast hz'
  set n : ℕ := ⌈max (max c1 c2) (max c3Impl ofNatCond)⌉₊
  have hnr : max (max c1 c2) (max c3Impl ofNatCond) ≤ (n : ℝ) := Nat.le_ceil _
  have hn1 : c1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnr
  have hn2 : c2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnr
  have hn3 : c3Impl ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnr
  have hLeTransIdentity : ofNatCond ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnr
  have hcov : arithmeticAbelianHeights_3 ⊆ {z : ℚ × ℚ | |z.1| ≤ n} ∪ {z | |z.2| ≤ n} ∪ SubDegLowFlagData 1 realInProof_50 c1 ∪
      finsuppEqAdd binaryPolynomial_44 '' SubDegLowFlagData 1 hPowEqMulLeMulLeft c2 ∪
      (SubDegLowFlagData 1 A ofNatCond \ (SubDegLowFlagData 1 (min realInProof_50 hMulEqLeMulOfPosRight) ofNatCond ∪ TopIdentityCondition f 1 f.totalDegree (min realInProof_50 hMulEqLeMulOfPosRight) ofNatCond)) ∪
      ⋃ a ∈ R, TopIdentitySignIdentityCondition 1 a hMulEqLeMulOfPosRight c3Impl := by
    rintro z ⟨hu, hvImpl⟩
    simp only [Set.mem_union]
    by_cases hu' : z.1 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (show |z.1| ≤ n by rwa [abs_of_nonneg hu])))))
    by_cases hv' : z.2 ≤ n
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (show |z.2| ≤ n by rwa [abs_of_nonneg hvImpl])))))
    have valueNeZero_14 : (n : ℝ) < z.1 := by exact_mod_cast not_le.1 hu'
    have hVrEqExp : (n : ℝ) < z.2 := by exact_mod_cast not_le.1 hv'
    have hu0 : (0 : ℝ) < z.1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hv0Impl : (0 : ℝ) < z.2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    by_cases h31 : (z.1 : ℝ) ≤ realInProof_50 * z.2
    · exact Or.inl (Or.inl (Or.inl (Or.inr
        (mulIff_57.2 ⟨by exact_mod_cast hu0, h31, by linarith⟩))))
    by_cases h42 : (z.2 : ℝ) ≤ hPowEqMulLeMulLeft * z.1
    · refine Or.inl (Or.inl (Or.inr ⟨(z.2, z.1),
        mulIff_57.2 ⟨by exact_mod_cast hv0Impl, h42, by simp; linarith⟩,
        by simp [binaryPolynomialIdentity_3]⟩))
    by_cases hTendstoEqBy : z ∈ TopIdentityCondition f 1 f.totalDegree (min realInProof_50 hMulEqLeMulOfPosRight) ofNatCond
    · obtain ⟨a, ha, hm, hza⟩ := hTendstoEqBy
      rw [mulIff_64] at hza
      refine Or.inr (Set.mem_iUnion₂.2 ⟨a, hNsmulMemIdentity a ha hm, mulIff_64.2 ⟨?_, by linarith⟩⟩)
      exact hza.1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hv0Impl.le)
    · refine Or.inl (Or.inr ⟨mulIff_57.2 ⟨by exact_mod_cast hu0, ?_, by linarith⟩, ?_⟩)
      · have hk : 1 ≤ (A : ℝ) * hPowEqMulLeMulLeft := by rwa [div_le_iff₀ hCardBound_13] at hA1
        have hlt : hPowEqMulLeMulLeft * (z.1 : ℝ) < z.2 := lt_of_not_ge h42
        calc (z.1 : ℝ) ≤ (A * hPowEqMulLeMulLeft) * z.1 := le_mul_of_one_le_left hu0.le hk
          _ = A * (hPowEqMulLeMulLeft * z.1) := by ring
          _ ≤ A * z.2 := mul_le_mul_of_nonneg_left hlt.le hA0Impl
      · rintro (hz | hz)
        · have hz' := (mulIff_57.1 hz).2.1
          have : (min realInProof_50 hMulEqLeMulOfPosRight) * (z.2 : ℝ) ≤ realInProof_50 * z.2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hv0Impl.le
          exact h31 (by linarith)
        · exact hTendstoEqBy hz
  refine (hL f).1 _ _ hcov ?_
  exact (hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _ ((hL f).2.1 _ _
    ((hL f).2.2 n).1 ((hL f).2.2 n).2) h1) h2') h4) h3Impl

end Arithmetic.Deduction.BinaryValues

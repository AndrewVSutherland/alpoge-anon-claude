module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

namespace Hl'lRootMultiplicityPosTheory

lemma lamInclusion_2 {lam : ℚ} {κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    SubDegLowFlagData lam κ c ⊆ SubDegLowFlagData lam κ₁ c₁ := by
  rintro z ⟨h1, h2, h3⟩
  have hvImpl : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg hvImpl.le _)), by linarith⟩

lemma lamInclusion_3 {lam : ℚ} {a κ κ₁ c c₁ : ℝ} (hκ : κ ≤ κ₁) (hc : c₁ ≤ c) (hc₁ : 0 ≤ c₁) :
    TopIdentitySignIdentityCondition lam a κ c ⊆ TopIdentitySignIdentityCondition lam a κ₁ c₁ := by
  rintro z ⟨h1, h2⟩
  have hvImpl : 0 < (z.2 : ℝ) := by linarith
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg hvImpl.le _)), by linarith⟩

lemma lamInclusion {lam mvPolynomialInProof_1020 : ℚ} {κ c : ℝ} (hl : mvPolynomialInProof_1020 ≤ lam) (hκ : 0 ≤ κ) (hc : 1 ≤ c) :
    SubDegLowFlagData mvPolynomialInProof_1020 κ c ⊆ SubDegLowFlagData lam κ c := by
  rintro z ⟨h1, h2, h3⟩
  have hvImpl : 1 ≤ (z.2 : ℝ) := by linarith
  refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hκ), h3⟩
  exact Real.rpow_le_rpow_of_exponent_le hvImpl (by exact_mod_cast hl)

lemma maxLtMaxOfLtLeftSubset {lam mvPolynomialInProof_1020 : ℚ} {S : Set (ℚ × ℚ)} (hl : mvPolynomialInProof_1020 ≤ lam) (h : AtTopHQCondition (SubDegLowFlagData lam) (· ⊆ S)) :
    AtTopHQCondition (SubDegLowFlagData mvPolynomialInProof_1020) (· ⊆ S) := by
  obtain ⟨κ, c, hκ, hc, hS⟩ := h
  refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
  exact (lamInclusion hl hκ.le (le_max_right _ _)).trans
    ((lamInclusion_2 le_rfl (le_max_left _ _) hc.le).trans hS)

lemma xLePow_57 {d : ℝ} (hd : 0 < d) (X : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ v : ℝ, c ≤ v → X ≤ v ^ d := by
  refine ⟨max 1 (max X 0 ^ d⁻¹), le_max_left _ _, fun v hvImpl => ?_⟩
  have h0 : 0 ≤ max X 0 ^ d⁻¹ := Real.rpow_nonneg (le_max_right _ _) _
  calc X ≤ max X 0 := le_max_left _ _
    _ = (max X 0 ^ d⁻¹) ^ d := (Real.rpow_inv_rpow (le_max_right _ _) hd.ne').symm
    _ ≤ v ^ d := Real.rpow_le_rpow h0 ((le_max_right _ _).trans hvImpl) hd.le

lemma infinitePlaceLamSubset {lam mvPolynomialInProof_1020 : ℚ} {a : ℝ} {S : Set (ℚ × ℚ)} (hl : mvPolynomialInProof_1020 < lam) (ha : 0 < a)
    (h : AtTopHQCondition (SubDegLowFlagData lam) (· ⊆ S)) : AtTopHQCondition (TopIdentitySignIdentityCondition mvPolynomialInProof_1020 a) (· ⊆ S) := by
  obtain ⟨infinitePlaceInProof, c₀, hInfinitePlaceNonneg, hc₀, hS⟩ := h
  obtain ⟨c₁, hc₁, hvImpl⟩ := xLePow_57 (d := (lam : ℝ) - mvPolynomialInProof_1020) (by
    have : (mvPolynomialInProof_1020 : ℝ) < lam := by exact_mod_cast hl
    linarith) (3 * a / (2 * infinitePlaceInProof))
  refine ⟨a / 2, max c₀ c₁, by positivity, lt_max_of_lt_left hc₀, ?_⟩
  refine Set.Subset.trans ?_ hS
  rintro z ⟨h1, h2⟩
  have hMulNeZeroDistinct_2 := le_max_left c₀ c₁
  have hMaxEqLeTrans_3 := le_max_right c₀ c₁
  have hValuationEqZeroLtIff_3 : 0 < (z.2 : ℝ) := by linarith
  have hp : 0 < (z.2 : ℝ) ^ (mvPolynomialInProof_1020 : ℝ) := Real.rpow_pos_of_pos hValuationEqZeroLtIff_3 _
  have hsplit :
      (z.2 : ℝ) ^ (lam : ℝ) = (z.2 : ℝ) ^ (mvPolynomialInProof_1020 : ℝ) * (z.2 : ℝ) ^ ((lam : ℝ) - mvPolynomialInProof_1020) := by
    rw [← Real.rpow_add hValuationEqZeroLtIff_3]
    congr 1
    ring
  have hX := hvImpl (z.2 : ℝ) (by linarith)
  have hX' : 3 * a / 2 ≤ infinitePlaceInProof * (z.2 : ℝ) ^ ((lam : ℝ) - mvPolynomialInProof_1020) := by
    have e : 3 * a / 2 = infinitePlaceInProof * (3 * a / (2 * infinitePlaceInProof)) := by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hX hInfinitePlaceNonneg.le
  obtain ⟨h2aImpl, h2b⟩ := abs_le.mp h1
  refine ⟨?_, ?_, by linarith⟩
  · have : (0 : ℝ) < z.1 := by nlinarith
    exact_mod_cast this
  · rw [hsplit]
    nlinarith

abbrev binaryPolynomial_53 : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial := renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)

lemma renameEquivEqSwap (z : ℚ × ℚ) : finsuppEqAdd binaryPolynomial_53 z = (z.2, z.1) := by
  simp [finsuppEqAdd, ev, binaryPolynomial_53, Equiv.swap_apply_left, Equiv.swap_apply_right]

lemma binaryPolynomialDegreeOfRenameOf {f : BinaryPolynomial} {lam : ℚ} {S : Set (ℚ × ℚ)} (hlam : 0 < lam)
    (hS : AtTopHQCondition (SubDegLowFlagData lam) (· ⊆ S)) (hd : f.degreeOf 1 ≤ 1) : PrimeNeZeroCondition f S := by
  obtain ⟨κ, c₀, hκ, hc₀, hsub⟩ := hS
  refine ⟨binaryPolynomial_53, 0, ?_, ?_, ?_⟩
  · rw [renameEquivEqSwap]
    rfl
  · have h := degreeOf_rename_of_injective (p := f) (Equiv.swap (0 : Fin 2) 1).injective 1
    rw [Equiv.swap_apply_right] at h
    simpa [binaryPolynomial_53, h] using hd
  · intro c hc
    obtain ⟨c₁, hc₁, hvImpl⟩ := xLePow_57 (d := (lam : ℝ)) (by exact_mod_cast hlam) (c / κ)
    refine ⟨(⌈max c₀ c₁⌉₊ : ℚ), fun t ht => hsub ?_⟩
    rw [renameEquivEqSwap]
    have ht' : max c₀ c₁ < (t : ℝ) := by
      have h1 : max c₀ c₁ ≤ (⌈max c₀ c₁⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈max c₀ c₁⌉₊ : ℚ) : ℝ) < (t : ℝ) := by exact_mod_cast ht
      push_cast at h2
      linarith
    have hX := hvImpl (t : ℝ) (by linarith [le_max_right c₀ c₁])
    refine ⟨hc, ?_, by linarith [le_max_left c₀ c₁]⟩
    rw [div_le_iff₀ hκ] at hX
    linarith

lemma inductionOnEmptyMem_4 (hL : BinaryPolynomialCondition) {f : BinaryPolynomial} (R : Finset ℝ) (T : ℝ → Set (ℚ × ℚ))
    (h : ∀ a ∈ R, IsHomogeneousEvalCondition_2 f (T a)) : IsHomogeneousEvalCondition_2 f {z | ∃ a ∈ R, z ∈ T a} := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine (hL f).1 _ _ ?_ ((hL f).2.2 0).1
    rintro z ⟨a, ha, -⟩
    simp at ha
  | insert a R ha ih =>
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))
    rintro z ⟨b, hb, hz⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl hz
    · exact Or.inr ⟨b, hb, hz⟩

lemma existsInfinitePlaceLam (hL : BinaryPolynomialCondition) {f : BinaryPolynomial} {lam : ℚ} (R : Finset ℝ)
    (h : ∀ a ∈ R, AtTopHQCondition (TopIdentitySignIdentityCondition lam a) (IsHomogeneousEvalCondition_2 f)) : ∃ infinitePlaceInProof c₀ : ℝ, 0 < infinitePlaceInProof ∧ 1 ≤ c₀ ∧
      ∀ κ c : ℝ, κ ≤ infinitePlaceInProof → c₀ ≤ c → ∀ a ∈ R, IsHomogeneousEvalCondition_2 f (TopIdentitySignIdentityCondition lam a κ c) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, le_rfl, fun _ _ _ _ a ha => by simp at ha⟩
  | insert a R ha ih =>
    obtain ⟨κ₁, c₁, hκ₁, hc₁, h₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨κ₂, c₂, hκ₂, hc₂, h₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨min κ₁ κ₂, max c₁ c₂, lt_min hκ₁ hκ₂, le_max_of_le_right hc₂, fun κ c hκ hc b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hL f).1 _ _ (lamInclusion_3 (hκ.trans (min_le_left _ _))
        ((le_max_left _ _).trans hc) hc₁.le) h₁
    · exact h₂ κ c (hκ.trans (min_le_right _ _)) ((le_max_right _ _).trans hc) b hb

lemma hl'lInProof {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hd : PerfectFieldIdealCondition f S') :
    PerfectFieldIdealCondition f S := by
  obtain ⟨c, hc, hd⟩ := hd
  exact ⟨c, hc, fun z hz => hd z (h hz)⟩

lemma inrMax (hM : BinaryPolynomialTotalDegreeCondition_3) {f : BinaryPolynomial} {lam : ℚ} {κ c : ℝ} {D : Set (ℚ × ℚ)}
    (h3 : 3 ≤ f.totalDegree) (h1 : 2 ≤ f.degreeOf 1) (hLamLeDegreeOf : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0)
    (hc : 1 ≤ c) (hD : D ⊆ SubDegLowFlagData lam κ c) (hdom : PerfectFieldIdealCondition f D) : IsHomogeneousEvalCondition_2 f D := by
  refine hM f D hdom (fun z hz => ⟨(hD hz).1, ?_⟩) h3 h1 ?_
  · have := (hD hz).2.2
    have : (0 : ℝ) < z.2 := by linarith
    exact_mod_cast this
  · rcases hLamLeDegreeOf with hl | h0
    · refine Or.inr ⟨(⌈max κ 0⌉₊ : ℚ), fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hD hz
      have hvImpl : 1 ≤ (z.2 : ℝ) := by linarith
      have hpowImpl : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hvImpl (show (lam : ℝ) ≤ 1 by exact_mod_cast hl)
      have hκ : max κ 0 ≤ (⌈max κ 0⌉₊ : ℝ) := Nat.le_ceil _
      have key : (z.1 : ℝ) ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := by
        calc (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) := h2
          _ ≤ max κ 0 * (z.2 : ℝ) ^ (lam : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
          _ ≤ max κ 0 * z.2 := mul_le_mul_of_nonneg_left hpowImpl (le_max_right _ _)
          _ ≤ (⌈max κ 0⌉₊ : ℝ) * z.2 := mul_le_mul_of_nonneg_right hκ (by linarith)
      exact_mod_cast key
    · exact Or.inl h0

def aevalIdentity_13 (f : BinaryPolynomial) (lam μ : ℚ) : Finset ℝ :=
  ((cardGt_3 f lam μ).map (algebraMap ℚ ℝ)).roots.toFinset.filter (fun a => 0 < a)

lemma aMemAevalIdentity_3 {f : BinaryPolynomial} {lam μ : ℚ} {a : ℝ} (ha : 0 < a) (hm : 0 < finInf f lam μ a) :
    a ∈ aevalIdentity_13 f lam μ := by
  rw [finInf, Polynomial.rootMultiplicity_pos'] at hm
  simp only [aevalIdentity_13, Finset.mem_filter, Multiset.mem_toFinset]
  exact ⟨Polynomial.mem_roots'.mpr hm, ha⟩

lemma finInfPos_2 {f : BinaryPolynomial} {lam μ : ℚ} {a : ℝ} (ha : a ∈ aevalIdentity_13 f lam μ) :
    0 < a ∧ 1 ≤ finInf f lam μ a := by
  simp only [aevalIdentity_13, Finset.mem_filter, Multiset.mem_toFinset] at ha
  refine ⟨ha.2, ?_⟩
  rw [finInf, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Polynomial.rootMultiplicity_pos']
  exact Polynomial.mem_roots'.mp ha.1

lemma finInfLeCardGt (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) :
    finInf f lam μ a ≤ (cardGt_3 f lam μ).natDegree := by
  classical
  rw [finInf, ← Polynomial.count_roots, ← Polynomial.natDegree_map (algebraMap ℚ ℝ)]
  exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)

lemma lamInProof_74 (hL : BinaryPolynomialCondition) (hN : BinaryPolynomialLamCondition_5) (hM : BinaryPolynomialTotalDegreeCondition_3) (hT : BinaryPolynomialLamCondition_7)
    {f : BinaryPolynomial} {lam μ : ℚ} (htop : PosTopCardEventuallyCurryIffData f lam μ) (hlam : 0 < lam)
    (binaryPolynomial_62 : ∀ (g : BinaryPolynomial) (l ν : ℚ), PosTopCardEventuallyCurryIffData g l ν → 0 < l →
      (cardGt_3 g l ν).natTrailingDegree < (cardGt_3 f lam μ).natTrailingDegree → LamTotalDegreeCondition g l)
    (binaryPolynomial_61 : ∀ (g : BinaryPolynomial) (n : ℕ) (ν : ℚ), PosTopCardEventuallyCurryIffData g n ν → 1 ≤ n →
      (cardGt_3 g n ν).natTrailingDegree = (cardGt_3 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        LamTotalDegreeCondition g n)
    {S : Set (ℚ × ℚ)} (hS : AtTopHQCondition (SubDegLowFlagData lam) (· ⊆ S))
    (hsub : (3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ SubringOrderExponentTestData S)
    (h3 : 3 ≤ f.totalDegree) (hd1Impl : 2 ≤ f.degreeOf 1) (hLamLeDegreeOf : lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) :
    AtTopHQCondition (SubDegLowFlagData lam) (IsHomogeneousEvalCondition_2 f) ∨ ArithmeticActionCondition f S := by
  by_cases hspImpl : ArithmeticActionCondition f S
  · exact Or.inr hspImpl
  left
  rcases hN f lam μ htop hlam with
    ⟨A, κ, c, hκ, hc, hdom⟩ | ⟨mvPolynomialInProof_1020, μ', hValueNeZero_41, hl'l, htop', coeffInProof_54, ringKrullDimInProof, κ, hκ, hκ'⟩
  · refine ⟨κ, max c 1, hκ, lt_max_of_lt_left hc, ?_⟩
    have hD : IsHomogeneousEvalCondition_2 f (SubDegLowFlagData lam κ (max c 1) ∩ {z | A < z.1}) :=
      inrMax hM h3 hd1Impl hLamLeDegreeOf (le_max_right _ _) Set.inter_subset_left
        (hl'lInProof
          (Set.inter_subset_inter_left _ (lamInclusion_2 le_rfl (le_max_left _ _) hc.le)) hdom)
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hD ((hL f).2.2 A).1)
    intro z hz
    by_cases hA : A < z.1
    · exact Or.inl ⟨hz, hA⟩
    · right
      change |z.1| ≤ A
      rw [abs_of_pos hz.1]
      exact le_of_not_gt hA
  ·
    have hDegreeOfEqImpLeft : mvPolynomialInProof_1020 ≤ 1 ∨ 2 ≤ f.degreeOf 0 := hLamLeDegreeOf.imp_left fun h => hl'l.le.trans h
    obtain ⟨κ₁, c₁, hκ₁, hc₁, hHl'l⟩ : AtTopHQCondition (SubDegLowFlagData mvPolynomialInProof_1020) (IsHomogeneousEvalCondition_2 f) := by
      have hsubImpl : (3 ≤ f.totalDegree ∧ mvPolynomialInProof_1020 ≤ 1) ∨ SubringOrderExponentTestData S :=
        hsub.imp_left fun h => ⟨h.1, hl'l.le.trans h.2⟩
      rcases binaryPolynomial_62 f mvPolynomialInProof_1020 μ' htop' hValueNeZero_41 ringKrullDimInProof S (maxLtMaxOfLtLeftSubset hl'l.le hS) hsubImpl with h | h | h
      · exact h
      · exact absurd h hspImpl
      · exfalso
        rcases hLamLeDegreeOf with h' | h'
        · exact h.1 ⟨h3, hl'l.le.trans h'⟩
        · omega
    have hR : ∀ a ∈ aevalIdentity_13 f mvPolynomialInProof_1020 μ', AtTopHQCondition (TopIdentitySignIdentityCondition mvPolynomialInProof_1020 a) (IsHomogeneousEvalCondition_2 f) := by
      intro a ha
      obtain ⟨ha0, hk⟩ := finInfPos_2 ha
      have zeroLeCardDistinct : finInf f mvPolynomialInProof_1020 μ' a ≤ (cardGt_3 f lam μ).natTrailingDegree :=
        coeffInProof_54 ▸ finInfLeCardGt f mvPolynomialInProof_1020 μ' a
      refine (hT f mvPolynomialInProof_1020 μ' a S htop' hValueNeZero_41 ha0 hk (infinitePlaceLamSubset hl'l ha0 hS) h3 hd1Impl hDegreeOfEqImpLeft
        fun g n ν eqnCutSubIff hn htrImpl aMemB => ?_).resolve_right hspImpl
      rcases lt_or_eq_of_le zeroLeCardDistinct with hlt | heq
      · exact binaryPolynomial_62 g n ν eqnCutSubIff (by exact_mod_cast hn) (htrImpl ▸ hlt)
      · rcases aMemB with hn' | hlt'
        · exact binaryPolynomial_61 g n ν eqnCutSubIff hn (htrImpl.trans heq) (hn' ▸ hl'l)
        · exfalso
          rw [coeffInProof_54] at hlt'
          omega
    obtain ⟨κ₂, c₂, hκ₂, hc₂, hAevalIdentity_241⟩ := existsInfinitePlaceLam hL (aevalIdentity_13 f mvPolynomialInProof_1020 μ') hR
    obtain ⟨c, hc, hdom⟩ := hκ' (min κ₁ κ₂) (lt_min hκ₁ hκ₂)
    set κ' := min κ₁ κ₂ with minInProof_42
    set c' := max (max c c₁) c₂ with algebraMapInProof_190
    have hMaxEqLeMaxLeft : c ≤ c' := (le_max_left _ _).trans (le_max_left _ _)
    have hLeMaxRightIdentity_29 : c₁ ≤ c' := (le_max_right _ _).trans (le_max_left _ _)
    have hLeMaxRightIdentity_26 : c₂ ≤ c' := le_max_right _ _
    have hOneBound_45 : 1 ≤ c' := hc₂.trans hLeMaxRightIdentity_26
    refine ⟨κ, c', hκ, by linarith, ?_⟩
    have hDs :
        IsHomogeneousEvalCondition_2 f ((SubDegLowFlagData lam κ c \ (SubDegLowFlagData mvPolynomialInProof_1020 κ' c ∪ TopIdentityCondition f mvPolynomialInProof_1020 μ' κ' c)) ∩ SubDegLowFlagData lam κ c') :=
      inrMax hM h3 hd1Impl hLamLeDegreeOf hOneBound_45 Set.inter_subset_right
        (hl'lInProof Set.inter_subset_left hdom)
    have hTs : IsHomogeneousEvalCondition_2 f {z | ∃ a ∈ aevalIdentity_13 f mvPolynomialInProof_1020 μ', z ∈ TopIdentitySignIdentityCondition mvPolynomialInProof_1020 a κ' c'} :=
      inductionOnEmptyMem_4 hL _ _ fun a ha => hAevalIdentity_241 κ' c' (min_le_right _ _) hLeMaxRightIdentity_26 a ha
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ hDs ((hL f).2.1 _ _ hHl'l hTs))
    intro z hz
    by_cases hH : z ∈ SubDegLowFlagData mvPolynomialInProof_1020 κ' c
    · right; left
      obtain ⟨h1, h2, -⟩ := hH
      have hvImpl : 0 < (z.2 : ℝ) := by linarith [hz.2.2]
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg hvImpl.le _)), by linarith [hz.2.2]⟩
    by_cases submoduleMatrix_216 : z ∈ TopIdentityCondition f mvPolynomialInProof_1020 μ' κ' c
    · right; right
      obtain ⟨a, ha, hm, ht⟩ := submoduleMatrix_216
      exact ⟨a, aMemAevalIdentity_3 ha hm, ht.1, hz.2.2⟩
    · left
      exact ⟨⟨lamInclusion_2 le_rfl hMaxEqLeMaxLeft hc.le hz, fun h => h.elim hH submoduleMatrix_216⟩, hz⟩

lemma polynomialIdentity_2 (hL : BinaryPolynomialCondition) (hN : BinaryPolynomialLamCondition_5) (hM : BinaryPolynomialTotalDegreeCondition_3) (hD : BinaryPolynomialTotalDegreeCondition_4) (hT : BinaryPolynomialLamCondition_7)
    {f : BinaryPolynomial} {lam μ : ℚ} (htop : PosTopCardEventuallyCurryIffData f lam μ) (hlam : 0 < lam)
    (binaryPolynomial_62 : ∀ (g : BinaryPolynomial) (l ν : ℚ), PosTopCardEventuallyCurryIffData g l ν → 0 < l →
      (cardGt_3 g l ν).natTrailingDegree < (cardGt_3 f lam μ).natTrailingDegree → LamTotalDegreeCondition g l)
    (binaryPolynomial_61 : ∀ (g : BinaryPolynomial) (n : ℕ) (ν : ℚ), PosTopCardEventuallyCurryIffData g n ν → 1 ≤ n →
      (cardGt_3 g n ν).natTrailingDegree = (cardGt_3 f lam μ).natTrailingDegree → (n : ℚ) < lam →
        LamTotalDegreeCondition g n) :
    LamTotalDegreeCondition f lam := by
  intro S hS hsub
  by_cases hd1Impl : f.degreeOf 1 ≤ 1
  · exact Or.inr (Or.inl (Or.inl (binaryPolynomialDegreeOfRenameOf hlam hS hd1Impl)))
  have hFinrankEqFinrankPos : 2 ≤ f.degreeOf 1 := by omega
  by_cases hA : 3 ≤ f.totalDegree ∧ lam ≤ 1
  · rcases lamInProof_74 hL hN hM hT htop hlam binaryPolynomial_62 binaryPolynomial_61 hS hsub hA.1 hFinrankEqFinrankPos (Or.inl hA.2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hW : SubringOrderExponentTestData S := hsub.resolve_left hA
  by_cases h0 : f.degreeOf 0 ≤ 1
  · exact Or.inr (Or.inr ⟨hA, h0⟩)
  by_cases h2 : f.totalDegree ≤ 2
  · rcases hD f S h2 hW with h | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr ⟨hA, h⟩)
  rcases lamInProof_74 hL hN hM hT htop hlam binaryPolynomial_62 binaryPolynomial_61 hS hsub (by omega) hFinrankEqFinrankPos (Or.inr (by omega)) with
    h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

lemma logBound_82 {f : BinaryPolynomial} (hf : f ≠ 0) (lam : ℚ) : ∃ μ, PosTopCardEventuallyCurryIffData f lam μ := by
  have hNeInProof : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (wt lam) hNeInProof
  exact ⟨wt lam m, hmax, m, hm, rfl⟩

lemma binaryPolynomialLam (hL : BinaryPolynomialCondition) (hN : BinaryPolynomialLamCondition_5) (hM : BinaryPolynomialTotalDegreeCondition_3) (hD : BinaryPolynomialTotalDegreeCondition_4)
    (hT : BinaryPolynomialLamCondition_7)
    (t : ℕ) : ∀ (n : ℕ) (f : BinaryPolynomial) (lam μ : ℚ), PosTopCardEventuallyCurryIffData f lam μ → 0 < lam →
      (cardGt_3 f lam μ).natTrailingDegree = t → ⌈lam⌉₊ = n → LamTotalDegreeCondition f lam := by
  induction t using Nat.strong_induction_on with
  | _ t hSum =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro f lam μ htop hlam ht hn
  refine polynomialIdentity_2 hL hN hM hD hT htop hlam ?_ ?_
  · intro g l ν eqnCutSubIff hl hlt
    exact hSum _ (ht ▸ hlt) _ g l ν eqnCutSubIff hl rfl rfl
  · intro g k ν eqnCutSubIff hk heq hlt
    refine ihn k ?_ g k ν eqnCutSubIff (by exact_mod_cast hk) (heq.trans ht) (Nat.ceil_natCast k)
    rw [← hn]
    exact Nat.lt_ceil.mpr hlt

end Hl'lRootMultiplicityPosTheory

open Hl'lRootMultiplicityPosTheory in
theorem lamLogBound : ArithmeticDeductionCondition_5 := by
  intro hL hN hM hD hT f lam hf hlam
  obtain ⟨μ, htop⟩ := logBound_82 hf lam
  exact binaryPolynomialLam hL hN hM hD hT _ _ f lam μ htop hlam rfl rfl
end Arithmetic.Deduction.BinaryValues

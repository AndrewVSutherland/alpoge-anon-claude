module

public import P.DiophantineApplications.RationalDistanceSets.LiftCondition3
public import P.DiophantineApplications.RationalDistanceSets.MulHeightEqExp

public section

namespace Corollaries.RationalDistanceSets

open Module AbcStatement Corollaries.CharZeroTrdegCondition Corollaries.IsSquareCosphericalTheory

private theorem injectiveMemS_2 {α : Type*} {S : Set α} {k : ℕ}
    (h : (k : ℕ∞) ≤ S.encard) : ∃ f : Fin k → α, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨T, hTS, hT⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe hT
  have hcard : Nat.card T = k := by
    rw [Nat.card_coe_set_eq, ← Nat.cast_inj (R := ℕ∞), hfin.cast_ncard_eq, hT]
  have : Finite T := hfin
  let g : Fin k ≃ T := (finCongr hcard.symm).trans (Finite.equivFin T).symm
  exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, fun i => hTS (g i).2⟩

variable {K : Type} [Field K]

private theorem valueNeZero_192 {a b c z : K} (hab : a ≠ b) (hac : a ≠ c) (hzb : z ≠ b)
    (hzcImpl : z ≠ c) : mvPolynomialGtBit a b c z ≠ 0 := by
  rw [mvPolynomialGtBit]
  exact div_ne_zero (mul_ne_zero (sub_ne_zero.2 hac) (sub_ne_zero.2 hzb))
    (mul_ne_zero (sub_ne_zero.2 hab) (sub_ne_zero.2 hzcImpl))

variable [NumberField K]

private theorem addLeTop_2 {x y p q r J C : ℝ} (hJImpl : 1 ≤ J) (hC : 0 ≤ C)
    (hx : x ≤ y + 4 * (1 + p + q + r)) (hp : p ≤ J) (hq : q ≤ J) (hr : r ≤ J)
    (hy : y ≤ (x + J) / 68 + C) : x + J ≤ 2 * C + 34 * J ∧ y ≤ J / 2 + 2 * C := by
  have h : x + J ≤ 2 * C + 34 * J := by linarith
  exact ⟨h, by linarith⟩

private def InjectiveConditionCondition_4 (S : Set K) (M J : ℕ) : Prop :=
  1 ≤ J ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ e : Fin M → K, InjectiveCondition_2 e ∧
    (∀ i, e i ∈ mvPolynomialGtBit a b c '' (S \ {c})) ∧ ∀ i, ht (e i) ≤ J

private theorem existsNatAdd (hCF : NumberFieldInjOnCondition) (σ : K ≃ₐ[ℚ] K) {S : Set K} {M : ℕ}
    (hS : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard) : ∃ J, InjectiveConditionCondition_4 S M J := by
  obtain ⟨f, hf, hfSImpl⟩ := injectiveMemS_2 hS
  have hNeInProof {p q : Fin (M + 3)} (h : p.val ≠ q.val) : f p ≠ f q :=
    fun hpq => h (congrArg Fin.val (hf hpq))
  set a := f (Fin.natAdd M 0)
  set b := f (Fin.natAdd M 1)
  set c := f (Fin.natAdd M 2)
  have hab : a ≠ b := hNeInProof (by simp)
  have hac : a ≠ c := hNeInProof (by simp)
  have hbc : b ≠ c := hNeInProof (by simp)
  have hwb (i : Fin M) : f (Fin.castAdd 3 i) ≠ b := hNeInProof (by simp; omega)
  have hwc (i : Fin M) : f (Fin.castAdd 3 i) ≠ c := hNeInProof (by simp; omega)
  obtain ⟨hinj, -, -, -⟩ := hCF K σ S a b c hab hac hbc
  set e : Fin M → K := fun i => mvPolynomialGtBit a b c (f (Fin.castAdd 3 i))
  refine ⟨⌈∑ i, ht (e i)⌉₊ + 1, Nat.le_add_left _ _, a, hfSImpl _, b, hfSImpl _, c, hfSImpl _, hab, hac, hbc,
    e, ⟨fun i j h => Fin.castAdd_injective _ _ (hf (hinj (Set.mem_compl_singleton_iff.2 (hwc i))
      (Set.mem_compl_singleton_iff.2 (hwc j)) h)), fun i => valueNeZero_192 hab hac (hwb i) (hwc i)⟩,
    fun i => ⟨_, Set.mem_sdiff_singleton.2 ⟨hfSImpl _, hwc i⟩, rfl⟩, fun i => ?_⟩
  calc ht (e i) ≤ ∑ j, ht (e j) :=
        Finset.single_le_sum (fun j _ => valueNonneg_2 (e j)) (Finset.mem_univ i)
    _ ≤ ⌈∑ j, ht (e j)⌉₊ := Nat.le_ceil _
    _ ≤ ((⌈∑ j, ht (e j)⌉₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _

theorem encardLeTrans : LiftCondition_199 := by
  intro hCLeH_2 hCF hNCImpl B M n R C flatAlgebraMap K _ _ σ S hK hS hB hN
  classical
  have hM3 : ((M + 3 : ℕ) : ℕ∞) ≤ S.encard := by
    refine le_trans ?_ hN.le
    rw [corollariesInProof_103]
    exact_mod_cast (by generalize R + M ^ 4 + corollariesInProof_97 (138 * C + 136) = x; omega :
      M + 3 ≤ R + M ^ 4 + corollariesInProof_97 (138 * C + 136) + M + 3)
  have hex := existsNatAdd hCF σ hM3
  obtain ⟨hJ1, a, ha, b, hb, c, hc, hab, hac, hbc, e, he, triMapIntCastEq, hSubIdentity_4⟩ := Nat.find_spec hex
  set J := Nat.find hex with hJdef
  obtain ⟨-, hPowEqMatrix, hLift_3, valuationCondition_94⟩ := hCF K σ S a b c hab hac hbc
  have hPowEqPowSucc_10 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hC0Impl : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  obtain ⟨P, hP0, hSumMemRange, hX⟩ := flatAlgebraMap K σ _ e J hK (hLift_3 ha hb hc hS) (valuationCondition_94 B hB) he triMapIntCastEq hPowEqPowSucc_10 hSubIdentity_4
  refine ⟨a, ha, b, hb, c, hc, hab, hac, hbc, P, hP0, hSumMemRange, ?_⟩
  set S' := mvPolynomialGtBit a b c '' (S \ {c}) with hS'
  let T : Fin M × Fin M × Fin M → Set K := fun t => {z ∈ S' | (∀ i, z ≠ e i) ∧ t.1 ≠ t.2.1 ∧
    t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ ht (mvPolynomialGtBit (e t.1) (e t.2.1) (e t.2.2) z) ≤ (ht z + J) / 68 + C}
  have hsub : {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0} ⊆
      {z ∈ S' | MvPolynomial.aeval ![z, σ z] P ≠ 0 ∧ ¬ ((∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧
        j ≠ l ∧ ht (mvPolynomialGtBit (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C)} ∪ ⋃ t, T t := by
    rintro z ⟨hCoeffMemS, hzPImpl⟩
    by_cases h : (∀ i, z ≠ e i) ∧ ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
        ht (mvPolynomialGtBit (e i) (e j) (e l) z) ≤ (ht z + J) / 68 + C
    · obtain ⟨hSubringMemDep, i, j, l, hij, hilImpl, hjl, hχ⟩ := h
      exact Or.inr (Set.mem_iUnion.2 ⟨(i, j, l), hCoeffMemS, hSubringMemDep, hij, hilImpl, hjl, hχ⟩)
    · exact Or.inl ⟨hCoeffMemS, hzPImpl, h⟩
  have hptImpl : ∀ t, ∀ z ∈ T t, ht z + J ≤ 2 * C + 34 * J ∧
      ht (mvPolynomialGtBit (e t.1) (e t.2.1) (e t.2.2) z) ≤ J / 2 + 2 * C := by
    rintro ⟨i, j, l⟩ z ⟨-, hSubringMemDep, hij, hilImpl, hjl, hχ⟩
    exact addLeTop_2 hPowEqPowSucc_10 hC0Impl
      (hCLeH_2 K _ _ _ z (he.1.ne hij) (he.1.ne hilImpl) (he.1.ne hjl) (hSubringMemDep l)) (hSubIdentity_4 i) (hSubIdentity_4 j) (hSubIdentity_4 l) hχ
  have hU : (⋃ t, T t).encard ≤ ((M ^ 4 : ℕ) : ℕ∞) + (corollariesInProof_97 (138 * C + 136) : ℕ∞) := by
    by_cases h1 : ∃ t, (M : ℕ∞) ≤ (T t).encard
    · refine le_add_left ?_
      obtain ⟨⟨i, j, l⟩, hLogLePow_14⟩ := h1
      obtain ⟨f, hf, hAlgebraMapEqAeval_2⟩ := injectiveMemS_2 hLogLePow_14
      obtain ⟨-, -, hij, hilImpl, hjl, -⟩ := hAlgebraMapEqAeval_2 ⟨0, i.pos⟩
      obtain ⟨a', ha', hai⟩ := triMapIntCastEq i
      obtain ⟨b', hb', hbj⟩ := triMapIntCastEq j
      obtain ⟨c', hc', hclImpl⟩ := triMapIntCastEq l
      rw [Set.mem_sdiff_singleton] at ha' hb' hc'
      obtain ⟨hinj, -, -, -⟩ :=
        hCF K σ S (e i) (e j) (e l) (he.1.ne hij) (he.1.ne hilImpl) (he.1.ne hjl)
      have hJ' : InjectiveConditionCondition_4 S M ⌈(J : ℝ) / 2 + 2 * C⌉₊ := by
        refine ⟨Nat.ceil_pos.2 (by linarith), a', ha'.1, b', hb'.1, c', hc'.1,
          fun h => he.1.ne hij (by rw [← hai, ← hbj, h]),
          fun h => he.1.ne hilImpl (by rw [← hai, ← hclImpl, h]),
          fun h => he.1.ne hjl (by rw [← hbj, ← hclImpl, h]),
          fun m => mvPolynomialGtBit (e i) (e j) (e l) (f m),
          ⟨fun m m' h => hf (hinj (Set.mem_compl_singleton_iff.2 ((hAlgebraMapEqAeval_2 m).2.1 l))
            (Set.mem_compl_singleton_iff.2 ((hAlgebraMapEqAeval_2 m').2.1 l)) h),
            fun m => valueNeZero_192 (he.1.ne hij) (he.1.ne hilImpl) ((hAlgebraMapEqAeval_2 m).2.1 j) ((hAlgebraMapEqAeval_2 m).2.1 l)⟩,
          fun m => ?_, fun m => (hptImpl (i, j, l) (f m) (hAlgebraMapEqAeval_2 m)).2.trans (Nat.le_ceil _)⟩
        obtain ⟨w, hw, hwmImpl⟩ := (hAlgebraMapEqAeval_2 m).1
        rw [Set.mem_sdiff_singleton] at hw
        have hWDistinct : w ≠ c' := fun h => (hAlgebraMapEqAeval_2 m).2.1 l (by rw [← hwmImpl, ← hclImpl, h])
        refine ⟨w, Set.mem_sdiff_singleton.2 ⟨hw.1, hWDistinct⟩, ?_⟩
        change mvPolynomialGtBit a' b' c' w = mvPolynomialGtBit (e i) (e j) (e l) (f m)
        rw [← hai, ← hbj, ← hclImpl, ← hwmImpl]
        exact (hPowEqMatrix a' b' c' w ha'.2 hb'.2 hc'.2 hw.2).symm
      have hJJ : (J : ℝ) < J / 2 + 2 * C + 1 :=
        (Nat.cast_le.2 (Nat.find_min' hex hJ')).trans_lt (Nat.ceil_lt_add_one (by positivity))
      have hsubImpl : ⋃ t, T t ⊆ {z : K | ht z ≤ ((138 * C + 136 : ℕ) : ℝ)} := by
        intro z hz
        obtain ⟨t, hzt⟩ := Set.mem_iUnion.1 hz
        have := (hptImpl t z hzt).1
        simp only [Set.mem_ofPred_eq]
        push_cast
        linarith
      exact (Set.encard_le_encard hsubImpl).trans (hNCImpl _ K hK)
    · push Not at h1
      refine le_add_right ?_
      calc (⋃ t, T t).encard ≤ ∑ t, (T t).encard := Set.encard_iUnion_le_of_fintype T
        _ ≤ ∑ _t : Fin M × Fin M × Fin M, (M : ℕ∞) := Finset.sum_le_sum fun t _ => (h1 t).le
        _ = ((M ^ 4 : ℕ) : ℕ∞) := by simp; ring
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (R : ℕ∞) + (((M ^ 4 : ℕ) : ℕ∞) + (corollariesInProof_97 (138 * C + 136) : ℕ∞)) :=
      add_le_add hX hU
    _ ≤ corollariesInProof_103 M R C := by
      rw [corollariesInProof_103]
      exact_mod_cast (by generalize M ^ 4 = x; generalize corollariesInProof_97 _ = y; omega :
        R + (M ^ 4 + corollariesInProof_97 (138 * C + 136)) ≤
          R + M ^ 4 + corollariesInProof_97 (138 * C + 136) + M + 3)

end Corollaries.RationalDistanceSets

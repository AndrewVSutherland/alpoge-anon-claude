module
public import P.ExplicitAbcCorollaries.SquarefreeGaps.SquarefreeConditionCondition

@[expose] public section

noncomputable section

namespace Arithmetic.IntegerAbcCorollaries

open AbcStatement Corollaries

namespace SquarefreeConditionCondition_3

def iccFilter_5 (x t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc x (2 * x)).filter
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))

theorem iffIccFilterSquarefree {x t m : ℕ} :
    m ∈ iccFilter_5 x t ↔
      x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i) := by
  unfold iccFilter_5
  simp only [Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem squarefreeEqIcc (x t : ℕ) :
    {m : ℕ | x ≤ m ∧ m ≤ 2 * x ∧ Squarefree m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)}.ncard = (iccFilter_5 x t).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, iffIccFilterSquarefree]

theorem iccFilterLeMul (x t : ℕ) (hx : 1 ≤ x) : (iccFilter_5 x t).card ≤ 2 * x := by
  have h : iccFilter_5 x t ⊆ Finset.Icc x (2 * x) := fun m hm => by
    rw [iffIccFilterSquarefree] at hm
    exact Finset.mem_Icc.2 ⟨hm.1, hm.2.1⟩
  have := Finset.card_le_card h
  rw [Nat.card_Icc] at this
  omega

theorem addLtC {x t m m' : ℕ} (hm : m ∈ iccFilter_5 x t) (hm' : m' ∈ iccFilter_5 x t)
    (h : m < m') : m + t < m' := by
  rw [iffIccFilterSquarefree] at hm hm'
  by_contra hc
  exact hm.2.2.2 (m' - m) (by omega) (by omega) (by rw [Nat.add_sub_cancel' h.le]; exact hm'.2.2.1)

theorem prodBound_43 {k : ℕ} (p : Fin k → ℕ) (hp : ∀ j, (p j).Prime) (j : Fin k) :
    p j ≤ ∏ i, p i ^ 2 :=
  (Nat.le_self_pow two_ne_zero (p j)).trans
    (Finset.single_le_prod (fun i _ => Nat.one_le_pow _ _ (hp i).pos) (Finset.mem_univ j))

theorem iccFilterLePow (squarefreeCondition_2 : SquarefreeCondition_3) (factorialInProof_190 : PrimeInjectiveCondition_3)
    (hInv : ArithmeticCondition_93) (k x₀ t₀ : ℕ)
    (hB : ∀ x t m : ℕ, x₀ ≤ x → t₀ ≤ t → x ≤ m → m ≤ 2 * x →
      (∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i)) →
        ∃ (n : ℕ) (a p : Fin k → ℕ), m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
          (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
          ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j)
    (x t : ℕ) (hx₀ : x₀ ≤ x) (hx : 1 ≤ x) (ht₀ : t₀ ≤ t) (ht : 10 ≤ t) :
    ((iccFilter_5 x t).card : ℝ) ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k := by
  classical
  set S := iccFilter_5 x t
  have hAlgebraMapIdentity_127 : ∀ m : ℕ, ∃ (n : ℕ) (a p : Fin k → ℕ), m ∈ S →
      m < n ∧ n ≤ m + t ∧ (∀ j, a j < 60 * k) ∧
        (∀ j, (p j).Prime) ∧ Function.Injective p ∧ (∀ j, t < 10 * p j) ∧
        ∏ j, p j ^ 2 ≤ x ∧ ∀ j, p j ^ 2 ∣ n + a j := by
    intro m
    by_cases hm : m ∈ S
    · have hm' := iffIccFilterSquarefree.1 hm
      obtain ⟨n, a, p, h⟩ := hB x t m hx₀ ht₀ hm'.1 hm'.2.1 hm'.2.2.2
      exact ⟨n, a, p, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hm⟩
  choose n a p squarefreeInProof_12 using hAlgebraMapIdentity_127
  let T : Finset ℕ := (Finset.Icc 1 x).filter (fun q => t < 10 * q)
  let A : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => Finset.range (60 * k))
  let P : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => T)
  have hmaps : ∀ m ∈ S, (a m, p m) ∈ A ×ˢ P := by
    intro m hm
    obtain ⟨-, -, ha, hp, -, htp, hprodImpl, -⟩ := squarefreeInProof_12 m hm
    refine Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (ha j),
      Fintype.mem_piFinset.2 fun j => Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(hp j).pos, ?_⟩, htp j⟩⟩
    exact (prodBound_43 (p m) hp j).trans hprodImpl
  have hSLeUniv : ∀ ap ∈ A ×ˢ P,
      ((S.filter (fun m => (a m, p m) = ap)).card : ℝ) ≤ 5 * x / ∏ j, (ap.2 j : ℝ) ^ 2 := by
    rintro ⟨a₀, p₀⟩ -
    set F := S.filter (fun m => (a m, p m) = (a₀, p₀))
    rcases F.eq_empty_or_nonempty with hE | ⟨m₀, hm₀⟩
    · rw [hE, Finset.card_empty, Nat.cast_zero]
      positivity
    obtain ⟨hMemFilterIdentity_9, hMemFilter_9⟩ := Finset.mem_filter.1 hm₀
    obtain ⟨-, -, -, hp, hinj, -, hprodImpl, -⟩ := squarefreeInProof_12 m₀ hMemFilterIdentity_9
    simp only [Prod.mk.injEq] at hMemFilter_9
    rw [hMemFilter_9.2] at hp hinj hprodImpl
    have hQ : 1 ≤ ∏ j, p₀ j ^ 2 := Finset.one_le_prod fun j _ => Nat.one_le_pow _ _ (hp j).pos
    have hcountImpl : F.card ≤
        {n' : ℕ | x ≤ n' ∧ n' ≤ x + 3 * x ∧ ∀ i, p₀ i ^ 2 ∣ n' + a₀ i}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn n ?_ ?_
        ((Set.finite_Icc x (x + 3 * x)).subset fun n' hn' => ⟨hn'.1, hn'.2.1⟩)
      · intro m hm
        obtain ⟨hmSImpl, hme⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
        simp only [Prod.mk.injEq] at hme
        obtain ⟨hlt, hle, -, -, -, -, -, hdvd⟩ := squarefreeInProof_12 m hmSImpl
        have hm' := iffIccFilterSquarefree.1 hmSImpl
        have htm := squarefreeCondition_2 m t (hx.trans hm'.1) hm'.2.2.2
        refine ⟨by omega, by omega, fun i => ?_⟩
        rw [← hme.1, ← hme.2]
        exact hdvd i
      · intro m hm m' hm' hnn
        have hmSImpl := (Finset.mem_filter.1 (Finset.mem_coe.1 hm)).1
        have hMemFilterIdentity_17 := (Finset.mem_filter.1 (Finset.mem_coe.1 hm')).1
        have h1 := squarefreeInProof_12 m hmSImpl
        have h2 := squarefreeInProof_12 m' hMemFilterIdentity_17
        rcases lt_trichotomy m m' with hlt | heq | hgt
        · have := addLtC hmSImpl hMemFilterIdentity_17 hlt
          omega
        · exact heq
        · have := addLtC hMemFilterIdentity_17 hmSImpl hgt
          omega
    have hAevalIdentity_6 := factorialInProof_190 k p₀ a₀ x (3 * x) hp hinj
    have hQx : ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast hprodImpl
    have hQ1Impl : (1 : ℝ) ≤ ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by exact_mod_cast hQ
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hQPos : (0 : ℝ) < ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by linarith
    have hmainImpl : ((3 * x : ℕ) + 1 : ℝ) / ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) + 1 ≤
        5 * x / ((∏ j, p₀ j ^ 2 : ℕ) : ℝ) := by
      rw [div_add_one hQPos.ne', div_le_div_iff_of_pos_right hQPos]
      push_cast at hQx ⊢
      linarith
    calc (F.card : ℝ) ≤ _ := by exact_mod_cast hcountImpl
      _ ≤ _ := hAevalIdentity_6
      _ ≤ _ := hmainImpl
      _ = 5 * x / ∏ j, (p₀ j : ℝ) ^ 2 := by push_cast; rfl
  have hT : ∑ q ∈ T, 1 / (q : ℝ) ^ 2 ≤ 20 / (t : ℝ) := by
    have ht1Impl : (1 : ℝ) ≤ (t : ℝ) / 10 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 1 * 10 ≤ t)
    have := hInv ((t : ℝ) / 10) ht1Impl T fun q hq => by
      have := (Finset.mem_filter.1 hq).2
      rw [div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by omega : t < q * 10)
    calc _ ≤ 2 / ((t : ℝ) / 10) := this
      _ = 20 / (t : ℝ) := by field_simp; ring
  have hLogHeightEqSumNonneg_3 : 0 ≤ ∑ q ∈ T, 1 / (q : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have hsum : ∑ ap ∈ A ×ˢ P, 5 * (x : ℝ) / ∏ j, (ap.2 j : ℝ) ^ 2 =
      (60 * k : ℝ) ^ k * (5 * x * (∑ q ∈ T, 1 / (q : ℝ) ^ 2) ^ k) := by
    rw [Finset.sum_product]
    dsimp only
    rw [Finset.sum_const]
    simp only [A, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    congr 1
    simp only [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.mul_sum]
    congr 1
    simp only [P]
    rw [← Finset.prod_univ_sum (t := fun _ => T) (f := fun _ q => ((q : ℝ) ^ 2)⁻¹),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul]
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  calc ((S.card : ℕ) : ℝ) = ∑ ap ∈ A ×ˢ P, ((S.filter (fun m => (a m, p m) = ap)).card : ℝ) := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        push_cast
        rfl
    _ ≤ ∑ ap ∈ A ×ˢ P, 5 * (x : ℝ) / ∏ j, (ap.2 j : ℝ) ^ 2 := Finset.sum_le_sum hSLeUniv
    _ = (60 * k : ℝ) ^ k * (5 * x * (∑ q ∈ T, 1 / (q : ℝ) ^ 2) ^ k) := hsum
    _ ≤ (60 * k : ℝ) ^ k * (5 * x * (20 / t) ^ k) := by gcongr
    _ = 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k := by
        rw [div_pow, mul_pow (20 : ℝ)]
        field_simp

end SquarefreeConditionCondition_3

open SquarefreeConditionCondition_3 in
theorem maxLeOfMaxLeRight : SquarefreeConditionCondition_3 := by
  intro hB squarefreeCondition_2 factorialInProof_190 hInv k hk
  obtain ⟨x₀, t₀, hB⟩ := hB k hk
  refine ⟨max (2 * ((max t₀ 10 : ℕ) : ℝ) ^ k) (5 * (20 * (60 * k : ℝ)) ^ k), max x₀ 1, ?_⟩
  intro x t hx ht
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  rw [squarefreeEqIcc]
  have htposImpl : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  have hZeroLeLogHeightIdentity : (0 : ℝ) ≤ x := by positivity
  by_cases httImpl : max t₀ 10 ≤ t
  · calc _ ≤ 5 * (20 * (60 * k : ℝ)) ^ k * x / (t : ℝ) ^ k :=
          iccFilterLePow squarefreeCondition_2 factorialInProof_190 hInv k x₀ t₀ hB x t (le_of_max_le_left hx) hx1
            (le_of_max_le_left httImpl) (le_of_max_le_right httImpl)
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hc : ((iccFilter_5 x t).card : ℝ) ≤ 2 * x := by
      exact_mod_cast iccFilterLeMul x t hx1
    have mulIdentity_19 : (t : ℝ) ^ k ≤ ((max t₀ 10 : ℕ) : ℝ) ^ k := by
      gcongr
      exact_mod_cast (by omega : t ≤ max t₀ 10)
    calc _ ≤ (2 * x : ℝ) := hc
      _ ≤ 2 * ((max t₀ 10 : ℕ) : ℝ) ^ k * x / (t : ℝ) ^ k := by
          rw [le_div_iff₀ htposImpl]
          nlinarith
      _ ≤ _ := by gcongr; exact le_max_left _ _

end Arithmetic.IntegerAbcCorollaries

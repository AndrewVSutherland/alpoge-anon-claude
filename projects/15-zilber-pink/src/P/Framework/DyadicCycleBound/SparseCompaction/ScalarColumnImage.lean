module

public import P.Framework.DyadicCycleBound.SparseCompaction.Deduction

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι J : Type}

lemma submoduleGtSum_7 (S : Finset J) : ∀ {ι : Type} {a b : (ι → F) → J → F} {o : (ι → F) → F},
    (∀ j, CompCondition (a · j)) → (∀ j, CompCondition (b · j)) → CompCondition o →
    submoduleInProof_14 (129 * #S + 1) fun x => adjoinEqTop (o x = ∑ j ∈ S, a x j * b x j) := by
  induction S using Finset.induction_on with
  | empty => intro ι a b o ha hb ho; simpa using submoduleGt_2 ho ho ho fun u _ _ => u = 0
  | insert t S ht ih =>
    intro ι a b o ha hb ho
    have h := submoduleGt_3 (ih (a := fun y => a fun i => y (.inl i)) (b := fun y => b fun i => y (.inl i))
      (o := fun y : ι ⊕ Unit → F => y (.inr ())) (fun k => (ha k).supportEqAlgebraMap _) (fun k => (hb k).supportEqAlgebraMap _)
          (CompCondition.existsArithmeticAbelianHeights _))
      (submoduleCard_3 (K := Fin 4) (g := fun y => ![o fun i => y (.inl i), a (fun i => y (.inl i)) t,
        b (fun i => y (.inl i)) t, y (.inr ())]) (fun k => by
          fin_cases k
          exacts [ho.supportEqAlgebraMap _, (ha t).supportEqAlgebraMap _, (hb t).supportEqAlgebraMap _, CompCondition.existsArithmeticAbelianHeights _]) fun v => adjoinEqTop (v 0 = v 1 * v 2 +
              v 3))
    refine submoduleInProof_27 (submoduleGt_6 h (fun x _ => ∑ k ∈ S, a x k * b x k) fun x u => ?_)
      (by simp [card_insert_of_notMem ht]; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, sum_insert ht, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨funext fun _ => h1, by rw [h2, h1]⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
lemma cardGt_10 (S : Finset J) : ∀ {ι : Type} {a : (ι → F) → J → F} {o o' : (ι → F) → F},
    (∀ j, CompCondition (a · j)) → CompCondition o → CompCondition o' → submoduleInProof_14 (258 * #S + 1) fun x =>
      adjoinEqTop (o x = adjoinEqTop (1 ≤ #{j ∈ S | a x j = 1}) ∧ o' x = adjoinEqTop (2 ≤ #{j ∈ S | a x j = 1})) := by
  induction S using Finset.induction_on with
  | empty => intro ι a o o' ha ho ho'; simpa using submoduleGt_2 ho ho' ho fun u v _ => u = 0 ∧ v = 0
  | insert t S ht ih =>
    intro ι a o o' ha ho ho'
    have h := submoduleGt_3 (ih (a := fun y => a fun i => y (.inl i)) (o := fun y : ι ⊕ Bool → F => y
        (.inr true))
      (o' := fun y => y (.inr false)) (fun k => (ha k).supportEqAlgebraMap _) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _))
      (submoduleCard_3 (K := Fin 5) (g := fun y => ![o fun i => y (.inl i), o' fun i => y (.inl i),
        a (fun i => y (.inl i)) t, y (.inr true), y (.inr false)]) (fun k => by
          fin_cases k
          exacts [ho.supportEqAlgebraMap _, ho'.supportEqAlgebraMap _, (ha t).supportEqAlgebraMap _, CompCondition.existsArithmeticAbelianHeights _, CompCondition.existsArithmeticAbelianHeights _])
        fun v => adjoinEqTop (v 0 = adjoinEqTop (v 3 = 1 ∨ v 2 = 1) ∧ v 1 = adjoinEqTop (v 4 = 1 ∨ v 3 = 1 ∧ v 2 = 1)))
    refine submoduleInProof_27 (submoduleGt_6 h (fun x b => adjoinEqTop ((if b then 1 else 2) ≤ #{j ∈ S | a x j = 1})) fun x u
        => ?_)
      (by simp [card_insert_of_notMem ht]; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    have polynomialEqMvPolynomial : #{j ∈ insert t S | a x j = 1} = #{j ∈ S | a x j = 1} + if a x t = 1 then 1 else 0 :=
        by
      by_cases hat : a x t = 1
      · rw [filter_insert, if_pos hat, if_pos hat, card_insert_of_notMem (by simp [ht])]
      · rw [filter_insert, if_neg hat, if_neg hat, add_zero]
    have k1Impl : (adjoinEqTop (adjoinEqTop (1 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∨ a x t = 1) : F) =
        adjoinEqTop (1 ≤ #{j ∈ insert t S | a x j = 1}) := by
      apply propextExactsEq; rw [pIff, polynomialEqMvPolynomial]; by_cases hat : a x t = 1 <;> simp only [hat, if_true,
          if_false,
        true_iff, or_true, or_false, add_zero] <;> omega
    have k2Impl : (adjoinEqTop (adjoinEqTop (2 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∨
        adjoinEqTop (1 ≤ #{j ∈ S | a x j = 1}) = (1 : F) ∧ a x t = 1) : F) =
        adjoinEqTop (2 ≤ #{j ∈ insert t S | a x j = 1}) := by
      apply propextExactsEq; rw [pIff, pIff, polynomialEqMvPolynomial]; by_cases hat : a x t = 1 <;> simp only [hat,
        if_true, if_false, and_true, and_false, or_false, add_zero, ne_eq, not_false_eq_true] <;>
            omega
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨funext fun b => by cases b <;> assumption, ?_⟩
      rw [h3, h4, h1, h2]; exact ⟨k1Impl, k2Impl⟩
    · rintro ⟨rfl, h3, h4⟩; exact ⟨⟨rfl, rfl⟩, h3.trans k1Impl.symm, h4.trans k2Impl.symm⟩

variable [Fintype J] {P : Type} [Fintype P] [DecidableEq P]
def scalarColumnImage (g : J → P) (A : Finset J) : Finset J := {j ∈ A | 2 ≤ #{i ∈ A | g i = g j}}
lemma scalarColumnImageInclusion (g : J → P) {A B} (h : A ⊆ B) : scalarColumnImage g A ⊆ scalarColumnImage g B := fun j hj => by
  simp only [scalarColumnImage, mem_filter] at hj ⊢
  exact ⟨h hj.1, hj.2.trans (card_le_card (filter_subset_filter _ h))⟩
lemma mulLeScalarColumnImage (A : Finset J) (u : ℕ) :
    #{g : J → P | 2 * u ≤ #(scalarColumnImage g A) + 1} ≤ 2 ^ #A * (#A ^ u * card P ^ (card J - u)) := by
  have key : ∀ B ∈ powersetCard u A, #{g : J → P | ∀ j ∈ B, ∃ r ∈ A, r ∉ B ∧ g j = g r} ≤
      #A ^ u * card P ^ (card J - u) := by
    intro B hB
    rw [mem_powersetCard] at hB
    let f : (J → P) → J → J ⊕ P := fun g j =>
      if h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r then .inl h.2.choose else .inr (g j)
    calc _ ≤ #(Fintype.piFinset fun j => if j ∈ B then A.map .inl else (univ : Finset P).map .inr)
        := by
          refine card_le_card_of_injOn f (by
            intro g hg
            have hg := (mem_filter.1 hg).2
            rw [mem_coe, Fintype.mem_piFinset]
            intro j
            by_cases hj : j ∈ B
            · have h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r := ⟨hj, hg j hj⟩
              simp only [f, dif_pos h, if_pos hj, mem_map, Function.Embedding.inl_apply,
                  Sum.inl.injEq]
              exact ⟨_, h.2.choose_spec.1, rfl⟩
            · simp [f, hj]) ?_
          intro g hg g' hg' e
          have hg := (mem_filter.1 hg).2
          have hg' := (mem_filter.1 hg').2
          have off : ∀ j ∉ B, g j = g' j := fun j hj => by simpa [f, hj] using congrFun e j
          funext j
          by_cases hj : j ∈ B
          · have h : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g j = g r := ⟨hj, hg j hj⟩
            have h' : j ∈ B ∧ ∃ r ∈ A, r ∉ B ∧ g' j = g' r := ⟨hj, hg' j hj⟩
            have e1 := congrFun e j
            simp only [f, dif_pos h, dif_pos h', Sum.inl.injEq] at e1
            rw [h.2.choose_spec.2.2, h'.2.choose_spec.2.2, ← e1, off _ h.2.choose_spec.2.1]
          · exact off j hj
      _ = _ := by
          rw [Fintype.card_piFinset]
          rw [prod_congr rfl fun j _ => (apply_ite card _ _ _).trans (by simp : ite (j ∈ B) #(A.map
            Function.Embedding.inl) #((univ : Finset P).map Function.Embedding.inr) = ite (j ∈ B)
                #A (card P)),
            prod_ite, prod_const, prod_const]
          have h1 : filter (· ∈ B) univ = B := by ext; simp
          have h2 : filter (· ∉ B) univ = Bᶜ := by ext; simp
          rw [h1, h2, card_compl, hB.2]
  calc _ ≤ #((powersetCard u A).biUnion fun B => {g : J → P | ∀ j ∈ B, ∃ r ∈ A, r ∉ B ∧ g j = g r})
      := by
        refine card_le_card fun g hg => ?_
        have hu := (mem_filter.1 hg).2
        have hC : scalarColumnImage g A ⊆ A := filter_subset _ _
        obtain ⟨R, injectiveAlgebraMap_27, hCastSuccIdentity_2, hEvalGt⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (↑(scalarColumnImage g A))
          ((scalarColumnImage g A).image g) (by rw [coe_image]; exact Set.surjOn_image _ _)
        have hR : 2 * #R ≤ #(scalarColumnImage g A) := by
          rw [← card_image_of_injOn hCastSuccIdentity_2, hEvalGt]
          refine mul_card_image_le_card _ _ fun p hp => ?_
          obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
          have hj2 := (mem_filter.1 hj).2
          refine hj2.trans (card_le_card fun i hi => ?_)
          have hi' := mem_filter.1 hi
          refine mem_filter.2 ⟨mem_filter.2 ⟨hi'.1, ?_⟩, hi'.2⟩
          have : filter (fun k => g k = g i) A = filter (fun k => g k = g j) A := by rw [hi'.2]
          rwa [this]
        obtain ⟨B, hB, hBuImpl⟩ := exists_subset_card_eq (s := scalarColumnImage g A \ R) (n := u) (by
          rw [card_sdiff_of_subset (by exact_mod_cast injectiveAlgebraMap_27)]; omega)
        refine mem_biUnion.2 ⟨B, mem_powersetCard.2 ⟨(hB.trans sdiff_subset).trans hC, hBuImpl⟩,
          mem_filter.2 ⟨mem_univ _, fun j hj => ?_⟩⟩
        have hjC := (mem_sdiff.1 (hB hj)).1
        have : g j ∈ R.image g := hEvalGt ▸ mem_image_of_mem g hjC
        obtain ⟨r, hr, e⟩ := mem_image.1 this
        exact ⟨r, hC (by exact_mod_cast injectiveAlgebraMap_27 hr), fun bInProof_3 => (mem_sdiff.1 (hB bInProof_3)).2 hr, e.symm⟩
    _ ≤ ∑ B ∈ powersetCard u A, #A ^ u * card P ^ (card J - u) := card_biUnion_le.trans (sum_le_sum
        key)
    _ ≤ _ := by
        rw [sum_const, card_powersetCard, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

private lemma powBoundInProof_1217 {m i a s : ℕ} (hJImpl : m ≤ 2 ^ i * a) (hs : s < a) :
    m.choose (s + 1) * (2 ^ (s + 1) * (s + 1) ^ (s / 4 + 1)) ^ (i + 4) * 2 ^ (s + 2) ≤
      ((256 * a) ^ (s / 4 + 1)) ^ (i + 4) := by
  have hf : (s + 1) ^ (s + 1) ≤ 3 ^ (s + 1) * (s + 1).factorial := by
    have h := Real.pow_div_factorial_le_exp (x := ((s + 1 : ℕ) : ℝ)) (by positivity) (s + 1)
    rw [div_le_iff₀ (by positivity)] at h
    have h3 : Real.exp ((s + 1 : ℕ) : ℝ) ≤ 3 ^ (s + 1) := by
      rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le
    exact_mod_cast h.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hnCImpl : (s + 1) ^ (s + 1) * m.choose (s + 1) ≤ 3 ^ (s + 1) * (2 ^ i * a) ^ (s + 1) := by
    calc _ ≤ 3 ^ (s + 1) * ((s + 1).factorial * m.choose (s + 1)) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hf
      _ ≤ _ := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hJImpl
              _))
  have hL : s + 1 ≤ (s / 4 + 1) * (i + 4) :=
    (show s + 1 ≤ (s / 4 + 1) * 4 by omega).trans (Nat.mul_le_mul_left _ (by omega))
  have han : a ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) ≤
      (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) := by
    calc _ = a ^ (s + 1) * ((s + 1) ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4) - (s + 1))) := by
          rw [← pow_add, Nat.add_sub_cancel' hL]
      _ ≤ a ^ (s + 1) * ((s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4) - (s + 1))) := by
          gcongr; omega
      _ = _ := by rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hL]
  have h8Impl : 2 * (s + 1) ≤ 8 * (s / 4 + 1) := by omega
  have hexpImpl : 2 * (s + 1) + i * (s + 1) + (s + 1) * (i + 4) + (s + 2) ≤ 8 * ((s / 4 + 1) * (i + 4))
      := by
    nlinarith [Nat.mul_le_mul_right (i + 4) h8Impl]
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < s + 1) (s + 1))
  calc _ = (s + 1) ^ (s + 1) * m.choose (s + 1) *
        (2 ^ ((s + 1) * (i + 4)) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (s + 2)) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ 3 ^ (s + 1) * (2 ^ i * a) ^ (s + 1) *
        (2 ^ ((s + 1) * (i + 4)) * (s + 1) ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (s + 2)) :=
        Nat.mul_le_mul_right _ hnCImpl
    _ = 3 ^ (s + 1) * 2 ^ (i * (s + 1)) * 2 ^ ((s + 1) * (i + 4)) * 2 ^ (s + 2) *
        (a ^ (s + 1) * (s + 1) ^ ((s / 4 + 1) * (i + 4))) := by
        simp only [mul_pow, ← pow_mul]; ring
    _ ≤ 4 ^ (s + 1) * 2 ^ (i * (s + 1)) * 2 ^ ((s + 1) * (i + 4)) * 2 ^ (s + 2) *
        ((s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4))) := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _))))
              han
    _ = (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) *
        2 ^ (2 * (s + 1) + i * (s + 1) + (s + 1) * (i + 4) + (s + 2)) := by
        rw [show (4 : ℕ) ^ (s + 1) = 2 ^ (2 * (s + 1)) by rw [pow_mul]; norm_num]; ring
    _ ≤ (s + 1) ^ (s + 1) * a ^ ((s / 4 + 1) * (i + 4)) * 2 ^ (8 * ((s / 4 + 1) * (i + 4))) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hexpImpl)
    _ = _ := by rw [← pow_mul, pow_mul 2 8, mul_pow, show (2 : ℕ) ^ 8 = 256 by norm_num]; ring

lemma scalarColumnImageBound_11 {i a : ℕ} (a0 : 0 < a) (hJImpl : card J ≤ 2 ^ i * a) :
    ∃ g : Fin (i + 4) → J → Fin (256 * a), ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(scalarColumnImage (g r) A) ≤ #A :=
        by
  by_contra hno
  push_neg at hno
  have term : ∀ s < a, (card J).choose (s + 1) * (2 ^ (s + 1) * ((s + 1) ^ (s / 4 + 1) *
      (256 * a) ^ (card J - (s / 4 + 1)))) ^ (i + 4) * 2 ^ (s + 2) ≤ ((256 * a) ^ card J) ^ (i + 4)
          := by
    intro s hs
    rcases lt_or_ge (card J) (s + 1) with hm | hm
    · simp [Nat.choose_eq_zero_of_lt hm]
    have core := powBoundInProof_1217 (s := s) hJImpl hs
    have hu : s / 4 + 1 ≤ card J := by omega
    calc _ = ((256 * a) ^ (card J - (s / 4 + 1))) ^ (i + 4) * ((card J).choose (s + 1) *
          (2 ^ (s + 1) * (s + 1) ^ (s / 4 + 1)) ^ (i + 4) * 2 ^ (s + 2)) := by
          simp only [mul_pow, ← pow_mul]; ring
      _ ≤ ((256 * a) ^ (card J - (s / 4 + 1))) ^ (i + 4) * ((256 * a) ^ (s / 4 + 1)) ^ (i + 4) :=
          Nat.mul_le_mul_left _ core
      _ = _ := by rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hu]
  have cover : (univ : Finset (Fin (i + 4) → J → Fin (256 * a))) ⊆ (range a).biUnion fun s =>
      (powersetCard (s + 1) univ).biUnion fun A =>
        Fintype.piFinset fun _ => {h : J → Fin (256 * a) | 2 * (s / 4 + 1) ≤ #(scalarColumnImage h A) + 1} := by
    intro g _
    obtain ⟨A, hA, hr⟩ := hno g
    obtain ⟨s, hs⟩ : ∃ s, #A = s + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h0 => by
        have := hr 0; have : #(scalarColumnImage (g 0) A) ≤ #A := card_le_card (filter_subset _ _); omega
    exact mem_biUnion.2 ⟨s, mem_range.2
        (by omega), mem_biUnion.2 ⟨A, mem_powersetCard.2 ⟨subset_univ _, hs⟩,
      Fintype.mem_piFinset.2 fun r => mem_filter.2 ⟨mem_univ _, by have := hr r; omega⟩⟩⟩
  have hA : ∀ s, ∀ A ∈ powersetCard (s + 1) (univ : Finset J), #(Fintype.piFinset fun _ : Fin (i +
      4) =>
      {h : J → Fin (256 * a) | 2 * (s / 4 + 1) ≤ #(scalarColumnImage h A) + 1}) ≤
      (2 ^ (s + 1) * ((s + 1) ^ (s / 4 + 1) * (256 * a) ^ (card J - (s / 4 + 1)))) ^ (i + 4) := by
    intro s A hA
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ _
    have := mulLeScalarColumnImage (P := Fin (256 * a)) A (s / 4 + 1)
    rwa [(mem_powersetCard.1 hA).2, Fintype.card_fin] at this
  have h2 := (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun s _ =>
    card_biUnion_le.trans (sum_le_sum (hA s))))
  simp only [sum_const, card_powersetCard, card_univ, smul_eq_mul, Fintype.card_fun,
      Fintype.card_fin] at h2
  set M := ((256 * a) ^ card J) ^ (i + 4) with hMdImpl
  have h3 : (M : ℝ) ≤ ∑ s ∈ range a, (M : ℝ) / 2 ^ (s + 2) := by
    refine ((Nat.cast_le (α := ℝ)).2 h2).trans ?_
    rw [Nat.cast_sum]
    refine sum_le_sum fun s hs => ?_
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast term s (mem_range.1 hs)
  have h4 : ∑ s ∈ range a, (M : ℝ) / 2 ^ (s + 2) = (M : ℝ) / 4 * ∑ s ∈ range a, (1 / 2 : ℝ) ^ s :=
      by
    rw [mul_sum]; refine sum_congr rfl fun s _ => ?_; rw [pow_add, one_div_pow]; ring
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (pow_pos (pow_pos (by omega) _) _)
  nlinarith [sum_geometric_two_le a]

theorem isIntegralToSubring : MaskCondition := by
  refine ⟨10 ^ 4, fun J Kv _ _ i a k hJImpl hak => ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | a0
  · haveI : IsEmpty J := Fintype.card_eq_zero_iff.1 (by simpa using hJImpl)
    exact ⟨Empty, inferInstance, fun _ j => isEmptyElim j, by simp, fun _ _ j => isEmptyElim j,
      submoduleInProof_40 oneGt fun x => oneIdentity_2 ⟨by simp [wt], fun p => p.elim⟩⟩
  obtain ⟨D, hD⟩ : ∃ D, D = i + 4 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin D → J → Fin (256 * a), ∀ A : Finset J, #A ≤ a → ∃ r, 2 * #(scalarColumnImage (g r)
      A) ≤ #A := by
    subst hD; exact scalarColumnImageBound_11 a0 hJImpl
  have D0Impl : 0 < D := by omega
  set T := D * (k + 1) with hT
  have powerSeries : 0 < T := Nat.mul_pos D0Impl k.succ_pos
  let G : ℕ → J → Fin (256 * a) := fun t => g ⟨t % D, Nat.mod_lt _ D0Impl⟩
  let A : (J → F) → ℕ → Finset J := fun S t => Nat.rec {j | S j = 1} (fun t B => scalarColumnImage (G t) B) t
  have As : ∀ S t, A S (t + 1) = scalarColumnImage (G t) (A S t) := fun _ _ => rfl
  have A0Impl : ∀ S j, j ∈ A S 0 ↔ S j = 1 := fun S j => by simp [A]
  have hCoeCastSucc : ∀ S t t', t ≤ t' → A S t' ⊆ A S t := fun S t t' h => by
    induction h with
    | refl => exact subset_rfl
    | step _ ih => rw [As]; exact (filter_subset _ _).trans ih
  have mulMemOfReal : ∀ S, wt S ≤ a → ∀ q, 2 ^ q * #(A S (D * q)) ≤ wt S := by
    intro S hS q
    induction q with
    | zero => simp [A, wt]
    | succ q ih =>
      obtain ⟨r, hr⟩ := hg (A S (D * q)) ((Nat.le_mul_of_pos_left _ (by positivity)).trans
          (ih.trans hS))
      have e : G (D * q + r) = g r := congrArg g (Fin.ext (show (D * q + r) % D = r by
        rw [Nat.mul_comm, Nat.mul_add_mod_of_lt r.2]))
      have h1 : A S (D * (q + 1)) ⊆ scalarColumnImage (g r) (A S (D * q)) := by
        refine (hCoeCastSucc S (D * q + r + 1) (D * (q + 1))
            (by have := r.2; rw [mul_add_one]; omega)).trans ?_
        rw [As, e]; exact scalarColumnImageInclusion _ (hCoeCastSucc _ _ _ (by omega))
      calc _ ≤ 2 ^ q * (2 * #(scalarColumnImage (g r) (A S (D * q)))) := by
            rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (card_le_card h1))
        _ ≤ _ := (Nat.mul_le_mul_left _ hr).trans ih
  have matrixLePow_4 : ∀ S, wt S ≤ a → A S T = ∅ := fun S hS => card_eq_zero.1 (by
    have h1 : 2 ^ (k + 1) * #(A S T) ≤ wt S := mulMemOfReal S hS (k + 1)
    have h2 : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    by_contra h0
    have := Nat.le_mul_of_pos_right (2 ^ (k + 1)) (Nat.pos_of_ne_zero h0)
    omega)
  let τ : (J → F) → J → ℕ := fun S j => if h : ∃ t, j ∉ A S (t + 1) then Nat.find h else 0
  have hAddEqBy_172 : ∀ S j, wt S ≤ a → S j = 1 → j ∈ A S (τ S j) ∧ j ∉ A S (τ S j + 1) ∧ τ S j < T := by
    intro S j hS hj
    have ex : ∃ t, j ∉ A S (t + 1) := ⟨T - 1, by rw [Nat.sub_add_cancel powerSeries, matrixLePow_4 S hS]; simp⟩
    simp only [τ, dif_pos ex]
    refine ⟨?_, Nat.find_spec ex, (Nat.find_min' ex (show j ∉ A S (T - 1 + 1) by
      rw [Nat.sub_add_cancel powerSeries, matrixLePow_4 S hS]; simp)).trans_lt (by omega)⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h, A0Impl]; exact hj
    · have := Nat.find_min ex (Nat.sub_lt h one_pos)
      rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find ex from h), not_not] at this
  have mem : ∀ S j, wt S ≤ a → ∀ t, (j ∈ A S t ↔ S j = 1 ∧ t ≤ τ S j) := by
    intro S j hS t
    by_cases hj : S j = 1
    · obtain ⟨h1, h2, -⟩ := hAddEqBy_172 S j hS hj
      refine ⟨fun h => ⟨hj, not_lt.1 fun h' => h2 (hCoeCastSucc _ _ _ h' h)⟩, fun h => hCoeCastSucc _ _ _ h.2 h1⟩
    · exact ⟨fun h => (hj ((A0Impl S j).1 (hCoeCastSucc _ _ _ (Nat.zero_le t) h))).elim, fun h => (hj h.1).elim⟩
  let ν : (J → F) → J → Fin D × Fin (256 * a) := fun S j => (⟨τ S j % D, Nat.mod_lt _ D0Impl⟩, G (τ S
      j) j)
  refine ⟨Fin D × Fin (256 * a), inferInstance, ν,
    by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith, fun S hS => ?_, ?_⟩
  · have key : ∀ j j', S j = 1 → S j' = 1 → τ S j ≤ τ S j' → ν S j = ν S j' → j = j' := by
      intro j j' hj hj' hle he
      obtain ⟨a1, a2, -⟩ := hAddEqBy_172 S j hS hj
      have b1Impl := (hAddEqBy_172 S j' hS hj').1
      simp only [ν, Prod.mk.injEq, Fin.mk.injEq] at he
      have hDLeG : G (τ S j') = G (τ S j) := congrArg g (Fin.ext he.1.symm)
      by_contra hNeInProof
      apply a2
      rw [As, scalarColumnImage, mem_filter]
      refine ⟨a1, (card_pair hNeInProof).symm.le.trans (card_le_card ?_)⟩
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_filter.2 ⟨a1, rfl⟩
      · rw [mem_singleton.1 hx]
        exact mem_filter.2 ⟨hCoeCastSucc _ _ _ hle b1Impl, (congrFun hDLeG j').symm.trans he.2.symm⟩
    intro j hj j' hj' he
    rcases le_total (τ S j) (τ S j') with h | h
    exacts [key j j' hj hj' h he, (key j' j hj' hj h he.symm).symm]
  have hAddIdentity_432 : ∀ r : Fin D, #{t : Fin T | (t : ℕ) % D = r} ≤ k + 1 := fun r => by
    refine (card_le_card_of_injOn (fun t : Fin T => (⟨(t : ℕ) / D, Nat.div_lt_of_lt_mul t.2⟩ : Fin
        (k + 1)))
      (by intro t _; exact mem_coe.2 (mem_univ _)) ?_).trans (by simp)
    intro t ht t' ht' e
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Fin.mk.injEq] at ht ht' e
    have h1 := Nat.div_add_mod (t : ℕ) D
    have h2 := Nat.div_add_mod (t' : ℕ) D
    rw [e, ht.trans ht'.symm] at h1
    exact Fin.ext (by omega)
  have hValuePos_35 : card J < 2 ^ (i + k + 1) := (hJImpl.trans (Nat.mul_le_mul_left _ hak)).trans_lt
    (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have haw : a < 2 ^ (i + k + 1) := hak.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  let V := (J ⊕ (J ⊕ Fin D × Fin (256 * a)) × Kv) ⊕
    ((Fin (T + 1) × J) ⊕ ((Fin T × Fin (256 * a)) × Bool) ⊕ (J × Fin D))
  have C0 : submoduleInProof_14 (card J * 1) fun y : V → F => adjoinEqTop (∀ j, y (.inr (.inl (0, j))) = y (.inl (.inl j)))
      :=
    submoduleGt fun j => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights (ι := V) (.inr (.inl (0, j)))) (CompCondition.existsArithmeticAbelianHeights _)
      (CompCondition.existsArithmeticAbelianHeights (ι := V) (.inr (.inl (0, j)))) fun u v _ => u = v
  have C1 : submoduleInProof_14 (∑ logBound_4 : Fin T × Fin (256 * a), (258 * #{j | G logBound_4.1 j = logBound_4.2} + 1)) fun y : V → F =>
      adjoinEqTop (∀ logBound_4 : Fin T × Fin (256 * a),
        y (.inr (.inr (.inl (logBound_4, true)))) = adjoinEqTop (1 ≤ #{j ∈ {j | G logBound_4.1 j = logBound_4.2} | y (.inr (.inl
            (logBound_4.1.castSucc, j))) = 1}) ∧
        y (.inr (.inr (.inl (logBound_4, false)))) = adjoinEqTop (2 ≤ #{j ∈ {j | G logBound_4.1 j = logBound_4.2} | y (.inr (.inl
            (logBound_4.1.castSucc, j))) = 1})) :=
    submoduleInProof_40 (submoduleInProof_14.prodMemCard fun logBound_4 => cardGt_10 _ (a := fun (y : V → F) (j : J) => y (.inr (.inl
        (logBound_4.1.castSucc, j))))
      (o := fun y : V → F => y (.inr (.inr (.inl (logBound_4, true))))) (o' := fun y => y (.inr (.inr (.inl
          (logBound_4, false)))))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _)) fun _ => submoduleEqProd _
  have C2Impl : submoduleInProof_14 (card (Fin T × J) * 1) fun y : V → F => adjoinEqTop (∀ tj : Fin T × J, y (.inr (.inl
      (tj.1.succ, tj.2))) =
      y (.inr (.inl (tj.1.castSucc, tj.2))) * y (.inr (.inr (.inl ((tj.1, G tj.1 tj.2), false)))))
          :=
    submoduleGt fun tj => submoduleGt_2 (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _) fun u v w => u = v * w
  have fEqFinrank : submoduleInProof_14 (card (J × Fin D) * (129 * (k + 1) + 1)) fun y : V → F => adjoinEqTop (∀ mvPolynomialInProof_22 : J × Fin D,
      y (.inr (.inr (.inr mvPolynomialInProof_22))) = ∑ t ∈ {t : Fin T | (t : ℕ) % D = mvPolynomialInProof_22.2},
        y (.inr (.inl (t.castSucc, mvPolynomialInProof_22.1))) * (1 + y (.inr (.inl (t.succ, mvPolynomialInProof_22.1))))) :=
    submoduleGt fun mvPolynomialInProof_22 => submoduleInProof_27 (submoduleGtSum_7 _ (a := fun (y : V → F) (t : Fin T) => y (.inr (.inl
        (t.castSucc, mvPolynomialInProof_22.1))))
      (b := fun (y : V → F) (t : Fin T) => 1 + y (.inr (.inl (t.succ, mvPolynomialInProof_22.1)))) (o := fun y : V → F
          => y (.inr (.inr (.inr mvPolynomialInProof_22))))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => (CompCondition.existsArithmeticAbelianHeights _).map (1 + ·)) (CompCondition.existsArithmeticAbelianHeights _))
          (by have := hAddIdentity_432 mvPolynomialInProof_22.2; omega)
  have logHeightDistinct : submoduleInProof_14 (20 * (card J + 1) * (i + k + 1)) fun y : V → F => adjoinEqTop (wt (fun j => y (.inl (.inl
      j))) ≤ a) :=
    submoduleInProof_40 (submoduleGtAddBound_2 (act := fun y : V → F => fun j => y (.inl (.inl j))) (fun _ => CompCondition.existsArithmeticAbelianHeights _)
        hValuePos_35 haw)
      fun y => by rw [addBoundIdentity]; unfold wt; congr!
  have matrixLeSubmodule : submoduleInProof_14 (∑ mulIdentity_5 : (Fin D × Fin (256 * a)) × Kv, (129 * #{j | g mulIdentity_5.1.1 j = mulIdentity_5.1.2} + 1)) fun y
      : V → F =>
      adjoinEqTop (∀ mulIdentity_5 : (Fin D × Fin (256 * a)) × Kv, y (.inl (.inr (.inr mulIdentity_5.1, mulIdentity_5.2))) =
        ∑ j ∈ {j | g mulIdentity_5.1.1 j = mulIdentity_5.1.2}, y (.inr (.inr (.inr (j, mulIdentity_5.1.1)))) * y (.inl (.inr (.inl
            j, mulIdentity_5.2)))) :=
    submoduleInProof_40 (submoduleInProof_14.prodMemCard fun mulIdentity_5 => submoduleGtSum_7 _ (a := fun (y : V → F) (j : J) => y (.inr (.inr (.inr (j,
        mulIdentity_5.1.1)))))
      (b := fun (y : V → F) (j : J) => y (.inl (.inr (.inl j, mulIdentity_5.2)))) (o := fun y : V → F => y
          (.inl (.inr (.inr mulIdentity_5.1, mulIdentity_5.2))))
      (fun _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ => CompCondition.existsArithmeticAbelianHeights _) (CompCondition.existsArithmeticAbelianHeights _)) fun _ => submoduleEqProd _
  refine submoduleInProof_27 (submoduleGt_6 (submoduleGt_3 (submoduleGt_3 (submoduleGt_3 (submoduleGt_3 (submoduleGt_3 C0 C1) C2Impl) fEqFinrank) logHeightDistinct) matrixLeSubmodule)
    (fun x => Sum.elim (fun tj => adjoinEqTop (tj.2 ∈ A (fun j => x (.inl j)) tj.1))
      (Sum.elim (fun hMem_62 => adjoinEqTop ((if hMem_62.2 then 1 else 2) ≤ #{j ∈ {j | G hMem_62.1.1 j = hMem_62.1.2} |
          (adjoinEqTop (j ∈ A (fun j => x (.inl j)) hMem_62.1.1) : F) = 1}))
        fun mvPolynomialInProof_22 => adjoinEqTop (x (.inl mvPolynomialInProof_22.1) = 1 ∧ τ (fun j => x (.inl j)) mvPolynomialInProof_22.1 % D = mvPolynomialInProof_22.2))) fun x b =>
            ?_) ?_
  · have expSymElim : ∀ j, (adjoinEqTop (j ∈ A (fun j => x (.inl j)) 0) : F) = x (.inl j) := fun j => by
      rw [propextExactsEq (A0Impl _ j), aIdentity_14]
    have countInProof : ∀ (t : ℕ) j, (adjoinEqTop (j ∈ A (fun j => x (.inl j)) (t + 1)) : F) = adjoinEqTop (j ∈ A (fun j => x
        (.inl j)) t) *
        adjoinEqTop (2 ≤ #{i ∈ {i | G t i = G t j} | (adjoinEqTop (i ∈ A (fun j => x (.inl j)) t) : F) = 1}) := fun
                t j => by
      rw [mulIdentity_11]; apply propextExactsEq; rw [As, scalarColumnImage, mem_filter]
      exact and_congr_right fun _ => iff_of_eq (congrArg (2 ≤ ·) (congrArg card
          (by ext i; simp [pIff, and_comm])))
    have matrixFromBlocks : wt (fun j => x (.inl j)) ≤ a → ∀ j (r : Fin D), (adjoinEqTop (x (.inl j) = 1 ∧ τ (fun j => x
        (.inl j)) j % D = r) : F) =
        ∑ t ∈ {t : Fin T | (t : ℕ) % D = r}, adjoinEqTop (j ∈ A (fun j => x (.inl j)) t) *
          (1 + adjoinEqTop (j ∈ A (fun j => x (.inl j)) (t + 1))) := fun hw j r => by
      by_cases h1 : x (.inl j) = 1
      · have hτ := (hAddEqBy_172 _ j hw h1).2.2
        have term : ∀ t : ℕ, (adjoinEqTop (j ∈ A (fun j => x (.inl j)) t) : F) * (1 + adjoinEqTop (j ∈ A (fun j =>
            x (.inl j)) (t + 1))) =
            adjoinEqTop (t = τ (fun j => x (.inl j)) j) := fun t => by
          simp only [mem _ j hw, h1, true_and]
          unfold adjoinEqTop; split_ifs <;> first | decide | omega
        simp only [term]
        rw [sum_filter, sum_eq_single (⟨_, hτ⟩ : Fin T) (fun t _ ht => by
          split_ifs; exacts [valueEqZero_9 fun h => ht (Fin.ext h), rfl]) (fun h => (h (mem_univ
              _)).elim)]
        simp only [h1, true_and]; split_ifs with h <;> simp [h]
      · have : ∀ t, j ∉ A (fun j => x (.inl j)) t := fun t h => h1 ((mem _ j hw t).1 h).1
        simp [this, h1]
    have hIndepEqIdealCondition : wt (fun j => x (.inl j)) ≤ a → ∀ (p : Fin D × Fin (256 * a)) k,
        ∑ j ∈ {j | g p.1 j = p.2}, (adjoinEqTop (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j % D = p.1) : F)
            * x (.inr (.inl j, k)) =
          ∑ j, adjoinEqTop (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) * x (.inr (.inl j, k)) := fun
              hw p k => by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      have e : (x (.inl j) = 1 ∧ ν (fun j => x (.inl j)) j = p) ↔
          (g p.1 j = p.2 ∧ (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j % D = p.1)) := by
        obtain ⟨r, q⟩ := p
        simp only [ν, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3⟩; subst h2; exact ⟨h3, h1, rfl⟩
        · rintro ⟨h3, h1, h2⟩
          obtain rfl : (⟨_, Nat.mod_lt _ D0Impl⟩ : Fin D) = r := Fin.ext h2
          exact ⟨h1, rfl, h3⟩
      by_cases hq : g p.1 j = p.2 <;> simp [hq, propextExactsEq e]
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      have halImpl : ∀ (t : Fin (T + 1)) j, b (.inl (t, j)) = adjoinEqTop (j ∈ A (fun j => x (.inl j)) t) := by
        intro t
        induction t using Fin.induction with
        | zero => intro j; rw [h0 j, Fin.val_zero, expSymElim]
        | succ t ih =>
          intro j
          rw [h2 (t, j), ih, (h1 (t, G t j)).2]
          simp only [ih, Fin.val_succ, Fin.coe_castSucc]
          exact (countInProof t j).symm
      refine ⟨funext fun v => ?_, h4, fun p k => ?_⟩
      · rcases v with tj | ⟨⟨t, q⟩, _ | _⟩ | mvPolynomialInProof_22
        · exact halImpl tj.1 tj.2
        · simp only [Sum.elim_inl, Sum.elim_inr, (h1 (t, q)).2, halImpl, Fin.coe_castSucc,
            Bool.false_eq_true, ↓reduceIte]
        · simp only [Sum.elim_inl, Sum.elim_inr, (h1 (t, q)).1, halImpl, Fin.coe_castSucc, ↓reduceIte]
        · simp only [Sum.elim_inl, Sum.elim_inr, h3 mvPolynomialInProof_22, halImpl, Fin.coe_castSucc, Fin.val_succ]
          exact (matrixFromBlocks h4 mvPolynomialInProof_22.1 mvPolynomialInProof_22.2).symm
      · rw [h5 (p, k)]
        have hex : ∀ j r, b (.inr (.inr (j, r))) = adjoinEqTop (x (.inl j) = 1 ∧ τ (fun j => x (.inl j)) j
            % D = r) := fun j r => by
          rw [h3 (j, r)]; simp only [halImpl, Fin.coe_castSucc, Fin.val_succ]; exact (matrixFromBlocks h4 j r).symm
        simp only [hex]; exact hIndepEqIdealCondition h4 p k
    · rintro ⟨rfl, hw, hout⟩
      simp only [Sum.elim_inl, Sum.elim_inr, Fin.val_zero, Fin.coe_castSucc, Fin.val_succ,
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨⟨⟨⟨fun j => expSymElim j, fun logBound_4 => ⟨rfl, rfl⟩⟩, fun tj => countInProof _ _⟩, fun mvPolynomialInProof_22 => matrixFromBlocks hw mvPolynomialInProof_22.1
          mvPolynomialInProof_22.2⟩, hw⟩,
        fun mulIdentity_5 => (hout mulIdentity_5.1 mulIdentity_5.2).trans (hIndepEqIdealCondition hw mulIdentity_5.1 mulIdentity_5.2).symm⟩
  · have fib : ∀ h : J → Fin (256 * a), ∑ q, #{j | h j = q} = card J := fun h => by
      rw [← card_univ]; exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
    have s0 : ∀ (c : ℕ) (h : J → Fin (256 * a)), ∑ q, (c * #{j | h j = q} + 1) = c * card J + 256 *
        a :=
      fun c h => by
          rw [sum_add_distrib, ← mul_sum, fib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one]
    have s1 : ∑ logBound_4 : Fin T × Fin (256 * a), (258 * #{j | G logBound_4.1 j = logBound_4.2} + 1) = T * (258 * card J
        + 256 * a) := by
      rw [Fintype.sum_prod_type]; simp only [s0, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    have s2 : ∑ mulIdentity_5 : (Fin D × Fin (256 * a)) × Kv, (129 * #{j | g mulIdentity_5.1.1 j = mulIdentity_5.1.2} + 1) =
        card Kv * (D * (129 * card J + 256 * a)) := by
      rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, smul_eq_mul]
      rw [← mul_sum, Fintype.sum_prod_type]; simp only [s0, sum_const, card_univ, Fintype.card_fin,
          smul_eq_mul]
    have hZ1 : 1 ≤ 2 ^ i * a := Nat.one_le_iff_ne_zero.2 (by positivity)
    have ha' : a ≤ 2 ^ i * a := Nat.le_mul_of_pos_left _ (by positivity)
    rw [s1, s2]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [hT, hD]
    nlinarith [Nat.mul_le_mul_right (i * k) hJImpl, Nat.mul_le_mul_right i hJImpl, Nat.mul_le_mul_right k
        hJImpl,
      Nat.mul_le_mul_right (card Kv * i) hJImpl, Nat.mul_le_mul_right (card Kv) hJImpl,
          Nat.mul_le_mul_right (i * k) ha',
      Nat.mul_le_mul_right i ha', Nat.mul_le_mul_right k ha', Nat.mul_le_mul_right (card Kv * i)
          ha',
      Nat.mul_le_mul_right (card Kv) ha', Nat.mul_le_mul_right i hZ1, Nat.mul_le_mul_right k hZ1]

end
end ArithmeticProofFramework.DyadicCycleBound

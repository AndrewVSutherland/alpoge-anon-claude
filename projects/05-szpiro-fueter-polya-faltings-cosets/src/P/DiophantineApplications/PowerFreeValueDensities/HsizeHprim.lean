module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

variable {n : ℕ}

private theorem iccIdentity_8 (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  simp only [Pi.card_Icc, Fin.prod_univ_succ, Fin.tail]

open Classical in
private theorem iccBound_13 (a b : Fin (n + 1) → ℤ) (P : ℤ → (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | P (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | P t y} := by
  calc #{x ∈ Icc a b | P (x 0) (Fin.tail x)}
      ≤ #((Icc (Fin.tail a) (Fin.tail b)).biUnion fun y =>
          ({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hP⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_Icc]
          exact ⟨fun i => hax i.succ, fun i => hxb i.succ⟩
        · rw [mem_image]
          refine ⟨x 0, ?_, Fin.cons_self_tail x⟩
          rw [mem_filter, mem_Icc]
          exact ⟨⟨hax 0, hxb 0⟩, hP⟩
    _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #(({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ _ := sum_le_sum fun y _ => card_image_le

open Classical in
private theorem iccBound_6 (a b : Fin (n + 1) → ℤ) (Q : (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | Q (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y} := by
  calc #{x ∈ Icc a b | Q (Fin.tail x)}
      ≤ #(({y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}).biUnion fun y =>
          (Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hQ⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_filter, mem_Icc]
          exact ⟨⟨fun i => hax i.succ, fun i => hxb i.succ⟩, hQ⟩
        · rw [mem_image]
          exact ⟨x 0, mem_Icc.2 ⟨hax 0, hxb 0⟩, Fin.cons_self_tail x⟩
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y},
          #((Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}, #(Icc (a 0) (b 0)) :=
        sum_le_sum fun y _ => card_image_le
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
private theorem addBound_323 {α : Type*} (s : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop)
    (h : ∀ x ∈ s, P x → ((P₁ x ∨ P₂ x) ∨ P₃ x) ∨ P₄ x) :
    #{x ∈ s | P x} ≤ #{x ∈ s | P₁ x} + #{x ∈ s | P₂ x} + #{x ∈ s | P₃ x} + #{x ∈ s | P₄ x} := by
  calc #{x ∈ s | P x}
      ≤ #({x ∈ s | P₁ x} ∪ {x ∈ s | P₂ x} ∪ {x ∈ s | P₃ x} ∪ {x ∈ s | P₄ x}) := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        rcases h x hx.1 hx.2 with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨hx.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h⟩))
        · exact Or.inl (Or.inr ⟨hx.1, h⟩)
        · exact Or.inr ⟨hx.1, h⟩
    _ ≤ _ := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _

private theorem mvPolynomialLePow (P : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X)
    (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤
      (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  gcongr
  rw [abs_prod]
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ ∑ i, m i := by rw [prod_pow_eq_pow_sum]
    _ ≤ X ^ P.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private theorem supportLeTotalDegree (P : MvPolynomial (Fin n) ℤ) {e : ℕ} (hP : P.totalDegree ≤ e) :
    #P.support ≤ (e + 1) ^ n := by
  classical
  have hsub : P.support ⊆ (Fintype.piFinset fun _ : Fin n => range (e + 1)).image
      (Finsupp.equivFunOnFinite.symm) := by
    intro m hm
    rw [mem_image]
    refine ⟨⇑m, ?_, Finsupp.equivFunOnFinite_symm_coe m⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [mem_range]
    have h1 := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
    have h2 : m i ≤ ∑ j, m j := single_le_sum (fun j _ => Nat.zero_le (m j)) (mem_univ i)
    omega
  calc #P.support ≤ #((Fintype.piFinset fun _ : Fin n => range (e + 1)).image
        (Finsupp.equivFunOnFinite.symm)) := card_le_card hsub
    _ ≤ #(Fintype.piFinset fun _ : Fin n => range (e + 1)) := card_image_le
    _ = (e + 1) ^ n := by simp [Fintype.card_piFinset]

private theorem mvPolynomialEval_26 (P : MvPolynomial (Fin n) ℤ) {e K : ℕ} (hP : HasDegreeCoeffBound e K P)
    (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X) (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by
  refine (mvPolynomialLePow P y hX hy).trans ?_
  have hsum : ∑ m ∈ P.support, |(P.coeff m : ℝ)| ≤ #P.support * (K : ℝ) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun m _ => ?_
    exact_mod_cast hP.2 m
  have hcard : (#P.support : ℝ) ≤ ((e : ℝ) + 1) ^ n := by
    exact_mod_cast supportLeTotalDegree P hP.1
  calc (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree
      ≤ (#P.support * (K : ℝ)) * X ^ e :=
        mul_le_mul hsum (pow_le_pow_right₀ hX hP.1) (by positivity) (by positivity)
    _ ≤ ((e : ℝ) + 1) ^ n * K * X ^ e := by gcongr

private theorem mvPolynomialRename_13 {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f) {e K : ℕ}
    {P : MvPolynomial σ ℤ} (hP : HasDegreeCoeffBound e K P) : HasDegreeCoeffBound e K (MvPolynomial.rename f P) := by
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, fun s => ?_⟩
  by_cases h : (MvPolynomial.rename f P).coeff s = 0
  · rw [h, abs_zero]
    exact Int.natCast_nonneg K
  · obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero f P s h
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
    exact hP.2 u

private theorem HasDegreeCoeffBound.tailInProof_3 {σ : Type*} {e e' K K' : ℕ} {P : MvPolynomial σ ℤ}
    (hP : HasDegreeCoeffBound e K P) (he : e ≤ e') (hK : K ≤ K') : HasDegreeCoeffBound e' K' P :=
  ⟨hP.1.trans he, fun s => (hP.2 s).trans (by exact_mod_cast hK)⟩

private theorem mvPolynomialFinSuccEquiv {e K : ℕ} {G : MvPolynomial (Fin (n + 1)) ℤ}
    (hG : HasDegreeCoeffBound e K G) (i : ℕ) : HasDegreeCoeffBound e K ((MvPolynomial.finSuccEquiv ℤ n G).coeff i) := by
  refine ⟨?_, fun m => ?_⟩
  · by_cases h : (MvPolynomial.finSuccEquiv ℤ n G).coeff i = 0
    · rw [h, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le e
    · have := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le G i h
      have := hG.1
      omega
  · rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact hG.2 _

private theorem kLeSInf (e K : ℕ) : K ≤ sInfInProof n e K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact Nat.zero_le _
  unfold sInfInProof corollariesUpdateCondition_6
  have h1 : 1 ≤ (e + 1) ^ n := Nat.one_le_pow _ _ (Nat.succ_pos e)
  have h2 : 1 ≤ ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * K) ^ (2 * e + 1) :=
    Nat.one_le_pow _ _ (by positivity)
  calc K = 1 * K * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2

private theorem aBound_24 {A B C D z : ℕ} (h : z = A + B + C + D) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z := by
  omega

private theorem aBound_27 {A B C D E G z : ℕ} (h : z = A + B + C + D + E + G) :
    A ≤ z ∧ B ≤ z ∧ C ≤ z ∧ D ≤ z ∧ E ≤ z ∧ G ≤ z := by
  omega

private theorem powBoundInProof_1339 {X η : ℝ} (hX : 0 ≤ X) (hValueNonneg_21 : 0 ≤ η) (hOneBound_22 : η ≤ 1) :
    (X + 1) ^ η ≤ X ^ η + 1 := by
  have h := NNReal.coe_le_coe.2 (NNReal.rpow_add_le_add_rpow (Real.toNNReal X) 1 hValueNonneg_21 hOneBound_22)
  simpa only [NNReal.coe_rpow, NNReal.coe_add, Real.coe_toNNReal _ hX, NNReal.coe_one,
    Real.one_rpow] using h

theorem hsizeHprim : CorollariesUpdateConditionCondition_7 := by
  classical
  intro C tailInProof_9 argumentInProof_9 hContentIdentity_2 iSupConstZero n hIH F hF e H hsize a b X hX lo hi hB
  obtain ⟨c, F₁, rfl, hc, hF₁, hcF, hprim, hscImpl, hsF⟩ := hContentIdentity_2 n F e H hF hsize
  have hT : sInfRange C (n + 1) e H a b =
      sInfRange C n e (corollariesUpdateCondition_11 (n + 1) e H) a (4 * b + 3) +
      corollariesUpdateCondition_25 (n + 1) 2 e (corollariesUpdateCondition_11 (n + 1) e H) a (arithmeticAbelianHeights_15 (n + 1) e H a b) +
      corollariesUpdateCondition_25 (n + 1) 2 (corollariesUpdateCondition_21 e) (sInfInProof n e (corollariesUpdateCondition_11 (n + 1) e H)) a
        (arithmeticAbelianHeights_15 (n + 1) e H a b) +
      rangeInProof_33 C e (e + 1) a (4 * b + 3) (arithmeticAbelianHeights_15 (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * corollariesUpdateCondition_11 (n + 1) e H + 2 := by
    rw [sInfRange]
  have hL : arithmeticAbelianHeights_15 (n + 1) e H a b =
      arithmeticAbelianHeights_15 n e (corollariesUpdateCondition_11 (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * corollariesUpdateCondition_10 (n + 1) 2 e (corollariesUpdateCondition_11 (n + 1) e H) a +
      4 * (b + 1) * corollariesUpdateCondition_10 (n + 1) 2 (corollariesUpdateCondition_21 e)
        (sInfInProof n e (corollariesUpdateCondition_11 (n + 1) e H)) a +
      corollariesUpdateCondition_23 e (4 * b + 3) := by
    rw [arithmeticAbelianHeights_15]
  unfold iccFilter
  obtain ⟨z, hz⟩ : ∃ z, arithmeticAbelianHeights_15 (n + 1) e H a b = z := ⟨_, rfl⟩
  obtain ⟨rangeInProof_4, hRankLtAleph0IffIdentity⟩ : ∃ rangeInProof_4, corollariesUpdateCondition_11 (n + 1) e H = rangeInProof_4 := ⟨_, rfl⟩
  rw [hz] at hT hL ⊢
  rw [hRankLtAleph0IffIdentity] at hT hL hscImpl hsF
  obtain ⟨U, V, D, -, hUV, hDF, boundedDegree_140⟩ := iSupConstZero n F₁ e rangeInProof_4 hF₁ hprim hsF
  obtain ⟨hX₁, hX₂, hX₃, hSubZsmulIdentity, hABound_9, -⟩ := aBound_27 hT
  obtain ⟨hz₁, hz₂, hAlgebraMapIdentity_36, hABound_10⟩ := aBound_24 hL
  have hNormLeT : ∀ m : ℕ, m ≤ sInfRange C (n + 1) e H a b → (m : ℝ) ≤ X :=
    fun m hm => le_trans (by exact_mod_cast hm) hX
  have hX2 : (2 : ℝ) ≤ X := hNormLeT 2 (by omega)
  have eqnsInProof_3 : ((e : ℝ) + 1) ^ n * rangeInProof_4 ≤ X := by
    have h : (e + 1) ^ n * rangeInProof_4 ≤ sInfRange C (n + 1) e H a b :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos e) (Nat.le_succ n))).trans hABound_9
    exact_mod_cast hNormLeT _ h
  have extInProof : 1 ≤ corollariesUpdateCondition_23 e (4 * b + 3) := by
    unfold corollariesUpdateCondition_23
    exact Nat.succ_le_of_lt (by positivity)
  have hz1Impl : 1 ≤ z := extInProof.trans hABound_10
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz1Impl
  have hB0 : (0 : ℝ) ≤ #(Icc lo hi) := Nat.cast_nonneg _
  have realInProof_35 : (((4 * b + 3 : ℕ) : ℝ) + 1) = 4 * ((b : ℝ) + 1) := by push_cast; ring
  have hBc : (#(Icc lo hi) : ℝ) = #(Icc (lo 0) (hi 0)) * #(Icc (Fin.tail lo) (Fin.tail hi)) := by
    exact_mod_cast iccIdentity_8 lo hi
  have hBt : IsWideBox X (1 / ((a : ℝ) + 1)) (Fin.tail lo) (Fin.tail hi) := fun i => hB i.succ
  have hS₁ : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    have h := hIH c hc e rangeInProof_4 hscImpl a (4 * b + 3) X (hNormLeT _ hX₁) _ _ hBt
    rw [realInProof_35] at h
    have hmono : #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧ z < p ∧
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} ≤
          iccFilter c (arithmeticAbelianHeights_15 n e rangeInProof_4 a (4 * b + 3)) (Fin.tail lo) (Fin.tail hi) := by
      unfold iccFilter
      apply card_le_card
      intro y
      simp only [mem_filter]
      rintro ⟨hy, p, hp, hPowEqPolynomial_2, hd⟩
      exact ⟨hy, p, hp, by omega, hd⟩
    calc (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ)
        ≤ ((#(Icc (lo 0) (hi 0)) * #{y ∈ Icc (Fin.tail lo) (Fin.tail hi) | ∃ p : ℕ, p.Prime ∧
            z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} : ℕ) : ℝ) :=
          Nat.cast_le.2 (iccBound_6 lo hi (fun y => ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval y c))
      _ ≤ #(Icc (lo 0) (hi 0)) * (#(Icc (Fin.tail lo) (Fin.tail hi)) / (4 * ((b : ℝ) + 1))) := by
          push_cast
          gcongr
          exact (Nat.cast_le.2 hmono).trans h
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by rw [hBc]; ring
  have hE : ∀ E : ℕ, 4 * (b + 1) * E ≤ z →
      (E : ℝ) / z * #(Icc lo hi) ≤ #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    intro E hEqInProof_43
    have hEImpl : (4 * ((b : ℝ) + 1)) * E ≤ z := by exact_mod_cast hEqInProof_43
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hzpos (by positivity)]
    nlinarith
  have hS₂ := tailInProof_9 (n + 1) 2 ![MvPolynomial.rename Fin.succ c, F₁] e rangeInProof_4 hcF
    (Fin.forall_fin_two.2 ⟨mvPolynomialRename_13 (Fin.succ_injective n) hscImpl, hsF⟩) a z hz1Impl X
    (hNormLeT _ hX₂) lo hi hB
  have hMvPolynomialIdentity_13 := tailInProof_9 (n + 1) 2 ![MvPolynomial.rename Fin.succ
      ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] (corollariesUpdateCondition_21 e)
    (sInfInProof n e rangeInProof_4) hDF
    (Fin.forall_fin_two.2 ⟨mvPolynomialRename_13 (Fin.succ_injective n) boundedDegree_140,
      hsF.tailInProof_3 (by unfold corollariesUpdateCondition_21 corollariesUpdateCondition_4; omega) (kLeSInf e rangeInProof_4)⟩)
    a z hz1Impl X (hNormLeT _ hX₃) lo hi hB
  have monicInProof_35 := hE _ hz₂
  have hMonoIdentity := hE _ hAlgebraMapIdentity_36
  have hLogBound_36 : ∀ y ∈ Icc (Fin.tail lo) (Fin.tail hi), (#{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
      p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc (lo 0) (hi 0)) / (4 * ((b : ℝ) + 1)) := by
    intro y hy
    rw [mem_Icc] at hy
    have distInProof_15 : ∀ i, |(y i : ℝ)| ≤ X := by
      intro i
      obtain ⟨h1, h2, -⟩ := hB i.succ
      have h3 : (lo i.succ : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h4 : (y i : ℝ) ≤ hi i.succ := by exact_mod_cast hy.2 i
      rw [abs_le]
      constructor <;> linarith
    by_cases h0 : MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff = 0
    · have hempty : ({t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ, p.Prime ∧
          z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
            MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁}) = ∅ := by
        apply filter_false_of_mem
        rintro t - ⟨p, -, -, hnd, -⟩
        exact hnd (h0 ▸ dvd_zero _)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    have hlc : MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ≠ 0 :=
      right_ne_zero_of_mul h0
    have hMvPolynomialIdentity_80 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).leadingCoeff =
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
    have rEqZero : (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at hMvPolynomialIdentity_80
      exact hlc hMvPolynomialIdentity_80.symm
    have hdegImpl : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).natDegree ≤ e :=
      natDegree_map_le.trans (by
        rw [MvPolynomial.natDegree_finSuccEquiv]
        exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hsF.1)
    have hcoeff : ∀ i, |(((MvPolynomial.finSuccEquiv ℤ n F₁).map
        (MvPolynomial.eval y)).coeff i : ℝ)| ≤ (X + 1) ^ (e + 1) := by
      intro i
      rw [Polynomial.coeff_map]
      calc _ ≤ ((e : ℝ) + 1) ^ n * rangeInProof_4 * X ^ e :=
            mvPolynomialEval_26 _ (mvPolynomialFinSuccEquiv hsF i) y (by linarith) distInProof_15
        _ ≤ X * X ^ e := by gcongr
        _ = X ^ (e + 1) := by ring
        _ ≤ (X + 1) ^ (e + 1) := by gcongr; linarith
    have hidImpl : U.map (MvPolynomial.eval y) *
        (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) +
        V.map (MvPolynomial.eval y) *
          derivative ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)) =
        Polynomial.C (MvPolynomial.eval y D) := by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
        Polynomial.map_C]
    have logHeightLeFinrank : ∀ t : ℤ, ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).eval t =
        MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁ :=
      fun t => (MvPolynomial.eval_eq_eval_mv_eval' y t F₁).symm
    obtain ⟨ha0, hb0Impl, hw0⟩ := hB 0
    have hValueNonneg_21 : (0 : ℝ) ≤ 1 / ((a : ℝ) + 1) := by positivity
    have hOneBound_22 : 1 / ((a : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have hPowEqRpowNonneg : (0 : ℝ) ≤ X ^ (1 / ((a : ℝ) + 1)) := Real.rpow_nonneg (by linarith) _
    have hab : lo 0 ≤ hi 0 := by
      have : (0 : ℝ) ≤ ((hi 0 - lo 0 : ℤ) : ℝ) := hPowEqRpowNonneg.trans hw0
      have : (0 : ℤ) ≤ hi 0 - lo 0 := by exact_mod_cast this
      omega
    obtain ⟨DifferentiableAtInlIdentityCondition, hPInProof_3⟩ : ∃ DifferentiableAtInlIdentityCondition : ℕ, #(Icc (lo 0) (hi 0)) = DifferentiableAtInlIdentityCondition := ⟨_, rfl⟩
    have hH : (DifferentiableAtInlIdentityCondition : ℤ) = hi 0 - lo 0 + 1 := by
      rw [← hPInProof_3, Int.card_Icc_of_le _ _ (by omega)]
      ring
    have coeffCondition_100 : (DifferentiableAtInlIdentityCondition : ℝ) = (hi 0 : ℝ) - lo 0 + 1 := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hH
      push_cast at this
      exact this
    have hIccEqIco : Icc (lo 0) (hi 0) = Ioc (lo 0 - 1) (lo 0 - 1 + DifferentiableAtInlIdentityCondition) := by
      ext t
      simp only [mem_Icc, mem_Ioc]
      omega
    have hpowImpl : (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ (DifferentiableAtInlIdentityCondition : ℝ) := by
      calc (X + 1) ^ (1 / ((a : ℝ) + 1)) ≤ X ^ (1 / ((a : ℝ) + 1)) + 1 :=
            powBoundInProof_1339 (by linarith) hValueNonneg_21 hOneBound_22
        _ ≤ ((hi 0 - lo 0 : ℤ) : ℝ) + 1 := by linarith
        _ = DifferentiableAtInlIdentityCondition := by rw [coeffCondition_100]; push_cast; ring
    have key := argumentInProof_9 e (e + 1) a (4 * b + 3) z hABound_10 (X + 1)
      (by have := hNormLeT _ hSubZsmulIdentity; linarith)
      ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y))
      (U.map (MvPolynomial.eval y)) (V.map (MvPolynomial.eval y)) (MvPolynomial.eval y D)
      (lo 0 - 1) DifferentiableAtInlIdentityCondition rEqZero hdegImpl hcoeff hidImpl (by push_cast; linarith)
      (by rw [coeffCondition_100]; push_cast; linarith) hpowImpl
    rw [realInProof_35] at key
    rw [hPInProof_3]
    refine le_trans ?_ key
    exact_mod_cast card_le_card (by
      rw [hIccEqIco]
      intro t
      simp only [mem_filter]
      rintro ⟨ht, p, hp, hPowEqPolynomial_2, hnd, hd⟩
      refine ⟨ht, p, hp, hPowEqPolynomial_2, by rwa [hMvPolynomialIdentity_80], ?_⟩
      rwa [logHeightLeFinrank])
  have hIccStrictBound : (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
    calc _ ≤ ((∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi), #{t ∈ Icc (lo 0) (hi 0) | ∃ p : ℕ,
            p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℕ) : ℝ) := by
          refine Nat.cast_le.2 (iccBound_13 lo hi (fun t y => ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁))
      _ ≤ ∑ y ∈ Icc (Fin.tail lo) (Fin.tail hi),
            (#(Icc (lo 0) (hi 0)) : ℝ) / (4 * ((b : ℝ) + 1)) := by
          push_cast
          exact sum_le_sum hLogBound_36
      _ = #(Icc lo hi) / (4 * ((b : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul, hBc]
          ring
  have hsplit := addBound_323 (Icc lo hi)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ c * F₁))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (![MvPolynomial.rename Fin.succ c, F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x
      (![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁)
    (by
      rintro x - ⟨p, hp, hPowEqPolynomial_2, hdvd⟩
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hrc : MvPolynomial.eval x (MvPolynomial.rename Fin.succ c) =
          MvPolynomial.eval (Fin.tail x) c := by
        rw [MvPolynomial.eval_rename]
        rfl
      have hRangeIdentity_4 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ
          ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)) =
          MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff := by
        rw [MvPolynomial.eval_rename, map_mul, mul_comm]
        rfl
      rw [map_mul, hrc] at hdvd
      by_cases hpc : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) c
      · by_cases hpF : (p : ℤ) ∣ MvPolynomial.eval x F₁
        · refine Or.inl (Or.inl (Or.inr ⟨p, hp, hPowEqPolynomial_2, ?_⟩))
          intro i
          fin_cases i
          · simpa [hrc] using hpc
          · simpa using hpF
        · exact Or.inl (Or.inl (Or.inl ⟨p, hp, hPowEqPolynomial_2, hp'.pow_dvd_of_dvd_mul_right 2 hpF hdvd⟩))
      · have hp2 : (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F₁ := hp'.pow_dvd_of_dvd_mul_left 2 hpc hdvd
        by_cases hpD : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff
        · refine Or.inl (Or.inr ⟨p, hp, hPowEqPolynomial_2, ?_⟩)
          intro i
          fin_cases i
          · change (p : ℤ) ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ
              ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D))
            rw [hRangeIdentity_4]
            exact hpD
          · simpa using (dvd_pow_self (p : ℤ) two_ne_zero).trans hp2
        · refine Or.inr ⟨p, hp, hPowEqPolynomial_2, hpD, ?_⟩
          rwa [Fin.cons_self_tail])
  unfold iccPrime at hS₂ hMvPolynomialIdentity_13
  have hsplit' := (Nat.cast_le (α := ℝ)).2 hsplit
  push_cast at hsplit'
  have hq : (#(Icc lo hi) : ℝ) / (4 * ((b : ℝ) + 1)) = #(Icc lo hi) / ((b : ℝ) + 1) / 4 := by
    rw [div_div, mul_comm]
  linarith

end Corollaries.PowerFreeValues

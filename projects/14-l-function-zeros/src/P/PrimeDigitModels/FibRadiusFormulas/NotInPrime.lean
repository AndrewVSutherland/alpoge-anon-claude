module
public import P.PrimeDigitModels.FibRadiusFormulas.ExpandLtMemNhds

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.ComplexCarrier
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry Classical

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def push (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (v : OnePoint (ZMod p)) : ℝ≥0 :=
  ∑ i, if x i = v then w i else 0

def onePointZMod_22 (x : ι → OnePoint (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  Finset.univ.image x

def evalInProof_2 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) : ℝ :=
  (onePointZMod_7 (onePointZMod_22 x) (push w x) : ℝ) ^ 2 - (max (minInProof_3 (onePointZMod_22 x) (push w x)) 0) ^ 2

def onePointZMod_40 (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : OnePoint (ZMod p) → OnePoint (ZMod p) :=
  onePointZMod_14 Finset.univ fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0

def notInPrime (w : ι → ℝ≥0) (x : ι → OnePoint (ZMod p)) (i : ι) : Prop :=
  ((Finset.univ.filter fun v => onePointZMod_40 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
    onePointZMod_40 w x i (x i) = x i

variable (w : ι → ℝ≥0)

theorem evalNonnegInProof (x : ι → OnePoint (ZMod p)) : 0 ≤ evalInProof_2 w x := by
  unfold evalInProof_2
  have h1 := maxBound_15 (onePointZMod_22 x) (push w x)
  have h0 : (0 : ℝ) ≤ max (minInProof_3 (onePointZMod_22 x) (push w x)) 0 := le_max_right _ _
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (add_nonneg h0 h0)]

theorem updateIdentity_38 (x : ι → OnePoint (ZMod p)) (i : ι) (v : OnePoint (ZMod p)) :
    onePointZMod_40 w (Function.update x i v) i = onePointZMod_40 w x i := by
  unfold onePointZMod_40
  congr 1
  funext u
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · simp [hj]
  · rw [Function.update_of_ne hj]

theorem pushEqSum_5 (x : ι → OnePoint (ZMod p)) (P : OnePoint (ZMod p) → Prop) :
    ∑ v ∈ onePointZMod_22 x with P v, (push w x v : ℝ) = ∑ i, if P (x i) then (w i : ℝ) else 0 := by
  simp only [push, NNReal.coe_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hx : x i ∈ onePointZMod_22 x := Finset.mem_image_of_mem x (Finset.mem_univ i)
  by_cases hP : P (x i)
  · rw [Finset.sum_eq_single (x i)]
    · simp [hP]
    · intro v _ hvImpl
      simp [Ne.symm hvImpl]
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hx, hP⟩) h
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun v hvImpl => ?_
    have hv' := (Finset.mem_filter.1 hvImpl).2
    have : x i ≠ v := fun h => hP (h ▸ hv')
    simp [this]

theorem pushEqSum_3 (x : ι → OnePoint (ZMod p)) : ∑ v ∈ onePointZMod_22 x, (push w x v : ℝ) = ∑ i, (w i : ℝ) := by
  have h := pushEqSum_5 w x fun _ => True
  simpa using h

theorem pushIdentity_23 (x : ι → OnePoint (ZMod p)) :
    (fun v => if v ∈ onePointZMod_22 x then push w x v else 0) = push w x := by
  funext v
  by_cases hvImpl : v ∈ onePointZMod_22 x
  · simp [hvImpl]
  · rw [if_neg hvImpl]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x i ≠ v := fun h => hvImpl (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
    simp [this]

theorem pushIdentity_20 (x : ι → OnePoint (ZMod p)) (i : ι) :
    ∑ v, |(push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ)| = w i := by
  have hd : ∀ v, (push w x v : ℝ) - ((∑ j, if j ≠ i ∧ x j = v then w j else 0 : ℝ≥0) : ℝ) =
      if x i = v then (w i : ℝ) else 0 := by
    intro v
    simp only [push, NNReal.coe_sum]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · by_cases h : x i = v <;> simp [h]
    · intro j _ hj
      by_cases h : x j = v <;> simp [h, hj]
    · simp
  simp_rw [hd]
  have ha : ∀ v, |(if x i = v then (w i : ℝ) else 0)| = if x i = v then (w i : ℝ) else 0 := by
    intro v
    split_ifs <;> simp
  simp_rw [ha]
  simp

theorem evalLeCard_4 {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (mvPowerSeriesPderiv : ∑ i, (w i : ℝ) ≤ 2 * p) (x : ι → OnePoint (ZMod p)) :
    evalInProof_2 w x ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 +
      2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if notInPrime w x i then 1 else 0) := by
  have hValueNonneg : (0 : ℝ) ≤ onePointZMod_7 (onePointZMod_22 x) (push w x) := NNReal.coe_nonneg _
  have hk0Impl : (0 : ℝ) ≤ (Fintype.card ι : ℝ) / p := by positivity
  have hmax := maxBound_15 (onePointZMod_22 x) (push w x)
  have hValuePos_34 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) * (if notInPrime w x i then 1 else 0) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have hRHSImpl : 0 ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if notInPrime w x i then 1 else 0) := by positivity
  have hexc : evalInProof_2 w x ≤ (onePointZMod_7 (onePointZMod_22 x) (push w x) : ℝ) ^ 2 := by
    unfold evalInProof_2
    nlinarith [sq_nonneg (max (minInProof_3 (onePointZMod_22 x) (push w x)) 0)]
  by_cases hA : (onePointZMod_7 (onePointZMod_22 x) (push w x) : ℝ) ≤ max a ((Fintype.card ι : ℝ) / p) ∨
      (onePointZMod_7 (onePointZMod_22 x) (push w x) : ℝ) ≤ minInProof_3 (onePointZMod_22 x) (push w x)
  · rcases hA with hA | hA
    · have hsq : (onePointZMod_7 (onePointZMod_22 x) (push w x) : ℝ) ^ 2 ≤ a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 := by
        rcases le_total a ((Fintype.card ι : ℝ) / p) with h | h
        · rw [max_eq_right h] at hA
          nlinarith [mul_le_mul hA hA hValueNonneg hk0Impl, sq_nonneg a]
        · rw [max_eq_left h] at hA
          nlinarith [mul_le_mul hA hA hValueNonneg (le_trans hValueNonneg hA), sq_nonneg ((Fintype.card ι : ℝ) / p)]
      linarith
    · have h0 : evalInProof_2 w x = 0 := by
        unfold evalInProof_2
        have : max (minInProof_3 (onePointZMod_22 x) (push w x)) 0 = onePointZMod_7 (onePointZMod_22 x) (push w x) :=
          le_antisymm hmax (le_max_of_le_left hA)
        rw [this]
        ring
      rw [h0]
      nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]
  push_neg at hA
  obtain ⟨hA1, hA2⟩ := hA
  set N := onePointZMod_22 x with hN
  set ω := push w x with hω
  have hFind_2 : ∑ v ∈ N, (ω v : ℝ) = ∑ i, (w i : ℝ) := pushEqSum_3 w x
  have hFilterIdentity_3 : (N.card : ℝ) ≤ Fintype.card ι := by
    have : N.card ≤ Fintype.card ι := (Finset.card_image_le).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
  have hAlgebraMapIdentity_49 : (onePointZMod_7 N ω : ℝ) ≤ ∑ i, (w i : ℝ) := by
    have h := sumBound_6 N ω
    rw [← hFind_2]
    exact_mod_cast h
  have hBMembershipEqLtOfLtOfLe : 0 < a := by
    by_contra h
    push_neg at h
    have hw0 : ∑ i, (w i : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun i _ => (ha i).trans h
    have : (Fintype.card ι : ℝ) / p < onePointZMod_7 N ω := lt_of_le_of_lt (le_max_right _ _) hA1
    linarith
  have hfix := univLeCard_14 N ω (by rw [hFind_2]; exact mvPowerSeriesPderiv) hBMembershipEqLtOfLtOfLe (by
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hA1) (max_lt ?_ hA2)
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (le_max_right _ _) hA1)
    exact div_le_div_of_nonneg_right hFilterIdentity_3 (Nat.cast_nonneg _))
  have hCardEqBy_180 : ∑ i, (w i : ℝ) ≤ Fintype.card ι * a := by
    calc ∑ i, (w i : ℝ) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => ha i
      _ = Fintype.card ι * a := by simp [Finset.sum_const, Finset.card_univ]
  have hCastToBlocks : ((Finset.univ.filter fun v => onePointZMod_14 N ω v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 := by
    refine hfix.trans ?_
    have : (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * a) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity), hFind_2]
      calc (∑ i, (w i : ℝ)) * N.card ≤ (Fintype.card ι * a) * Fintype.card ι :=
            mul_le_mul hCardEqBy_180 hFilterIdentity_3 (Nat.cast_nonneg _) (by positivity)
        _ = (Fintype.card ι : ℝ) ^ 2 / 2 * (2 * a) := by ring
    linarith
  have hLtOfLtOfLeIdentity_40 : (0 : ℝ) < onePointZMod_7 N ω := lt_of_lt_of_le hBMembershipEqLtOfLtOfLe (le_max_left _ _) |>.trans hA1
  have hValuationEqZeroLtIff : 0 < onePointZMod_7 N ω := by exact_mod_cast hLtOfLtOfLeIdentity_40
  have hU := univIdentity_44 N ω
  rw [hN, hω, pushIdentity_23 w x, ← hN, ← hω] at hU
  obtain ⟨hUdImpl, hUp⟩ := hU
  have hCls_3 := hUp hValuationEqZeroLtIff
  have hoff : ∀ i, onePointZMod_40 w x i = onePointZMod_14 N ω := by
    intro i
    have hsum := pushIdentity_20 w x i
    have hlip := subLeSum Finset.univ ω (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)
    rw [hsum, hUdImpl] at hlip
    have hwa : (w i : ℝ) < onePointZMod_7 N ω := lt_of_le_of_lt (ha i) (lt_of_le_of_lt (le_max_left _ _) hA1)
    have hAlgOfSizeIdentity_3 : (0 : ℝ) < onePointZMod_7 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      have := (abs_le.1 hlip).2
      linarith
    by_contra hNeInProof
    have hne' : onePointZMod_14 Finset.univ ω ≠ onePointZMod_14 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0) := by
      rw [hCls_3]
      exact fun h => hNeInProof h.symm
    rcases minEqSum Finset.univ ω _ hne' with h | h
    · rw [hUdImpl] at h
      have h2 : (0 : ℝ≥0) < min (onePointZMod_7 N ω)
          (onePointZMod_7 Finset.univ (fun v => ∑ j, if j ≠ i ∧ x j = v then w j else 0)) :=
        lt_min hValuationEqZeroLtIff (by exact_mod_cast hAlgOfSizeIdentity_3)
      rw [h] at h2
      exact lt_irrefl _ h2
    · rw [hsum, hUdImpl] at h
      linarith
  have hSumIdentityIdentity_5 := sumIdentity_427 N ω hValuationEqZeroLtIff
  rw [hFind_2, hN, hω, pushEqSum_5 w x (fun v => onePointZMod_14 (onePointZMod_22 x) (push w x) v = v), ← hN, ← hω] at hSumIdentityIdentity_5
  have hUnivGtGood : ∑ i, (if onePointZMod_14 N ω (x i) = x i then (w i : ℝ) else 0) ≤
      ∑ i, (w i : ℝ) * (if notInPrime w x i then 1 else 0) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : onePointZMod_14 N ω (x i) = x i
    · have hb : notInPrime w x i := ⟨by rw [hoff i]; exact hCastToBlocks, by rw [hoff i]; exact h⟩
      simp [h, hb]
    · rw [if_neg h]
      exact mul_nonneg (NNReal.coe_nonneg _) (by split_ifs <;> norm_num)
  have h2 : ∑ i, (w i : ℝ) ≤ 2 * ∑ i, (w i : ℝ) * (if notInPrime w x i then 1 else 0) := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hValuePos_34
  calc evalInProof_2 w x ≤ (onePointZMod_7 N ω : ℝ) ^ 2 := hexc
    _ ≤ (∑ i, (w i : ℝ)) ^ 2 := pow_le_pow_left₀ hValueNonneg hAlgebraMapIdentity_49 2
    _ ≤ 2 * (∑ i, (w i : ℝ)) * ∑ i, (w i : ℝ) * (if notInPrime w x i then 1 else 0) := by nlinarith [h3]
    _ ≤ _ := by nlinarith [sq_nonneg a, sq_nonneg ((Fintype.card ι : ℝ) / p)]

variable {T : ι → Type} [∀ i, Fintype (T i)] (cls : ∀ i, T i → OnePoint (ZMod p)) (π : ∀ i, T i → ℝ≥0)

omit [Fact p.Prime] in
theorem updateEqUniv_7 (i : ι) (t : ∀ j, T j) (s : T i) :
    ∏ j, (π j (Function.update t i s j) : ℝ) = (π i s : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fact p.Prime] in
theorem updateEqSum_6 (i : ι) (G : (∀ j, T j) → ℝ) :
    ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) =
      ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
  let e : (∀ j, T j) × T i ≃ (∀ j, T j) × T i :=
    { toFun := fun q => (Function.update q.1 i q.2, q.1 i)
      invFun := fun q => (Function.update q.1 i q.2, q.1 i)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have hP : ∀ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = (π i (t i) : ℝ) * ∏ j ∈ Finset.univ.erase i, (π j (t j) : ℝ) := by
    intro t
    have h := updateEqUniv_7 π i t (t i)
    rwa [Function.update_eq_self] at h
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← e.sum_comp]
  refine Fintype.sum_congr _ _ fun q => ?_
  obtain ⟨t, s⟩ := q
  simp only [e, Equiv.coe_fn_mk, Function.update_idem, Function.update_eq_self, Function.update_self]
  rw [updateEqUniv_7 π i t s, hP t]
  ring

omit [Fact p.Prime] in
theorem sumEqOne_9 (hπ : ∀ i, ∑ t, π i t = 1) : ∑ t : ∀ j, T j, ∏ j, (π j (t j) : ℝ) = 1 := by
  rw [← Fintype.prod_sum (fun j (s : T j) => (π j s : ℝ))]
  refine Finset.prod_eq_one fun i _ => ?_
  exact_mod_cast hπ i

theorem notInPrimeLeCard (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    (i : ι) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (if notInPrime w (fun j => cls j (t j)) i then 1 else 0) ≤
      ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
  have kInProof : 0 ≤ ρ := le_trans (Finset.sum_nonneg fun t _ => by split_ifs <;> simp) (hρ i OnePoint.infty)
  have hπi : ∑ s, (π i s : ℝ) = 1 := by exact_mod_cast hπ i
  set G : (∀ j, T j) → ℝ := fun t => if notInPrime w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hinner : ∀ t : ∀ j, T j, ∑ s, (π i s : ℝ) * G (Function.update t i s) ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
    intro t
    set x : ι → OnePoint (ZMod p) := fun j => cls j (t j) with hx
    have hupd : ∀ s, (fun j => cls j (Function.update t i s j)) = Function.update x i (cls i s) := by
      intro s
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj, hx]
    have hMvPolynomialEqZero : ∀ s, G (Function.update t i s) =
        if ((Finset.univ.filter fun v => onePointZMod_40 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧
          onePointZMod_40 w x i (cls i s) = cls i s then 1 else 0 := by
      intro s
      simp only [hG, hupd s, notInPrime, updateIdentity_38, Function.update_self]
    simp_rw [hMvPolynomialEqZero]
    by_cases hC : ((Finset.univ.filter fun v => onePointZMod_40 w x i v = v).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 / 2 + 1
    · have h1 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => onePointZMod_40 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ onePointZMod_40 w x i (cls i s) = cls i s then 1 else 0) =
          ∑ v ∈ Finset.univ.filter (fun v => onePointZMod_40 w x i v = v), if cls i s = v then (π i s : ℝ) else 0 := by
        intro s
        rw [Finset.sum_ite_eq]
        simp [hC]
      simp_rw [h1]
      rw [Finset.sum_comm]
      calc ∑ v ∈ Finset.univ.filter (fun v => onePointZMod_40 w x i v = v), ∑ s, (if cls i s = v then (π i s : ℝ) else 0)
          ≤ ∑ _v ∈ Finset.univ.filter (fun v => onePointZMod_40 w x i v = v), ρ := Finset.sum_le_sum fun v _ => hρ i v
        _ = ((Finset.univ.filter fun v => onePointZMod_40 w x i v = v).card : ℝ) * ρ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) * ρ := mul_le_mul_of_nonneg_right hC kInProof
        _ = _ := by ring
    · have h0 : ∀ s, (π i s : ℝ) * (if ((Finset.univ.filter fun v => onePointZMod_40 w x i v = v).card : ℝ) ≤
            (Fintype.card ι : ℝ) ^ 2 / 2 + 1 ∧ onePointZMod_40 w x i (cls i s) = cls i s then 1 else 0) = 0 := by
        intro s
        simp [hC]
      simp_rw [h0]
      simp only [Finset.sum_const_zero]
      positivity
  calc ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * G t
      = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G t := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum, hπi]
        ring
    _ = ∑ t : ∀ j, T j, ∑ s : T i, (∏ j, (π j (t j) : ℝ)) * π i s * G (Function.update t i s) :=
        (updateEqSum_6 π i G).symm
    _ = ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * ∑ s, (π i s : ℝ) * G (Function.update t i s) := by
        refine Fintype.sum_congr _ _ fun t => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
    _ ≤ ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
        Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (hinner t) (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _)
    _ = ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := by
        rw [← Finset.sum_mul, sumEqOne_9 π hπ, one_mul]

theorem evalLeCard_2 (hπ : ∀ i, ∑ t, π i t = 1) {ρ : ℝ} (hρ : ∀ i v, ∑ t, (if cls i t = v then (π i t : ℝ) else 0) ≤ ρ)
    {a : ℝ} (ha : ∀ i, (w i : ℝ) ≤ a) (mvPowerSeriesPderiv : ∑ i, (w i : ℝ) ≤ 2 * p) :
    ∑ t : ∀ j, T j, (∏ j, (π j (t j) : ℝ)) * evalInProof_2 w (fun j => cls j (t j)) ≤
      a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * (∑ i, (w i : ℝ)) ^ 2 := by
  set A : ℝ := a ^ 2 + ((Fintype.card ι : ℝ) / p) ^ 2 with hA
  set Ω : ℝ := ∑ i, (w i : ℝ) with spaceBall
  set P : (∀ j, T j) → ℝ := fun t => ∏ j, (π j (t j) : ℝ) with hP
  set G : ι → (∀ j, T j) → ℝ := fun i t => if notInPrime w (fun j => cls j (t j)) i then 1 else 0 with hG
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _
  have hValuePos_34 : 0 ≤ Ω := Finset.sum_nonneg fun i _ => NNReal.coe_nonneg _
  have hInrMembership : ∑ t, P t = 1 := sumEqOne_9 π hπ
  have hUnivGtGood : ∀ i, ∑ t, P t * G i t ≤ ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1) := fun i => notInPrimeLeCard w cls π hπ hρ i
  have hptImpl : ∀ t, evalInProof_2 w (fun j => cls j (t j)) ≤ A + 2 * Ω * ∑ i, (w i : ℝ) * G i t :=
    fun t => evalLeCard_4 w ha mvPowerSeriesPderiv _
  have e1 : ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) = 2 * Ω * ∑ i, (w i : ℝ) * ∑ t, P t * G i t := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  have e2 : ∑ i, (w i : ℝ) * ∑ t, P t * G i t ≤ ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hUnivGtGood i) (NNReal.coe_nonneg _)
  have e3Impl : ∑ i, (w i : ℝ) * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) =
      Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1)) := by
    rw [← Finset.sum_mul]
  calc ∑ t, P t * evalInProof_2 w (fun j => cls j (t j))
      ≤ ∑ t, P t * (A + 2 * Ω * ∑ i, (w i : ℝ) * G i t) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hptImpl t) (hP0 t)
    _ = ∑ t, (A * P t + P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t)) :=
        Finset.sum_congr rfl fun t _ => by ring
    _ = A * ∑ t, P t + ∑ t, P t * (2 * Ω * ∑ i, (w i : ℝ) * G i t) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ A * 1 + 2 * Ω * (Ω * (ρ * ((Fintype.card ι : ℝ) ^ 2 / 2 + 1))) := by
        rw [hInrMembership, e1, ← e3Impl]
        have := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 2 * Ω)
        linarith
    _ = A + ρ * ((Fintype.card ι : ℝ) ^ 2 + 2) * Ω ^ 2 := by ring

end ZeroFreeHalfPlane.ComplexCarrier

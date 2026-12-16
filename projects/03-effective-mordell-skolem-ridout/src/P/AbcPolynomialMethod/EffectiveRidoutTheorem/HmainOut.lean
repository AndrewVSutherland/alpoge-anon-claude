module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.CardVolumeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial MeasureTheory

private def arithmeticRoth_132 (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1

private theorem nStrictBound_5 (n : ℕ) (k : Fin (2 * n - 1)) : arithmeticRoth_132 n k < n := by
  have := k.2
  unfold arithmeticRoth_132
  split_ifs <;> omega

private def elimInr_79 (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ elimInr (arithmeticRoth_2 n) where
  toFun
    | none => ⟨(1, 0), by simp only [arithmeticRoth_2]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, arithmeticRoth_132 n k), nStrictBound_5 n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [arithmeticRoth_2] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [arithmeticRoth_2] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, arithmeticRoth_132]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, arithmeticRoth_132, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [arithmeticRoth_2] at hj
    fin_cases l
    · simp [arithmeticRoth_132, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, arithmeticRoth_132]
        congr 2
        omega

private theorem elimInrEqRange (n : ℕ) (hn : 1 ≤ n) (f : elimInr (arithmeticRoth_2 n) → ℝ) :
    ∑ v, f v = f (elimInr_79 n hn none) + ∑ k, f (elimInr_79 n hn (some k)) := by
  rw [← (elimInr_79 n hn).sum_comp, Fintype.sum_option]

private theorem supportIdentity_6 (p n : ℕ) (ω : Fin 2 → ℝ) (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) :
    asIdealEqP p ω a = ∑ v, ω v.1.1 * natDegreeBound p v * a v := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]

private def arithmeticRoth_133 (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}

private theorem cardEqN (n : ℕ) (hn : 1 ≤ n) : (arithmeticRoth_133 n).card = n := by
  rw [arithmeticRoth_133, Fin.card_filter_val_lt]
  omega

private theorem elimInrIdentity_22 (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    natDegreeBound p (elimInr_79 n hn (some k)) = (p : ℝ) ^ arithmeticRoth_132 n k * natDegreeBound p (elimInr_79 n hn none) := by
  simp only [natDegreeBound, elimInr_79, Equiv.coe_fn_mk, arithmeticRoth_2]
  ring

private theorem elimInrEqOne_3 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    natDegreeBound p (elimInr_79 n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [natDegreeBound, elimInr_79, Equiv.coe_fn_mk, arithmeticRoth_2, zero_add, pow_one, h]
  field_simp

private theorem elimInrEqPow_5 (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    natDegreeBound p (elimInr_79 n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - arithmeticRoth_132 n k) := by
  have hl := nStrictBound_5 n k
  have h : (p : ℝ) ^ n = p ^ (arithmeticRoth_132 n k + 1) * p ^ (n - 1 - arithmeticRoth_132 n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [natDegreeBound, elimInr_79, Equiv.coe_fn_mk, arithmeticRoth_2]
  rw [h, inv_pow]
  field_simp

private theorem sumIdentity_14 (p n : ℕ) (hn : 1 ≤ n) (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) :
    asIdealEqP p 1 a = natDegreeBound p (elimInr_79 n hn none) * a (elimInr_79 n hn none) +
      ∑ k, natDegreeBound p (elimInr_79 n hn (some k)) * a (elimInr_79 n hn (some k)) := by
  rw [supportIdentity_6, elimInrEqRange n hn]
  simp

private theorem elimInrIdentity_20 (p n : ℕ) (hn : 1 ≤ n) (a : ProjectiveVarietiesCondition (arithmeticRoth_2 n)) :
    asIdealEqP p arithmeticRoth_32 a = ∑ k ∈ arithmeticRoth_133 n,
      natDegreeBound p (elimInr_79 n hn (some k)) * a (elimInr_79 n hn (some k)) := by
  rw [supportIdentity_6, elimInrEqRange n hn, arithmeticRoth_133, Finset.sum_filter]
  simp [arithmeticRoth_32, elimInr_79]

private theorem sumBound_210 (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
  have hq : p⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos hp
  calc ∑ i ∈ T, p⁻¹ ^ i ≤ ∑ i ∈ T, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hq i
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _

private theorem elimInrBound_2 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ arithmeticRoth_133 n, natDegreeBound p (elimInr_79 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => elimInrEqPow_5 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - arithmeticRoth_132 n k)]
  · exact sumBound_210 _ hp _
  · intro k hk k' hk' h
    simp only [arithmeticRoth_133, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [arithmeticRoth_132, hk, hk', ite_true] at h
    ext
    omega

private theorem elimInrBound_4 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (arithmeticRoth_133 n)ᶜ, natDegreeBound p (elimInr_79 n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => elimInrEqPow_5 p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - arithmeticRoth_132 n k)]
  · exact sumBound_210 _ hp _
  · intro k hk k' hk' h
    simp only [arithmeticRoth_133, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [arithmeticRoth_132, hk, hk', ite_false] at h
    ext
    omega

private theorem depBound_14 (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, natDegreeBound p (elimInr_79 n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (arithmeticRoth_133 n)]
  linarith [elimInrBound_2 p n hn hp, elimInrBound_4 p n hn hp]

private def finsuppEquivFunOnFinite_23 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    ProjectiveVarietiesCondition (arithmeticRoth_2 n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((elimInr_79 n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ arithmeticRoth_132 n k * m k) m

private theorem elimInrIdentity_19 (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : finsuppEquivFunOnFinite_23 p n hn e m (elimInr_79 n hn (some k)) = m k := by
  simp [finsuppEquivFunOnFinite_23]

private theorem elimInrEqSum (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    finsuppEquivFunOnFinite_23 p n hn e m (elimInr_79 n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ arithmeticRoth_132 n k * m k := by
  simp [finsuppEquivFunOnFinite_23]

private theorem elimInrIdentity_21 (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, natDegreeBound p (elimInr_79 n hn (some k)) * (m k : ℝ) =
      natDegreeBound p (elimInr_79 n hn none) * ((∑ k, p ^ arithmeticRoth_132 n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [elimInrIdentity_22]
  ring

private theorem elimInrBound_5 (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (arithmeticRoth_36 p n e).ncard ∧
    (arithmeticRoth_63 p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ arithmeticRoth_133 n, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < natDegreeBound p (elimInr_79 n hn none) := by
    have := elimInrEqOne_3 p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ natDegreeBound p (elimInr_79 n hn (some k)) := fun k => by
    rw [elimInrIdentity_22]
    positivity
  have flatAlgebraMap : ∀ a ∈ arithmeticRoth_36 p n e,
      ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (a (elimInr_79 n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : asIdealEqP p 1 a = e := ha
    rw [sumIdentity_14 p n hn a] at ha'
    have : 0 ≤ natDegreeBound p (elimInr_79 n hn none) * (a (elimInr_79 n hn none) : ℝ) := by positivity
    linarith
  have hInjOnGtElimInr : Set.InjOn (fun a : ProjectiveVarietiesCondition (arithmeticRoth_2 n) => fun k => a (elimInr_79 n hn (some k)))
      (arithmeticRoth_36 p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (elimInr_79 n hn (some k)) = b (elimInr_79 n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, natDegreeBound p (elimInr_79 n hn (some k)) * (a (elimInr_79 n hn (some k)) : ℝ) =
        ∑ k, natDegreeBound p (elimInr_79 n hn (some k)) * (b (elimInr_79 n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : asIdealEqP p 1 a = e := ha
    have hb' : asIdealEqP p 1 b = e := hb
    rw [sumIdentity_14 p n hn] at ha' hb'
    have h0 : (a (elimInr_79 n hn none) : ℝ) = b (elimInr_79 n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (elimInr_79 n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      finsuppEquivFunOnFinite_23 p n hn e m ∈ arithmeticRoth_36 p n e := by
    intro m hm
    have hm' : ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show asIdealEqP p 1 _ = e
    have hT : (e : ℝ) = natDegreeBound p (elimInr_79 n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (elimInrEqOne_3 p n hn hp).symm
    rw [elimInrIdentity_21] at hm'
    have hle : ∑ k, p ^ arithmeticRoth_132 n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [sumIdentity_14 p n hn, elimInrEqSum]
    simp only [elimInrIdentity_19]
    rw [elimInrIdentity_21, Nat.cast_sub hle, hT]
    ring
  have hmono : (arithmeticRoth_36 p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) hInjOnGtElimInr
    rintro _ ⟨a, ha, rfl⟩
    exact flatAlgebraMap a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (finsuppEquivFunOnFinite_23 p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : ProjectiveVarietiesCondition (arithmeticRoth_2 n) => fun k => a (elimInr_79 n hn (some k)))
      ?_ (hInjOnGtElimInr.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : ProjectiveVarietiesCondition (arithmeticRoth_2 n) => a (elimInr_79 n hn (some k))) h
    simpa [elimInrIdentity_19] using this
  · intro a ha
    refine ⟨flatAlgebraMap a ha.1, ?_⟩
    have := ha.2
    rw [elimInrIdentity_20 p n hn] at this
    exact this

private theorem sumLeNcard_4 (h1 : VolumeToRealCondition_2) (h2 : CardVolumeCondition) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (hSumBound_6 : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (hmainImpl : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have heImpl : (0 : ℝ) < e := by exact_mod_cast he
  have hAddEqBy_143 : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) hAddEqBy_143
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX heImpl le_rfl heImpl.le
  have hc : 0 < ((2 * n - 1).factorial : ℝ) * ∏ j, w j := by
    have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hw j
    positivity
  have hfin : volume {u : Fin (2 * n - 1) → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4} ≠ ⊤ := by
    have : (volume {u : Fin (2 * n - 1) → ℝ |
        (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4}).toReal ≠ 0 := by
      rw [hC]
      positivity
    exact (ENNReal.toReal_ne_zero.mp this).2
  have hmono : (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + ∑ j, w j ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + ∑ j ∈ X, w j}).toReal
      ≤ (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + 4 ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + 2}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono fun u hu => ⟨hu.1, hu.2.1⟩))
      (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  have hpos : 0 < (e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) := by
    positivity
  have key : ((e : ℝ) + 4) ^ (2 * n - 1) =
      (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * (e : ℝ) ^ (2 * n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨Set.finite_of_ncard_pos ?_, ?_⟩
  · have : (0 : ℝ) < ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  calc (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ)
      ≤ (d : ℝ) * (((e : ℝ) + 4) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) *
          rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right hmainImpl hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS

theorem hmainOut (h1 : VolumeToRealCondition_2) (h2 : CardVolumeCondition) : PrimeRangeCondition := by
  intro p _ n d e ν hn he hν hmainImpl
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hPosIffNeZeroIdentity : ∀ k, 0 < natDegreeBound p (elimInr_79 n hn (some k)) := fun k => by
    rw [elimInrEqPow_5 p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := sumLeNcard_4 h1 h2 n d e ν (fun k => natDegreeBound p (elimInr_79 n hn (some k)))
    (arithmeticRoth_133 n) hn hPosIffNeZeroIdentity (cardEqN n hn) (depBound_14 p n hn hp)
    (elimInrBound_2 p n hn hp) he hν hmainImpl
  obtain ⟨hA, hB⟩ := elimInrBound_5 p n e ν hn hfin
  have : (d : ℝ) * ((arithmeticRoth_63 p n e ν).ncard : ℝ) < ((arithmeticRoth_36 p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((arithmeticRoth_63 p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ arithmeticRoth_133 n, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, natDegreeBound p (elimInr_79 n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((arithmeticRoth_36 p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this

end Arithmetic.Roth

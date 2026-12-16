import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData

section

noncomputable section

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial NumberField _root_.AbcStatement Arithmetic.V.EffectiveForm
open Fintype (card)

theorem xLtPow_3 (x : ℕ) : x < 2 ^ x := by
  induction x with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem powBoundInProof_1604 {a : ℕ} (ha : 1 ≤ a) : 2 ^ a + 1 ≤ 2 ^ (81 * a ^ 3) := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have hp := Nat.two_pow_pos a
  calc 2 ^ a + 1 ≤ 2 ^ (a + 1) := by rw [pow_succ]; omega
    _ ≤ 2 ^ (81 * a ^ 3) := Nat.pow_le_pow_right (by norm_num)
        (by generalize a ^ 3 = b at h3 ⊢; omega)

theorem powLeMax_59 {a c : ℕ} (ha : 1 ≤ a) (hc : c ≤ tower 2 a) :
    (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ 2 ^ maxInProof_16 (243 * a ^ 3 + 2) := by
  have hT : tower 2 a = 2 ^ 2 ^ a := rfl
  have hP : maxInProof_16 (243 * a ^ 3 + 2) = 2 ^ 2 ^ 2 ^ (100 * (243 * a ^ 3 + 2 + 1) ^ 2) := rfl
  rw [hP]
  rw [hT] at hc
  have hOneStrictBound_4 := xLtPow_3 a
  have hc1 : c + 1 ≤ 2 ^ (2 ^ a + 1) := by
    rw [pow_succ]; have := Nat.two_pow_pos (2 ^ a); generalize 2 ^ 2 ^ a = W at hc this ⊢; omega
  have ha3Impl : 81 * a ^ 3 + 1 ≤ 2 ^ (3 * a + 7) := by
    have h : a ^ 3 ≤ 2 ^ (3 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hOneStrictBound_4.le 3
    have h7 : 2 ^ (3 * a + 7) = 2 ^ (3 * a) * 128 := by rw [pow_add]; norm_num
    rw [h7]; have := Nat.two_pow_pos (3 * a)
    generalize a ^ 3 = Z at h ⊢; generalize 2 ^ (3 * a) = W at h this ⊢; omega
  have hbase : 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 2 ^ (a + 4) := by
    calc 9 * (c + 1) * (81 * a ^ 3 + 1) ≤ 2 ^ 4 * 2 ^ (2 ^ a + 1) * 2 ^ (3 * a + 7) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hc1) ha3Impl
      _ = 2 ^ (4 + (2 ^ a + 1) + (3 * a + 7)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ 2 ^ (a + 4) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have expInProof_148 : 2 ^ (a + 4) = 2 ^ a * 16 := by rw [pow_add]; norm_num
        rw [expInProof_148]; generalize 2 ^ a = X at hOneStrictBound_4 ⊢; omega
  have hexpImpl : 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (3 * a + 7) := by
    have h2 : a ^ 2 ≤ 2 ^ (2 * a) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left hOneStrictBound_4.le 2
    calc 2 ^ (a + 4) * (8 * a ^ 2) ≤ 2 ^ (a + 4) * (2 ^ 3 * 2 ^ (2 * a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (by norm_num) h2)
      _ = 2 ^ (3 * a + 7) := by rw [← pow_add, ← pow_add, show a + 4 + (3 + 2 * a) =
                                  3 * a + 7 by omega]
  generalize hN : 100 * (243 * a ^ 3 + 2 + 1) ^ 2 = N
  have haN : 3 * a + 7 ≤ N := by
    have h1 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
    have h2 : 243 * a ^ 3 + 2 + 1 ≤ (243 * a ^ 3 + 2 + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    rw [← hN]; generalize (243 * a ^ 3 + 2 + 1) ^ 2 = Y at h2 ⊢; generalize a ^ 3 =
        Z at h1 h2; omega
  have hN1 := xLtPow_3 N
  have hMulIdentityEqSqrt : 3 * a + 7 ≤ 2 ^ 2 ^ N :=
    haN.trans (hN1.le.trans (Nat.pow_le_pow_right (by norm_num) hN1.le))
  calc (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤ (2 ^ 2 ^ (a + 4)) ^ (8 * a ^ 2) :=
        Nat.pow_le_pow_left hbase _
    _ = 2 ^ (2 ^ (a + 4) * (8 * a ^ 2)) := (pow_mul 2 _ _).symm
    _ ≤ 2 ^ 2 ^ (3 * a + 7) := Nat.pow_le_pow_right (by norm_num) hexpImpl
    _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ N := Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) hMulIdentityEqSqrt)

theorem logHeightLeFinrank_6 {n : ℤ} {L : ℝ} (hL : 0 ≤ L) (hn : |(n : ℝ)| ≤ Real.exp L) :
    Height.logHeight₁ (n : ℚ) ≤ L := by
  rw [Rat.logHeight₁_eq_log_max, Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_natAbs,
    Int.cast_abs, Nat.cast_one]
  calc Real.log (max |(n : ℝ)| 1) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (lt_max_of_lt_right one_pos) (max_le hn (Real.one_le_exp hL))
    _ = L := Real.log_exp L

theorem expLeOne_3 {c₁ A ρ u J a : ℝ} (hc : 1 ≤ c₁) (hA : 1 ≤ A) (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (hJImpl : J / (4 * a ^ 2) = 2 * u) :
    4 * c₁ * (A * ρ) * Real.exp (-(J / (4 * a ^ 2))) ≤ 1 := by
  rw [hJImpl]
  have hw : Real.exp (-(2 * u)) * (Real.exp u * Real.exp u) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -(2 * u) + (u + u) = 0 by ring, Real.exp_zero]
  have hw0 := (Real.exp_pos (-(2 * u))).le
  have hE0 := (Real.exp_pos u).le
  have hCNotMemAdjoin : 0 ≤ c₁ * A := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (mul_nonneg hCNotMemAdjoin hw0),
    mul_nonneg (sub_nonneg.2 hB) (mul_nonneg hE0 hw0), mul_nonneg (mul_nonneg hCNotMemAdjoin hE0) hw0]

theorem mulLeExp_11 {c₁ A ρ u J a : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c₁) (hA : 1 ≤ A)
    (hρ : ρ ≤ 2 * Real.exp u)
    (hB : 9 * c₁ * A ≤ Real.exp u) (formallyUnramifiedInProof_5 : J = 8 * a ^ 2 * u) (hu : 0 < u) : 4 * (A * ρ) ≤
        Real.exp (J / 2) := by
  have hE0 := (Real.exp_pos u).le
  have h9Impl : 9 * A ≤ Real.exp u := le_trans (by nlinarith) hB
  have hsq : Real.exp u * Real.exp u ≤ Real.exp (J / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp, formallyUnramifiedInProof_5]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) hu.le,
        mul_nonneg (mul_nonneg (sub_nonneg.2 ha) hu.le) (by linarith : (0 : ℝ) ≤ a)]
  nlinarith [mul_nonneg (sub_nonneg.2 hρ) (by linarith : (0 : ℝ) ≤ A),
      mul_nonneg (sub_nonneg.2 h9Impl) hE0,
    mul_nonneg hE0 hE0]

theorem expLtPow_2 {a f : ℕ} {c₁ A ρ M J u : ℝ} (ha : 1 ≤ a) (hf : f ≤ a) (hc : 1 ≤ c₁)
    (hA : 1 ≤ A)
    (hM0Impl : 0 ≤ M) (hM : M ≤ Real.exp J) (formallyUnramifiedInProof_5 : J = 8 * (a : ℝ) ^ 2 * u) (hu : 0 < u)
    (hρ : Real.exp u ≤ ρ)
    (hB : 9 * c₁ * A ≤ Real.exp u) :
    (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J) < ρ ^ (40 * a ^ 2) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hE1 : 1 ≤ Real.exp u := Real.one_le_exp hu.le
  have algebraMapInProof_148 : 1 ≤ ρ := hE1.trans hρ
  have hMulEqMulLeMul_3 : 1 ≤ A * ρ := by nlinarith
  have hb1 : 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h1 : 8 * c₁ * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have h2 : 4 * (A * ρ) + 1 ≤ 9 * c₁ * A * ρ := by nlinarith
  have hpowImpl : (8 * c₁ * (A * ρ) + 1) ^ f ≤ (9 * c₁ * A * ρ) ^ a :=
    (pow_le_pow_left₀ (by nlinarith) h1 f).trans (pow_le_pow_right₀ hb1 hf)
  have hkeyImpl : Real.exp u ^ (a + 1) * Real.exp (3 * J) < Real.exp u ^ (38 * a ^ 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
    push_cast
    rw [formallyUnramifiedInProof_5]
    nlinarith [mul_nonneg (sub_nonneg.2 ha') hu.le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha') hu.le) (by linarith : (0 : ℝ) ≤ a)]
  have hexpImpl : (a + 1) + 38 * a ^ 2 ≤ 40 * a ^ 2 := by nlinarith
  have hMaxEqBy_26 : (0 : ℝ) < ρ ^ (a + 1) := pow_pos (by linarith) _
  have h0 : 0 ≤ (9 * c₁ * A * ρ) ^ a := pow_nonneg (by linarith) _
  calc (8 * c₁ * (A * ρ) + 1) ^ f * (4 * (A * ρ) + 1) * M * Real.exp (2 * J)
      ≤ (9 * c₁ * A * ρ) ^ a * (9 * c₁ * A * ρ) * Real.exp J * Real.exp (2 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hpowImpl h2 (by linarith) h0) hM hM0Impl
          (mul_nonneg h0 (by linarith))) (Real.exp_pos _).le
    _ = (9 * c₁ * A) ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) := by
        rw [show (3 : ℝ) * J = J + 2 * J by ring, Real.exp_add]; ring
    _ ≤ Real.exp u ^ (a + 1) * ρ ^ (a + 1) * Real.exp (3 * J) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by nlinarith) hB _) hMaxEqBy_26.le)
          (Real.exp_pos _).le
    _ = ρ ^ (a + 1) * (Real.exp u ^ (a + 1) * Real.exp (3 * J)) := by ring
    _ < ρ ^ (a + 1) * Real.exp u ^ (38 * a ^ 2) := mul_lt_mul_of_pos_left hkeyImpl hMaxEqBy_26
    _ ≤ ρ ^ (a + 1) * ρ ^ (38 * a ^ 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hρ _) hMaxEqBy_26.le
    _ = ρ ^ ((a + 1) + 38 * a ^ 2) := (pow_add _ _ _).symm
    _ ≤ ρ ^ (40 * a ^ 2) := pow_le_pow_right₀ algebraMapInProof_148 hexpImpl

theorem boundedDegree_130 (hL : MvPolynomialBoundedDegreeCondition) {k g g' : ℕ} {σ Φ : Type}
    {ξ : Φ → MvPolynomial σ ℤ}
    (hξ : ∀ i, Bounded g (ξ i)) (hg : g + 1 ≤ g') (p : Option (Fin k) × Φ ⊕ Fin k × Φ) :
    Bounded g' (mvPolynomialInProof_392 k ξ p) := by
  have mono : ∀ {h : ℕ} {P : MvPolynomial (Option (Fin k) × σ) ℤ}, h ≤ g' → Bounded h P →
      Bounded g' P :=
    fun hh hP => (hL _ σ _ _ _ 0).1 hh hP
  have supportEqAlgebraMap : ∀ (q : Option (Fin k)) (P : MvPolynomial σ ℤ), Bounded g P →
      Bounded g (rename (Prod.mk q) P) :=
    fun q P hP => (hL σ (Option (Fin k) × σ) g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP _
  rcases p with p | p
  · exact mono (by omega) (supportEqAlgebraMap _ _ (hξ p.2))
  · show Bounded g' (rename (Prod.mk (some p.1)) (ξ p.2) - rename (Prod.mk none) (ξ p.2))
    rw [sub_eq_add_neg]
    have hneg := (hL (Option (Fin k) × σ) σ g 0 (rename (Prod.mk none) (ξ p.2)) 0).2.2.2.2.1
        (supportEqAlgebraMap _ _ (hξ p.2))
    exact mono hg ((hL (Option (Fin k) × σ) σ g 0 _ _).2.2.2.2.2.1 (supportEqAlgebraMap _ _ (hξ p.2)) hneg)

theorem powBoundInProof_1556 {a s f : ℕ} (h : s + f ≤ a) :
    (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤ 81 * a ^ 3 := by
  have h3 : a ≤ a ^ 3 := Nat.le_self_pow (by norm_num) a
  have e3Impl : (80 * a ^ 2 + 1) * a = 80 * a ^ 3 + a := by ring
  calc (40 * a ^ 2 + 1) * s + ((40 * a ^ 2 + 1) * f + 40 * a ^ 2 * f) ≤
        (80 * a ^ 2 + 1) * (s + f) := by
        nlinarith [Nat.zero_le (a ^ 2 * s)]
    _ ≤ (80 * a ^ 2 + 1) * a := Nat.mul_le_mul_left _ h
    _ ≤ 81 * a ^ 3 := by rw [e3Impl]; linarith

end ExplicitBounds.CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds

namespace ExplicitBounds.CountingFieldsBounds.TowerConstants
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory MvPolynomial NumberField _root_.AbcStatement Arithmetic.V.EffectiveForm
  CountingFieldsBounds.TowerConstants.ExplicitBoundsCountingFieldsBounds
open Fintype (card)

theorem hcardCard_11 : ExplicitBoundsCountingFieldsBounds := by
  intro hL hIntermediateFieldIdentity hNCImpl a c M m σ Φ _ _ ξ i J e hcard hξ hc hM hMJ hJImpl he dualNumber_35 valuationAlgebraMap_5
  have ha : 1 ≤ a := by
    have : 0 < card σ := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hBLeSubmoduleSystem : (9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1)) ^ (8 * a ^ 2) ≤ J := by
    have h1 : (9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) ≤
        (m + 2) ^ maxInProof_16 (243 * a ^ 3 + 2) :=
      (ExplicitBoundsCountingFieldsBounds.powLeMax_59 ha hc).trans (Nat.pow_le_pow_left (by omega) _)
    have h2 : (((9 * (c + 1) * (81 * a ^ 3 + 1)) ^ (8 * a ^ 2) : ℕ) : ℝ) ≤ J :=
        (Nat.cast_le.mpr h1).trans hJImpl
    exact_mod_cast h2
  have hc1 : (1 : ℝ) ≤ (c : ℝ) + 1 := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hA1 : (1 : ℝ) ≤ 81 * (a : ℝ) ^ 3 + 1 := by
    linarith [pow_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) 3]
  have hb1 : (1 : ℝ) ≤ 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) := by nlinarith
  have ha2Impl : 0 < a ^ 2 := pow_pos (by omega) 2
  have hn : 8 * a ^ 2 ≠ 0 := by omega
  have hJB : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ J := (le_self_pow₀ hb1 hn).trans hBLeSubmoduleSystem
  have hJ0Impl : 0 < J := by linarith
  have ha0 : (a : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < a).ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = J / (8 * (a : ℝ) ^ 2) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact div_pos hJ0Impl (by positivity)
  have formallyUnramifiedInProof_5 : J = 8 * (a : ℝ) ^ 2 * u := by rw [hu]; field_simp
  have hBuImpl : 9 * ((c : ℝ) + 1) * (81 * (a : ℝ) ^ 3 + 1) ≤ Real.exp u := by
    refine (pow_le_pow_iff_left₀ (by linarith) (Real.exp_pos u).le hn).mp ?_
    rw [← Real.exp_nat_mul]
    push_cast
    rw [← formallyUnramifiedInProof_5]
    linarith [Real.add_one_le_exp J]
  have extInProof_18 : J / (4 * (a : ℝ) ^ 2) = 2 * u := by rw [hu]; field_simp; ring
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, ρ = ⌈Real.exp u⌉₊ := ⟨_, rfl⟩
  have algebraMapInProof_148 : Real.exp u ≤ ρ := hρ ▸ Nat.le_ceil _
  have algebraMapInProof_151 : (ρ : ℝ) ≤ 2 * Real.exp u := by
    have := Nat.ceil_lt_add_one (Real.exp_pos u).le
    rw [hρ]; linarith [Real.one_le_exp hu0.le]
  have hDominantModulusEqLtOfLeOfNe : 0 < ρ := Nat.one_le_cast.mp ((Real.one_le_exp hu0.le).trans algebraMapInProof_148)
  have hAddEqBy_132 : ∀ j, FilterAevalCondition ξ (c + 1) M fun l => (e j l : ℚ) := by
    intro j v hvImpl
    refine dualNumber_35 j v fun p => ⟨?_, (hvImpl p).2⟩
    have h := (hvImpl p).1
    have h0 := abs_nonneg (filterInProof_3 (fun l => (e j l : ℚ)) v (ξ p))
    push_cast at h
    nlinarith
  have hη : 4 * ((c + 1 : ℕ) : ℝ) * (((81 * a ^ 3 + 1) * ρ : ℕ) : ℝ) * Real.exp
      (-(J / (4 * a ^ 2))) ≤ 1 := by
    push_cast
    exact ExplicitBoundsCountingFieldsBounds.expLeOne_3 hc1 hA1 algebraMapInProof_151 hBuImpl extInProof_18
  obtain ⟨inlStrictBound_2, hcol⟩ := hNCImpl (c + 1) M (40 * a ^ 2) ((81 * a ^ 3 + 1) * ρ) σ Φ ξ _
      (fun j l => (e j l : ℚ))
    (Nat.succ_pos c) (Nat.mul_pos (Nat.succ_pos _) hDominantModulusEqLtOfLeOfNe) hη hAddEqBy_132 valuationAlgebraMap_5
  have hCard_7 : card (Option (Fin (40 * a ^ 2)) × σ) + card
      (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ)
      ≤ 81 * a ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    exact ExplicitBoundsCountingFieldsBounds.powBoundInProof_1556 hcard
  have hbdd : ∀ p, Bounded (2 ^ (81 * a ^ 3)) (mvPolynomialInProof_392 (40 * a ^ 2) ξ p) :=
    ExplicitBoundsCountingFieldsBounds.boundedDegree_130 hL hξ (ExplicitBoundsCountingFieldsBounds.powBoundInProof_1604 ha)
  have haAImpl : (a : ℝ) ≤ 2 ^ (81 * a ^ 3) := by
    exact_mod_cast (ExplicitBoundsCountingFieldsBounds.xLtPow_3 a).le.trans ((Nat.le_succ _).trans
        (ExplicitBoundsCountingFieldsBounds.powBoundInProof_1604 ha))
  have hFinrankIdentity : ∀ l : Option (Fin (40 * a ^ 2)) × σ, Height.logHeight₁ ((e l.1 l.2 : ℤ) : ℚ) ≤
      2 ^ (81 * a ^ 3) * J :=
    fun l => (ExplicitBoundsCountingFieldsBounds.logHeightLeFinrank_6 (mul_nonneg (Nat.cast_nonneg a) hJ0Impl.le)
        (he l.1 l.2)).trans
      (mul_le_mul_of_nonneg_right haAImpl hJ0Impl.le)
  have hJ' : ((m + 2) ^ maxInProof_16 (3 * (81 * a ^ 3) + 2) : ℕ) ≤ J := by
    rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring]; exact hJImpl
  have periodPair := hIntermediateFieldIdentity (81 * a ^ 3) m (40 * a ^ 2) M ρ _ (Option (Fin (40 * a ^ 2)) × σ)
    (Option (Fin (40 * a ^ 2)) × Φ ⊕ Fin (40 * a ^ 2) × Φ) (fun l => (e l.1 l.2 : ℚ))
        (mvPolynomialInProof_392 (40 * a ^ 2) ξ)
    ⟨fun j => (some j, i), fun j j' h => Option.some_injective _ (congrArg Prod.fst h)⟩ J
        inlStrictBound_2 hCard_7
    (by omega) hM hbdd hFinrankIdentity hJ'
    (by push_cast; exact ExplicitBoundsCountingFieldsBounds.mulLeExp_11 ha' hc1 hA1 algebraMapInProof_151 hBuImpl formallyUnramifiedInProof_5 hu0)
    (by push_cast; exact ExplicitBoundsCountingFieldsBounds.expLtPow_2 ha (by omega) hc1 hA1
          (Nat.cast_nonneg M) hMJ formallyUnramifiedInProof_5 hu0 algebraMapInProof_148 hBuImpl)
  rcases periodPair with h | h
  · rw [show 3 * (81 * a ^ 3) + 2 = 243 * a ^ 3 + 2 by ring] at h
    exact h
  · exact absurd h hcol

end ExplicitBounds.CountingFieldsBounds.TowerConstants

module
public import P.ThetaNullHeights.SiegelMatrices.ArithmeticAbelianHeightsCondition
public import P.ThetaNullHeights.SiegelMatrices.ConeCondition2
public import P.ThetaNullHeights.SiegelMatrices.MatrixSiegelCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open NumberField Height Module

def arithmeticAbelianHeights_157 (g n : ℕ) : ℕ := 2 * (g + 1) * ((n + 1) * g + 1) - 1

def arithmeticAbelianHeights_166 (g n : ℕ) : ℕ := 2 * ((n + 1) * g + 1) - 1

def arithmeticAbelianHeights_169 (M₁ : ℕ → ℕ → ℕ) (M₂ naturalInProof_74 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g (arithmeticAbelianHeights_157 g n) * M₂ g * naturalInProof_74 g

def arithmeticAbelianHeights_154 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  2 * (C₈ g (arithmeticAbelianHeights_166 g n) M d + g * C₁ g (arithmeticAbelianHeights_157 g n) M d)

def arithmeticAbelianHeights_89 (M₁ : ℕ → ℕ → ℕ) (M₂ naturalInProof_74 : ℕ → ℕ) (g n : ℕ) : ℕ :=
  if g = 0 then 1 else if g = 1 then arithmeticAbelianHeights_169 M₁ M₂ naturalInProof_74 2 n
  else arithmeticAbelianHeights_169 M₁ M₂ naturalInProof_74 g n

def arithmeticAbelianHeights_90 (C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ) (g n M d : ℕ) : ℕ :=
  if g = 0 then 0 else if g = 1 then arithmeticAbelianHeights_154 C₁ C₈ 2 n M d
  else arithmeticAbelianHeights_154 C₁ C₈ g n M d

private lemma addIdentity_697 (g n : ℕ) :
    ((arithmeticAbelianHeights_157 g n : ℕ) : ℝ) + 1 = 2 * (g + 1) * ((n + 1) * g + 1) := by
  unfold arithmeticAbelianHeights_157
  have h : 1 ≤ 2 * (g + 1) * ((n + 1) * g + 1) := (by positivity : 0 < 2 * (g + 1) * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

private lemma addIdentity_1169 (g n : ℕ) :
    ((arithmeticAbelianHeights_166 g n : ℕ) : ℝ) + 1 = 2 * ((n + 1) * g + 1) := by
  unfold arithmeticAbelianHeights_166
  have h : 1 ≤ 2 * ((n + 1) * g + 1) := (by positivity : 0 < 2 * ((n + 1) * g + 1))
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem logHeightLeLog_10 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ naturalInProof_74 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : ArithmeticAbelianHeightsCondition_32 M₁ C₁) (h₂ : ConeCondition_4 M₂)
    (h₈ : ArithmeticAbelianHeightsCondition_37 naturalInProof_74 C₈) (g : ℕ) (hg2 : 2 ≤ g) (n : ℕ) :
    0 < arithmeticAbelianHeights_169 M₁ M₂ naturalInProof_74 g n ∧ ∀ M : ℕ, 0 < M → arithmeticAbelianHeights_169 M₁ M₂ naturalInProof_74 g n ∣ M →
      ∀ d : ℕ, ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CharZeroDerivationRankGermData g M → L),
        finrank ℚ L = d → ArithmeticAbelianHeightsCondition i (expInProof M τ) y →
          2 * logHeight y ≤ (g + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| +
            arithmeticAbelianHeights_154 C₁ C₈ g n M d := by
  obtain ⟨hM₁, hSphereMembership⟩ := h₁ g hg2 (arithmeticAbelianHeights_157 g n)
  obtain ⟨hM₂, halg⟩ := h₂ g hg2
  obtain ⟨arithmeticCondition_176, hsecImpl⟩ := h₈ g hg2
  refine ⟨by unfold arithmeticAbelianHeights_169; positivity, fun M hMPos hM d τ hτ L _ _ i y hd hy => ?_⟩
  unfold arithmeticAbelianHeights_169 at hM
  have d₁ : M₁ g (arithmeticAbelianHeights_157 g n) ∣ M := Dvd.dvd.trans ⟨M₂ g * naturalInProof_74 g, by ring⟩ hM
  have d₂ : M₂ g ∣ M := Dvd.dvd.trans ⟨M₁ g (arithmeticAbelianHeights_157 g n) * naturalInProof_74 g, by ring⟩ hM
  have hDvdIdentity_3 : naturalInProof_74 g ∣ M := Dvd.dvd.trans ⟨M₁ g (arithmeticAbelianHeights_157 g n) * M₂ g, by ring⟩ hM
  set q : ℝ := ((n : ℝ) + 1) * g + 1 with hq
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hq1Impl : 1 ≤ q := by rw [hq]; nlinarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε : ℝ := 1 / ((n : ℝ) + 1) with univErase_21
  set η : ℝ := 1 / q with antidiagonalTupleInProof_5
  have hε : 0 < ε := by positivity
  have hValueNonneg_4 : 0 ≤ η := by positivity
  have hη : η * (g + ε) ≤ ε := by
    rw [antidiagonalTupleInProof_5, univErase_21, hq]
    apply le_of_eq
    field_simp
  obtain ⟨L', _, _, _, i', w, hi', hw⟩ := halg M hMPos d₂ τ hτ L i y hy
  have hy' : ArithmeticAbelianHeightsCondition i' (expInProof M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi']
    rfl
  have a₁ := hSphereMembership M hMPos d₁ τ hτ L L' i' y w hy' hw
  have a₈ := hsecImpl M hMPos hDvdIdentity_3 (arithmeticAbelianHeights_166 g n) τ hτ L L' i' y w hy' hw
  rw [hd] at a₁ a₈
  have e₁ : 1 / ((arithmeticAbelianHeights_157 g n : ℕ) + 1 : ℝ) = η / (2 * (g + 1)) := by
    rw [addIdentity_697, antidiagonalTupleInProof_5, hq]
    field_simp
  have e₈ : 1 / ((arithmeticAbelianHeights_166 g n : ℕ) + 1 : ℝ) = η / 2 := by
    rw [addIdentity_1169, antidiagonalTupleInProof_5, hq]
    field_simp
  rw [e₁] at a₁
  rw [e₈] at a₈
  have ha₁ := mul_le_mul_of_nonneg_left a₁ hg
  have hε₁ : (g : ℝ) * (η / (2 * (g + 1))) ≤ η / 2 := by
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  set K : ℝ := (C₈ g (arithmeticAbelianHeights_166 g n) M d : ℝ) + g * (C₁ g (arithmeticAbelianHeights_157 g n) M d : ℝ)
    with hK
  have hmainImpl : (2 - η) * logHeight y ≤ g * Real.log |(discr L : ℝ)| + K := by
    have h0 := logHeight_nonneg y
    nlinarith
  have key := mulLeAdd_47 (logNonneg L) hg hε hValueNonneg_4 hη hmainImpl
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [abs_of_nonneg hK0] at key
  have : (arithmeticAbelianHeights_154 C₁ C₈ g n M d : ℝ) = 2 * K := by
    rw [hK]
    unfold arithmeticAbelianHeights_154
    push_cast
    ring
  rw [this]
  exact key

theorem constantZeroInProof_3 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ naturalInProof_74 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (h₁ : ArithmeticAbelianHeightsCondition_32 M₁ C₁) (h₂ : ConeCondition_4 M₂)
    (h₈ : ArithmeticAbelianHeightsCondition_37 naturalInProof_74 C₈) (hd : MatrixSiegelCondition_47) :
    MatrixSiegelCondition_21 (arithmeticAbelianHeights_89 M₁ M₂ naturalInProof_74) (arithmeticAbelianHeights_90 C₁ C₈) := by
  intro g n
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g
    · refine ⟨by simp [arithmeticAbelianHeights_89], fun M _ _ d τ _ L _ _ i y _ _ => ?_⟩
      rw [logHeight_eq_zero_of_subsingleton]
      have := logNonneg L
      simp only [arithmeticAbelianHeights_90, ↓reduceIte]
      push_cast
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      nlinarith
    · obtain ⟨hpos, h2⟩ := logHeightLeLog_10 h₁ h₂ h₈ 2 le_rfl n
      simp only [arithmeticAbelianHeights_89, arithmeticAbelianHeights_90, one_ne_zero, ↓reduceIte]
      refine ⟨hpos, fun M hM hdvd d τ hτ L _ _ i y hdegImpl hy => ?_⟩
      have hD := logNonneg L
      have hC0Impl : (0 : ℝ) ≤ (arithmeticAbelianHeights_154 C₁ C₈ 2 n M d : ℝ) := Nat.cast_nonneg _
      by_cases hy0 : y = 0
      · rw [hy0, logHeight_zero]
        have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
        push_cast
        nlinarith
      obtain ⟨hs, hprodImpl⟩ := hd M τ hM hτ
      obtain ⟨κ, hκ⟩ := hy
      set Y : CharZeroDerivationRankGermData 2 M → L :=
        (fun q : CharZeroDerivationRankGermData 1 M × CharZeroDerivationRankGermData 1 M => y q.1 * y q.2) ∘
          toFunInvFun_7 M with hY
      have hY' : ArithmeticAbelianHeightsCondition i (expInProof M (matrixInProof_377 τ)) Y := by
        refine ⟨κ ^ 2, funext fun c => ?_⟩
        rw [hprodImpl c, hκ]
        simp only [hY, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
        ring
      have hb := h2 M hM hdvd d (matrixInProof_377 τ) hs L i Y hdegImpl hY'
      have hh : logHeight Y = 2 * logHeight y := by
        rw [hY, logHeight_comp_equiv, logHeight_fun_mul_eq hy0 hy0]
        ring
      rw [hh] at hb
      have hε0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      push_cast at hb ⊢
      nlinarith
  · have hg0 : g ≠ 0 := by omega
    have hg1 : g ≠ 1 := by omega
    simp only [arithmeticAbelianHeights_89,     arithmeticAbelianHeights_90, hg0, hg1, ↓reduceIte]
    exact logHeightLeLog_10           h₁ h₂ h₈ g hg n

private lemma primrecInProof_60 : Primrec₂ arithmeticAbelianHeights_157 := by
  have : Primrec fun p : ℕ × ℕ => 2 * (p.1 + 1) * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp Primrec.fst))
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma primrecInProof_50 : Primrec₂ arithmeticAbelianHeights_166 := by
  have : Primrec fun p : ℕ × ℕ => 2 * ((p.2 + 1) * p.1 + 1) - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)))
      (Primrec.const 1)
  exact this.of_eq fun p => rfl

private lemma computableInProof_80 {M₁ : ℕ → ℕ → ℕ} {M₂ naturalInProof_74 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable naturalInProof_74) : Computable₂ (arithmeticAbelianHeights_169 M₁ M₂ naturalInProof_74) := by
  have a : Computable fun p : ℕ × ℕ => M₁ p.1 (arithmeticAbelianHeights_157 p.1 p.2) :=
    h₁.comp Computable.fst (primrecInProof_60.to_comp)
  have b : Computable fun p : ℕ × ℕ => M₂ p.1 := h₂.comp Computable.fst
  have c : Computable fun p : ℕ × ℕ => naturalInProof_74 p.1 := h₈.comp Computable.fst
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp a b) c).of_eq fun p => rfl

private lemma computableGt_140 (k : ℕ) : Computable fun p : ℕ × ℕ => decide (p.1 = k) :=
  (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const k)).to_comp

theorem computableInProof_34 {M₁ : ℕ → ℕ → ℕ} {M₂ naturalInProof_74 : ℕ → ℕ} (h₁ : Computable₂ M₁)
    (h₂ : Computable M₂) (h₈ : Computable naturalInProof_74) : Computable₂ (arithmeticAbelianHeights_89 M₁ M₂ naturalInProof_74) := by
  have L := computableInProof_80 h₁ h₂ h₈
  have L2 : Computable fun p : ℕ × ℕ => arithmeticAbelianHeights_169 M₁ M₂ naturalInProof_74 2 p.2 :=
    L.comp (Computable.const 2) Computable.snd
  have e := Computable.cond (computableGt_140 0) (Computable.const 1)
    (Computable.cond (computableGt_140 1) L2 L)
  refine e.of_eq fun p => ?_
  unfold arithmeticAbelianHeights_89
  by_cases h0 : p.1 = 0 <;> by_cases h1 : p.1 = 1 <;> simp_all

theorem computableGt_197 {C₁ C₈ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (h₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₈ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => arithmeticAbelianHeights_90 C₁ C₈ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have two : ∀ {g : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable g →
      Computable fun x : ℕ × ℕ × ℕ × ℕ => arithmeticAbelianHeights_154 C₁ C₈ (g x) x.2.1 x.2.2.1 x.2.2.2 := by
    intro g hg
    have n := (Computable.fst.comp Computable.snd : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1)
    have M := (Computable.fst.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1)
    have d := (Computable.snd.comp (Computable.snd.comp Computable.snd) :
      Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2)
    have hComputableIdentity_3 : Computable fun x : ℕ × ℕ × ℕ × ℕ => arithmeticAbelianHeights_166 (g x) x.2.1 :=
      primrecInProof_50.to_comp.comp hg n
    have i₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => arithmeticAbelianHeights_157 (g x) x.2.1 :=
      primrecInProof_60.to_comp.comp hg n
    have hMapOfNatIdentity : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ (g x) (arithmeticAbelianHeights_166 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₈.comp (hg.pair (hComputableIdentity_3.pair (M.pair d)))
    have c₁ : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ (g x) (arithmeticAbelianHeights_157 (g x) x.2.1) x.2.2.1 x.2.2.2 :=
      h₁.comp (hg.pair (i₁.pair (M.pair d)))
    exact (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp hMapOfNatIdentity (Primrec.nat_mul.to_comp.comp hg c₁))).of_eq fun x => rfl
  have g0Impl : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 0) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 0)).to_comp
  have g1 : Computable fun x : ℕ × ℕ × ℕ × ℕ => decide (x.1 = 1) :=
    (PrimrecRel.decide (Primrec.eq (α := ℕ)) |>.comp Primrec.fst (Primrec.const 1)).to_comp
  have e := Computable.cond g0Impl (Computable.const 0)
    (Computable.cond g1 (two (Computable.const 2)) (two Computable.fst))
  refine e.of_eq fun x => ?_
  unfold arithmeticAbelianHeights_90
  by_cases h0 : x.1 = 0 <;> by_cases h1 : x.1 = 1 <;> simp_all

theorem computableComputableGt_2 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {M₂ naturalInProof_74 : ℕ → ℕ}
    {C₈ : ℕ → ℕ → ℕ → ℕ → ℕ} (computableInProof_153 : Computable₂ M₁)
    (hComputableGt_8 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₁ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (computableInProof_151 : Computable M₂) (computableInProof_156 : Computable naturalInProof_74)
    (hComputableGt_10 : Computable fun x : ℕ × ℕ × ℕ × ℕ => C₈ x.1 x.2.1 x.2.2.1 x.2.2.2)
    (h₁ : ArithmeticAbelianHeightsCondition_32 M₁ C₁) (h₂ : ConeCondition_4 M₂) (h₈ : ArithmeticAbelianHeightsCondition_37 naturalInProof_74 C₈)
    (hd : MatrixSiegelCondition_47) : ComputableCondition_16 :=
  ⟨_, _, computableInProof_34 computableInProof_153 computableInProof_151 computableInProof_156, computableGt_197 hComputableGt_8 hComputableGt_10,
    constantZeroInProof_3 h₁ h₂ h₈ hd⟩

end Arithmetic.AbelianHeights

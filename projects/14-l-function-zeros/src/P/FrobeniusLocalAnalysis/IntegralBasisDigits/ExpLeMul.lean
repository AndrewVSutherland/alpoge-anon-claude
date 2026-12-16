module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity2
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
open ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.SubOneLtFloorTEqTheory ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L)

theorem cardBound_19 : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h2 : (2 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast (E.p.1.P).2.two_le
  have h₁ : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h₂ : (2 : ℝ) ^ Fintype.card E.w.D ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D :=
    pow_le_pow_left₀ (by norm_num) h2 _
  linarith [E.pow_le]

theorem valueNonneg_42 : 0 ≤ E.sc.Y := by
  obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (f := E.sc.ω.w) (by rw [E.sc.ω.expLeAdd]; norm_num)
  exact (Nat.cast_nonneg _).trans (E.sc.existsComputableEffectiveCase P hP).2

theorem qLeTop {m Q : ℕ} (hQ : E.NumberFieldCloseLogHeightSetupData m 0 Q) : Q ≤ E.top := by
  rcases hQ.2.2 with h | h
  · have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact (Nat.le_mul_of_pos_right Q hOneBound_29).trans h
  · exact h.le

theorem cardLePow_20 {m Q : ℕ} [NeZero Q] (hQ : E.NumberFieldCloseLogHeightSetupData m 0 Q) :
    (Fintype.card E.w.D : ℝ) * Real.log Q ≤ 2 * E.Z ^ 6 := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hP : (1 : ℝ) ≤ E.P := by exact_mod_cast (E.p.1.P).2.one_lt.le
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have elimInProof_170 : (Q : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    have := qLeTop E hQ
    unfold LocalResolutionData.top at this
    exact_mod_cast this
  have hLogLePow_12 : Real.log Q ≤ ⌈E.Z ^ 5⌉₊ * Real.log E.P := by
    rw [← Real.log_pow]; exact Real.log_le_log hAevalGtElim elimInProof_170
  have hCardEqBy_3 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogEqLogLeSubOneOfPos_2 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hValueNonneg_30 : 0 ≤ Real.log E.P := Real.log_nonneg hP
  have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hc0 : (0 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := Nat.cast_nonneg _
  calc (Fintype.card E.w.D : ℝ) * Real.log Q ≤ Fintype.card E.w.D * (⌈E.Z ^ 5⌉₊ * Real.log E.P) :=
        mul_le_mul_of_nonneg_left hLogLePow_12 hd0Impl
    _ = ⌈E.Z ^ 5⌉₊ * (Fintype.card E.w.D * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hc (hCardEqBy_3.trans hLogEqLogLeSubOneOfPos_2) (by positivity) (by positivity)
    _ ≤ 2 * E.Z ^ 6 := by
        have h5 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
        nlinarith [show E.Z ^ 6 = E.Z ^ 5 * E.Z by ring]

theorem cardLeExp_8 {ι : Type} [Fintype ι] [DecidableEq ι] {κ m Q : ℕ} {q : ι → ℕ} [∀ z, NeZero (q z)]
    {x y : ι} (hQ : E.NumberFieldCloseLogHeightSetupData m 0 Q) (hq : ∀ z, z ≠ x → q z = Q) (hι : (Fintype.card ι : ℝ) ≤ E.Z ^ κ)
    (hZT : E.Z ^ (κ + 7) ≤ E.sc.T) :
    (Fintype.card (ExpIdentityAlgebraicNumbersCarrier E.w q x y) : ℝ) ≤ Real.exp E.sc.T := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hfac : ∀ γ : TopGoodCutEqnData x y, (Fintype.card (expIdentity E.w.D (q γ.1)) : ℝ) ≤ Real.exp (2 * E.Z ^ 6) := by
    intro γ
    have hQ' : NeZero Q := ⟨by rw [← hq γ.1 γ.2.1]; exact NeZero.ne _⟩
    have he : q γ.1 = Q := hq γ.1 γ.2.1
    refine cardLeExp_3 ?_
    rw [he]
    exact cardLePow_20 E hQ
  have hrestImpl : (Fintype.card (TopGoodCutEqnData x y) : ℝ) ≤ E.Z ^ κ :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  rw [Fintype.card_pi]
  push_cast
  calc (∏ γ : TopGoodCutEqnData x y, (Fintype.card (expIdentity E.w.D (q γ.1)) : ℝ)) ≤ ∏ antidiagonalTupleInProof_6 : TopGoodCutEqnData x y, Real.exp (2 * E.Z ^ 6) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => hfac γ)
    _ = Real.exp (Fintype.card (TopGoodCutEqnData x y) * (2 * E.Z ^ 6)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp E.sc.T := by
        refine Real.exp_le_exp.mpr ?_
        calc (Fintype.card (TopGoodCutEqnData x y) : ℝ) * (2 * E.Z ^ 6) ≤ E.Z ^ κ * (E.Z * E.Z ^ 6) :=
              mul_le_mul hrestImpl (by nlinarith [pow_pos (by linarith : (0:ℝ) < E.Z) 6]) (by positivity) (by positivity)
          _ = E.Z ^ (κ + 7) := by ring
          _ ≤ E.sc.T := hZT

theorem unfoldLocalResolutionDataLe (j : ℕ) : E.g.β ≤ E.expInProof_12 j := by
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  unfold LocalResolutionData.expInProof_12
  exact le_mul_of_one_le_right filterInProof_54.le (Real.one_le_exp (mul_nonneg (by positivity) E.g.hValuePos_2.le))

theorem valuePos_133 : 0 < E.localResolutionData_2 ∧ E.localResolutionData_2 ≤ 1 / 50 := by
  have hη := E.g.hValuePos_2
  have hN1 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hLamEqZeroLe := E.hMulBound_4
  unfold LocalResolutionData.localResolutionData_2
  constructor
  · exact mul_pos (by linarith) hη
  · have : ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith

theorem lamBound_5 {j₁ : ℕ} (hj : j₁ < E.intermediateFieldAlgebraicClosure) (hZT : E.Z ≤ E.sc.T) :
    E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 ≤ E.g.β * E.sc.T ^ 2 := by
  have hη := E.g.hValuePos_2
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.tEqLeSelfPowLe]
  have hK : (E.g.K : ℝ) = E.N₁ * E.intermediateFieldAlgebraicClosure := by exact_mod_cast E.valuationIdentityIdentity_5
  have hJLeK : (j₁ : ℝ) + 1 ≤ E.intermediateFieldAlgebraicClosure := by exact_mod_cast hj
  have inlInr : (0 : ℝ) ≤ E.N₁ := Nat.cast_nonneg _
  have hlinImpl : (j₁ : ℝ) * E.N₁ + (E.N₁ - 1) ≤ E.N₁ * E.intermediateFieldAlgebraicClosure := by nlinarith
  have hexpImpl : (j₁ : ℝ) * E.N₁ * E.g.η + E.localResolutionData_2 ≤ E.g.K * E.g.η := by
    unfold LocalResolutionData.localResolutionData_2
    rw [hK]
    have := mul_le_mul_of_nonneg_right hlinImpl hη.le
    linarith
  have hOneLeMul_2 : Real.exp (E.g.K * E.g.η) ≤ E.sc.T := E.expBound_4.trans hZT
  calc E.expInProof_12 j₁ * Real.exp E.localResolutionData_2 = E.g.β * Real.exp ((j₁ : ℝ) * E.N₁ * E.g.η + E.localResolutionData_2) := by
        rw [LocalResolutionData.expInProof_12, Real.exp_add]; ring
    _ ≤ E.g.β * Real.exp (E.g.K * E.g.η) := by gcongr
    _ ≤ E.g.β * E.sc.T := by gcongr
    _ ≤ E.g.β * E.sc.T ^ 2 := by
        gcongr
        calc E.sc.T = E.sc.T * 1 := (mul_one _).symm
          _ ≤ E.sc.T * E.sc.T := by gcongr
          _ = E.sc.T ^ 2 := (sq _).symm

theorem expLeMul_6 {k : ℝ} (hk : 2 ≤ k) : Real.exp E.localResolutionData_2 ≤ k * (1 - 1 / E.sc.T) := by
  obtain ⟨hAlgebraMapNeZero, hl1Impl⟩ := valuePos_133 E
  have hT := E.sc.tEqLeSelfPowLe
  have he := Real.add_one_le_exp (-E.localResolutionData_2)
  have hep := Real.exp_pos E.localResolutionData_2
  have hmul : Real.exp E.localResolutionData_2 * Real.exp (-E.localResolutionData_2) = 1 := by rw [← Real.exp_add]; simp
  have h1 : Real.exp E.localResolutionData_2 ≤ 50 / 49 := by nlinarith
  have hTi : 1 / E.sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
  have h3 : 2 * (1 - 1 / E.sc.T) ≤ k * (1 - 1 / E.sc.T) := mul_le_mul_of_nonneg_right hk (by linarith)
  linarith

end ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory

end

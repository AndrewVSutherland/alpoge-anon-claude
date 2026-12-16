module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.IsOpenLattice2
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EquivOfBijective
public import P.SerreUniformityBounds.PeriodLatticeEstimates.HdistTsumEq
public import P.SerreUniformityBounds.PeriodLatticeEstimates.NeZeroFieldSimp
public import P.SerreUniformityBounds.PeriodLatticeEstimates.IndepNeZero
public import P.SerreUniformityBounds.PeriodLatticeEstimates.GcdGcdDvdLeft
public import P.SerreUniformityBounds.PeriodLatticeEstimates.NeZeroOut2
public import P.SerreUniformityBounds.PeriodLatticeEstimates.AlgebraicZMod
public import P.SerreUniformityBounds.PeriodLatticeEstimates.MvPolynomialZMod
public import P.SerreUniformityBounds.PeriodLatticeEstimates.DivNonnegHeight
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLeTrans
public import P.SerreUniformityBounds.PeriodLatticeEstimates.EvalIffLog

@[expose] public section

namespace Corollaries.EllipticTranscendence

open AbcStatement Real Module Matrix Complex PeriodPairLatticeTheory PeriodPairLatticeTheory.PeriodPairLatticeCondition_7
  PeriodPairLatticeTheory.PeriodPairPrimeCondition_2 PeriodPairLatticeTheory.PeriodPairNatAbsCondition PeriodPairLatticeTheory.PrimeZModCondition_30
  PeriodPairLatticeTheory.PeriodPairPrimeCondition PeriodPairLatticeTheory.PrimeIntermediateFieldCondition_5
  PeriodPairLatticeTheory.CorollariesCondition_258 PeriodPairLatticeTheory.PrimeEvalIffCondition

private theorem pushNotInProof_34 (weierstrassPInProof_13 : PeriodPairLatticeCondition_7) (hRootInProof_3 : PeriodPairLatticeCondition_17)
    (weierstrassPInProof_17 : CorollariesCondition_116) (hx'UInProof : PeriodPairPrimeCondition_2) (cardCondition : PeriodPairNatAbsCondition)
    (coeToRingHomInProof_2 : PrimeZModCondition_30) (weierstrassPInProof_19 : PeriodPairPrimeCondition) (hAlg : PrimeIntermediateFieldCondition_5)
    (cardFinset_2 : CorollariesCondition_258) (hRootInProof_5 : NumberFieldCondition_20) (cardCondition_62 : PrimeEvalIffCondition)
    (hquotInProof_2 : EvalIffLogCondition) (weierstrassPInProof_16 : PeriodPairWeierstrassPCondition) (weierstrassPInProof_14 : PrimeIntermediateFieldCondition_2) :
    PrimeIntermediateFieldCondition_7 := by
  intro p _ L _ j Λ ν hred hν hMem_20 hp
  by_contra hM
  push Not at hM
  have hpp : p.Prime := Fact.out
  set l := evalIff (finrank ℚ L) (ht j) p with hl
  have hh := hRootInProof_5 L j
  obtain ⟨hp3, hl2Impl⟩ := cardCondition_62 p (finrank ℚ L) (ht j) hpp hh hp
  obtain ⟨measureInProof_22, ν₁, α, β, hdetImpl, hmax, hNeInProof, hWeierstrassP_3⟩ := coeToRingHomInProof_2 p ν hν
  rw [← hWeierstrassP_3] at hMem_20
  obtain ⟨Λ', h1, h2, hmem, hdist, hIm⟩ := hx'UInProof Λ p measureInProof_22 ν₁ α β hpp hdetImpl
  obtain ⟨hτ, hω, -⟩ := weierstrassPInProof_14 p L j Λ _ l hp3 hred hMem_20 rfl
  have hWeierstrassP : measureInProof_22 ≠ 0 ∨ ν₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hdetImpl
    simp at hdetImpl
  obtain ⟨hN1, hN2⟩ := cardCondition Λ l (max measureInProof_22.natAbs ν₁.natAbs) measureInProof_22 ν₁ hred hl2Impl hτ (le_max_left _ _)
    (le_max_right _ _) hWeierstrassP
  have hnot : Λ'.ω₂ / 2 ∉ Λ'.lattice := Λ'.ω₂_div_two_notMem_lattice
  have hcos := weierstrassPInProof_17 weierstrassPInProof_13 hRootInProof_3 Λ Λ' p Λ'.ω₁ (Λ'.ω₂ / 2) hmem hdist hnot
  have hper : ∀ z, ∀ ω ∈ Λ.lattice, (6 * Λ.weierstrassP (z + ω) ^ 2 - Λ.g₂ / 2) =
      6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    intro z ω hω
    rw [Λ.weierstrassP_add_coe z ⟨ω, hω⟩]
  have hreImpl := weierstrassPInProof_19 Λ p measureInProof_22 ν₁ α β (fun z => 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) hper
  obtain ⟨γ, hγ⟩ := hAlg p L j Λ ![(measureInProof_22 : ZMod p), ν₁] ![(α : ZMod 2), β] hNeInProof hMem_20
  have hsum : 6 * Λ'.weierstrassP (Λ'.ω₂ / 2) ^ 2 - Λ'.g₂ / 2 = ((γ : AlgebraicImpl) : ℂ) := by
    rw [hcos, hγ, ← hreImpl, h1, h2]
  obtain ⟨hne0, finsuppSingle_53⟩ := weierstrassPInProof_16 Λ'
  have hValueNonneg_24 : γ ≠ 0 := by
    rintro rfl
    apply hne0
    rw [hsum]
    simp
  have hlowImpl := cardFinset_2 weierstrassPInProof_14 p L j Λ _ _ γ hp3 hred hMem_20 hγ hValueNonneg_24
  have hValueNeZero_18 : Λ.ω₁ ≠ 0 := by
    intro h0
    have := Λ.indep.ne_zero 0
    simp [h0] at this
  have hMp : max measureInProof_22.natAbs ν₁.natAbs ^ 4 ≤ p :=
    le_trans (Nat.pow_le_pow_left hmax 4) hM
  refine hquotInProof_2 p (finrank ℚ L) (max measureInProof_22.natAbs ν₁.natAbs) (ht j) ‖((γ : AlgebraicImpl) : ℂ)‖ ‖Λ.ω₁‖
    ‖Λ'.ω₁‖ |(Λ.ω₂ / Λ.ω₁).im| (‖(measureInProof_22 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2) |(Λ'.ω₂ / Λ'.ω₁).im| hh hp hMp
    ?_ (norm_pos_iff.mpr hValueNeZero_18) (abs_nonneg _) ?_ hIm hN2 (by simpa using hlowImpl) hω ?_ ?_
  · rw [norm_pos_iff]
    intro h0
    apply hValueNonneg_24
    exact_mod_cast h0
  · nlinarith
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [h1, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hpos.ne']
    have : (measureInProof_22 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = Λ.ω₁ * ((measureInProof_22 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)) := by
      field_simp
    rw [this, norm_mul]
    nlinarith [norm_nonneg Λ.ω₁]
  · intro hY
    rw [← hsum]
    exact finsuppSingle_53 hY

theorem pushNotAlgebraicZMod : CorollariesCondition_272 := fun weierstrassPInProof_16 weierstrassPInProof_14 =>
  pushNotInProof_34 isOpenLattice equivOfBijective_8 hdistTsumEq
    neZeroFieldSimp indepNeZero gcdGcdDvdLeft_2 neZeroOut_5 algebraicZMod
    zModElim_2 divNonnegHeight_2 evalIffLeTrans evalIffLog weierstrassPInProof_16 weierstrassPInProof_14

end Corollaries.EllipticTranscendence

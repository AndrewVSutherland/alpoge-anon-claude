import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable.InvEqOfMulEqOneLeftCoeffSingleSameTheory
open GenusImpl
open HahnSeries (single)

theorem valueIdentity_30 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) (c : R) :
    valueImpl p (single (-(k : ℤ)) c) = c * p k := by
  unfold valueImpl
  rw [finsum_eq_single _ k]
  · rw [HahnSeries.coeff_single_same]
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

theorem maximalIdealEqIsAdmissible (coreInProof_3 : DegreeMvPolynomialCondition) (freeRingFilterCondition : MetricDistPData) {O O' : Type} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g n : ℕ} {D : CellData O g n}
    (hD : D.IsAdmissibleImpl) (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} {L : O⸨X⸩} (hΨ : CoeffCondition_4 1 Ψ)
    (hy : SubmoduleLenCondition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (hymImpl : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowStepFtopData (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1))
    (hL : L ∈ D.ring) (hMulIdentity_27 : Ψ L = y (2 * g)) (hLLeM : ∀ i, valueImpl (D.val i) L ∈ maximalIdeal O) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : CellData (FractionRing O') g n)
      (Θ : (FractionRing O')⸨X⸩ ≃ₐ[FractionRing O'] (FractionRing O')⸨X⸩),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.IsAdmissibleImpl ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).subsemiringDep E ν Θ ∧ (∃ z, SubmoduleLenCondition g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          CoeffCondition_10 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j)) ∧
      ∀ i, E.val i (2 * g) ∈ (algebraMap O' (FractionRing O')).range := by
  classical
  have hS := coreInProof_3.cells.rootIff
  have hIspan := coreInProof_3.cells.genusInProof_3
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, hIrreducibleEqBy⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hIsLocalRingIdentity_2 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hIrreducibleEqBy
  have hValueNeZero : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hIrreducibleEqBy.ne_zero
  set ν : K'ˣ := (Units.mk0 _ hValueNeZero)⁻¹ with hν
  have hAlgebraMapIdentity_85 : algebraMap O' K' π * ν = 1 := by simp [hν, hValueNeZero]
  have hL' := hS.genusInProof_2
  obtain ⟨toAffinePoint_50, hMulLeLam, hCInProof_15⟩ := (((hL' O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at hMulLeLam
  obtain ⟨Θ, hΘ, hPowLeT⟩ := ((hL' K').2 ν).1
  have hT : CoeffCondition_4 ν (toAffinePoint_50.trans Θ) := by
    simpa using (((hL' K').2 1).2 toAffinePoint_50 hMulLeLam).2.1 ν Θ hΘ
  have hX := (hS.genusInProof O g D.toMvPolynomialPolynomialConstBallData hD.1).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (hIspan K' g (D.toMvPolynomialPolynomialConstBallData.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, hPowLeT, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  have hptImpl : ∀ i, IsPointInProof (D.toMvPolynomialPolynomialConstBallData.map σ) (σ ∘ D.val i) ∧
      ∀ x, valueImpl (σ ∘ D.val i) (x.map σ) = σ (valueImpl (D.val i) x) :=
    fun i => (freeRingFilterCondition O g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i) |>.2.2.2.2.1 K' σ
  have hiso := fun i => ((freeRingFilterCondition K' g (D.toMvPolynomialPolynomialConstBallData.map σ) hX.1).2 _ (hptImpl i).1).2.2.2.2.2 E ν (toAffinePoint_50.trans Θ) hE hXE
  choose q hq using fun i => (hiso i).1.exists
  have hqL : ∀ i, valueImpl (q i) ((toAffinePoint_50.trans Θ) (L.map σ)) = σ (valueImpl (D.val i) L) := by
    intro i
    rw [← (hptImpl i).2]
    exact ((hiso i).2 (q i) (hq i).1 (hq i).2 _ (hX.2.2.2.1 L hL)).symm
  have hSingleIdentity_4 : (toAffinePoint_50.trans Θ) (L.map σ) = single (-((2 * g : ℕ) : ℤ)) (((ν : K') ^ (-((2 * g : ℕ) : ℤ)))) := by
    rw [AlgEquiv.trans_apply, hCInProof_15, hMulIdentity_27, hy.1]
    ext m
    have hm : ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).map σ).coeff m = σ ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).coeff m) :=
      rfl
    rw [hPowLeT, hm, Units.val_zpow_eq_zpow_val]
    by_cases hmgImpl : m = -((2 * g : ℕ) : ℤ)
    · subst hmgImpl
      simp
    · rw [HahnSeries.coeff_single_of_ne hmgImpl, HahnSeries.coeff_single_of_ne hmgImpl, map_zero, mul_zero]
  refine ⟨π, ν, ⟨E, q⟩, toAffinePoint_50.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 hIrreducibleEqBy.not_isUnit, hAlgebraMapIdentity_85,
    ⟨hE, fun i => (hq i).1⟩, ⟨hXE, fun i j => (hq i).2 j⟩,
    ⟨fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine aMembership_4 _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [hCInProof_15]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := hymImpl j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← hIsLocalRingIdentity_2]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have hpowImpl : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpowImpl, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [hAlgebraMapIdentity_85, one_pow, mul_one]
        _ = _ := by ring
  ·
    have hvImpl := hqL i
    rw [hSingleIdentity_4, valueIdentity_30] at hvImpl
    have h2 : ρ (valueImpl (D.val i) L) ∈ Ideal.span {π ^ (M + 1)} := by
      rw [← Ideal.span_singleton_pow, ← hIsLocalRingIdentity_2]
      exact hle (Ideal.mem_map_of_mem ρ (hLLeM i))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
    have hGLeM : 2 * g ≤ M + 1 := by
      have : 2 * g ≤ 4 * g + 2 := by omega
      calc 2 * g ≤ 4 * g + 2 := this
        _ ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ M + 1 := Nat.le_succ _
    refine ⟨t * π ^ (M + 1 - 2 * g), ?_⟩
    change _ = q i (2 * g)
    have hσ : σ (valueImpl (D.val i) L) = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1) := by
      rw [show σ (valueImpl (D.val i) L) = algebraMap O' K' (ρ (valueImpl (D.val i) L)) from rfl, ← ht, map_mul, map_pow]
    rw [hσ] at hvImpl
    have hPowEqAlgebraMap_6 : (ν : K') ^ (-((2 * g : ℕ) : ℤ)) = algebraMap O' K' π ^ (2 * g) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      rw [inv_eq_of_mul_eq_one_left hAlgebraMapIdentity_85]
    rw [hPowEqAlgebraMap_6] at hvImpl
    have hpowImpl : algebraMap O' K' π ^ (M + 1) = algebraMap O' K' π ^ (M + 1 - 2 * g) * algebraMap O' K' π ^ (2 * g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpowImpl] at hvImpl
    have hNeInProof : algebraMap O' K' π ^ (2 * g) ≠ 0 := pow_ne_zero _ hValueNeZero
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ hNeInProof
    rw [mul_comm (q i (2 * g)), hvImpl]
    ring

end Arithmetic.MilnorWood.MarkedCurves.ProofTable.InvEqOfMulEqOneLeftCoeffSingleSameTheory

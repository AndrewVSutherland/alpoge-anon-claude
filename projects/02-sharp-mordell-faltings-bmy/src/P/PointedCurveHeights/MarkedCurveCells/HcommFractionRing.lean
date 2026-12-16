import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.MarkedCurveCells.IsAdmissibleGenusGt
import P.PointedCurveHeights.MarkedCurveCells.ExistsIsAdmissibleAlgebraMap
import P.PointedCurveHeights.MarkedCurveCells.CoeffConditionEqValue
import P.PointedCurveHeights.MarkedCurveCells.MaximalIdealEqIsAdmissible

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl RCellsTheory MExistIntegerMultiplesOfFinsetTheory CoeffSingleSameSinglePowTheory InvEqOfMulEqOneLeftCoeffSingleSameTheory

private theorem evalIdentityIdentity_4 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : CellData R g n) (ρ : R →+* R')
    (p : CardCarrier n) : (M.map ρ).evalIdentity_2 p = ρ (M.evalIdentity_2 p) := by
  rcases p with p | p <;> rfl

private theorem oneLeFinsupp_2 {g n : ℕ} (hg : 0 < g) {p : CardCarrier n} (hp : p ∈ icc_3 g n) : 1 ≤ p.expBound := by
  rcases p with p | p
  · rw [icc_3, Finset.inl_mem_disjSum, GenusImpl.icc_3, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact hp.2.1
  · rw [icc_3, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    change (1 : ℤ) ≤ (p.2 : ℤ)
    have := hp.2.1
    omega

private theorem algebraMapIdentity_270 {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ hMap_307 : K →+* FractionRing O', ∀ o, hMap_307 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem xMemAlgebraMap_4 {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (hMap_307 : K →+* K') (hcomm : ∀ o, hMap_307 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : hMap_307 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu


theorem coreInProof_80 : ArithmeticGeneratorsCondition_11 := by
  intro coreInProof_3 freeRingFilterCondition tableInProof_4 tableInProof tableInProof_5
  refine ⟨fun R ι _ g n M C' hg finsuppSingle_53 hM hslImpl => existsCoreCells coreInProof_3 freeRingFilterCondition M C' hg finsuppSingle_53 hM hslImpl,
    ?_⟩
  intro O K ι _ _ _ _ _ _ g n M M' μ hg finsuppSingle_53 hM hslImpl hint hbig
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, hRealIdentity_4⟩ :=
    existsIsAdmissibleAlgebraMap_2 coreInProof_3 freeRingFilterCondition tableInProof_4 tableInProof tableInProof_5 hg finsuppSingle_53 hM hslImpl a₀ ha₀
  by_contra hno
  have hUnivGtGood : (D.map (residue O)).notInPrime := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, L, hΨ, hy, hymImpl, hL, hMulIdentity_27, hLLeM⟩ := coeffConditionEqValue coreInProof_3 freeRingFilterCondition hg finsuppSingle_53 hD hUnivGtGood
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (coreInProof_3.cells.extensions O).2 ((4 * g + 2) ^ 2)
  obtain ⟨hMap_307, hcomm⟩ := algebraMapIdentity_270 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, hAlgebraMapIdentity_85, hE, hDE, ⟨z, hz, hzw⟩, hvalImpl⟩ :=
    maximalIdealEqIsAdmissible coreInProof_3 freeRingFilterCondition hD ρ hle hΨ hy hymImpl hL hMulIdentity_27 hLLeM
  have hIsUnitIdentity_2 : IsUnit (small g : O') := by simpa using finsuppSingle_53.map ρ
  have hDv : (D.map (algebraMap O K)).IsAdmissibleImpl := ((tableInProof O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)).1
  have lieInProof_141 := (tableInProof K g n M hg hM).2.2.2.2.2.2 _ hMap_307
  obtain ⟨Φ', latticeInProof_18⟩ := lieInProof_141.2.2 _ μ Φ hDv hRealIdentity_4
  have hmapImpl : (D.map (algebraMap O K)).map hMap_307 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    have h : hMap_307.comp (algebraMap O K) = (algebraMap O' (FractionRing O')).comp ρ := RingHom.ext hcomm
    rw [← h]
    rfl
  rw [hmapImpl] at latticeInProof_18
  have hWittVectorEqUnitSpec : (D.map ((algebraMap O' (FractionRing O')).comp ρ)).IsAdmissibleImpl :=
    ((tableInProof O g n D hg hD).2.2.2.2.2.2 _ _).1
  have hCE := ((tableInProof _ g n (M.map hMap_307) hg lieInProof_141.1).2.2.2.1 _ _ _ hWittVectorEqUnitSpec latticeInProof_18).2.2.2 E ν Θ hE hDE
  obtain ⟨a', D₃, -, hHcoverAdm⟩ := existsIsAdmissibleAlgebraMap coreInProof_3 freeRingFilterCondition tableInProof_4 tableInProof tableInProof_5 hg
    hIsUnitIdentity_2 lieInProof_141.1 (isAdmissibleGenusGt tableInProof hMap_307 hg hM hslImpl) hE hCE hz hzw hvalImpl
  obtain ⟨p, hp, hpn⟩ := hbig a'
  apply hpn
  apply xMemAlgebraMap_4 ρ hMap_307 hcomm
  have hw := oneLeFinsupp_2 hg hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.expBound = m := ⟨p.expBound.toNat, by omega⟩
  have h3 := hHcoverAdm.2 p
  rw [evalIdentityIdentity_4, evalIdentityIdentity_4, hm] at h3
  refine ⟨π ^ m * D₃.evalIdentity_2 p, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hm, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ m * ((hMap_307 μ) ^ m * (ν : FractionRing O') ^ m * hMap_307 ((M' a').evalIdentity_2 p))
      = (algebraMap O' (FractionRing O') π * ν) ^ m * ((hMap_307 μ) ^ m * hMap_307 ((M' a').evalIdentity_2 p)) := by ring
    _ = (hMap_307 μ) ^ m * hMap_307 ((M' a').evalIdentity_2 p) := by rw [hAlgebraMapIdentity_85, one_pow, one_mul]

end Arithmetic.MilnorWood.MarkedCurves.ProofTable

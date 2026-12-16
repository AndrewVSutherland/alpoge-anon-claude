import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.AddMembership

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.CoprimeMulRightAddRightCoprimeOneTheory
open Arithmetic.MilnorWood.GenusImpl

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeffEqZero_14 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {j k : ℕ} (hk : 2 * g ≤ k) (hjk : j < k) :
    ∀ n ≤ -(k : ℤ), (C.f j).coeff n = 0 := by
  intro n hn
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -(l : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [FinsumInductionImageSubsetRangeTheory.coeffIdentity_42 hC (FinsumInductionImageSubsetRangeTheory.jNotMem hC (by omega))]
  split_ifs with h
  · omega
  · rfl

private theorem coeffCondition_62 {k : ℕ} {x y : R⸨X⸩} (hx : CoeffCondition_2 k x) (hy : ∀ n ≤ -(k : ℤ), y.coeff n = 0) :
    CoeffCondition_2 k (x + y) :=
  ⟨by rw [HahnSeries.coeff_add, hx.1, hy _ le_rfl, add_zero],
   fun n hn => by rw [HahnSeries.coeff_add, hx.2 n hn, hy n hn.le, add_zero]⟩

private theorem coeffCondition_21 {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {x : R⸨X⸩} (hx : CoeffCondition_2 k x) :
    CoeffCondition_2 k (x.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hx.1, map_one], fun n hn => by rw [HahnSeries.map_coeff, hx.2 n hn, map_zero]⟩

private theorem coprimeInProof_9 (g : ℕ) : (2 * g).Coprime (2 * g + 1) := by
  have := (Nat.coprime_mul_right_add_right (2 * g) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul] at this

private theorem coprimeInProof_11 (g : ℕ) : (4 * g + 2).Coprime (4 * g + 3) := by
  have := (Nat.coprime_mul_right_add_right (4 * g + 2) 1 1).2 (Nat.coprime_one_right _)
  rwa [one_mul, show 4 * g + 2 + 1 = 4 * g + 3 by omega] at this

private theorem coprimeInProof_17 (k : ℕ) : k.Coprime (13 * k + 1) :=
  (Nat.coprime_mul_right_add_right k 1 13).2 (Nat.coprime_one_right _)

private theorem addEqPow_28 (hg : 0 < g) : (2 * g - 1) * (2 * g + 1) = 4 * g ^ 2 - 1 := by
  have h1 : 1 ≤ 2 * g := by omega
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  zify [h1, h2]
  ring

private theorem powPos_18 (hg : 0 < g) : 0 < 4 * g ^ 2 - 1 := by
  have : 4 ≤ 4 * g ^ 2 := by nlinarith
  omega

private theorem addLtPow_3 (hg : 0 < g) : (4 * g + 2 - 1) * (4 * g + 3) < 13 * (4 * g ^ 2 - 1) + 1 := by
  have h2 : 1 ≤ 4 * g ^ 2 := by nlinarith
  have h3 : 4 * g + 2 - 1 = 4 * g + 1 := by omega
  rw [h3]
  zify [h2]
  nlinarith

private theorem isUnitInProof_110 (hu : IsUnit (small g : R)) : IsUnit (((4 * g + 2 : ℕ)) : R) := by
  have hd : 4 * g + 2 ∣ small g := Nat.dvd_factorial (by omega) (Nat.le_self_pow (by norm_num) _)
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hu

theorem coeffCondition_8 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {a : ℕ} (ha : 2 * g ≤ a) (b : Fin a → R) : CoeffCondition_2 a (C.instMulIdentityCard b) := by
  unfold MvPolynomialPolynomialConstBallData.instMulIdentityCard
  refine coeffCondition_62 (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC ha) fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero fun h _ => by rw [HahnSeries.coeff_smul, coeffEqZero_14 hC ha h.2 n hn, smul_zero]

theorem coeffConditionAeval (atTopInProof_3 : ArithmeticFixedDegreeCarrier_3) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hg : 0 < g) {t : R}
    (ht : ((2 * g : ℕ) : R) * t = 1) (F₁ : MvPolynomial (Fin 2) R)
    (hF₁ : SupportConditionAevalCondition (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) F₁) :
    CoeffCondition_2 (4 * g ^ 2 - 1) (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)) := by
  obtain ⟨-, hallImpl⟩ := atTopInProof_3 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprimeInProof_9 g) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC le_rfl) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (by omega))
  have := (hallImpl F₁ hF₁).2.1 t ht
  rwa [addEqPow_28 hg] at this

theorem coeffConditionGtPderiv (atTopInProof_3 : ArithmeticFixedDegreeCarrier_3) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hg : 0 < g)
    (hu : IsUnit (small g : R)) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) (F₂ : MvPolynomial (Fin 2) R)
    (hF₂ : SupportConditionAevalCondition (4 * g + 2) (4 * g + 3) (C.instMulIdentityCard fun h => (b h : R)) (C.instMulIdentityCard fun h => (b' h : R)) F₂)
    {y : R⸨X⸩} (hy : CoeffCondition_2 (4 * g ^ 2 - 1) y) :
    CoeffCondition_2 (13 * (4 * g ^ 2 - 1) + 1) (aeval ![C.instMulIdentityCard fun h => (b h : R), C.instMulIdentityCard fun h => (b' h : R)] (pderiv 1 F₂) +
      y * C.f (12 * (4 * g ^ 2 - 1) + 1)) := by
  obtain ⟨-, hallImpl⟩ := atTopInProof_3 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprimeInProof_11 g)
    (coeffCondition_8 hC (by omega) fun h => (b h : R)) (coeffCondition_8 hC (by omega) fun h => (b' h : R))
  have h4 := isUnitInProof_110 hu
  have hm := (hallImpl F₂ hF₂).2.1 (↑h4.unit⁻¹ : R) h4.mul_val_inv
  set A := aeval ![C.instMulIdentityCard fun h => (b h : R), C.instMulIdentityCard fun h => (b' h : R)] (pderiv 1 F₂)
  have hlt := addLtPow_3 hg
  have hA : ∀ n ≤ -((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ), A.coeff n = 0 := by
    intro n hn
    have hA' : A = ((4 * g + 2 : ℕ) : R) • ((↑h4.unit⁻¹ : R) • A) := by rw [smul_smul, h4.mul_val_inv, one_smul]
    have hc : (((4 * g + 2 - 1) * (4 * g + 3) : ℕ) : ℤ) < ((13 * (4 * g ^ 2 - 1) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [hA', HahnSeries.coeff_smul, hm.2 n (by omega), smul_zero]
  have hM : 2 * g ≤ 12 * (4 * g ^ 2 - 1) + 1 := by
    have : 4 ≤ 4 * g ^ 2 := by nlinarith
    have : g ≤ g ^ 2 := by nlinarith
    omega
  have hprodImpl := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 hy (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC hM)
  rw [show 4 * g ^ 2 - 1 + (12 * (4 * g ^ 2 - 1) + 1) = 13 * (4 * g ^ 2 - 1) + 1 by ring] at hprodImpl
  rw [add_comm A]
  exact coeffCondition_62 hprodImpl hA

theorem existsAtTopCoprime (atTopInProof_3 : ArithmeticFixedDegreeCarrier_3) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) (b : Fin (4 * g + 2) → ℕ) (b' : Fin (4 * g + 3) → ℕ) :
    ∃ d, C.MvPolynomialAevalCondition_29 t b b' d := by
  obtain ⟨⟨F₁, hF₁, -⟩, -⟩ := atTopInProof_3 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprimeInProof_9 g) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC le_rfl) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (by omega))
  have hy := coeffConditionAeval atTopInProof_3 hC hg ht F₁ hF₁
  obtain ⟨⟨F₂, hF₂, -⟩, -⟩ := atTopInProof_3 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprimeInProof_11 g)
    (coeffCondition_8 hC (by omega) fun h => (b h : R)) (coeffCondition_8 hC (by omega) fun h => (b' h : R))
  have hw := coeffConditionGtPderiv atTopInProof_3 hC hg hu b b' F₂ hF₂ hy
  obtain ⟨⟨F₃, arithmeticCondition_168, -⟩, -⟩ := atTopInProof_3 R _ _ _ _ (powPos_18 hg) (by omega) (coprimeInProof_17 _) hy hw
  exact ⟨F₃.coeff 0, F₁, F₂, F₃, _, hF₁, hF₂, rfl, arithmeticCondition_168, rfl⟩

theorem dIdentity_10 (atTopInProof_3 : ArithmeticFixedDegreeCarrier_3) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d d' : R}
    (hd : C.MvPolynomialAevalCondition_29 t b b' d) (hd' : C.MvPolynomialAevalCondition_29 t b b' d') : d = d' := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  obtain ⟨F₁', F₂', F₃', y', h₁', h₂', rfl, h₃', rfl⟩ := hd'
  obtain ⟨hAtTopInProof_3, -⟩ := atTopInProof_3 R (2 * g) (2 * g + 1) (C.f (2 * g)) (C.f (2 * g + 1)) (by omega) (by omega)
    (coprimeInProof_9 g) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC le_rfl) (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (by omega))
  obtain rfl := hAtTopInProof_3.unique h₁' h₁
  obtain ⟨hAtTopCoprime_2, -⟩ := atTopInProof_3 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprimeInProof_11 g)
    (coeffCondition_8 hC (by omega) fun h => (b h : R)) (coeffCondition_8 hC (by omega) fun h => (b' h : R))
  obtain rfl := hAtTopCoprime_2.unique h₂' h₂
  have hy := coeffConditionAeval atTopInProof_3 hC hg ht F₁' h₁
  obtain ⟨hAtTopPowPos, -⟩ := atTopInProof_3 R _ _ _ _ (powPos_18 hg) (by omega) (coprimeInProof_17 _) hy
    (coeffConditionGtPderiv atTopInProof_3 hC hg hu b b' F₂' h₂ hy)
  rw [hAtTopPowPos.unique h₃ h₃']

theorem coeffConditionLeRfl (atTopInProof_3 : ArithmeticFixedDegreeCarrier_3) {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hg : 0 < g) (hu : IsUnit (small g : R))
    {t : R} (ht : ((2 * g : ℕ) : R) * t = 1) {b : Fin (4 * g + 2) → ℕ} {b' : Fin (4 * g + 3) → ℕ} {d : R}
    (hd : C.MvPolynomialAevalCondition_29 t b b' d) {R' : Type} [CommRing R'] (ρ : R →+* R') : (C.map ρ).MvPolynomialAevalCondition_29 (ρ t) b b' (ρ d) := by
  obtain ⟨F₁, F₂, F₃, y, h₁, h₂, rfl, h₃, rfl⟩ := hd
  have hm₁ := FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (j := 2 * g) le_rfl
  have hm₂ := FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (j := 2 * g + 1) (by omega)
  have hb := coeffCondition_8 hC (show 2 * g ≤ 4 * g + 2 by omega) fun h => (b h : R)
  have hb' := coeffCondition_8 hC (show 2 * g ≤ 4 * g + 3 by omega) fun h => (b' h : R)
  obtain ⟨-, hMemFieldRange⟩ := atTopInProof_3 R (2 * g) (2 * g + 1) _ _ (by omega) (by omega) (coprimeInProof_9 g) hm₁ hm₂
  obtain ⟨-, hAtTopCoprime⟩ := atTopInProof_3 R (4 * g + 2) (4 * g + 3) _ _ (by omega) (by omega) (coprimeInProof_11 g) hb hb'
  have hy := coeffConditionAeval atTopInProof_3 hC hg ht F₁ h₁
  have hw := coeffConditionGtPderiv atTopInProof_3 hC hg hu b b' F₂ h₂ hy
  obtain ⟨-, hAtTopPowPos_2⟩ := atTopInProof_3 R _ _ _ _ (powPos_18 hg) (by omega) (coprimeInProof_17 _) hy hw
  have hfnImpl : ∀ {a : ℕ} (c : Fin a → ℕ), (C.map ρ).instMulIdentityCard (fun h => (c h : R')) = (C.instMulIdentityCard fun h => (c h : R)).map ρ := by
    intro a c
    rw [← BaseChange.arithmeticGenusEq]
    simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, map_add, map_sum, BaseChange.arithmeticGenusEq, BaseChange.submoduleSystemIdentity_3, map_natCast]
    rfl
  have hf : ∀ j, (C.map ρ).f j = (C.f j).map ρ := fun _ => rfl
  have hyeq : ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) =
      (t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁)).map ρ := by
    rw [BaseChange.submoduleSystemIdentity_3, CoeffNsmulSingleZeroMulEqSmulTheory.mvPolynomialIdentity_107, pderiv_map]
    rfl
  have hweqImpl : aeval ![(C.map ρ).instMulIdentityCard fun h => (b h : R'), (C.map ρ).instMulIdentityCard fun h => (b' h : R')] (pderiv 1 (map ρ F₂)) +
      ρ t • aeval ![(C.map ρ).f (2 * g), (C.map ρ).f (2 * g + 1)] (pderiv 1 (map ρ F₁)) *
        (C.map ρ).f (12 * (4 * g ^ 2 - 1) + 1) =
      (aeval ![C.instMulIdentityCard fun h => (b h : R), C.instMulIdentityCard fun h => (b' h : R)] (pderiv 1 F₂) +
        t • aeval ![C.f (2 * g), C.f (2 * g + 1)] (pderiv 1 F₁) * C.f (12 * (4 * g ^ 2 - 1) + 1)).map ρ := by
    rw [hyeq, hfnImpl, hfnImpl, hf]
    simp only [← BaseChange.arithmeticGenusEq, map_add, map_mul]
    congr 1
    rw [show ∀ (P : MvPolynomial (Fin 2) R) (y z : R⸨X⸩), BaseChange.toFunAlgebraMap ρ (aeval ![y, z] P) =
      aeval ![y.map ρ, z.map ρ] (map ρ P) from fun P y z => CoeffNsmulSingleZeroMulEqSmulTheory.mvPolynomialIdentity_107 ρ P y z, pderiv_map]
    rfl
  refine ⟨map ρ F₁, map ρ F₂, map ρ F₃, _, ?_, ?_, rfl, ?_, (coeff_map ρ F₃ 0).symm⟩
  · exact (hMemFieldRange F₁ h₁).1 R' ρ _ _ (coeffCondition_21 ρ hm₁) (coeffCondition_21 ρ hm₂) fun _ _ => ⟨rfl, rfl⟩
  · rw [hfnImpl, hfnImpl]
    exact (hAtTopCoprime F₂ h₂).1 R' ρ _ _ (coeffCondition_21 ρ hb) (coeffCondition_21 ρ hb') fun _ _ => ⟨rfl, rfl⟩
  · rw [hweqImpl, hyeq]
    exact (hAtTopPowPos_2 F₃ h₃).1 R' ρ _ _ (coeffCondition_21 ρ hy) (coeffCondition_21 ρ hw) fun _ _ => ⟨rfl, rfl⟩

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells.CoprimeMulRightAddRightCoprimeOneTheory

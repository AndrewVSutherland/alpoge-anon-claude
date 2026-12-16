import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.BirationalData

noncomputable section

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace cellsRootIff

variable {S K : Type} [CommRing S] [CommRing K] {g : ℕ}

theorem injectiveTensorProduct (ρ : S →+* K) (hρ : Function.Injective ρ) {x y : S⸨X⸩}
    (h : x.map ρ = y.map ρ) : x = y := by
  ext n
  apply hρ
  have := congrArg (fun z : K⸨X⸩ => z.coeff n) h
  simpa using this

def tagInProof (ρ : S →+* K) : S⸨X⸩ →+ K⸨X⸩ where
  toFun x := x.map ρ
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem map_smul' (ρ : S →+* K) (a : S) (x : S⸨X⸩) : (a • x).map ρ = ρ a • x.map ρ := by
  ext n
  simp [HahnSeries.coeff_smul]

theorem sumIdentity_444 (ρ : S →+* K) (hρ : Function.Injective ρ) (b : ℕ → S) (F : ℕ → S⸨X⸩) :
    (∑ᶠ l, b l • F l).map ρ = ∑ᶠ l, ρ (b l) • (F l).map ρ := by
  have hfunImpl : (fun l => ρ (b l) • (F l).map ρ) = fun l => tagInProof ρ (b l • F l) := by
    funext l
    simp [tagInProof, map_smul']
  rw [hfunImpl]
  show tagInProof ρ _ = _
  by_cases hfin : (Function.support fun l => b l • F l).Finite
  · exact (tagInProof ρ).map_finsum hfin
  · have hs : (Function.support fun l => tagInProof ρ (b l • F l)) =
        Function.support fun l => b l • F l := by
      ext l
      simp only [Function.mem_support, ne_eq]
      constructor
      · intro h h0
        apply h
        rw [h0]
        exact map_zero _
      · intro h h0
        apply h
        apply injectiveTensorProduct ρ hρ
        rw [show (b l • F l).map ρ = tagInProof ρ (b l • F l) from rfl, h0]
        exact (map_zero (tagInProof ρ)).symm
    rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (by rwa [hs])]
    exact map_zero _

theorem sizeBound (fromBlocksIdentity : IsAdmissibleCoeffCondition) (ρ : S →+* K) (hρ : Function.Injective ρ) (C₀ : MvPolynomialPolynomialConstBallData S g)
    (hC₀ : C₀.IsAdmissibleImpl) (w : S⸨X⸩) (hw : w.map ρ ∈ (C₀.map ρ).ring) : w ∈ C₀.ring := by
  have hB := fromBlocksIdentity S g C₀ hC₀
  have hV : (C₀.map ρ).IsAdmissibleImpl := (hB.2.2.2.2.2.1 K ρ).1
  have h1 := ((fromBlocksIdentity K g (C₀.map ρ) hV).1 (w.map ρ)).1 hw
  refine (hB.1 w).2 (injectiveTensorProduct ρ hρ ?_)
  rw [sumIdentity_444 ρ hρ]
  exact h1

theorem mulDvdSmall (hg : 0 < g) : 2 * g ∣ small g := by
  unfold small
  apply Nat.dvd_factorial (by omega)
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

end cellsRootIff

theorem cellsRootIff : ArithmeticGenusCondition_34 := by
  intro cells
  have cl := cells.rootIff.genusInProof_2
  have rtImpl := cells.rootIff.root
  have fromBlocksIdentity := cells.rootIff.genusInProof
  intro K _ g C D μ Φ hg hiso hD
  classical
  have hsymm : CoeffCondition_4 μ⁻¹ Φ.symm := (((cl K).2 μ).2 Φ hiso.1).1
  have hBaseIdentity_5 : ∀ m < -((2 * g : ℕ) : ℤ),
      (HahnSeries.single (-((2 * g : ℕ) : ℤ)) (1 : K)).coeff m = 0 :=
    fun m hm => HahnSeries.coeff_single_of_ne (ne_of_lt hm)
  have hz := hsymm (-((2 * g : ℕ) : ℤ)) _ hBaseIdentity_5
  set z : K⸨X⸩ := Φ.symm (HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1) with ratFunc_83
  refine ⟨(Finset.range (2 * g + 1)).image (fun l : ℕ => z.coeff (-(l : ℤ))), ?_⟩
  intro S _ ρ C₀ D₀ μ₀ hρ hT finsuppSingle_53 hC₀ hFactorialIdentity hC hD' hμ
  subst hC hD'
  have hB := fromBlocksIdentity S g C₀ hC₀
  have hBD := fromBlocksIdentity S g D₀ hFactorialIdentity
  have hcoverAdm : (C₀.map ρ).IsAdmissibleImpl := (hB.2.2.2.2.2.1 K ρ).1
  have hzmemImpl : z ∈ (C₀.map ρ).ring := by
    have h1 : (D₀.map ρ).f (2 * g) ∈ (D₀.map ρ).ring := Algebra.subset_adjoin ⟨2 * g, rfl⟩
    rw [← hiso.2] at h1
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h1
    have hxe' : Φ x = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
      rw [← hD]
      simpa using hxe
    have : z = x := by
      rw [ratFunc_83, ← hxe', AlgEquiv.symm_apply_apply]
    rw [this]
    exact hx
  have hinImpl : ∀ l : ℕ, z.coeff (-(l : ℤ)) ∈ Set.range ρ := by
    intro l
    by_cases hl : l ≤ 2 * g
    · exact hT (Finset.mem_coe.2 (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩))
    · have h0 : z.coeff (-(l : ℤ)) = 0 := (hz.1 _ (by push_cast; omega))
      exact ⟨0, by rw [h0, map_zero]⟩
  let a : ℕ → S := fun l => (hinImpl l).choose
  have ha : ∀ l, ρ (a l) = z.coeff (-(l : ℤ)) := fun l => (hinImpl l).choose_spec
  let z₀ : S⸨X⸩ := ∑ᶠ l, a l • C₀.f l
  have hHahnSeries_24 : z₀.map ρ = z := by
    have hexpImpl := ((fromBlocksIdentity K g _ hcoverAdm).1 z).1 hzmemImpl
    calc z₀.map ρ = ∑ᶠ l, ρ (a l) • (C₀.f l).map ρ := cellsRootIff.sumIdentity_444 ρ hρ _ _
      _ = ∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) • (C₀.map ρ).f l := by simp only [ha]; rfl
      _ = z := hexpImpl.symm
  have hCoeffIdentity_47 : ∀ n, ρ (z₀.coeff n) = z.coeff n := by
    intro n
    rw [← hHahnSeries_24]
    simp
  have hHahnSeries_13 : z₀ ∈ C₀.ring :=
    cellsRootIff.sizeBound fromBlocksIdentity ρ hρ C₀ hC₀ z₀ (by rw [hHahnSeries_24]; exact hzmemImpl)
  have hUnitsIdentity_9 : Units.map (ρ : S →* K) μ₀ = μ := Units.ext (by simpa using hμ)
  have valuationInProof_90 : ρ ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) := by
    rw [← hUnitsIdentity_9, ← map_zpow]
    rfl
  have hunit :
      ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * ((μ⁻¹ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) = 1 := by
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
  let y₀ : S⸨X⸩ := ((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ) : S) • z₀
  have hCoeffIdentity_37 : ∀ n, ρ (y₀.coeff n) = ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) * z.coeff n := by
    intro n
    simp only [y₀, HahnSeries.coeff_smul, smul_eq_mul, map_mul, valuationInProof_90, hCoeffIdentity_47]
  have hmonImpl : CoeffCondition_2 (2 * g) y₀ := by
    constructor
    · apply hρ
      rw [hCoeffIdentity_37, hz.2, HahnSeries.coeff_single_same, mul_one, hunit, map_one]
    · intro n hn
      apply hρ
      rw [hCoeffIdentity_37, hz.1 n hn, mul_zero, map_zero]
  have h2g : IsUnit (((2 * g : ℕ)) : S) := by
    obtain ⟨c, hc⟩ := cellsRootIff.mulDvdSmall hg
    rw [hc, Nat.cast_mul] at finsuppSingle_53
    exact isUnit_of_mul_isUnit_left finsuppSingle_53
  obtain ⟨Ψ, ⟨hΨ, hahnSeries_9⟩, -⟩ := rtImpl S (2 * g) y₀ (by omega) h2g hmonImpl
  obtain ⟨Λ, hΛ, hCardLePow_2⟩ := ((cl S).2 μ₀).1
  have pointIsOfFinAddOrder : CoeffCondition_4 μ₀ (Ψ.trans Λ) := by
    have := (((cl S).2 1).2 Ψ hΨ).2.1 μ₀ Λ hΛ
    rwa [one_mul] at this
  have hPowIdentity_623 : z₀ = (((μ₀ ^ (-((2 * g : ℕ) : ℤ)) : Sˣ)⁻¹ : Sˣ) : S) • y₀ := by
    simp only [y₀, smul_smul, Units.inv_mul, one_smul]
  have hHahnSeriesIdentity_14 : (Ψ.trans Λ) z₀ = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [AlgEquiv.trans_apply, hPowIdentity_623, mapMulAlgEquivEq, hahnSeries_9, mapMulAlgEquivEq]
    ext n
    rw [HahnSeries.coeff_smul, hCardLePow_2, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      simp
    · simp
  obtain ⟨Φ', latticeInProof_18, hExtra_3⟩ := (((cl S).2 μ₀).2 (Ψ.trans Λ) pointIsOfFinAddOrder).2.2.1 K ρ
  rw [hUnitsIdentity_9] at latticeInProof_18
  have hHahnSeriesIdentity_13 : Φ' z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [← hHahnSeries_24, hExtra_3, hHahnSeriesIdentity_14]
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hHahnSeriesIdentity_6 : Φ z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    rw [ratFunc_83, AlgEquiv.apply_symm_apply]
  obtain ⟨Λ', hValueNonneg_27, hHahnSeries_56⟩ := ((cl K).2 μ⁻¹).1
  have hA : CoeffCondition_4 1 (Φ.trans Λ') := by
    have := (((cl K).2 μ).2 Φ hiso.1).2.1 μ⁻¹ Λ' hValueNonneg_27
    rwa [mul_inv_cancel] at this
  have hA' : CoeffCondition_4 1 (Φ'.trans Λ') := by
    have := (((cl K).2 μ).2 Φ' latticeInProof_18).2.1 μ⁻¹ Λ' hValueNonneg_27
    rwa [mul_inv_cancel] at this
  let adjoinRootRoot : K⸨X⸩ := ((μ ^ (-((2 * g : ℕ) : ℤ)) : Kˣ) : K) • z
  have hCoeffConditionEqBy_4 : CoeffCondition_2 (2 * g) adjoinRootRoot := by
    constructor
    · simp only [adjoinRootRoot, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.2, HahnSeries.coeff_single_same, mul_one, hunit]
    · intro n hn
      simp only [adjoinRootRoot, HahnSeries.coeff_smul, smul_eq_mul]
      rw [hz.1 n hn, mul_zero]
  have hIsUnitEqBy_20 : IsUnit (((2 * g : ℕ)) : K) := by
    have := h2g.map ρ
    rwa [map_natCast] at this
  have hscImpl : ∀ F : K⸨X⸩ ≃ₐ[K] K⸨X⸩, F z = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 →
      (F.trans Λ') adjoinRootRoot = HahnSeries.single (-((2 * g : ℕ) : ℤ)) 1 := by
    intro F hF
    rw [AlgEquiv.trans_apply, mapMulAlgEquivEq, hF, mapMulAlgEquivEq]
    ext n
    rw [HahnSeries.coeff_smul, hHahnSeries_56, HahnSeries.coeff_single]
    split_ifs with h
    · subst h
      rw [smul_eq_mul, mul_one]
      exact hunit
    · simp
  obtain ⟨toAffinePoint_50, -, huniq⟩ := rtImpl K (2 * g) adjoinRootRoot (by omega) hIsUnitEqBy_20 hCoeffConditionEqBy_4
  have hAB : Φ.trans Λ' = Φ'.trans Λ' :=
    (huniq _ ⟨hA, hscImpl Φ hHahnSeriesIdentity_6⟩).trans (huniq _ ⟨hA', hscImpl Φ' hHahnSeriesIdentity_13⟩).symm
  have hRootIffIdentity : Φ' = Φ := by
    refine AlgEquiv.ext fun x => ?_
    apply Λ'.injective
    have := congrArg (fun F : K⸨X⸩ ≃ₐ[K] K⸨X⸩ => F x) hAB
    simpa using this.symm
  refine ⟨Ψ.trans Λ, pointIsOfFinAddOrder, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hy
    apply cellsRootIff.sizeBound fromBlocksIdentity ρ hρ D₀ hFactorialIdentity
    show ((Ψ.trans Λ) x).map ρ ∈ _
    rw [← hExtra_3, hRootIffIdentity, ← hiso.2]
    exact Subalgebra.mem_map.2 ⟨x.map ρ, (hB.2.2.2.2.2.1 K ρ).2.2.2.1 x hx, rfl⟩
  · intro hy
    refine Subalgebra.mem_map.2 ⟨(Ψ.trans Λ).symm y, ?_, by simp⟩
    apply cellsRootIff.sizeBound fromBlocksIdentity ρ hρ C₀ hC₀
    have h1 : Φ (((Ψ.trans Λ).symm y).map ρ) = y.map ρ := by
      rw [← hRootIffIdentity, hExtra_3, AlgEquiv.apply_symm_apply]
    have h2 : y.map ρ ∈ (C₀.map ρ).ring.map (Φ : K⸨X⸩ →ₐ[K] K⸨X⸩) := by
      rw [hiso.2]
      exact (hBD.2.2.2.2.2.1 K ρ).2.2.2.1 y hy
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 h2
    have h3 : ((Ψ.trans Λ).symm y).map ρ = x := by
      apply Φ.injective
      rw [h1]
      simpa using hxe.symm
    rw [h3]
    exact hx

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

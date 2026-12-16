import P.PointedCurveHeights.CellHeightBounds.MaximalCells
import P.PointedCurveHeights.CellHeightBounds.PowIdentity
import P.PointedCurveHeights.CellHeightBounds.CoeffMemO
import P.PointedCurveHeights.CellHeightBounds.EvalEqDerivative
import P.PointedCurveHeights.CellHeightBounds.PolynomialAeval
import P.PointedCurveHeights.CellHeightBounds.CoeffConditionGePow2
import P.PointedCurveHeights.CellHeightBounds.IntermediateFieldLtOne
import P.PointedCurveHeights.CellHeightBounds.TNeHahnSeries
import P.PointedCurveHeights.CellHeightBounds.IntermediateFieldEqTop

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.HxvalCoeffSingleSameTheory
open NormalForms

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : MvPolynomialPolynomialConstBallData O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

set_option maxHeartbeats 800000 in
theorem coeffMemO_9 (cells : TopIntSmulSubData) (maximalInProof : ValuationSubringPolynomialCondition_3) (algebraicIndependentIdentity : valuationInProof) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.IsAdmissibleImpl)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoeffCondition_2 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      MvPolynomialAevalCondition_4 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ n, (Y (2 * g)).coeff n ∈ O := by
  classical
  set A := (D.map O.subtype).ring with hA
  obtain ⟨V, red, hG1Impl, hG⟩ := algebraicIndependentIdentity L (FractionRing A) O g D hD
  set ι : A →+* FractionRing A := algebraMap A (FractionRing A) with hι
  have hmapImpl : ∀ y ∈ D.ring, y.map O.subtype ∈ A := fun y hy =>
    ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1 y hy
  have extInProof_5 : ∀ c : L, algebraMap L L⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have torsionPoints_3 : ∀ c : O, algebraMap O O⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hK2 : ∀ c : L, ι (algebraMap L A c) ∈ V → c ∈ O := by
    intro c hc
    have := ((hG (algebraMap L A c)).1.mp hc) 0
    change (algebraMap L L⸨X⸩ c).coeff 0 ∈ O at this
    rwa [extInProof_5, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  have hred : ∀ c : O, ∃ h : V, (h : FractionRing A) = ι (algebraMap L A c) ∧ red h = HahnSeries.C (residue O c) := by
    intro c
    have hmem : HahnSeries.C c ∈ D.ring := torsionPoints_3 c ▸ D.ring.algebraMap_mem c
    obtain ⟨h, hh, hr⟩ := (hG (algebraMap L A c)).2.1 (HahnSeries.C c) hmem (by
      change (HahnSeries.C c).map O.subtype = algebraMap L L⸨X⸩ c
      rw [HahnSeries.map_C, extInProof_5]; rfl)
    exact ⟨h, hh, by rw [hr, HahnSeries.map_C]⟩
  have hK1 : ∀ c : L, O.valuation c < 1 → V.valuation (ι (algebraMap L A c)) < 1 := by
    intro c hc
    have hOneBound_27 : c ∈ O := (O.valuation_le_one_iff c).mp hc.le
    have hm : (⟨c, hOneBound_27⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff ⟨c, hOneBound_27⟩).mpr hc
    obtain ⟨h, hh, hr⟩ := hred ⟨c, hOneBound_27⟩
    rw [(residue_eq_zero_iff _).mpr hm, map_zero] at hr
    rw [← hh]
    exact (hG1Impl h).mp hr
  have hM : ∀ y : A, ∀ n, (y : L⸨X⸩).coeff n = 1 → 1 ≤ V.valuation (ι y) := by
    intro y n hn
    have hy0 : y ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, y₀, hy₀, hr0, hya⟩ := (hG y).2.2 hy0
    set subtypeInProof_4 : A := ⟨y₀.map O.subtype, hmapImpl y₀ hy₀⟩
    have hsplit : y = algebraMap L A a * subtypeInProof_4 := by
      apply Subtype.ext
      change (y : L⸨X⸩) = algebraMap L L⸨X⸩ a * y₀.map O.subtype
      rw [hya, extInProof_5, HahnSeries.C_mul_eq_smul]
    have hv0Impl : V.valuation (ι subtypeInProof_4) = 1 := by
      have hinImpl : ι subtypeInProof_4 ∈ V := (hG subtypeInProof_4).1.mpr fun m => by
        change (y₀.map O.subtype).coeff m ∈ O
        simp [HahnSeries.map_coeff]
      obtain ⟨h, hh, hr⟩ := (hG subtypeInProof_4).2.1 y₀ hy₀ rfl
      refine le_antisymm ((V.valuation_le_one_iff _).mpr hinImpl) ?_
      rw [← hh]
      exact not_lt.mp fun hlt => hr0 (hr ▸ (hG1Impl h).mpr hlt)
    rw [hsplit, map_mul, map_mul, hv0Impl, mul_one]
    by_contra hlt
    push Not at hlt
    have haO : a ∈ O := hK2 a ((V.valuation_le_one_iff _).mp hlt.le)
    obtain ⟨h, hh, hr⟩ := hred ⟨a, haO⟩
    have hz : red h = 0 := (hG1Impl h).mpr (hh ▸ hlt)
    rw [hz] at hr
    have hres : residue O ⟨a, haO⟩ = 0 := by
      have := congrArg (fun x : (ResidueField O)⸨X⸩ => x.coeff 0) hr
      simpa using this.symm
    have hm : (⟨a, haO⟩ : O) ∈ maximalIdeal O := (residue_eq_zero_iff _).mp hres
    have hcoefImpl : (⟨a, haO⟩ : O) * y₀.coeff n = 1 := by
      apply Subtype.ext
      have := hn
      rw [hya] at this
      simpa [HahnSeries.map_coeff] using this
    exact (mem_maximalIdeal _).mp hm ⟨⟨_, _, hcoefImpl, by rw [mul_comm]; exact hcoefImpl⟩, rfl⟩
  let submoduleZMod_130 : ℕ → A := fun j => if h : j ∈ Set.Icc (2 * g) (4 * g + 1) then ⟨Y j, (hY j h).1⟩ else 0
  have hMulEqTrace : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ((submoduleZMod_130 j : A) : L⸨X⸩) = Y j := fun j hj => by
    simp only [submoduleZMod_130]
    split_ifs
    rfl
  have hgeImpl : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), 1 ≤ V.valuation (ι (submoduleZMod_130 j)) := fun j hj =>
    hM (submoduleZMod_130 j) (-(j : ℤ)) (by rw [hMulEqTrace j hj]; exact (hY j hj).2.1)
  have hvalImpl : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      V.valuation (ι (submoduleZMod_130 (j + 1))) ^ j = V.valuation (ι (submoduleZMod_130 j)) ^ (j + 1) := by
    intro j hj
    obtain ⟨hjaImpl, hjb⟩ := hj
    have hj0 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hjaImpl, by omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    obtain ⟨⟨hrel, hwt⟩, -, finsuppSingle_53⟩ := hF j ⟨hjaImpl, hjb⟩
    set φ : L →+* FractionRing A := ι.comp (algebraMap L A) with hφ
    set H : MvPolynomial (Fin 2) L := F j - MvPolynomial.X 1 ^ j + MvPolynomial.X 0 ^ (j + 1) with hH
    have hA0Impl : MvPolynomial.aeval ![submoduleZMod_130 j, submoduleZMod_130 (j + 1)] (F j) = 0 := by
      apply Subtype.ext
      have e := MvPolynomial.comp_aeval_apply ![submoduleZMod_130 j, submoduleZMod_130 (j + 1)] A.val (F j)
      rw [Subalgebra.coe_val] at e
      rw [e, ZeroMemClass.coe_zero]
      have hfunImpl : (fun i => ((![submoduleZMod_130 j, submoduleZMod_130 (j + 1)] i : A) : L⸨X⸩)) = ![Y j, Y (j + 1)] := by
        funext i
        fin_cases i
        · exact hMulEqTrace j hj0
        · exact hMulEqTrace (j + 1) hj1
      rw [hfunImpl]
      exact hrel
    have hK0 : MvPolynomial.eval₂ φ ![ι (submoduleZMod_130 j), ι (submoduleZMod_130 (j + 1))] (F j) = 0 := by
      have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![submoduleZMod_130 j, submoduleZMod_130 (j + 1)] (F j)
      rw [← MvPolynomial.aeval_def, hA0Impl, map_zero] at e
      have hAlgebraMapIdentity_68 : (⇑ι ∘ ![submoduleZMod_130 j, submoduleZMod_130 (j + 1)]) = ![ι (submoduleZMod_130 j), ι (submoduleZMod_130 (j + 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [hAlgebraMapIdentity_68] at e
      exact e.symm
    refine OneLePowOfOneLeLeMulOfOneLeRightTheory.powIdentity_152 V.valuation (by omega) (by omega) (ι (submoduleZMod_130 j)) (ι (submoduleZMod_130 (j + 1)))
      (hgeImpl j hj0) (hgeImpl (j + 1) hj1) (H.map φ) (fun m hm => ?_) ?_
    · have hm' : m ∈ H.support := MvPolynomial.support_map_subset φ H hm
      have hw := hwt m hm'
      have h1 : m ≠ Finsupp.single 1 j := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (j + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : H.coeff m = (F j).coeff m := by
        have h2' : ¬(Finsupp.single 0 j + Finsupp.single 0 1 = m) := by
          rw [← Finsupp.single_add]; exact Ne.symm h2
        simp [hH, MvPolynomial.coeff_X_pow, Ne.symm h1, h2']
      rw [MvPolynomial.coeff_map, hc]
      exact hK1 _ (finsuppSingle_53 m h1 h2)
    · rw [MvPolynomial.eval_map, hH]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  by_contra hnot
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have hIccIdentity_2 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have hLK : ∀ c : L, algebraMap L (FractionRing A) c = ι (algebraMap L A c) := fun c =>
    IsScalarTower.algebraMap_apply L A (FractionRing A) c
  have hValuationEqBy_63 : 1 < V.valuation (ι (submoduleZMod_130 (2 * g))) := by
    by_contra hle
    push Not at hle
    refine hnot fun n => ?_
    have := (hG _).1.mp ((V.valuation_le_one_iff _).mp hle) n
    rwa [hMulEqTrace _ h2g] at this
  have hIntermediateFieldEqFinrank : V.valuation (ι (submoduleZMod_130 (2 * g + 1))) ^ (2 * g) = V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g + 1) :=
    hvalImpl (2 * g) ⟨le_rfl, by omega⟩
  obtain ⟨G, hMvPolynomialEqZero, hRangeIdentity_7⟩ : ∃ G : MvPolynomial (Fin 2) L, (∀ m ∈ G.support,
      m 0 * (2 * g) + m 1 * (2 * g + 1) < 2 * g * (2 * g + 1) ∧
        V.valuation (algebraMap L (FractionRing A) (G.coeff m)) < 1) ∧
      ι (submoduleZMod_130 (2 * g + 1)) ^ (2 * g) - ι (submoduleZMod_130 (2 * g)) ^ (2 * g + 1) +
        MvPolynomial.eval ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) = 0 := by
    obtain ⟨⟨hrel, hwt⟩, -, finsuppSingle_53⟩ := hF (2 * g) ⟨le_rfl, by omega⟩
    refine ⟨F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1), fun m hm => ?_, ?_⟩
    · have hw := hwt m hm
      have h1 : m ≠ Finsupp.single 1 (2 * g) := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (2 * g + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : (F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1)).coeff m =
          (F (2 * g)).coeff m := by
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow,
          if_neg (Ne.symm h1), if_neg (Ne.symm h2), sub_zero, add_zero]
      rw [hc, hLK]
      exact hK1 _ (finsuppSingle_53 m h1 h2)
    · have hA0Impl : MvPolynomial.aeval ![submoduleZMod_130 (2 * g), submoduleZMod_130 (2 * g + 1)] (F (2 * g)) = 0 := by
        apply Subtype.ext
        have e := MvPolynomial.comp_aeval_apply ![submoduleZMod_130 (2 * g), submoduleZMod_130 (2 * g + 1)] A.val (F (2 * g))
        rw [Subalgebra.coe_val] at e
        rw [e, ZeroMemClass.coe_zero]
        have hfunImpl : (fun i => ((![submoduleZMod_130 (2 * g), submoduleZMod_130 (2 * g + 1)] i : A) : L⸨X⸩)) = ![Y (2 * g), Y (2 * g + 1)] := by
          funext i
          fin_cases i
          · exact hMulEqTrace _ h2g
          · exact hMulEqTrace _ hIccIdentity_2
        rw [hfunImpl]
        exact hrel
      have hK0 : MvPolynomial.eval₂ (algebraMap L (FractionRing A)) ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))]
          (F (2 * g)) = 0 := by
        have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![submoduleZMod_130 (2 * g), submoduleZMod_130 (2 * g + 1)] (F (2 * g))
        rw [← MvPolynomial.aeval_def, hA0Impl, map_zero] at e
        have hAlgebraMapIdentity_68 : (⇑ι ∘ ![submoduleZMod_130 (2 * g), submoduleZMod_130 (2 * g + 1)]) = ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))] := by
          funext i
          fin_cases i <;> rfl
        rw [hAlgebraMapIdentity_68, ← IsScalarTower.algebraMap_eq] at e
        exact e.symm
      rw [MvPolynomial.eval_map]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  obtain ⟨w, hw0, hwv, hwz⟩ : ∃ w : L, w ≠ 0 ∧
      V.valuation (algebraMap L (FractionRing A) w) = V.valuation (ι (submoduleZMod_130 (2 * g + 1))) ∧
      V.valuation (ι (submoduleZMod_130 (2 * g + 1)) / algebraMap L (FractionRing A) w - 1) < 1 := by
    have hNeInProof : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), submoduleZMod_130 j ≠ 0 := fun j hj h => by
      have e := (hY j hj).2.1
      rw [← hMulEqTrace j hj, h] at e
      simp at e
    have hv1 : ∀ u : V, red u ≠ 0 → V.valuation (u : FractionRing A) = 1 := fun u hu =>
      le_antisymm ((V.valuation_le_one_iff _).mpr u.2) (not_lt.mp fun hlt => hu ((hG1Impl u).mpr hlt))
    have hsplit : ∀ (s : A) (a : L) (W : O⸨X⸩) (hW : W ∈ D.ring), (s : L⸨X⸩) = a • W.map O.subtype →
        s = algebraMap L A a * ⟨_, hmapImpl W hW⟩ := fun s a W hW h => Subtype.ext (by
      change (s : L⸨X⸩) = algebraMap L L⸨X⸩ a * W.map O.subtype
      rw [h, extInProof_5, HahnSeries.C_mul_eq_smul])
    obtain ⟨a, Y₀, hValuationIdentity_5, hCells_23, hya⟩ := (hG _).2.2 (hNeInProof _ h2g)
    obtain ⟨b, Z₀, dependsOnInProof_13, hCells_21, hzb⟩ := (hG _).2.2 (hNeInProof _ hIccIdentity_2)
    obtain ⟨eisensteinSeriesUpperHalfPlane, hyh, hyr⟩ := (hG ⟨_, hmapImpl _ hValuationIdentity_5⟩).2.1 Y₀ hValuationIdentity_5 rfl
    obtain ⟨toSubmoduleInProof, houseInProof_9, hzr⟩ := (hG ⟨_, hmapImpl _ dependsOnInProof_13⟩).2.1 Z₀ dependsOnInProof_13 rfl
    have hValuationIdentity_99 : V.valuation (eisensteinSeriesUpperHalfPlane : FractionRing A) = 1 := hv1 eisensteinSeriesUpperHalfPlane (by rw [hyr]; exact hCells_23)
    have hValuationEqToSubmodule : V.valuation (toSubmoduleInProof : FractionRing A) = 1 := hv1 toSubmoduleInProof (by rw [hzr]; exact hCells_21)
    have hysImpl : ι (submoduleZMod_130 (2 * g)) = algebraMap L (FractionRing A) a * eisensteinSeriesUpperHalfPlane := by
      rw [hsplit _ a Y₀ hValuationIdentity_5 hya, map_mul, hLK, hyh]
    have hzs : ι (submoduleZMod_130 (2 * g + 1)) = algebraMap L (FractionRing A) b * toSubmoduleInProof := by
      rw [hsplit _ b Z₀ dependsOnInProof_13 hzb, map_mul, hLK, houseInProof_9]
    have hva : V.valuation (ι (submoduleZMod_130 (2 * g))) = V.valuation (algebraMap L (FractionRing A) a) := by
      rw [hysImpl, map_mul, hValuationIdentity_99, mul_one]
    have hvb : V.valuation (ι (submoduleZMod_130 (2 * g + 1))) = V.valuation (algebraMap L (FractionRing A) b) := by
      rw [hzs, map_mul, hValuationEqToSubmodule, mul_one]
    have hValuationIdentity_37 : 1 < V.valuation (algebraMap L (FractionRing A) a) := hva ▸ hValuationEqBy_63
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hValuationIdentity_37
    have hValuationEqZeroLtIff_3 : V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g + 1) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hValuationEqBy_63))
    have hE : V.valuation (MvPolynomial.eval ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A)))) < V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g + 1) := by
      rw [MvPolynomial.eval_eq']
      refine Valuation.map_sum_lt _ hValuationEqZeroLtIff_3 fun m hm => ?_
      have hm' : m ∈ G.support := MvPolynomial.support_map_subset _ G hm
      obtain ⟨hw, hc⟩ := hMvPolynomialEqZero m hm'
      rw [Fin.prod_univ_two, MvPolynomial.coeff_map, map_mul, map_mul, map_pow, map_pow]
      have hle : V.valuation (ι (submoduleZMod_130 (2 * g))) ^ m 0 * V.valuation (ι (submoduleZMod_130 (2 * g + 1))) ^ m 1 ≤
          V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g + 1) := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by omega : 2 * g ≠ 0)).mp ?_
        calc (V.valuation (ι (submoduleZMod_130 (2 * g))) ^ m 0 * V.valuation (ι (submoduleZMod_130 (2 * g + 1))) ^ m 1) ^ (2 * g)
            = V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (m 0 * (2 * g)) *
                (V.valuation (ι (submoduleZMod_130 (2 * g + 1))) ^ (2 * g)) ^ m 1 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m 1)]
          _ = V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (m 0 * (2 * g) + m 1 * (2 * g + 1)) := by
              rw [hIntermediateFieldEqFinrank, ← pow_mul, ← pow_add, mul_comm (2 * g + 1)]
          _ ≤ V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g * (2 * g + 1)) := pow_le_pow_right' hValuationEqBy_63.le hw.le
          _ = (V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g + 1)) ^ (2 * g) := by
              rw [← pow_mul, Nat.mul_comm (2 * g + 1) (2 * g)]
      calc V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            (V.valuation (ι (submoduleZMod_130 (2 * g))) ^ m 0 * V.valuation (ι (submoduleZMod_130 (2 * g + 1))) ^ m 1)
          ≤ V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g + 1) := by gcongr
        _ < 1 * V.valuation (ι (submoduleZMod_130 (2 * g))) ^ (2 * g + 1) :=
            mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr hValuationEqZeroLtIff_3)
        _ = _ := one_mul _
    set α := algebraMap L (FractionRing A) a with hα
    set β := algebraMap L (FractionRing A) b with hβ
    have hα0 : α ≠ 0 := by rw [hα]; exact (map_ne_zero _).mpr ha0
    set c : L := b ^ (2 * g) / a ^ (2 * g + 1) with hCEqAdd
    have hγ : algebraMap L (FractionRing A) c = β ^ (2 * g) / α ^ (2 * g + 1) := by
      rw [hCEqAdd, map_div₀, map_pow, map_pow]
    have hValuationDistinct_14 : V.valuation (algebraMap L (FractionRing A) c) = 1 := by
      rw [hγ, map_div₀, map_pow, map_pow, ← hvb, ← hva, hIntermediateFieldEqFinrank, div_self hValuationEqZeroLtIff_3]
    have hOneBound_27 : c ∈ O := hK2 c (by rw [← hLK]; exact (V.valuation_le_one_iff _).mp hValuationDistinct_14.le)
    obtain ⟨fractionRing_12, hCells_19, minConditionMatrix⟩ := hred ⟨c, hOneBound_27⟩
    have hres : residue O ⟨c, hOneBound_27⟩ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at minConditionMatrix
      have := (hG1Impl fractionRing_12).mp minConditionMatrix
      rw [hCells_19, ← hLK, hValuationDistinct_14] at this
      exact lt_irrefl _ this
    set ε := MvPolynomial.eval ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A))) / α ^ (2 * g + 1) with univErase_21
    have hValuationEqBy_21 : V.valuation ε < 1 := by
      rw [univErase_21, map_div₀, map_pow, ← hva]
      exact (div_lt_one₀ (zero_lt_iff.mpr hValuationEqZeroLtIff_3)).mpr hE
    have hValuationLeOneIffIdentity_3 : ε ∈ V := (V.valuation_le_one_iff _).mp hValuationEqBy_21.le
    have hFractionRingIdentity : (fractionRing_12 : FractionRing A) * (toSubmoduleInProof : FractionRing A) ^ (2 * g) - (eisensteinSeriesUpperHalfPlane : FractionRing A) ^ (2 * g + 1) + ε = 0 := by
      rw [hCells_19, ← hLK, hγ, univErase_21]
      have h : (β * toSubmoduleInProof) ^ (2 * g) - (α * eisensteinSeriesUpperHalfPlane) ^ (2 * g + 1) + MvPolynomial.eval ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))]
          (G.map (algebraMap L (FractionRing A))) = 0 := by
        rw [hα, hβ, ← hysImpl, ← hzs]; exact hRangeIdentity_7
      have e : β ^ (2 * g) / α ^ (2 * g + 1) * (toSubmoduleInProof : FractionRing A) ^ (2 * g) - (eisensteinSeriesUpperHalfPlane : FractionRing A) ^ (2 * g + 1) +
          MvPolynomial.eval ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) /
            α ^ (2 * g + 1) = ((β * toSubmoduleInProof) ^ (2 * g) - (α * eisensteinSeriesUpperHalfPlane) ^ (2 * g + 1) + MvPolynomial.eval
              ![ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))] (G.map (algebraMap L (FractionRing A)))) / α ^ (2 * g + 1) := by
        field_simp
        ring
      rw [e, h, zero_div]
    obtain ⟨hFractionRing_5, hFractionRing_4⟩ : ∃ e : V, (e : FractionRing A) = ε := ⟨⟨ε, hValuationLeOneIffIdentity_3⟩, rfl⟩
    have hToSubmoduleIdentity : fractionRing_12 * toSubmoduleInProof ^ (2 * g) - eisensteinSeriesUpperHalfPlane ^ (2 * g + 1) + hFractionRing_5 = 0 := by
      apply Subtype.ext
      rw [← hFractionRing_4] at hFractionRingIdentity
      exact hFractionRingIdentity
    have hRedIdentity_11 : red hFractionRing_5 = 0 := (hG1Impl _).mpr (by rw [hFractionRing_4]; exact hValuationEqBy_21)
    have heqR := congrArg red hToSubmoduleIdentity
    rw [red.map_add, red.map_sub, red.map_mul, red.map_pow, red.map_pow, hRedIdentity_11, minConditionMatrix, hyr, hzr, add_zero,
      red.map_zero, sub_eq_zero] at heqR
    have hResidueIdentity_6 : (D.map (residue O)).IsAdmissibleImpl :=
      ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 _ (residue O)).1
    have hB : ∀ x ∈ (D.map (residue O)).ring, (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) → x = 0 := by
      intro x hx hx0
      rw [((cells.rootIff.genusInProof _ g _ hResidueIdentity_6).1 x).mp hx]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rw [hx0 _ (by omega), zero_smul]
    have hFinrankEqMemRange : ∀ W ∈ D.ring, W.map (residue O) ∈ (D.map (residue O)).ring := fun W hW =>
      ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W hW
    have hResidueEqBy_2 : -((2 * g : ℕ) : ℤ) < (Y₀.map (residue O)).order := by
      by_contra hle
      push Not at hle
      apply (HahnSeries.coeff_order_eq_zero.not.mpr hCells_23)
      have hcoefImpl : ∀ n : ℤ, a * (Y₀.coeff n : L) = (Y (2 * g)).coeff n := fun n => by
        have := congrArg (fun s : L⸨X⸩ => s.coeff n) hya
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul] at this
        rw [← hMulEqTrace _ h2g]; exact this.symm
      set n := (Y₀.map (residue O)).order
      rw [HahnSeries.map_coeff]
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := (hY _ h2g).2.2 n (by exact_mod_cast hlt)
        rw [← hcoefImpl n, mul_eq_zero] at h0
        have : Y₀.coeff n = 0 := Subtype.ext (h0.resolve_left ha0)
        rw [this, map_zero]
      · have h1 := (hY _ h2g).2.1
        rw [← heq] at h1
        rw [← hcoefImpl] at h1
        have hSqrtBound_2 : (Y₀.coeff n : L) = a⁻¹ := by
          field_simp
          rw [mul_comm]; exact h1
        obtain ⟨hn, hAddBound_20, hnr⟩ := hred (Y₀.coeff n)
        have hlt1 : V.valuation (hn : FractionRing A) < 1 := by
          rw [hAddBound_20, ← hLK, hSqrtBound_2, map_inv₀, map_inv₀]
          exact inv_lt_one_of_one_lt₀ hValuationIdentity_37
        have := (hG1Impl hn).mpr hlt1
        rw [hnr] at this
        have := congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) this
        simpa using this
    obtain ⟨t, ht0Impl, hMem_26⟩ := OrderCOrderMulTheory.tNeHahnSeries hg _ hB _ _ (hFinrankEqMemRange Y₀ hValuationIdentity_5) (hFinrankEqMemRange Z₀ dependsOnInProof_13)
      hCells_23 hCells_21 hResidueEqBy_2 _ hres heqR.symm
    obtain ⟨t', ht'⟩ := IsLocalRing.residue_surjective t
    obtain ⟨fractionRing_14, hCls_4, hAevalEqAlgebraMap_5⟩ := hred t'
    have hτ1 : V.valuation (fractionRing_14 : FractionRing A) = 1 := hv1 fractionRing_14 (by
      rw [hAevalEqAlgebraMap_5, ht']; exact fun h => ht0Impl (by simpa using congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) h))
    have inlInProof_57 : (fractionRing_14 : FractionRing A) ≠ 0 := fun h => by rw [h, map_zero] at hτ1; exact zero_ne_one hτ1
    have filterInProof_54 : β ≠ 0 := fun h => by
      have := lt_of_lt_of_le zero_lt_one (hgeImpl _ hIccIdentity_2)
      rw [hvb, h, map_zero] at this
      exact lt_irrefl _ this
    refine ⟨b * t', ?_, ?_, ?_⟩
    · have hb0Impl : b ≠ 0 := fun h => filterInProof_54 (by rw [hβ, h, map_zero])
      have hMulNeZeroDistinct_3 : (t' : L) ≠ 0 := fun h => inlInProof_57 (by rw [hCls_4, ← hLK, h, map_zero])
      exact mul_ne_zero hb0Impl hMulNeZeroDistinct_3
    · rw [map_mul, map_mul, ← hβ, ← hvb, hLK t', ← hCls_4, hτ1, mul_one]
    · have hAlgebraMapIdentity_251 : ι (submoduleZMod_130 (2 * g + 1)) / algebraMap L (FractionRing A) (b * t') - 1 =
          ((toSubmoduleInProof : FractionRing A) - fractionRing_14) / fractionRing_14 := by
        rw [hzs, map_mul, hLK t', ← hCls_4, ← hβ]
        field_simp
      rw [hAlgebraMapIdentity_251, map_div₀, hτ1, div_one]
      have hd : red (toSubmoduleInProof - fractionRing_14) = 0 := by
        rw [red.map_sub, hzr, hAevalEqAlgebraMap_5, hMem_26, ht', sub_self]
      have := (hG1Impl _).mp hd
      exact this
  have hValuationIdentity_65 : V.valuation ((2 * g : ℕ) : FractionRing A) = 1 := by
    have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    have hu : IsUnit ((2 * g : ℕ) : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
    obtain ⟨u, hu'⟩ := hu
    have hmemV : ∀ c : O, algebraMap L (FractionRing A) c ∈ V := fun c =>
      hLK c ▸ (hG _).1.mpr fun n => by
        change (algebraMap L L⸨X⸩ c).coeff n ∈ O
        rw [extInProof_5, HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs
        · exact c.2
        · exact O.zero_mem
    have e1 : ((2 * g : ℕ) : FractionRing A) = algebraMap L (FractionRing A) ((u : O) : L) := by
      rw [hu', SubringClass.coe_natCast, map_natCast]
    have h1 := (V.valuation_le_one_iff _).mpr (hmemV u)
    have h2 := (V.valuation_le_one_iff _).mpr (hmemV (u⁻¹ : Oˣ))
    have hprodImpl : V.valuation (algebraMap L (FractionRing A) ((u : O) : L)) *
        V.valuation (algebraMap L (FractionRing A) (((u⁻¹ : Oˣ) : O) : L)) = 1 := by
      rw [← map_mul, ← map_mul]
      have : ((u : O) : L) * (((u⁻¹ : Oˣ) : O) : L) = 1 := by
        rw [← MulMemClass.coe_mul]; simp
      simp [this]
    rw [e1]
    exact le_antisymm h1 (by
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_lt_of_le hlt h2
      rw [hprodImpl] at this
      exact lt_irrefl _ this)
  have htop : IntermediateField.adjoin L {ι (submoduleZMod_130 (2 * g)), ι (submoduleZMod_130 (2 * g + 1))} = ⊤ :=
    SingleZeroMulEqSmulNegLtNegTheory.intermediateFieldEqTop cells hg (D.map O.subtype)
      ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 _ O.subtype).1 (submoduleZMod_130 (2 * g)) (submoduleZMod_130 (2 * g + 1))
      (by rw [hMulEqTrace _ h2g]; exact (hY _ h2g).2) (by rw [hMulEqTrace _ hIccIdentity_2]; exact (hY _ hIccIdentity_2).2)
  have aevalInProof_80 := DegreeNegLiftsIffLiftsRingTheory.intermediateFieldLtOne maximalInProof V hg _ _ w hw0 G hMvPolynomialEqZero hRangeIdentity_7
    (hgeImpl _ h2g) (by rw [hwv, hIntermediateFieldEqFinrank]) hwz hValuationIdentity_65 htop
  obtain ⟨z₀, hyz, hzmemImpl, hVAddEqCard⟩ : ∃ z₀ : V, ι (submoduleZMod_130 (2 * g)) ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} ∧
      red z₀ ∈ (D.map (residue O)).ring ∧ (red z₀).order < 0 := by
    set c₀ := (Y (2 * g)).coeff 0
    set x : A := submoduleZMod_130 (2 * g) - algebraMap L A c₀ with hxdef
    have hxval : (x : L⸨X⸩) = Y (2 * g) - HahnSeries.C c₀ := by
      rw [hxdef, Subalgebra.coe_sub, hMulEqTrace _ h2g]
      rw [← extInProof_5]; rfl
    have hx0 : x ≠ 0 := by
      intro hx
      have e := congrArg (fun s : A => (s : L⸨X⸩).coeff (-((2 * g : ℕ) : ℤ))) hx
      simp only [hxval, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, HahnSeries.coeff_sub, HahnSeries.C_apply,
        HahnSeries.coeff_single] at e
      rw [(hY _ h2g).2.1, if_neg (by omega)] at e
      simp at e
    obtain ⟨a₁, W₀, monicInProof_36, hWr, hxa⟩ := (hG x).2.2 hx0
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, hmapImpl _ monicInProof_36⟩).2.1 W₀ monicInProof_36 rfl
    refine ⟨h, ?_, ?_, ?_⟩
    · have hsplit : submoduleZMod_130 (2 * g) = algebraMap L A a₁ * ⟨_, hmapImpl _ monicInProof_36⟩ + algebraMap L A c₀ := by
        rw [← sub_eq_iff_eq_add, ← hxdef]
        apply Subtype.ext
        change (x : L⸨X⸩) = algebraMap L L⸨X⸩ a₁ * W₀.map O.subtype
        rw [hxa, extInProof_5, HahnSeries.C_mul_eq_smul]
      rw [hsplit, map_add, map_mul, ← hLK, ← hLK, ← hh]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self L _)) (IntermediateField.algebraMap_mem _ _)
    · rw [hr]
      exact ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ monicInProof_36
    · rw [hr]
      have hResidueIdentity_6 : (D.map (residue O)).IsAdmissibleImpl :=
        ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 _ (residue O)).1
      have hResidueIdentity : W₀.map (residue O) ∈ (D.map (residue O)).ring :=
        ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ monicInProof_36
      have hexpImpl := ((cells.rootIff.genusInProof _ g _ hResidueIdentity_6).1 _).mp hResidueIdentity
      have hc0 : (W₀.map (residue O)).coeff 0 = 0 := by
        have e : (x : L⸨X⸩).coeff 0 = 0 := by
          rw [hxval, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same]
          exact sub_self _
        rw [hxa] at e
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          exact hx0 (Subtype.ext (by rw [hxa, zero_smul]; rfl))
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul, mul_eq_zero, ha₁, false_or] at e
        simp only [HahnSeries.map_coeff]
        have : W₀.coeff 0 = 0 := Subtype.ext e
        rw [this, map_zero]
      by_contra hContradiction_4
      push Not at hContradiction_4
      apply hWr
      rw [hexpImpl]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Nat.cast_zero, neg_zero, hc0, zero_smul]
      · have : (W₀.map (residue O)).coeff (-(l : ℤ)) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) hContradiction_4)
        rw [this, zero_smul]
  have hO : ∀ c : L, algebraMap L (FractionRing A) c ∈ V ↔ c ∈ O := by
    intro c
    rw [hLK]
    refine ⟨hK2 c, fun hc => (hG _).1.mpr fun n => ?_⟩
    change (algebraMap L L⸨X⸩ c).coeff n ∈ O
    rw [extInProof_5, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs
    · exact hc
    · exact O.zero_mem
  have hρ : ∀ c : O, ∃ h : V, (h : FractionRing A) = algebraMap L (FractionRing A) c ∧
      red h = HahnSeries.C (residue O c) := by
    intro c
    obtain ⟨h, hh, hr⟩ := hred c
    exact ⟨h, by rw [hh, hLK], hr⟩
  have infinitePlaceInProof_41 := CoeffToSubringMapToSubringTheory.evalEqDerivative O V red (residue O) hG1Impl hO hρ z₀ hVAddEqCard
  have hFEqMvPolynomial : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∃ P Q : Polynomial (ResidueField O), Q ≠ 0 ∧
      (D.map (residue O)).f j * Polynomial.aeval (red z₀) Q = Polynomial.aeval (red z₀) P := by
    intro j _
    have hmem : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, hmapImpl _ hmem⟩).2.1 (D.f j) hmem rfl
    obtain ⟨q, hq, hqv⟩ := aevalInProof_80 h h.2
    have hqV : q ∈ V := by
      have hd : (h : FractionRing A) - q ∈ V := (V.valuation_le_one_iff _).mp hqv.le
      have := V.sub_mem h.2 hd
      rwa [sub_sub_cancel] at this
    have hq' : q ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} :=
      (IntermediateField.adjoin_simple_le_iff.mpr hyz) hq
    obtain ⟨P, Q, hQ, hPQ⟩ := infinitePlaceInProof_41 q hq' hqV
    refine ⟨P, Q, hQ, ?_⟩
    have hdiff : red (h - ⟨q, hqV⟩) = 0 := by
      rw [hG1Impl]
      exact hqv
    have e := red.map_sub h ⟨q, hqV⟩
    rw [hdiff] at e
    have hRedIdentity_5 : red h = red ⟨q, hqV⟩ := sub_eq_zero.mp e.symm
    rw [← hPQ, ← hRedIdentity_5, hr]
    rfl
  obtain ⟨colIdentityMemValuationSubring, IsNoetherianRingIsAlgebraicCondition, hQ1Impl, h1⟩ := hFEqMvPolynomial (2 * g) h2g
  obtain ⟨BinaryPolynomialImpl, valuationSubringInProof_4, hQ2Impl, h2⟩ := hFEqMvPolynomial (2 * g + 1) hIccIdentity_2
  have hResidueIdentity_6 : (D.map (residue O)).IsAdmissibleImpl :=
    ((cells.rootIff.genusInProof O g D hD).2.2.2.2.2.1 _ (residue O)).1
  have hmonImpl := (cells.rootIff.genusInProof _ g _ hResidueIdentity_6).2.1
  have hm1 := LeadingCoeffEqOrderMulTheory.coeffConditionIffOrder.mp (hmonImpl (2 * g) le_rfl)
  have hm2Impl := LeadingCoeffEqOrderMulTheory.coeffConditionIffOrder.mp (hmonImpl (2 * g + 1) (by omega))
  have hOrderDistinct := ((cells.rootIff.extensionsInProof (ResidueField O) g (D.map (residue O)).ring).2
    (D.map (residue O)) hResidueIdentity_6 rfl).2.1
  exact OrderTopAddEqRightOrderTopSingleTheory.polynomialAeval_7 hg _ hOrderDistinct (red z₀) hzmemImpl hVAddEqCard _ _ hm1.1 hm2Impl.1 hm1.2.1 hm2Impl.2.1
    ⟨colIdentityMemValuationSubring, IsNoetherianRingIsAlgebraicCondition, hQ1Impl, h1⟩ ⟨BinaryPolynomialImpl, valuationSubringInProof_4, hQ2Impl, h2⟩

theorem coeffMemO_5 (cells : TopIntSmulSubData) (maximalInProof : ValuationSubringPolynomialCondition_3) (algebraicIndependentIdentity : valuationInProof) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.IsAdmissibleImpl)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoeffCondition_2 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      MvPolynomialAevalCondition_4 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O :=
  CoeffSingleSameCMulEqSmulTheory.coeffMemO_2 O D Y F cells algebraicIndependentIdentity hg hD hY hF
    (coeffMemO_9 O D Y F cells maximalInProof algebraicIndependentIdentity hg hs hD hY hF)

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.HxvalCoeffSingleSameTheory

import P.PointedCurveHeights.CellHeightBounds.MaximalCells
import P.PointedCurveHeights.CellHeightBounds.PowIdentity

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.CoeffSingleSameCMulEqSmulTheory
open NormalForms

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : MvPolynomialPolynomialConstBallData O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

theorem coeffMemO_2 (cells : TopIntSmulSubData) (algebraicIndependentIdentity : valuationInProof) (hg : 0 < g) (hD : D.IsAdmissibleImpl)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ CoeffCondition_2 j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      MvPolynomialAevalCondition_4 j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1)
    (h0 : ∀ n, (Y (2 * g)).coeff n ∈ O) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O := by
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
  have honeImpl : ∀ t ≤ 2 * g + 1, V.valuation (ι (submoduleZMod_130 (2 * g + t))) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hj : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hG (submoduleZMod_130 (2 * g))).1.mpr ?_)) (hgeImpl _ hj)
      intro n; rw [hMulEqTrace _ hj]; exact h0 n
    | succ t ih =>
      intro ht
      have h := hvalImpl (2 * g + t) ⟨by omega, by omega⟩
      rw [ih (by omega), one_pow] at h
      have hpos : 2 * g + t ≠ 0 := by omega
      show V.valuation (ι (submoduleZMod_130 (2 * g + t + 1))) = 1
      refine le_antisymm ?_ ?_
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
  intro j hj n
  obtain ⟨hjaImpl, hjb⟩ := hj
  have e : j = 2 * g + (j - 2 * g) := by omega
  have hvImpl := honeImpl (j - 2 * g) (by omega)
  rw [← e] at hvImpl
  have hinImpl : ι (submoduleZMod_130 j) ∈ V := (V.valuation_le_one_iff _).mp hvImpl.le
  have := (hG (submoduleZMod_130 j)).1.mp hinImpl n
  rwa [hMulEqTrace j ⟨hjaImpl, hjb⟩] at this

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds.CoeffSingleSameCMulEqSmulTheory

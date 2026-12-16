import P.PointedCurveHeights.CurvesDiscsAndForms.SubalgebraConditionCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.IsAdmissibleEqRange
import P.PointedCurveHeights.CurvesDiscsAndForms.Smooth2
import P.PointedCurveHeights.CurvesDiscsAndForms.OrderIdentity

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
open CoversAndRothBounds GenusImpl GenusImpl.NormalForms

private theorem algebraMapEqPowerSeries {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def toFunAlgebraMap_2 (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [algebraMapEqHahnSeries, algebraMapEqPowerSeries]
    by_cases h : n = 0 <;> simp [h]


private theorem yEqRange (genusInProof : IsAdmissibleCoeffCondition) {R : Type} [CommRing R] {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g}
    (hC : C.IsAdmissibleImpl) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    ∃ s : Finset ℕ, (∀ l ∈ s, l ∉ C.cardLeDistBound) ∧ y = ∑ l ∈ s, y.coeff (-(l : ℤ)) • C.f l := by
  have hfin := ((genusInProof R g C hC).1 y).1 hy
  refine ⟨(Finset.range ((-y.order).toNat + 1)).filter (· ∉ C.cardLeDistBound), fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
  refine hfin.trans (finsum_eq_sum_of_support_subset _ ?_)
  intro l hl
  rw [Function.mem_support] at hl
  rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
  refine ⟨?_, fun hg => hl (by rw [hC.zero l hg, smul_zero])⟩
  by_contra h
  apply hl
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]

private theorem orderIdentity_32 {F L : Type} [Field F] [Field L] [Algebra F L] (f : F⸨X⸩) :
    (toFunAlgebraMap_2 F L f).order = f.order ∧ (toFunAlgebraMap_2 F L f).leadingCoeff = algebraMap F L f.leadingCoeff := by
  have hc : ∀ n, (toFunAlgebraMap_2 F L f).coeff n = algebraMap F L (f.coeff n) := fun n => rfl
  by_cases hf : f = 0
  · subst hf
    simp
  have hNeInProof : (toFunAlgebraMap_2 F L f).coeff f.order ≠ 0 := by
    rw [hc]
    exact (map_ne_zero _).2 (fun h => hf (HahnSeries.coeff_order_eq_zero.1 h))
  have hordImpl : (toFunAlgebraMap_2 F L f).order = f.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hNeInProof) ?_
    by_contra h
    have hm : toFunAlgebraMap_2 F L f ≠ 0 := fun h0 => hNeInProof (by rw [h0, HahnSeries.coeff_zero])
    exact hm (HahnSeries.coeff_order_eq_zero.1
      (by rw [hc, HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge h), map_zero]))
  refine ⟨hordImpl, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hordImpl, hc]

private theorem coeffIdentity_335 {R : Type} [CommRing R] {g : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {G : Finset ℕ}
    (hG : C.cardLeDistBound = G) (s : Finset {l : ℕ // l ∉ G}) (c : {l : ℕ // l ∉ G} → R) {i : {l : ℕ // l ∉ G}}
    (hi : i ∈ s) : (∑ l ∈ s, c l • C.f l.1).coeff (-(i.1 : ℤ)) = c i := by
  have hg : ∀ l : {l : ℕ // l ∉ G}, l.1 ∉ C.cardLeDistBound := fun l h => l.2 (hG ▸ h)
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single i]
  · rw [HahnSeries.coeff_smul, hC.mvPolynomialEqCoeff i.1 (hg i) i.1 (hg i)]
    simp
  · intro l _ hl
    rw [HahnSeries.coeff_smul, hC.mvPolynomialEqCoeff l.1 (hg l) i.1 (hg i),
      ite_eq_right_iff.2 (fun h => absurd (Subtype.ext h.symm) hl)]
    simp
  · intro h
    exact absurd hi h

theorem cellsSums : SubalgebraConditionCondition_14 := by
  intro cells sumsImpl ext F L _ _ _ _ _ g A A' j w v ι μ O B hg hj hA hvImpl hB
  obtain ⟨E, hVolumeBound, hAlgebraMapMembership, padicValNatInProof_3⟩ := CoeLeOneToNNRealLeOneIffTheory.isAdmissibleEqRange_2 cells hg hA hB
  obtain ⟨⟨hμ, hahnSeries_10, hdisc⟩, hO, hBi, hspanImpl, hsmImpl⟩ := hB
  have hvw : ∀ x : F, v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1 := fun x => ((sumsImpl.2.2.1 F L).2.2 w v hvImpl x).1
  obtain ⟨C, hcoverAdm, hCe, hCA⟩ := (cells.rootIff.extensionsInProof F g A).1 hA.2.1 hA.2.2
  obtain ⟨-, hlift⟩ := (ext F L A).2 A' j hj
  have hφc : ∀ c : F, ((toFunAlgebraMap_2 F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) (algebraMap F A c) =
      algebraMap L L⸨X⸩ (algebraMap F L c) := by
    intro c
    change toFunAlgebraMap_2 F L (ι (algebraMap F A c)) = _
    rw [AlgHom.commutes, AlgHom.commutes, algebraMapEqPowerSeries, algebraMapEqPowerSeries]
    rfl
  obtain ⟨ι', hι'⟩ := hlift L⸨X⸩ ((toFunAlgebraMap_2 F L : F⸨X⸩ →+* L⸨X⸩).comp (ι : A →+* F⸨X⸩)) hφc
  have hHahnSeries_16 : ∀ f, ι' (j f) = toFunAlgebraMap_2 F L (ι f) := hι'
  replace hι' : ∀ f, ι' (j f) = (ι f).map (algebraMap F L) := hι'
  have hHcoverAdmIdentity := FinsumInductionZeroZpowTheory.orderIdentity_14 hcoverAdm hCe hCA cells.rootIff.genusInProof hj hahnSeries_10 hι'
  have hInjectiveEqBy_48 : Function.Injective ι' := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (hHcoverAdmIdentity f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ ((map_ne_zero _).2 hμ))
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have hInjectiveEqIsFractionRing : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (hahnSeries_10 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have hHahnSeries_21 : ∀ (c : L) (x : A'), ι' (c • x) = c • ι' x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMapIdentity_7]
  have hIsUnitEqMapNeZeroIff : ∀ (c : F) (x : A), ι (c • x) = c • ι x := fun c x => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMapIdentity_7]
  have hms : ∀ (c : F) (y : F⸨X⸩), toFunAlgebraMap_2 F L (c • y) = algebraMap F L c • toFunAlgebraMap_2 F L y := by
    intro c y
    ext n
    change algebraMap F L ((c • y).coeff n) = _
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul]
    rfl
  have rEPred_3 : ∀ l, E.f l ∈ ι.range := fun l => hAlgebraMapMembership ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  choose b hb using fun l => (AlgHom.mem_range ι).1 (rEPred_3 l)
  have hStepEqLeISup : ∀ l, b l ∈ B := fun l => (hBi _).2 (fun n => by rw [hb l]; exact padicValNatInProof_3 l n)
  have hCellsIdentity_2 := ((cells.rootIff.genusInProof F g E hVolumeBound).2.2.2.2.2.1 L (algebraMap F L)).1
  have hAlgebraMapIdentity_173 : ∀ l, (E.map (algebraMap F L)).f l = ι' (j (b l)) := fun l => by rw [hι', hb l]; rfl
  have hrange : ∀ y : A', ι' y ∈ (E.map (algebraMap F L)).ring := by
    intro y
    have hy : y ∈ Submodule.span L (Set.range j) := hj.2 ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : ι a ∈ E.ring := hAlgebraMapMembership ▸ AlgHom.mem_range_self ι a
      obtain ⟨s, -, hs⟩ := yEqRange cells.rootIff.genusInProof hVolumeBound ha
      rw [hHahnSeries_16, hs, map_sum]
      refine Subalgebra.sum_mem _ fun l _ => ?_
      rw [hms]
      exact aMembership_4 _ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    | zero => rw [map_zero]; exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx => rw [hHahnSeries_21]; exact aMembership_4 _ c hx
  have hCoeffIdentity_27 : ∀ x ∈ B, ∀ n, v ((ι' (j x)).coeff n) ≤ 1 := fun x hx n => by
    rw [hι']
    exact (hvw _).2 ((hBi x).1 hx n)
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  let O' : Subring L :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        rw [Set.mem_ofPred_eq, map_mul]; exact hm1 _ _ ha (AbsoluteValue.nonneg _ b) hb
      one_mem' := by simp
      add_mem' := fun {a b} ha hb => (NumberField.FinitePlace.add_le v a b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have hsmImpl_2 : ∀ (c : O') (x : A'), c • x = (c : L) • x := fun c x => rfl
  let BSImpl : Submodule O' A' := Submodule.span O' (j '' B)
  have honeImpl : (1 : A') ∈ BSImpl := Submodule.subset_span ⟨1, B.one_mem, map_one j⟩
  have hmul : ∀ x y : A', x ∈ BSImpl → y ∈ BSImpl → x * y ∈ BSImpl := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * c, B.mul_mem ha hc, map_mul j a c⟩
  let B' : Subalgebra O' A' := BSImpl.toSubalgebra honeImpl hmul
  have hiff : ∀ f : A', f ∈ BSImpl ↔ ∀ n, v ((ι' f).coeff n) ≤ 1 := by
    intro f
    constructor
    · intro hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact hCoeffIdentity_27 a ha
      | zero => intro n; simp
      | add x y _ _ hx hy =>
        intro n
        rw [map_add, HahnSeries.coeff_add]
        exact (NumberField.FinitePlace.add_le v _ _).trans (max_le (hx n) (hy n))
      | smul c x _ hx =>
        intro n
        rw [hsmImpl_2, hHahnSeries_21, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
        exact hm1 _ _ c.2 (AbsoluteValue.nonneg _ _) (hx n)
    · intro hf
      obtain ⟨s, -, hs⟩ := yEqRange cells.rootIff.genusInProof hCellsIdentity_2 (hrange f)
      have hmem : ∑ l ∈ s, (⟨(ι' f).coeff (-(l : ℤ)), hf _⟩ : O') • j (b l) ∈ BSImpl :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b l, hStepEqLeISup l, rfl⟩)
      convert hmem using 1
      apply hInjectiveEqBy_48
      refine hs.trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hsmImpl_2, hHahnSeries_21, ← hAlgebraMapIdentity_173]
  refine ⟨ι', O', B', ⟨⟨(map_ne_zero _).2 hμ, hHcoverAdmIdentity, ?_⟩, fun a => Iff.rfl, hiff, ?_, ?_⟩, rfl⟩
  · intro k hk
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hdisc k hk
    refine ⟨toFunAlgebraMap_2 F L f, ?_, (orderIdentity_32 f).1.trans hfo, ?_, fun n => (hvw _).2 (hfw n)⟩
    · clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Submodule.subset_span ⟨j a, hHahnSeries_16 a⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [hms]; exact Submodule.smul_mem _ _ hx
    · rw [(orderIdentity_32 f).2, hfl, map_one]
  · rw [eq_top_iff, ← hj.2, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span F (B : Set A) := hspanImpl ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (show j x ∈ BSImpl from Submodule.subset_span ⟨x, hx, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx =>
      have he : j (c • x) = algebraMap F L c • j x := by
        apply hInjectiveEqBy_48
        rw [hHahnSeries_16, hIsUnitEqMapNeZeroIff, hms, hHahnSeries_21, hHahnSeries_16]
      rw [he]
      exact Submodule.smul_mem _ _ hx
  ·
    let ρ : O →+* O' :=
      { toFun := fun x => ⟨algebraMap F L x, (hvw x).2 ((hO x).1 x.2)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
    let _ : Algebra O O' := ρ.toAlgebra
    let _ : Algebra O B' := ((algebraMap O' B').comp ρ).toAlgebra
    have : IsScalarTower O O' B' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hjc : ∀ c : F, j (algebraMap F A c) = algebraMap L A' (algebraMap F L c) := by
      intro c
      apply hInjectiveEqBy_48
      rw [hHahnSeries_16, ι'.commutes]
      exact hφc c
    let bv : {l : ℕ // l ∉ E.cardLeDistBound} → B := fun l => ⟨b l.1, hStepEqLeISup l.1⟩
    have hHahnSeries_17 : ∀ (s : Finset {l : ℕ // l ∉ E.cardLeDistBound}) (c : {l : ℕ // l ∉ E.cardLeDistBound} → O),
        ι ((∑ l ∈ s, c l • bv l : B) : A) = ∑ l ∈ s, (c l : F) • E.f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← hIsUnitEqMapNeZeroIff]
      rfl
    have hbiImpl : LinearIndependent O bv := by
      rw [linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B => (ι (x : A)).coeff (-(i.1 : ℤ))) hc
      simp only [hHahnSeries_17] at h
      rw [coeffIdentity_335 hVolumeBound rfl s _ hi] at h
      exact Subtype.ext (by simpa using h)
    have hbs : ⊤ ≤ Submodule.span O (Set.range bv) := by
      rintro x -
      have hx : ι x.1 ∈ E.ring := hAlgebraMapMembership ▸ AlgHom.mem_range_self ι x.1
      obtain ⟨s, hsg, hs⟩ := yEqRange cells.rootIff.genusInProof hVolumeBound hx
      have hmem : ∑ l ∈ s.attach, (⟨(ι x.1).coeff (-(l.1 : ℤ)), (hO _).2 ((hBi x.1).1 x.2 _)⟩ : O) •
          bv ⟨l.1, hsg l.1 l.2⟩ ∈ Submodule.span O (Set.range bv) :=
        Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      convert hmem using 1
      apply Subtype.ext
      apply hInjectiveEqIsFractionRing
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      conv_lhs => rw [hs]
      rw [← Finset.sum_attach s]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hb l.1, ← hIsUnitEqMapNeZeroIff]
      rfl
    let φ : B →ₐ[O] B' :=
      { toFun := fun x => ⟨j x, Submodule.subset_span ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one j)
        map_mul' := fun x y => Subtype.ext (map_mul j _ _)
        map_zero' := Subtype.ext (map_zero j)
        map_add' := fun x y => Subtype.ext (map_add j _ _)
        commutes' := fun r => by
          apply Subtype.ext
          change j (algebraMap O A r) = algebraMap L A' (algebraMap F L r)
          rw [IsScalarTower.algebraMap_apply O F A]
          exact hjc r }
    have hHahnSeries_19 : ∀ (s : Finset {l : ℕ // l ∉ E.cardLeDistBound}) (c : {l : ℕ // l ∉ E.cardLeDistBound} → O'),
        ι' ((∑ l ∈ s, c l • φ (bv l) : B') : A') = ∑ l ∈ s, (c l : L) • (E.map (algebraMap F L)).f l.1 := by
      intro s c
      rw [AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hAlgebraMapIdentity_173, ← hHahnSeries_21]
      rfl
    have hli : LinearIndependent O' (φ ∘ Basis.mk hbiImpl hbs) := by
      rw [Basis.coe_mk, linearIndependent_iff']
      intro s c hc i hi
      have h := congrArg (fun x : B' => (ι' (x : A')).coeff (-(i.1 : ℤ))) hc
      simp only [Function.comp_apply, hHahnSeries_19] at h
      erw [coeffIdentity_335 hCellsIdentity_2 rfl s (fun l => (c l : L)) hi] at h
      exact Subtype.ext (by simpa using h)
    have hspImpl : Submodule.span O' (Set.range (φ ∘ Basis.mk hbiImpl hbs)) = ⊤ := by
      rw [Basis.coe_mk, eq_top_iff]
      rintro y -
      have hy : (y : A') ∈ BSImpl := y.2
      have hle : BSImpl ≤ (Submodule.span O' (Set.range (φ ∘ bv))).map (B'.val.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hasCompactSupportInProof_6 : ∀ z ∈ Submodule.span O (Set.range bv), φ z ∈ Submodule.span O (Set.range (φ ∘ bv)) := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨i, rfl⟩ := hz
            exact Submodule.subset_span ⟨i, rfl⟩
          | zero => rw [map_zero]; exact Submodule.zero_mem _
          | add z z' _ _ hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
          | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
        exact ⟨φ ⟨x, hx⟩, Submodule.span_subset_span O O' _ (hasCompactSupportInProof_6 _ (hbs Submodule.mem_top)), rfl⟩
      obtain ⟨z, hz, hzy⟩ := hle hy
      rw [show y = z from Subtype.ext hzy.symm]
      exact hz
    exact BasisApplyEquivTheory.smoothInProof_6 (Basis.mk hbiImpl hbs) φ hli hspImpl

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData

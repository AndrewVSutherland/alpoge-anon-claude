import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

open Module IntermediateField
open scoped LaurentSeries

theorem orderIdentity_30 {k : Type} [Field k] {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩}
    (h : GenusImpl.CoeffCondition_4 μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem smulDefMapMulEq_3 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, GenusImpl.algebraMapIdentity_7]

theorem leAntisymmAdjoinSimpleLeIffEq_2 {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))

theorem orderIdentity_29 {k : Type} [Field k] {x : k⸨X⸩} (hx : x ≠ 0) :
    x⁻¹.order = -x.order ∧ x.coeff x.order * x⁻¹.coeff x⁻¹.order = 1 := by
  have h0 : x⁻¹ ≠ 0 := inv_ne_zero hx
  have e := HahnSeries.order_mul hx h0
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at e
  refine ⟨by omega, ?_⟩
  have := HahnSeries.coeff_mul_order_add_order x x⁻¹
  rw [mul_inv_cancel₀ hx, ← e, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  simpa using this.symm

theorem finiteDimensionalEqOrder_2 {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ι : V →+ k⸨X⸩)
    (hι : Function.Injective ι) (hs : ∀ (a : k) v, ι (a • v) = a • ι v) (W : Submodule k V)
    (h : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.Finite) :
    FiniteDimensional k W ∧ finrank k W = {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard := by
  generalize hn : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard = n
  induction n generalizing W with
  | zero =>
    obtain rfl : W = ⊥ := (Submodule.eq_bot_iff _).2 fun v hvImpl => by_contra fun h0 =>
      ((Set.ncard_eq_zero h).1 hn).subset ⟨v, hvImpl, h0, rfl⟩
    exact ⟨inferInstance, finrank_bot k V⟩
  | succ n ih =>
    obtain ⟨_, ⟨w, hw, hw0, rfl⟩, hminImpl⟩ :=
      Set.exists_min_image _ id h (Set.nonempty_of_ncard_ne_zero (by omega))
    have ne : ∀ v ≠ 0, ι v ≠ 0 := fun v hvImpl h0 => hvImpl (hι (h0.trans ι.map_zero.symm))
    let l : V →ₗ[k] k :=
      { toFun := fun v => (ι v).coeff (ι w).order, map_add' := by simp, map_smul' := by simp [hs] }
    have hl : l w ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (ne w hw0)
    have hS : {n : ℤ | ∃ v ∈ W ⊓ LinearMap.ker l, v ≠ 0 ∧ (ι v).order = n} =
        {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n} \ {(ι w).order} := by
      ext m
      constructor
      · rintro ⟨v, ⟨hvImpl, hv'⟩, h0, rfl⟩
        exact ⟨⟨v, hvImpl, h0, rfl⟩, fun e => ne v h0 (HahnSeries.coeff_order_eq_zero.1 (e ▸ hv'))⟩
      · rintro ⟨⟨v, hvImpl, h0, rfl⟩, e⟩
        exact ⟨v, ⟨hvImpl, HahnSeries.coeff_eq_zero_of_lt_order
          (lt_of_le_of_ne (hminImpl _ ⟨v, hvImpl, h0, rfl⟩) (Ne.symm e))⟩, h0, rfl⟩
    obtain ⟨_, hf⟩ := ih (W ⊓ LinearMap.ker l) (hS ▸ h.sdiff) (by
      rw [hS, Set.ncard_sdiff_singleton_of_mem (by exact ⟨w, hw, hw0, rfl⟩), hn]; rfl)
    have hW : W = W ⊓ LinearMap.ker l ⊔ k ∙ w := by
      refine le_antisymm (fun v hvImpl => Submodule.mem_sup.2 ⟨v - (l v / l w) • w,
        Submodule.mem_inf.2 ⟨W.sub_mem hvImpl (W.smul_mem _ hw), ?_⟩, _,
        Submodule.smul_mem _ (l v / l w) (Submodule.mem_span_singleton_self w), by simp⟩)
        (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hw))
      simp [hl]
    have key := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker l) (k ∙ w)
    rw [((Submodule.disjoint_span_singleton' hw0).2 fun e => hl (Submodule.mem_inf.1 e).2).eq_bot,
      finrank_bot, finrank_span_singleton hw0, hf, ← hW] at key
    exact ⟨hW ▸ inferInstance, key⟩

def submoduleInProof_638 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (d : ℕ) :
    Submodule k K where
  carrier := {f | MilnorWood.Field.ValuationSubringAlgebraMapCondition j f ∧ ∀ n < -(d : ℤ), (j f).coeff n = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf => ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz),
    fun n hn => by rw [smulDefMapMulEq_3, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem finiteDimensionalEqSubmodule_2 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (c : GenusImpl.NormalForms.TopIntSmulSubData) (j : K →ₐ[k] k⸨X⸩)
    (hP : ∀ y, y ∈ regularOff j ↔ ∃ f, MilnorWood.Field.ValuationSubringAlgebraMapCondition j f ∧ j f = y)
    (hg : DiscFormComparison.OrderEncardCondition g (regularOff j)) {d : ℕ} (hd : 2 * g ≤ d) :
    FiniteDimensional k (submoduleInProof_638 j d) ∧ finrank k (submoduleInProof_638 j d) + g = d + 1 ∧
      ∃ f ∈ submoduleInProof_638 j d, GenusImpl.CoeffCondition_2 d (j f) := by
  obtain ⟨C, hC, -, hr⟩ := (c.rootIff.extensionsInProof k g _).1 hg.1 hg.2
  have hm : ∀ i ≥ 2 * g, C.f i ∈ regularOff j ∧ GenusImpl.CoeffCondition_2 i (C.f i) :=
    fun i hi => ⟨hr ▸ Algebra.subset_adjoin ⟨i, rfl⟩, (c.rootIff.genusInProof k g C hC).2.1 i hi⟩
  set G := {n : ℕ | ∀ f ∈ regularOff j, f.order ≠ -n}
  have hG : G ⊆ Set.Iic d := fun i hi => Set.mem_Iic.2 <| not_lt.1 fun hl => by
    obtain ⟨h1, h2, h3⟩ := hm i (hd.trans hl.le)
    have h0 : (C.f i).coeff (-i) ≠ 0 := h2 ▸ one_ne_zero
    exact hi _ h1 (le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)).2 h3))
  have ho : {n : ℤ | ∃ v ∈ submoduleInProof_638 j d, v ≠ 0 ∧ (j v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, hvImpl, h0, rfl⟩
      have h1 := hg.1 _ ((hP _).2 ⟨v, hvImpl.1, rfl⟩)
      have h2 := (HahnSeries.le_order_iff_forall ((map_ne_zero j).2 h0)).2 hvImpl.2
      exact ⟨(-(j v).order).toNat, ⟨Set.mem_Iic.2 (by omega),
        fun H => H _ ((hP _).2 ⟨v, hvImpl.1, rfl⟩) (by omega)⟩, by simp only; omega⟩
    · rintro ⟨i, ⟨hi, H⟩, rfl⟩
      obtain ⟨y, hy, h0, hn⟩ : ∃ y ∈ regularOff j, y ≠ 0 ∧ y.order = -i := by
        rcases i.eq_zero_or_pos with rfl | hi
        · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
        by_contra! H'
        refine H fun y hy e => H' y hy ?_ e
        rintro rfl
        simp only [HahnSeries.order_zero] at e
        omega
      obtain ⟨f, hf, rfl⟩ := (hP y).1 hy
      have := Set.mem_Iic.1 hi
      exact ⟨f, ⟨hf, fun n h => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩,
        (map_ne_zero j).1 h0, hn⟩
  obtain ⟨h1, h2⟩ := finiteDimensionalEqOrder_2 (j : K →+ k⸨X⸩) j.injective (smulDefMapMulEq_3 j)
    (submoduleInProof_638 j d) (ho ▸ ((Set.finite_Iic d).subset Set.sdiff_subset).image _)
  refine ⟨h1, ?_, ?_⟩
  · have h3 : G.ncard = g := by rw [Set.ncard_def, hg.2]; rfl
    rw [h2.trans (congrArg _ ho),
      Set.ncard_image_of_injective _ fun a b h => by simpa using h, ← h3,
      Set.ncard_sdiff_add_ncard_of_subset hG (Set.finite_Iic d), Set.ncard_Iic_nat]
  · obtain ⟨f, hf, e⟩ := (hP _).1 (hm d hd).1
    exact ⟨f, ⟨hf, e ▸ (hm d hd).2.2⟩, e ▸ (hm d hd).2⟩

theorem redAlgebraMap_2 : DerivativeConditionCondition := by
  intro coeffEqSign sd F K _ _ _ _ g w O j hO hg ht V φ hk
  obtain ⟨κ, L, _, _, _, ρ, hV, hon, hc, hGLeSize, hnc, hdegImpl⟩ := hk
  let red : ∀ ψ : V, ρ ψ ∉ (algebraMap κ L).range → finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K →
      MilnorWood.Field.NumberFieldFinrankCondition F K g := fun ψ h1 h2 =>
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := ψ,
      mem := fun a => ⟨hO a, hV a⟩, gEqInl := hon, constants := hc, genusImpl := ⟨hg, hGLeSize⟩,
      regular := ⟨h1, h2⟩ }
  have castRingHomNeMvPolynomial := coeffEqSign.regular F K g (red φ hnc hdegImpl)
  have hz : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := castRingHomNeMvPolynomial.2.1
  have hvalImpl : ∀ f : K, ∃ a : F, V.valuation f = V.valuation (algebraMap F K a) := castRingHomNeMvPolynomial.2.2.1
  have hVdisj : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := fun a => (hV a).trans (hO a).symm
  have : Finite κ := castRingHomNeMvPolynomial.1
  have hConstantCoeffEqZero : ρ φ ≠ 0 := fun h => hnc ⟨0, by rw [h, map_zero]⟩
  have incInProof : V.valuation φ.1 = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).2 φ.2) (not_lt.1 fun h => hConstantCoeffEqZero ((hz φ).2 h))
  have hContinuousAtDistinct_2 : φ.1 ≠ 0 := fun h => by simp [h] at incInProof
  have hinv : φ.1⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, incInProof, inv_one])
  let φ' : V := ⟨φ.1⁻¹, hinv⟩
  have hLamBound_4 : ρ φ' = (ρ φ)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ hContinuousAtDistinct_2))
  have hAlgebraMapIdentity_26 : ρ φ' ∉ (algebraMap κ L).range := fun ⟨c, e⟩ =>
    hnc ⟨c⁻¹, by rw [map_inv₀, e, hLamBound_4, inv_inv]⟩
  have coeffInProof_54 : finrank κ⟮ρ φ'⟯ L = finrank F⟮φ'.1⟯ K := by
    rw [hLamBound_4]
    show finrank κ⟮(ρ φ)⁻¹⟯ L = finrank F⟮φ.1⁻¹⟯ K
    rw [leAntisymmAdjoinSimpleLeIffEq_2, leAntisymmAdjoinSimpleLeIffEq_2]
    exact hdegImpl
  obtain ⟨ψ, h1, h2, hfin⟩ : ∃ (ψ : V) (h1 : ρ ψ ∉ (algebraMap κ L).range)
      (h2 : finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K), (red ψ h1 h2).OrderCoeffCondition j := by
    by_cases hA : 0 ≤ (j φ.1).order ∧ (j φ.1).coeff 0 ∈ O
    · exact ⟨φ, hnc, hdegImpl, ht, hA.1, hA.2⟩
    refine ⟨φ', hAlgebraMapIdentity_26, coeffInProof_54, ht, ?_⟩
    have hx : j φ.1 ≠ 0 := (map_ne_zero j).2 hContinuousAtDistinct_2
    obtain ⟨e1, e2⟩ := orderIdentity_29 hx
    have hj' : j φ'.1 = (j φ.1)⁻¹ := map_inv₀ j _
    show 0 ≤ (j φ'.1).order ∧ (j φ'.1).coeff 0 ∈ O
    rw [hj']
    by_cases hneg : (j φ.1).order < 0
    · have hp : 0 < (j φ.1)⁻¹.order := by omega
      exact ⟨hp.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order hp]; exact O.zero_mem⟩
    · have h0 : 0 ≤ (j φ.1).order := not_lt.1 hneg
      have hc0 : (j φ.1).coeff 0 ∉ O := fun h => hA ⟨h0, h⟩
      have hNeInProof : (j φ.1).coeff 0 ≠ 0 := fun h => hc0 (h ▸ O.zero_mem)
      have ho : (j φ.1).order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hNeInProof) h0
      rw [ho, neg_zero] at e1
      rw [ho, e1] at e2
      refine ⟨e1.ge, ?_⟩
      rw [eq_inv_of_mul_eq_one_right e2]
      exact (O.mem_or_inv_mem _).resolve_left hc0
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', hEImpl⟩ : ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : O.toSubring →+* κ)
      (j' : L →ₐ[κ] κ⸨X⸩), GenusImpl.CoeffCondition_4 μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
      ∀ f : V, MilnorWood.Field.ValuationSubringAlgebraMapCondition j f.1 → MilnorWood.Field.ValuationSubringAlgebraMapCondition j' (ρ f) ∧
        ∃ y : (O.toSubring)⸨X⸩, y.map O.toSubring.subtype = Φ (j f.1) ∧ y.map τ = j' (ρ f) :=
    coeffEqSign.expansion F K g (red ψ h1 h2) j hfin
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have hkerImpl : ∀ b : O.toSubring, τ b ≠ 0 → (b : F)⁻¹ ∈ O := fun b hb => by
    have hu : IsUnit b := by
      by_contra h
      exact hb (((IsLocalRing.ker_eq_maximalIdeal τ hτ).symm ▸
        (IsLocalRing.mem_maximalIdeal b).2 h : b ∈ RingHom.ker τ))
    obtain ⟨v, hvImpl⟩ := hu.exists_right_inv
    have e : (b : F) * v = 1 := by exact_mod_cast congrArg Subtype.val hvImpl
    rw [← eq_inv_of_mul_eq_one_right e]
    exact v.2
  have hcoImpl : ∀ (f : K) (a : F) n, (Φ (j (a • f))).coeff n = a * (Φ (j f)).coeff n := fun f a n => by
    rw [smulDefMapMulEq_3, GenusImpl.mapMulAlgEquivEq, GenusImpl.algebraMapIdentity_7,
      GenusImpl.algebraMapEqHahnSeries, HahnSeries.coeff_single_zero_mul]
  have hcoefImpl : ∀ (f : V) (y : (O.toSubring)⸨X⸩), y.map O.toSubring.subtype = Φ (j f.1) →
      ∀ n, (y.coeff n : F) = (Φ (j f.1)).coeff n := fun f y hy n => by
    rw [← hy, HahnSeries.map_coeff]
    rfl
  refine ⟨μ, Φ, hΦ, fun f hf => ⟨fun hfVImpl n => ?_, fun hc1 => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨-, y, hy, -⟩ := hEImpl ⟨f, hfVImpl⟩ hf
    rw [← hcoefImpl _ y hy n]
    exact (hO _).1 (y.coeff n).2
  · by_contra hfVImpl
    have rEqZero : f ≠ 0 := fun h => hfVImpl (h ▸ V.zero_mem)
    obtain ⟨a, ha⟩ := hvalImpl f
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_eq_zero] at ha
      exact rEqZero ha
    have haO : a ∉ O := fun h => hfVImpl ((V.valuation_le_one_iff f).1
      (ha.trans_le ((V.valuation_le_one_iff _).2 ((hVdisj a).2 h))))
    have hb : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left haO
    have hh1Impl : V.valuation (a⁻¹ • f) = 1 := by
      rw [Algebra.smul_def, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      exact (map_ne_zero _).2 ((map_ne_zero _).2 ha0)
    have hDistLeMul : a⁻¹ • f ∈ V := (V.valuation_le_one_iff _).1 hh1Impl.le
    have hHzIdentity_4 : MilnorWood.Field.ValuationSubringAlgebraMapCondition j (a⁻¹ • f) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf P hP hz')
    obtain ⟨-, y, hy, hy'⟩ := hEImpl ⟨_, hDistLeMul⟩ hHzIdentity_4
    have valuationInProof_89 : τ ⟨a⁻¹, hb⟩ = 0 := by
      by_contra H
      exact haO (by simpa using hkerImpl _ H)
    have hzeroImpl : j' (ρ ⟨_, hDistLeMul⟩) = 0 := by
      rw [← hy']
      ext n
      have e2 : y.coeff n = ⟨a⁻¹, hb⟩ * ⟨_, (hO _).2 (hc1 n)⟩ := Subtype.ext (by
        rw [hcoefImpl _ y hy n]
        exact hcoImpl f a⁻¹ n)
      rw [HahnSeries.map_coeff, e2, map_mul, valuationInProof_89, zero_mul]
      rfl
    exact ((hz ⟨_, hDistLeMul⟩).1 ((map_eq_zero j').1 hzeroImpl)).ne hh1Impl
  · have c := coeffEqSign.cells
    have hPK := (coeffEqSign.haveIPrime F K g j hg ht).1
    have hPL := (coeffEqSign.haveIPrime κ L g j' hGLeSize hj').1
    obtain ⟨hfK, eK, -⟩ := finiteDimensionalEqSubmodule_2 c j hPK (coeffEqSign.cardLeDistBound F K g j hg ht).1 hn
    obtain ⟨_, eL, z, hIntermediateFieldMembership, hm⟩ :=
      finiteDimensionalEqSubmodule_2 c j' hPL (coeffEqSign.cardLeDistBound κ L g j' hGLeSize hj').1 hn
    obtain ⟨W, hW, hdim⟩ : ∃ W : Submodule κ L,
        (W : Set L) = ρ '' {f : V | f.1 ∈ submoduleInProof_638 j n} ∧
          finrank κ W = finrank F (submoduleInProof_638 j n) :=
      coeffEqSign.dimensionInProof_150 F K g (red ψ h1 h2) _ hfK
    have low : ∀ {f : V} {y : (O.toSubring)⸨X⸩}, f.1 ∈ submoduleInProof_638 j n →
        y.map O.toSubring.subtype = Φ (j f.1) → ∀ m < -(n : ℤ), y.coeff m = 0 :=
      fun hf hy m hm => Subtype.ext ((hcoefImpl _ _ hy m).trans ((hΦ _ _ hf.2).1 m hm))
    have key : W = submoduleInProof_638 j' n := by
      refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) (by omega)
      obtain ⟨f, hf, rfl⟩ := hW.le hx
      obtain ⟨h, y, hy, hy'⟩ := hEImpl f hf.1
      exact ⟨h, fun m hm => by rw [← hy', HahnSeries.map_coeff, low hf hy m hm, map_zero]⟩
    obtain ⟨f, hf, rfl⟩ := hW.le (key.ge hIntermediateFieldMembership)
    obtain ⟨-, y, hy, hy'⟩ := hEImpl f hf.1
    have hτ1 : τ (y.coeff (-(n : ℤ))) = 1 := by rw [← HahnSeries.map_coeff, hy', hm.1]
    have hb := hkerImpl _ (by rw [hτ1]; exact one_ne_zero)
    have hb0Impl : (y.coeff (-(n : ℤ)) : F) ≠ 0 := fun h => by
      have e : y.coeff (-(n : ℤ)) = 0 := Subtype.ext h
      rw [e, map_zero] at hτ1
      exact zero_ne_one hτ1
    set b : F := (y.coeff (-(n : ℤ)) : F)⁻¹
    have hfVImpl : b • f.1 ∈ V := by
      rw [Algebra.smul_def]
      exact mul_mem ((hVdisj b).2 hb) f.2
    have hoff : MilnorWood.Field.ValuationSubringAlgebraMapCondition j (b • f.1) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf.1 P hP hz')
    let f₂ : V := ⟨b • f.1, hfVImpl⟩
    have hc2Impl : ∀ m, (Φ (j f₂.1)).coeff m = b * (y.coeff m : F) := fun m => by
      show (Φ (j (b • f.1))).coeff m = _
      rw [hcoImpl, hcoefImpl _ y hy m]
    have hRangeOrderOf : ∀ m < -(n : ℤ), (Φ (j f₂.1)).coeff m = 0 := fun m hm => by
      rw [hc2Impl, low hf hy m hm]
      simp
    have hIntermediateFieldEqTop_8 : (Φ (j f₂.1)).coeff (-(n : ℤ)) = 1 := by
      rw [hc2Impl]
      exact inv_mul_cancel₀ hb0Impl
    have hne2 : (Φ (j f₂.1)).coeff (-(n : ℤ)) ≠ 0 := hIntermediateFieldEqTop_8 ▸ one_ne_zero
    have hord2 : (Φ (j f₂.1)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero hne2)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne2)).2 hRangeOrderOf)
    refine ⟨f₂, hoff, hord2, by rw [HahnSeries.leadingCoeff_eq, hord2, hIntermediateFieldEqTop_8], fun hn0Impl => ?_⟩
    obtain ⟨hoff', y₂, hy₂, hIsRatEqHy⟩ := hEImpl f₂ hoff
    have hCoeffIdentity_88 : ∀ m, (y₂.coeff m : F) = (Φ (j f₂.1)).coeff m := hcoefImpl _ _ hy₂
    have hc3 : ∀ m, (j' (ρ f₂)).coeff m = τ (y₂.coeff m) := fun m => by
      rw [← hIsRatEqHy, HahnSeries.map_coeff]
    have hCoeffIdentity_30 : ∀ m < -(n : ℤ), (j' (ρ f₂)).coeff m = 0 := fun m hm => by
      rw [hc3, show y₂.coeff m = 0 from Subtype.ext ((hCoeffIdentity_88 m).trans (hRangeOrderOf m hm)), map_zero]
    have hCoeffIdentity_100 : (j' (ρ f₂)).coeff (-(n : ℤ)) = 1 := by
      rw [hc3, show y₂.coeff (-(n : ℤ)) = 1 from Subtype.ext ((hCoeffIdentity_88 _).trans hIntermediateFieldEqTop_8), map_one]
    have hCoeffNeOneNeZero : (j' (ρ f₂)).coeff (-(n : ℤ)) ≠ 0 := hCoeffIdentity_100 ▸ one_ne_zero
    have hOrderEqLeAntisymm : (j' (ρ f₂)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero hCoeffNeOneNeZero)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hCoeffNeOneNeZero)).2 hCoeffIdentity_30)
    have hValuationIdentityIdentity_15 : (j f₂.1).order = -(n : ℤ) := (orderIdentity_30 hΦ _).symm.trans hord2
    obtain ⟨htrImpl, algebraMapInProof_150, -⟩ := sd κ L g j' hGLeSize hj' (ρ f₂) n hoff' hOrderEqLeAntisymm hn0Impl
    obtain ⟨-, hFinrankLeFactorial, -⟩ := sd F K g j hg ht f₂.1 n hoff hValuationIdentityIdentity_15 hn0Impl
    exact ⟨⟨κ, L, inferInstance, inferInstance, inferInstance, ρ, hV, hon, hc, hGLeSize,
      fun ⟨c', e⟩ => htrImpl (e ▸ isAlgebraic_algebraMap c'), algebraMapInProof_150.trans hFinrankLeFactorial.symm⟩, hoff,
      by rw [hValuationIdentityIdentity_15]; omega⟩

end Arithmetic.SmoothCurve

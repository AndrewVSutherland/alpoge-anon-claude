import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace HeightBelowInProof

theorem laurentSeriesEqOne {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, algebraMapEqHahnSeries]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def derivationInProof_4 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (D0Impl : Derivation F L M) : Derivation ℤ L M where
  toFun := D0Impl
  map_add' := D0Impl.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (D0Impl x)
    exact (map_zsmul D0Impl n x).trans h1.symm
  map_one_eq_zero' := D0Impl.map_one_eq_zero
  leibniz' := D0Impl.leibniz

theorem derivationIdentity_49 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (D0Impl : Derivation F L M) (f : L) :
    derivationInProof_4 D0Impl f = D0Impl f := rfl

theorem aIdentity_84 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) :
    Arithmetic.MilnorWood.extend A F = A := by
  have : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y; ext n; simp
  simp only [Arithmetic.MilnorWood.extend, this, Set.image_id]
  exact Algebra.adjoin_eq _

theorem valuationLtOne_30 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hO : ∀ c, algebraMap F F⸨X⸩ c ∈ O ↔ w c ≤ 1) (a : F) (ha : w a < 1) :
    O.valuation (algebraMap F F⸨X⸩ a) < 1 := by
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO a).2 ha.le)) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have hinv : algebraMap F F⸨X⸩ a⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ (w.pos ha0)] at h2
  linarith

end HeightBelowInProof

theorem detIdentityPts : EvalConditionSubalgebraCondition_3 := by
  intro detIdentityPts_2 detIdentity_2 pts gen red powEqZero_6 inrGt_2 matrixLoc sum F _ _ e R G N a b p hN hR evalEvalInProof_15 hb hab hp differentiableOnEqExp
  set G' := G.map (Int.castRingHom F) with hG'
  obtain ⟨K, _, _, x, y, hhyp⟩ := detIdentity_2 F G'
  have hgood : IsSmoothIsSaturatedCondition (e + 1) G' := evalEvalInProof_15 F (by exact_mod_cast hN)
  have hgen : AlgebraMapRangeCondition F K (e + 1) := gen F K (e + 1) G' x y hgood hhyp
  have hb2 : b ^ 2 = G'.eval a := by
    rw [hab, Polynomial.aeval_def, hG', Polynomial.eval_map, algebraMap_int_eq]
  obtain ⟨j, hj⟩ := pts F K G' x y hgood.1 hgood.2.1 (by rw [hgood.2.2.1]; omega) hhyp a b hb hb2
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, hred⟩ := detIdentityPts_2.placeDistinct F K (e + 1) j (Nat.succ_pos e) hgen ht
  refine ⟨regularOff j, hpc,
    fun w hNBound_6 hws => hred w hws (red F K (e + 1) G N x y w evalEvalInProof_15 hNBound_6 hhyp), fun h hle => ?_⟩
  rw [HeightBelowInProof.aIdentity_84] at hle
  have hinImpl : ∀ f : K, j f ∈ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (detIdentityPts_2.cardLeDistBound F K (e + 1) j hgen ht).2.2 f
    have h1 : j c ∈ regularOff j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j f = j (c * f) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have hclImpl : Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [hinImpl x, hinImpl y]
  obtain ⟨D0Impl, hD0⟩ := powEqZero_6 F
  have hDx : HeightBelowInProof.derivationInProof_4 D0Impl (j x) = 1 := by
    rw [HeightBelowInProof.derivationIdentity_49, hD0, hj.1, HeightBelowInProof.laurentSeriesEqOne]
  have hY : j y ≠ 0 := by
    intro h0
    have := hj.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have hOneIdentity_12 : j y ^ 2 = G.eval₂ (Int.castRingHom F⸨X⸩) (j x) := by
    rw [← map_pow, hhyp.2.1, ← Polynomial.aeval_algHom_apply, hG', Polynomial.aeval_def,
      Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have hNatDegreeLeAdd_2 : ∀ q : F[X], q.natDegree + 1 ≤ e + 1 →
      IsPluriform 1 (regularOff j) (j (aeval x q / y)) ∧
        (j (aeval x q / y)).coeff 0 = q.eval a / b :=
    fun q hq => inrGt_2 F K (e + 1) G' q x y a b j hgood hhyp hgen hj hq
  let η : InfinitePlace F → F⸨X⸩ := fun v => j (aeval x (p v) / y)
  let finitePlace_22 : FinitePlace F → F[X] := fun v => if v a < 1 then C (R : F) else C (R : F) * X ^ e
  let θ : FinitePlace F → F⸨X⸩ := fun v => j (aeval x (finitePlace_22 v) / y)
  have hDLtQ : ∀ v, (finitePlace_22 v).natDegree + 1 ≤ e + 1 := by
    intro v
    simp only [finitePlace_22]
    split_ifs
    · simp
    · have := Polynomial.natDegree_C_mul_X_pow_le (R : F) e
      omega
  have hValuePos_26 : ∀ v, (θ v).coeff 0 = R * (if v a < 1 then 1 else a ^ e) / b := by
    intro v
    rw [(hNatDegreeLeAdd_2 _ (hDLtQ v)).2]
    simp only [finitePlace_22]
    split_ifs <;> simp
  have hη : ∀ v, IsPluriform 1 (regularOff j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass 1 (regularOff j) (η v) σ := by
    intro v
    obtain ⟨hdegImpl, hNeInProof, hm⟩ := hp v
    have hq : (p v).natDegree + 1 ≤ e + 1 := by omega
    obtain ⟨h1, h2⟩ := hNatDegreeLeAdd_2 _ hq
    refine ⟨h1, by rw [h2]; exact div_ne_zero hNeInProof hb, fun σ hσ => ?_⟩
    apply matrixLoc F K (e + 1) G' (p v) x y a b j hgood hhyp hgen hj hq σ
    rw [hG', Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ)]
    exact hm σ hσ
  have hθ : ∀ v : FinitePlace F, IsPluriform 1 (regularOff j) (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
      IsIntegralForm 1 (regularOff j) (θ v) v.1 := by
    intro v
    refine ⟨(hNatDegreeLeAdd_2 _ (hDLtQ v)).1, ?_, fun O hO => ?_⟩
    · rw [hValuePos_26]
      have hR' : (R : F) ≠ 0 := by exact_mod_cast hR
      split_ifs with hvImpl
      · simpa using div_ne_zero hR' hb
      · have ha : a ≠ 0 := by
          rintro rfl
          exact hvImpl (by simp)
        exact div_ne_zero (mul_ne_zero hR' (pow_ne_zero _ ha)) hb
    · obtain ⟨hl1Impl, hl2Impl⟩ := differentiableOnEqExp F⸨X⸩ (HeightBelowInProof.derivationInProof_4 D0Impl) O (j x) (j y) hY hOneIdentity_12
      simp only [pow_one]
      by_cases hvImpl : v a < 1
      · obtain ⟨u, hu, hvalImpl⟩ := hl2Impl (HeightBelowInProof.valuationLtOne_30 v.1 O hO a hvImpl)
        refine ⟨u, hclImpl hu, ?_⟩
        rw [hDx, mul_one, HeightBelowInProof.derivationIdentity_49, hD0] at hvalImpl
        convert hvalImpl using 2
        simp [θ, finitePlace_22, hvImpl]
      · obtain ⟨u, hu, hvalImpl⟩ := hl1Impl
        refine ⟨u, hclImpl hu, ?_⟩
        rw [hDx, mul_one, HeightBelowInProof.derivationIdentity_49, hD0] at hvalImpl
        convert hvalImpl using 2
        simp [θ, finitePlace_22, hvImpl]
  obtain ⟨hfin, hsum⟩ := sum F a b e R (fun v => (θ v).coeff 0) hb hR hValuePos_26
  have key := hle η θ hη hθ hfin
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq : (p v).natDegree + 1 ≤ e + 1 := by have := (hp v).1; omega
    rw [(hNatDegreeLeAdd_2 _ hq).2, map_div₀, Real.log_div (InfinitePlace.pos_iff.2 (hp v).2.1).ne'
      (InfinitePlace.pos_iff.2 hb).ne']
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v b) - e * log⁺ (v a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e2]
  rw [e1] at key
  linarith

end Arithmetic.MilnorWood.SharpnessExamples

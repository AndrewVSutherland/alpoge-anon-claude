module
public import P.DiophantineApplications.SuperellipticHeights.LiftConditionCondition
public import P.DiophantineApplications.SuperellipticHeights.ValueAlgebraMapCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset
  NumberFieldFactorialCondition

theorem hGHmono : LiftCondition_186 := by
  intro hB hV _ G G' liftInProof_39 hunitInProof_4 hMod hbasisInProof F K _ _ _ _ 𝓑 P y g H hS
  classical
  obtain ⟨filterInProof_55, hG'⟩ := liftInProof_39
  obtain ⟨hlt, -, -, hmono, hHmonoArithmetic, h10Impl, -⟩ := hB G filterInProof_55
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hH : 0 ≤ H := by
    have h0 : 0 ≤ height P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => valueNonneg_2 _
    exact h0.trans hS.height_le
  have hci : Fintype.card 𝓑.CardCarrier ≤ g := hS.card_le
  set X := G^[9] g with hAlgebraMapEqEval
  have hGX : ∀ i ≤ 9, G^[i] g ≤ X := fun i hi => hmono i 9 g g hi le_rfl
  have hPowEqRpowPosOfPos_2 : 10 ^ 9 ≤ X := (h10Impl g).trans (hGX 3 (by norm_num))
  have hSubNeSubNeZero_6 : X ^ 10 ≤ G' g :=
    ((hHmonoArithmetic 9 g X 10 le_rfl (le_trans (by norm_num) hPowEqRpowPosOfPos_2)).2.2.1).trans
      ((hmono 10 99 g g (by norm_num) le_rfl).trans (hG' g))
  have hHeightLe_18 : G g ≤ X := hGX 1 (by norm_num)
  have hLen_3 : G (G g) ≤ X := hGX 2 (by norm_num)
  have hPowIdentity_706 : G^[3] g ≤ X := hGX 3 (by norm_num)
  have hG3 : 1 ≤ G^[3] g := le_trans (by norm_num) (h10Impl g)
  have hDerivativeIdentity_2 : g < G g := hlt g
  have hX1 : 1 ≤ X := le_trans (by norm_num) hPowEqRpowPosOfPos_2
  have ecInProof_2 : X ≤ X ^ 10 := Nat.le_self_pow (by norm_num) X
  have hHeightLe : X ≤ G' g := ecInProof_2.trans hSubNeSubNeZero_6
  have hAddEqBy_145 : X * (1 + X) ≤ G' g := by
    refine le_trans ?_ hSubNeSubNeZero_6
    calc X * (1 + X) ≤ X * (X * X) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X ^ 3 := by ring
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hOneBound_40 : (1 : ℝ) ≤ G' g := by exact_mod_cast hX1.trans hHeightLe
  have hPowBound_114 : H ≤ G' g * (1 + H) := by nlinarith
  have hAddEqBy_139 : (X : ℝ) * (1 + H) ≤ G' g * (1 + H) := by
    have : (X : ℝ) ≤ G' g := by exact_mod_cast hHeightLe
    nlinarith
  have hM' := hMod F K 𝓑 P y g H hS
  have e1 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.s a = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * 𝓑.elimInProof_71 i := fun a => (hM' a a).1
  have e2 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 2 * 𝓑.s a =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * 𝓑.elimInProof_50 i :=
    fun a => (hM' a a).2.1
  have e3Impl : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.detInProof a b = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * corollariesCurves_4 𝓑.elimInProof_71 i :=
    fun a b => (hM' a b).2.2.1
  have e4 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 6 * 𝓑.detInProof a b =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * corollariesCurves_4 𝓑.elimInProof_50 i :=
    fun a b => (hM' a b).2.2.2
  choose cF hcF using e1
  choose spanBoundSubmodule hCIdentity_3 using e2
  choose cW hcWImpl using e3Impl
  choose heightLe_3 heightLe_4 using e4
  have ht0Impl : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨hElim_11, hPolynomialMvPolynomial_3⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K, f = fun i => i.elim 𝓑.t 𝓑.ω := ⟨_, rfl⟩
  obtain ⟨hHeightLe_29, hHeightLe_30⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K,
    f = fun i => i.elim 𝓑.t⁻¹ fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l := ⟨_, rfl⟩
  obtain ⟨finiteSet_2, hInlConditionDistinct⟩ : ∃ finiteSet_2 : Finset K, finiteSet_2 = univ.image hElim_11 ∪ univ.image hHeightLe_29 := ⟨_, rfl⟩
  obtain ⟨Ξ, powerSeriesCoeff_13⟩ : ∃ Ξ : Finset K, Ξ = (finiteSet_2 ∪ finiteSet_2.image (· + 1)).filter fun u => 𝓑.D u ≠ 0 := ⟨_, rfl⟩
  have hD1 : ∀ u, 𝓑.D (u + 1) = 𝓑.D u := fun u => by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  have hAddIdentity_330 : ∀ u ∈ finiteSet_2, 𝓑.D u ≠ 0 → u ∈ Ξ ∧ u + 1 ∈ Ξ := fun u hu hD => by
    subst powerSeriesCoeff_13
    exact ⟨mem_filter.2 ⟨mem_union_left _ hu, hD⟩,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem (· + 1) hu), by rw [hD1]; exact hD⟩⟩
  have hQuotIdentity : ∀ i, 𝓑.D (hElim_11 i) ≠ 0 → hElim_11 i ∈ Ξ ∧ hElim_11 i + 1 ∈ Ξ := fun i =>
    hAddIdentity_330 _ (by rw [hInlConditionDistinct]; exact mem_union_left _ (mem_image_of_mem hElim_11 (mem_univ i)))
  have hmemI : ∀ i, 𝓑.D (hHeightLe_29 i) ≠ 0 → hHeightLe_29 i ∈ Ξ ∧ hHeightLe_29 i + 1 ∈ Ξ := fun i =>
    hAddIdentity_330 _ (by rw [hInlConditionDistinct]; exact mem_union_right _ (mem_image_of_mem hHeightLe_29 (mem_univ i)))
  have hCardEqBy_88 : Ξ.card ≤ 4 * (𝓑.m + 2) := by
    have h0 : finiteSet_2.card ≤ 2 * (𝓑.m + 2) := by
      rw [hInlConditionDistinct]
      refine (card_union_le _ _).trans ?_
      refine (add_le_add card_image_le card_image_le).trans ?_
      simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    rw [powerSeriesCoeff_13]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := finiteSet_2) (f := (· + 1))
    omega
  have hg1 : 1 ≤ g := by omega
  have hFInProof : g ≤ G g := hDerivativeIdentity_2.le
  have hHG : H ≤ G g * (1 + H) := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by omega)
    nlinarith
  have hR0Impl := (hunitInProof_4 F K P 𝓑.t y 𝓑.D g H hS.model 𝓑.hOneIdentity hS.degree hS.height_le).2
  have hR1 := (hunitInProof_4 F K P 𝓑.t y 𝓑.D (G g) (G g * (1 + H)) hS.model 𝓑.hOneIdentity
    ⟨hS.degree.1.trans hFInProof, fun i => (hS.degree.2 i).trans hFInProof⟩ (hS.height_le.trans hHG)).2
  have rtImpl : InlCondition F 𝓑.t y g H 𝓑.t := existsInlCondition hg1 hH
  have rω : ∀ l, InlCondition F 𝓑.t y g H (𝓑.ω l) := fun l => (hS.basis l).1
  have r1 : InlCondition F 𝓑.t y (G g) (G g * (1 + H)) 1 := by
    have := (hS.basis 0).1
    rw [𝓑.hOneIdentity_2] at this
    exact inlCondition this hFInProof hHG
  have hInlConditionIdentity_7 : InlCondition F 𝓑.t y g H 𝓑.t⁻¹ := by simpa using inlCondition_11 (y := y) ht0Impl (n := 1) hg1 hH
  have injectiveAlgebraMap_26 : ∀ i, InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (hElim_11 i) := by
    subst hPolynomialMvPolynomial_3
    rintro (_ | l)
    · exact inlCondition rtImpl hFInProof hHG
    · exact inlCondition (rω l) hFInProof hHG
  have hRI : ∀ i, InlCondition F 𝓑.t y (G g) (G g * (1 + H)) (hHeightLe_29 i) := by
    subst hHeightLe_30
    rintro (_ | l)
    · exact inlCondition hInlConditionIdentity_7 hFInProof hHG
    · exact (hR0Impl _ _ (rω l) (inlCondition_11 ht0Impl (hS.cardBound_5 l) hH)).1 _ (.inr (.inl (div_eq_mul_inv _ _)))
  have hFderivIdentity_11 : (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ G' g * (1 + H) := by
    have a1 : (G (G g) : ℝ) ≤ X := by exact_mod_cast hLen_3
    have a2 : (G g : ℝ) ≤ X := by exact_mod_cast hHeightLe_18
    have a3 : ((X * (1 + X) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hAddEqBy_145
    push_cast at a3
    have hClosedBallMembership : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    calc (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ X * (1 + X * (1 + H)) := by gcongr
      _ ≤ X * (1 + X) * (1 + H) := by nlinarith [mul_nonneg hClosedBallMembership hH]
      _ ≤ G' g * (1 + H) := by gcongr
  have hInlConditionDistinct_2 : ∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ InlCondition F 𝓑.t y (G' g) (G' g * (1 + H)) u := by
    intro u hu
    rw [powerSeriesCoeff_13, mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hbase : ∀ v ∈ finiteSet_2, InlCondition F 𝓑.t y (G g) (G g * (1 + H)) v := by
      intro v hvImpl
      rw [hInlConditionDistinct, mem_union, mem_image, mem_image] at hvImpl
      rcases hvImpl with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      exacts [injectiveAlgebraMap_26 i, hRI i]
    rcases mem_union.1 hu.1 with hvImpl | hvImpl
    · exact inlCondition (hbase u hvImpl) (hHeightLe_18.trans hHeightLe)
        (by have : (G g : ℝ) ≤ G' g := by exact_mod_cast hHeightLe_18.trans hHeightLe
            nlinarith)
    · obtain ⟨v, hv', rfl⟩ := mem_image.1 hvImpl
      exact inlCondition ((hR1 v 1 (hbase v hv') r1).1 (v + 1) (.inl rfl)) (hLen_3.trans hHeightLe) hFderivIdentity_11
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F[X], Q =
      (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.CardCarrier × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cF x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.CardCarrier × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => spanBoundSubmodule x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.CardCarrier × 𝓑.CardCarrier × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          cW x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      (univ.image fun x : 𝓑.CardCarrier × 𝓑.CardCarrier × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          heightLe_3 x.1 x.2.1 x.2.2.1 x.2.2.2) := ⟨_, rfl⟩
  have hLogLePow_11 : ∀ l l' a, 𝓑.table l l' a ∈ Q := fun l l' a => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨(l, l', a), rfl⟩)))
  have hQF : ∀ a l i, cF a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨(a, l, i), rfl⟩)))
  have hMvPolynomialIdentity_15 : ∀ a l i, spanBoundSubmodule a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨(a, l, i), rfl⟩))
  have hQW : ∀ a b l i, cW a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inr ⟨(a, b, l, i), rfl⟩)
  have hHeightLe_16 : ∀ a b l i, heightLe_3 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨(a, b, l, i), rfl⟩
  have hQp : ∀ p ∈ Q, p.natDegree ≤ X + 2 * g ∧ ∀ j, ht (p.coeff j) ≤ G' g * (1 + H) := by
    intro p hp
    rw [hQ] at hp
    simp only [mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · refine ⟨?_, fun j => (hS.table _ _ _ j).trans hPowBound_114⟩
      by_cases h0 : 𝓑.table x.1 x.2.1 x.2.2 = 0
      · rw [h0, natDegree_zero]; omega
      · have := 𝓑.hTableLeAdd _ _ _ h0
        have := hS.cardBound_5 x.1
        have := hS.cardBound_5 x.2.1
        omega
    · exact ⟨((hcF _).1 _ _).1.trans (by omega), fun j => (((hcF _).1 _ _).2 j).trans hAddEqBy_139⟩
    · exact ⟨((hCIdentity_3 _).1 _ _).1.trans (by omega), fun j => (((hCIdentity_3 _).1 _ _).2 j).trans hAddEqBy_139⟩
    · exact ⟨((hcWImpl _ _).1 _ _).1.trans (by omega), fun j => (((hcWImpl _ _).1 _ _).2 j).trans hAddEqBy_139⟩
    · exact ⟨((heightLe_4 _ _).1 _ _).1.trans (by omega), fun j => (((heightLe_4 _ _).1 _ _).2 j).trans hAddEqBy_139⟩
  have realInProof_58 : 𝓑.m + 1 + 1 ≤ X := by omega
  have hIndexEqMulLeMulLeft : 𝓑.m + 1 ≤ X := by omega
  have hcXImpl : Fintype.card 𝓑.CardCarrier ≤ X := by omega
  have hMultisetEqNatDegree_2 : Q.card ≤ 5 * X ^ 6 := by
    have hPowEqPowMul : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have hPowEqPowLePowRight_99 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have c1 : (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      calc (𝓑.m + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := hPowEqPowMul
    have c2 : ∀ f : 𝓑.CardCarrier → Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.CardCarrier × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) =>
          f x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.CardCarrier * ((𝓑.m + 1) * (𝓑.m + 1 + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := hPowEqPowMul
    have c3Impl : ∀ f : 𝓑.CardCarrier → 𝓑.CardCarrier → Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.CardCarrier × 𝓑.CardCarrier × Fin (𝓑.m + 1) ×
          (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
            f x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.CardCarrier * (Fintype.card 𝓑.CardCarrier * ((𝓑.m + 1) *
            ((𝓑.m + 1 + 1) * ((𝓑.m + 1 + 1) * (𝓑.m + 1 + 1))))) ≤
            X * (X * (X * (X * (X * X)))) := by gcongr
        _ = X ^ 6 := by ring
    rw [hQ]
    have hU : ∀ s t : Finset F[X], (s ∪ t).card ≤ s.card + t.card := fun s t => card_union_le s t
    refine (hU _ _).trans ?_
    refine (Nat.add_le_add_right (hU _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _)
      _).trans ?_
    have := c2 cF
    have := c2 spanBoundSubmodule
    have := c3Impl cW
    have := c3Impl heightLe_3
    omega
  obtain ⟨S, hSdef⟩ : ∃ S : Finset F, S =
      Q.biUnion fun p => ((range (X + 2 * g + 1)).image p.coeff).filter (· ≠ 0) := ⟨_, rfl⟩
  have hRootsIdentity : S.card ≤ Q.card * (X + 2 * g + 1) := by
    rw [hSdef]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (X + 2 * g + 1) fun p _ => ?_).trans (by simp)
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSp : ∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' g * (1 + H) := by
    intro c hc
    rw [hSdef, mem_biUnion] at hc
    obtain ⟨p, hp, hc⟩ := hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hc0⟩ := hc
    exact ⟨hc0, (hQp p hp).2 j⟩
  have hSEqRange : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 0 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∀ p ∈ Q, ∀ j,
      w (p.coeff j) ≤ ν := by
    intro w ν hν hLogHeightEqSumNonneg p hp j
    by_cases h0 : p.coeff j = 0
    · rw [h0, map_zero]; exact hν
    by_cases hj : j ≤ X + 2 * g
    · refine hLogHeightEqSumNonneg _ ?_
      rw [hSdef, mem_biUnion]
      exact ⟨p, hp, mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h0⟩⟩
    · exact absurd (coeff_eq_zero_of_natDegree_lt (by have := (hQp p hp).1; omega)) h0
  have hcard : Ξ.card + S.card ≤ G' g := by
    refine le_trans ?_ hSubNeSubNeZero_6
    have h7 : X ≤ X ^ 7 := Nat.le_self_pow (by norm_num) X
    have h3 : 24 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hPowEqRpowPosOfPos_2 3)
    have pointsInProof_16 : 24 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ h3
    have hS' : S.card ≤ 5 * X ^ 6 * (4 * X) :=
      hRootsIdentity.trans (Nat.mul_le_mul hMultisetEqNatDegree_2 (by omega))
    have e1 : 5 * X ^ 6 * (4 * X) = 20 * X ^ 7 := by ring
    have e2 : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e1] at hS'
    rw [e2]
    omega
  refine ⟨Ξ, S, hcard, hInlConditionDistinct_2, hSp, ?_⟩
  intro O H' hP hAnalyticOrderAtEqAnalyticOrderAtEq w
  obtain ⟨hMem_2, -, hPv⟩ := hP
  have hO : ValueAlgebraMapCondition O := (hV F K).1 O
  have hOMembership_3 : 𝓑.t ∈ O.1 := (hPv _ (.inl rfl)).1
  have hAddIdentity_23 : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (hPv _ (.inr (.inr (.inl ⟨l, rfl⟩)))).1
  have aevalDerivative_7 : ∀ l, 𝓑.dual l ∈ O.1 := fun l => (hPv _ (.inr (.inr (.inr ⟨l, rfl⟩)))).1
  have hSMemO : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem hOMembership_3 _) (aevalDerivative_7 _)
  have hWO : ∀ a b, 𝓑.detInProof a b ∈ O.1 := fun a b =>
    sub_mem (mul_mem (hSMemO a) (hMem_2 _ (hSMemO b))) (mul_mem (hSMemO b) (hMem_2 _ (hSMemO a)))
  have hSubmoduleIdentity_46 := hbasisInProof F K 𝓑 P y g H hS O w
  have hN : (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g ≤ G' g := by
    refine le_trans ?_ hSubNeSubNeZero_6
    have h5 : 2 ≤ X ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left hPowEqRpowPosOfPos_2 5)
    calc (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g
        ≤ X * (X * ((2 * X) * X * 1)) * X := by gcongr; omega
      _ = 2 * X ^ 5 := by ring
      _ ≤ X ^ 5 * X ^ 5 := Nat.mul_le_mul_right _ h5
      _ = X ^ 10 := by ring
  have hexpImpl : 1 + G^[3] g + G^[3] g ≤ G' g := by
    have h9Impl : 3 * X ≤ X ^ 9 * X :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hPowEqRpowPosOfPos_2 9))
    have e : X ^ 10 = X ^ 9 * X := by ring
    omega
  have hsplit : ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ gen : Option (Fin (𝓑.m + 1)) → K,
      (∀ i, 𝓑.D (gen i) ≠ 0 → gen i ∈ Ξ ∧ gen i + 1 ∈ Ξ) ∧ ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, IsNonarchimedeanCondition w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g)
        (valueImpl O (𝓑.s a)) (ν ^ (1 + G^[3] g + G^[3] g) * w (valueImpl O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (valueImpl O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (valueImpl O (𝓑.s a)) ≤ w (valueImpl O (𝓑.D u)) ∧
          w (valueImpl O (𝓑.detInProof a b)) ≤ w (valueImpl O (𝓑.D u)) ^ 3) := by
    intro ν hν hLogHeightEqSumNonneg
    have realInProof_32 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
    have hQMemSubfield := hSEqRange w ν realInProof_32 hLogHeightEqSumNonneg
    have hHeightLe_10 := hSubmoduleIdentity_46 ν hν (fun l l' a j => hQMemSubfield _ (hLogLePow_11 l l' a) j) hOMembership_3 hAddIdentity_23
    have onePoint_35 : (1 : ℝ) ≤ ν ^ G^[3] g := one_le_pow₀ hν
    by_cases ht1Impl : w (valueImpl O 𝓑.t) ≤ 1
    · have hDF : ∀ i, 𝓑.D (hElim_11 i) = 𝓑.elimInProof_71 i := by
        subst hPolynomialMvPolynomial_3
        rintro (_ | l)
        · exact 𝓑.hOneIdentity
        · rfl
      have hgen : ∀ i, hElim_11 i ∈ O.1 ∧ 𝓑.D (hElim_11 i) ∈ O.1 ∧
          IsNonarchimedeanCondition w (G^[3] g) (valueImpl O (hElim_11 i)) (ν ^ G^[3] g) := by
        subst hPolynomialMvPolynomial_3
        rintro (_ | l)
        · refine ⟨hOMembership_3, ?_, zeroLeOne_2 w ht1Impl hG3 onePoint_35⟩
          change 𝓑.D 𝓑.t ∈ O.1
          rw [𝓑.hOneIdentity]
          exact one_mem _
        · exact ⟨hAddIdentity_23 l, hMem_2 _ (hAddIdentity_23 l), hHeightLe_10.1 ht1Impl l⟩
      obtain ⟨i, hDi, h1, h2⟩ := genIdentity_11 𝓑 hO w hν (n := X) hOMembership_3 ht1Impl (one_mem _)
        (by rw [valueEqOne hO]; exact one_ne_zero) 𝓑.ω (fun l => ⟨hAddIdentity_23 l, hHeightLe_10.1 ht1Impl l⟩) hElim_11
        𝓑.elimInProof_71 hgen
        (fun i => ⟨hDF i ▸ (hgen i).2.1, by rw [valueEqOne hO, map_one, one_mul, hDF]⟩)
        ⟨none, by rw [hDF]; change valueImpl O 1 ≠ 0; rw [valueEqOne hO]; exact one_ne_zero⟩
        (fun i hD => hAnalyticOrderAtEqAnalyticOrderAtEq _ (hQuotIdentity i hD).1) hSMemO hWO
        (fun a => ⟨cF a, fun l i => ⟨((hcF a).1 l i).1, hQMemSubfield _ (hQF a l i)⟩,
          by rw [one_mul]; exact (hcF a).2⟩)
        (fun a b => ⟨cW a b, fun l i => ⟨((hcWImpl a b).1 l i).1, hQMemSubfield _ (hQW a b l i)⟩,
          by rw [one_pow, one_mul]; exact (hcWImpl a b).2⟩)
      exact ⟨hElim_11, hQuotIdentity, i, hDi, h1, h2⟩
    · have hCoeffEqAlgebraMap : 1 < w (valueImpl O 𝓑.t) := lt_of_not_ge ht1Impl
      have htv : valueImpl O 𝓑.t ≠ 0 := fun h => by rw [h, map_zero] at hCoeffEqAlgebraMap; linarith
      obtain ⟨hValueIdentity_18, hValueIdentity_17⟩ := valueIdentity_6 hO hOMembership_3 htv
      have hxw : w (valueImpl O 𝓑.t⁻¹) ≤ 1 := by
        rw [hValueIdentity_17, map_inv₀]
        exact inv_le_one_of_one_le₀ hCoeffEqAlgebraMap.le
      have hOMembership_5 : ∀ l, 𝓑.ω l / 𝓑.t ^ 𝓑.d l ∈ O.1 := fun l => by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (hAddIdentity_23 l) (pow_mem hValueIdentity_18 _)
      have hHahnSeriesIdentity_2 : 𝓑.t ^ 2 * 𝓑.D 𝓑.t⁻¹ = algebraMap F K (-1) := by
        rw [Derivation.leibniz_inv, 𝓑.hOneIdentity, smul_eq_mul, mul_one, map_neg, map_one, mul_neg,
          ← mul_pow, mul_inv_cancel₀ ht0Impl, one_pow]
      have hPowEqMapInv : valueImpl O (𝓑.t ^ 2) * valueImpl O (𝓑.D 𝓑.t⁻¹) = -1 := by
        rw [← mulDistinct hO (pow_mem hOMembership_3 2) (hMem_2 _ hValueIdentity_18), hHahnSeriesIdentity_2, valueEqEval hO]
      have hgen : ∀ i, hHeightLe_29 i ∈ O.1 ∧ 𝓑.D (hHeightLe_29 i) ∈ O.1 ∧
          IsNonarchimedeanCondition w (G^[3] g) (valueImpl O (hHeightLe_29 i)) (ν ^ G^[3] g) := by
        subst hHeightLe_30
        rintro (_ | l)
        · exact ⟨hValueIdentity_18, hMem_2 _ hValueIdentity_18, zeroLeOne_2 w hxw hG3 onePoint_35⟩
        · exact ⟨hOMembership_5 l, hMem_2 _ (hOMembership_5 l), hHeightLe_10.2 hCoeffEqAlgebraMap.le l⟩
      have hvImpl : ∀ i, 𝓑.elimInProof_50 i ∈ O.1 ∧
          w (valueImpl O (𝓑.elimInProof_50 i)) = w (valueImpl O (𝓑.t ^ 2)) * w (valueImpl O (𝓑.D (hHeightLe_29 i))) := by
        subst hHeightLe_30
        rintro (_ | l)
        · refine ⟨one_mem _, ?_⟩
          change w (valueImpl O 1) = w (valueImpl O (𝓑.t ^ 2)) * w (valueImpl O (𝓑.D 𝓑.t⁻¹))
          rw [← map_mul, hPowEqMapInv, valueEqOne hO]
          simp
        · refine ⟨mul_mem (pow_mem hOMembership_3 2) (hMem_2 _ (hOMembership_5 l)), ?_⟩
          change w (valueImpl O (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l))) =
            w (valueImpl O (𝓑.t ^ 2)) * w (valueImpl O (𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)))
          rw [mulDistinct hO (pow_mem hOMembership_3 2) (hMem_2 _ (hOMembership_5 l)), map_mul]
      have hpos : ∃ i, valueImpl O (𝓑.D (hHeightLe_29 i)) ≠ 0 := ⟨none, by
        subst hHeightLe_30
        change valueImpl O (𝓑.D 𝓑.t⁻¹) ≠ 0
        intro h
        rw [h, mul_zero] at hPowEqMapInv
        norm_num at hPowEqMapInv⟩
      obtain ⟨i, hDi, h1, h2⟩ := genIdentity_11 𝓑 hO w hν (n := X) hValueIdentity_18 hxw (pow_mem hOMembership_3 2)
        (by rw [valueIdentity_5 hO hOMembership_3]; exact pow_ne_zero _ htv) (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
        (fun l => ⟨hOMembership_5 l, hHeightLe_10.2 hCoeffEqAlgebraMap.le l⟩) hHeightLe_29 𝓑.elimInProof_50 hgen hvImpl hpos
        (fun i hD => hAnalyticOrderAtEqAnalyticOrderAtEq _ (hmemI i hD).1) hSMemO hWO
        (fun a => ⟨spanBoundSubmodule a, fun l i => ⟨((hCIdentity_3 a).1 l i).1, hQMemSubfield _ (hMvPolynomialIdentity_15 a l i)⟩, (hCIdentity_3 a).2⟩)
        (fun a b => ⟨heightLe_3 a b, fun l i => ⟨((heightLe_4 a b).1 l i).1, hQMemSubfield _ (hHeightLe_16 a b l i)⟩,
          by rw [← pow_mul]; exact (heightLe_4 a b).2⟩)
      exact ⟨hHeightLe_29, hmemI, i, hDi, h1, h2⟩
  refine ⟨fun ν hν hLogHeightEqSumNonneg => ?_, fun hw hS1 => ?_⟩
  · obtain ⟨gen, hmem, i, hDi, h1, -⟩ := hsplit ν hν hLogHeightEqSumNonneg
    refine ⟨gen i, (hmem i hDi).1, fun a => mulLeMulCastNonneg w (h1 a) hN ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans hν) _) (w.nonneg _))⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν hexpImpl) (w.nonneg _)
  · obtain ⟨gen, hmem, i, hDi, -, h2⟩ := hsplit 1 le_rfl hS1
    obtain ⟨u, hu, hu1, -, hb⟩ := h2 rfl hw
    refine ⟨u, ?_, hu1, hb⟩
    rcases hu with rfl | rfl
    exacts [(hmem i hDi).1, (hmem i hDi).2]

end Corollaries.Curves

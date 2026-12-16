module
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubringIsAlgebraicCondition
public import P.FaltingsHeightBounds.GoodReduction.HcoverBiUnion
public import P.FaltingsHeightBounds.GoodReduction.HcoverLogBound
public import P.FaltingsHeightBounds.GoodReduction.ToAlgebraAlgebraMap
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubringAlgebraMap

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces.TopFormModelCoeffCondition
open NumberField Neron Dual

namespace FilterCondition

variable {K' : Type} [Field K'] {M : Type} [AddCommGroup M] [Module K' M]

theorem exteriorPowerGt_2 {g : ℕ} (S : Subring K')
    (hM : ∀ (s : S) (x : M), s • x = (s : K') • x) (hE : ∀ (s : S) (e : ⋀[K']^g M), s • e = (s : K') • e)
    (V : Set M) (v : Fin g → M) (hvImpl : ∀ i, v i ∈ Submodule.span S V) :
    exteriorPower.ιMulti K' g v ∈
      Submodule.span S (Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) := by
  classical
  choose n c u hcu using fun i => Submodule.mem_span_set'.mp (hvImpl i)
  have hv' : v = fun i => ∑ t, ((c i t : S) : K') • ((u i t : V) : M) := by
    funext i
    rw [← hcu i]
    simp only [hM]
  rw [hv']
  have hsum := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_sum
    (fun i t => ((c i t : S) : K') • ((u i t : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hsmulImpl := (exteriorPower.ιMulti K' g (M := M)).toMultilinearMap.map_smul_univ
    (fun i => ((c i (r i) : S) : K')) (fun i => ((u i (r i) : V) : M))
  simp only [AlternatingMap.coe_multilinearMap] at hsmulImpl
  rw [hsmulImpl]
  have hmem : (∏ i, ((c i (r i) : S) : K')) ∈ S := prod_mem fun i _ => (c i (r i)).2
  rw [show (∏ i, ((c i (r i) : S) : K')) = ((⟨_, hmem⟩ : S) : K') from rfl, ← hE]
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : S) (Submodule.subset_span (Set.mem_range_self
    (f := fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : M)) fun i => u i (r i)))

end FilterCondition

open FilterCondition in
theorem valuationSubringToSubring (hD : TopFormModelValuationSubring) (hI : NumberFieldValuationSubringCondition_7) (hQ : ValuationSubringIsAlgebraicCondition) :
    TopFormModelSubalgebraCondition := by
  classical
  intro hF L K F _ _ _ _ _ _ a ψ hclImpl g m valuationSubringRatFunc_4 hcov hO hc
  let O : ValuationSubring K := { valuationSubringRatFunc_4.toSubring with mem_or_inv_mem' := hO.1 }
  obtain ⟨L', K', _, _, _, _, _, b, O', c, n, A, f, hK, halg, hcomap, hL', hc0, hmem, heq⟩ :=
    hD hF L K F a ψ hclImpl g m O hcov hc
  set ι := algebraMap K K'
  have hComapAlgebraMap_2 (y : K) : ι y ∈ O' ↔ y ∈ valuationSubringRatFunc_4 := by
    rw [← ValuationSubring.mem_comap, hcomap]
    rfl
  set R := Subring.closure (ι '' O ∪ Set.range (algebraMap L' K')) with hR
  have hToSubringEqBy : R ≤ O'.toSubring := by
    refine Subring.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨y, hy, rfl⟩
      exact (hComapAlgebraMap_2 y).mpr hy
    · rintro _ ⟨l, rfl⟩
      exact hL' l
  set x : Fin g → K := fun j => (m.coord j : K) with hx
  have hxb : BijectiveOfRealCondition L x := ((hF.dualInProof_8 L K g).1 m).1
  have hAbvIdentity_2 : BijectiveOfRealCondition L' (ι ∘ x) := TopFormModelCoeffCondition_2.algebraMapInProof_32 hK hxb
  obtain ⟨hrep, -, -⟩ := (hF.dualInProof_6 L K g x).2.2 hxb
  choose J hJImpl using fun o : Fin g → K => (hrep (natDegreeIdentity L 1 o)).exists
  obtain ⟨hFibreIdentity, -, -⟩ := (hF.dualInProof_6 L' K' g (ι ∘ x)).2.2 hAbvIdentity_2
  set dimInProof_29 := exteriorPower.ιMulti K' g fun j => KaehlerDifferential.D L' K' (ι (x j)) with hSubalgebraIdentity_6
  have hMulti_2 : dimInProof_29 ≠ 0 := by
    have := ((hF.dualInProof_6 L' K' g (ι ∘ x)).2.1).mp hAbvIdentity_2.1
    simpa [natDegreeIdentity, hSubalgebraIdentity_6] using this
  have hJ' (o : Fin g → K) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (ι (o i))) = ι (J o) • dimInProof_29 := by
    have h0 : ∑ j, natDegreeIdentity L (![1, -J o] j) (![o, x] j) = 0 := by
      rw [Fin.sum_univ_two]
      show natDegreeIdentity L 1 o + natDegreeIdentity L (-J o) x = 0
      rw [hJImpl o]
      simp only [natDegreeIdentity, neg_smul, add_neg_cancel]
    have h1 := (hF.dualInProof_13 L K L' K' b ι g 2 ![1, -J o] ![o, x] hK.1).1 h0
    rw [Fin.sum_univ_two] at h1
    change natDegreeIdentity L' (ι 1) (ι ∘ o) + natDegreeIdentity L' (ι (-J o)) (ι ∘ x) = 0 at h1
    simp only [natDegreeIdentity, map_one, one_smul, map_neg, neg_smul, Function.comp_apply, add_neg_eq_zero] at h1
    exact h1
  let S := O'.toSubring
  set V : Set (Ω[K'⁄L']) := (fun y => KaehlerDifferential.D L' K' (ι y)) '' O
  have hRMembership (z : K') (hz : z ∈ R) : KaehlerDifferential.D L' K' z ∈ Submodule.span S V := by
    rw [hR] at hz
    induction hz using Subring.closure_induction with
    | mem z hz =>
      rcases hz with ⟨y, hy, rfl⟩ | ⟨l, rfl⟩
      · exact Submodule.subset_span ⟨y, hy, rfl⟩
      · rw [Derivation.map_algebraMap]
        exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | one => rw [Derivation.map_one_eq_zero]; exact Submodule.zero_mem _
    | add z₁ z₂ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    | neg z _ h => rw [map_neg]; exact Submodule.neg_mem _ h
    | mul z₁ z₂ hz₁ hz₂ h₁ h₂ =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨z₁, hToSubringEqBy (hR ▸ hz₁)⟩ : S) h₂)
        (Submodule.smul_mem _ (⟨z₂, hToSubringEqBy (hR ▸ hz₂)⟩ : S) h₁)
  have hKaehlerDifferentialEqBy (y : K') (hy : y ∈ O') : KaehlerDifferential.D L' K' y ∈ Submodule.span S V := by
    obtain ⟨r, s, hr, hs, hs0, hsi, hysImpl⟩ := hQ K K' O O' halg hcomap y hy
    have hlb := (KaehlerDifferential.D L' K').leibniz y s
    rw [hysImpl] at hlb
    have hy' : KaehlerDifferential.D L' K' y =
        s⁻¹ • (KaehlerDifferential.D L' K' r - y • KaehlerDifferential.D L' K' s) := by
      rw [hlb, add_sub_cancel_left, inv_smul_smul₀ hs0]
    rw [hy']
    exact Submodule.smul_mem _ (⟨s⁻¹, hsi⟩ : S) (Submodule.sub_mem _ (hRMembership r (hI L K L' K' b O hK hc r hr))
      (Submodule.smul_mem _ (⟨y, hy⟩ : S) (hRMembership s (hI L K L' K' b O hK hc s hs))))
  set rangeEqTop : Set (⋀[K']^g Ω[K'⁄L']) :=
    Set.range fun u : Fin g → V => exteriorPower.ιMulti K' g fun i => (u i : Ω[K'⁄L'])
  have hToSubringMembership (j : Fin n) :
      exteriorPower.ιMulti K' g (fun i => KaehlerDifferential.D L' K' (f j i)) ∈ Submodule.span S rangeEqTop :=
    exteriorPowerGt_2 S (fun _ _ => rfl) (fun _ _ => rfl) V _ fun i => hKaehlerDifferentialEqBy _ ((hmem j).2 i)
  let ValuationCondition : K' → Prop := fun z => z = 0 ∨ ∃ o : Fin g → K, (∀ i, o i ∈ valuationSubringRatFunc_4) ∧ J o ≠ 0 ∧ z * (ι (J o))⁻¹ ∈ O'
  have filterInProof_55 (e) (he : e ∈ Submodule.span S rangeEqTop) : ∃ z, e = z • dimInProof_29 ∧ ValuationCondition z := by
    induction he using Submodule.span_induction with
    | mem e he =>
      obtain ⟨u, rfl⟩ := he
      choose o ho onePosFinrank using fun i => (u i).2
      have hu : (fun i => ((u i : V) : Ω[K'⁄L'])) = fun i => KaehlerDifferential.D L' K' (ι (o i)) :=
        funext fun i => (onePosFinrank i).symm
      refine ⟨ι (J o), ?_, ?_⟩
      · show exteriorPower.ιMulti K' g (fun i => ((u i : V) : Ω[K'⁄L'])) = _
        rw [hu, hJ']
      by_cases h0 : J o = 0
      · left
        rw [h0, map_zero]
      · right
        refine ⟨o, ho, h0, ?_⟩
        rw [mul_inv_cancel₀ ((map_ne_zero ι).mpr h0)]
        exact O'.one_mem
    | zero => exact ⟨0, (zero_smul _ _).symm, Or.inl rfl⟩
    | add e₁ e₂ _ _ h₁ h₂ =>
      obtain ⟨z₁, rfl, g₁⟩ := h₁
      obtain ⟨z₂, rfl, g₂⟩ := h₂
      refine ⟨z₁ + z₂, (add_smul _ _ _).symm, ?_⟩
      rcases g₁ with rfl | ⟨o₁, ho₁, hJ₁, hz₁⟩
      · simpa using g₂
      rcases g₂ with rfl | ⟨o₂, ho₂, hEqInProof_41, hz₂⟩
      · rw [add_zero]
        exact Or.inr ⟨o₁, ho₁, hJ₁, hz₁⟩
      right
      have hMapNeZeroDistinct_4 : ι (J o₁) ≠ 0 := (map_ne_zero ι).mpr hJ₁
      have hMapNeZeroDistinct_11 : ι (J o₂) ≠ 0 := (map_ne_zero ι).mpr hEqInProof_41
      rcases O.mem_or_inv_mem (J o₂ / J o₁) with h | h
      · refine ⟨o₁, ho₁, hJ₁, ?_⟩
        have hq : ι (J o₂ / J o₁) ∈ O' := (hComapAlgebraMap_2 _).mpr h
        have he : (z₁ + z₂) * (ι (J o₁))⁻¹ = z₁ * (ι (J o₁))⁻¹ + z₂ * (ι (J o₂))⁻¹ * ι (J o₂ / J o₁) := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem hz₁ (mul_mem hz₂ hq)
      · refine ⟨o₂, ho₂, hEqInProof_41, ?_⟩
        have hq : ι (J o₁ / J o₂) ∈ O' := (hComapAlgebraMap_2 _).mpr (by rw [inv_div] at h; exact h)
        have he : (z₁ + z₂) * (ι (J o₂))⁻¹ = z₁ * (ι (J o₁))⁻¹ * ι (J o₁ / J o₂) + z₂ * (ι (J o₂))⁻¹ := by
          rw [map_div₀]
          field_simp
        rw [he]
        exact add_mem (mul_mem hz₁ hq) hz₂
    | smul s e _ h =>
      obtain ⟨z, rfl, hz⟩ := h
      refine ⟨(s : K') * z, ?_, ?_⟩
      · show (s : K') • (z • dimInProof_29) = _
        rw [smul_smul]
      rcases hz with rfl | ⟨o, ho, hAnalyticOrderAtIdentity, hzo⟩
      · left
        rw [mul_zero]
      · right
        refine ⟨o, ho, hAnalyticOrderAtIdentity, ?_⟩
        rw [mul_assoc]
        exact mul_mem s.2 hzo
  have hExteriorPowerMembership : (∑ j, A j • exteriorPower.ιMulti K' g fun i => KaehlerDifferential.D L' K' (f j i)) ∈
      Submodule.span S rangeEqTop :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨A j, (hmem j).1⟩ : S) (hToSubringMembership j)
  obtain ⟨z, hz, hgzImpl⟩ := filterInProof_55 _ hExteriorPowerMembership
  rw [← heq] at hz
  have hφ : algebraMap L' K' c * ι (m.coeff : K) = z := by
    apply smul_left_injective K' hMulti_2
    simp only
    rw [← hz, TopFormModel.algebraMapCoeff, smul_smul]
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc0
  have hz0Impl : z ≠ 0 := by
    rw [← hφ]
    exact mul_ne_zero hc' ((map_ne_zero _).mpr (by exact_mod_cast m.coeff_ne_zero))
  obtain ⟨o, ho, hAnalyticOrderAtIdentity, hzo⟩ := hgzImpl.resolve_left hz0Impl
  have hMapNeZeroDistinct_13 : ι (J o) ≠ 0 := (map_ne_zero ι).mpr hAnalyticOrderAtIdentity
  have hq : (m.coeff : K) / J o ∈ valuationSubringRatFunc_4 := by
    rw [← hComapAlgebraMap_2, map_div₀]
    have he : ι (m.coeff : K) / ι (J o) = algebraMap L' K' c⁻¹ * (z * (ι (J o))⁻¹) := by
      rw [← hφ, map_inv₀]
      field_simp
    rw [he]
    exact mul_mem (hL' _) hzo
  refine ⟨1, fun _ => (m.coeff : K) / J o, fun _ => o, fun _ => ⟨hq, ho⟩, ?_⟩
  have h1 := hJImpl o
  simp only [natDegreeIdentity, one_smul] at h1
  rw [Fin.sum_univ_one, h1, smul_smul, div_mul_cancel₀ _ hAnalyticOrderAtIdentity, TopFormModel.algebraMapCoeff]
  simp [hx]

public theorem filterCondition_4 : TopFormModelSubalgebraCondition :=
  valuationSubringToSubring hcoverLogBound toAlgebraAlgebraMap_5 valuationSubringAlgebraMap_2

end Arithmetic.AbelianHeights.SmoothPlaces.TopFormModelCoeffCondition

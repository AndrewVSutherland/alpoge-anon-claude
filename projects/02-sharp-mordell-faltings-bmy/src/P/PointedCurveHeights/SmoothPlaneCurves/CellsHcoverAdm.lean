import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open NumberField
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves
open GenusImpl GenusImpl.NormalForms

private theorem arithmeticEq_18 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}
    (C : MvPolynomialPolynomialConstBallData R g) (φ : R →+* R') (ψ : R' →+* R'') : C.map (ψ.comp φ) = (C.map φ).map ψ := by
  simp only [MvPolynomialPolynomialConstBallData.map]
  congr 1

private def abc_and_logarithmicRadicalBound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    change w (-a) ≤ 1
    rw [map_neg_eq_map]
    exact ha

private theorem isUnitInProof_35 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : abc_and_logarithmicRadicalBound w)
    (ha : w (a : F) = 1) : IsUnit a := by
  have h0 : (a : F) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact zero_ne_one ha
  have hinv : (a : F)⁻¹ ∈ abc_and_logarithmicRadicalBound w := by
    change w (a : F)⁻¹ ≤ 1
    rw [map_inv₀, ha, inv_one]
  have h : a * ⟨_, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  exact ⟨⟨a, ⟨_, hinv⟩, h, (mul_comm _ _).trans h⟩, rfl⟩

theorem cellsHcoverAdm : ArithmeticCondition_362 := by
  intro cells powOneAlgebraMap F _ _ g A hg hA
  obtain ⟨C, Φ, hcoverAdm, -, shortInProof_3, carrierInProof_16, hΦ, hAC, -⟩ := cells.extensionsInProof_4 F g A hg hA
  set T : Set F := insert ((small g : F)⁻¹) ((fun p : ℕ × ℤ => C.c p.1 p.2) '' (rangeIccInProof g : Set (ℕ × ℤ)))
    with hT
  set S : Subring F := Subring.closure T with hS
  have hSmallDistinct : (small g : F) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hIsUnitIffValuation : IsUnit (small g : S) := by
    have hmem : (small g : F)⁻¹ ∈ S := Subring.subset_closure (Set.mem_insert _ _)
    have h : (small g : S) * ⟨_, hmem⟩ = 1 := Subtype.ext (by simp [hSmallDistinct])
    exact ⟨⟨_, ⟨_, hmem⟩, h, (mul_comm _ _).trans h⟩, rfl⟩
  have hcoeff : ∀ j w, C.c j w ∈ S :=
    (cells.rootIff.generate F S g C hg hIsUnitIffValuation hcoverAdm).2 shortInProof_3
      (fun p hp => Subring.subset_closure (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))
  obtain ⟨C₀, hIsAdmissibleIdentity, hExtra, -, -⟩ := (cells.rootIff.genusInProof F g C hcoverAdm).2.2.2.2.2.2 S S.subtype
    Subtype.val_injective (fun j w => ⟨⟨_, hcoeff j w⟩, rfl⟩)
  obtain ⟨r, δ, hδ⟩ := cells.extensionsInProof_9 S g C₀ hg hIsUnitIffValuation hIsAdmissibleIdentity
  obtain ⟨l, hl⟩ : ∃ l, ((δ l : S) : F) ≠ 0 := by
    let ρ := algebraMap F (AlgebraicClosure F)
    have hic : IsIntegrallyClosed (C.map ρ).ring := (carrierInProof_16 _ ρ).mp ⟨(), by simp⟩
    have h := hδ (AlgebraicClosure F) (ρ.comp S.subtype)
    rw [arithmeticEq_18, hExtra] at h
    obtain ⟨l, hl⟩ := h.mpr hic
    refine ⟨l, fun h0 => hl ?_⟩
    simp [h0]
  set Z : Set F := ({(small g : F), ((δ l : S) : F)} ∪
    (fun p : ℕ × ℤ => C.c p.1 p.2) '' (rangeIccInProof g : Set (ℕ × ℤ))) \ {0} with hZImpl
  have hPullIdentity_4 : Z.Finite :=
    ((Set.toFinite _).union ((rangeIccInProof g).finite_toSet.image _)).subset Set.sdiff_subset
  refine (hPullIdentity_4.biUnion fun x hx => FinitePlace.hasFiniteMulSupport (K := F) hx.2).subset ?_
  intro w hw
  by_contra hout
  apply hw
  simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
  have honeImpl : ∀ x : F, x ≠ 0 → (x = (small g : F) ∨ x = ((δ l : S) : F) ∨
      x ∈ (fun p : ℕ × ℤ => C.c p.1 p.2) '' (rangeIccInProof g : Set (ℕ × ℤ))) → w x = 1 := by
    intro x hx0 hx
    refine hout x ⟨?_, hx0⟩
    rcases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hSmallEqHcomp : w (small g : F) = 1 := honeImpl _ hSmallDistinct (Or.inl rfl)
  have hInrIdentity_20 : w ((δ l : S) : F) = 1 := honeImpl _ hl (Or.inr (Or.inl rfl))
  have hSO : S ≤ abc_and_logarithmicRadicalBound w := by
    rw [hS, Subring.closure_le]
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · change w (small g : F)⁻¹ ≤ 1
      rw [map_inv₀, hSmallEqHcomp, inv_one]
    · change w (C.c p.1 p.2) ≤ 1
      by_cases h0 : C.c p.1 p.2 = 0
      · simp [h0]
      · exact (honeImpl _ h0 (Or.inr (Or.inr ⟨p, hp, rfl⟩))).le
  set ι := Subring.inclusion hSO with hι
  have hsub : (abc_and_logarithmicRadicalBound w).subtype.comp ι = S.subtype := by
    ext x
    rfl
  have hD := (cells.rootIff.genusInProof S g C₀ hIsAdmissibleIdentity).2.2.2.2.2.1 (abc_and_logarithmicRadicalBound w) ι
  refine powOneAlgebraMap F g A w (abc_and_logarithmicRadicalBound w) (C₀.map ι) 1 Φ hg (fun a => Iff.rfl) hSmallEqHcomp hD.1 ?_ hΦ ?_
  · intro L _ _ ρ
    constructor
    · intro _
      have h := hδ L (ρ.comp ι)
      rw [arithmeticEq_18] at h
      refine h.mp ⟨l, ?_⟩
      exact (isUnitInProof_35 w (ι (δ l)) hInrIdentity_20).map ρ |>.ne_zero
    · intro _
      exact ⟨(), by simp⟩
  · rw [← arithmeticEq_18, hsub, hExtra, hAC]

end Arithmetic.MilnorWood.PlaneCurves

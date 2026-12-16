module
public import P.ThetaIntegralModels.SiegelModularForms.FEqZero
public import P.ThetaIntegralModels.SiegelModularForms.ValueEqZero
public import P.ThetaIntegralModels.SiegelModularForms.TsumEqHm

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SpecialLinearGroupData

open Matrix Complex

variable {g M : ℕ}

private theorem leRflHdiag {m : arithmeticAbelianHeights g → ℤ} (hm : LeRflCondition m) (p : arithmeticAbelianHeights g) :
    |m p| ≤ leRfl_4 m := by
  have hdiag : ∀ j, 0 ≤ m (leRfl_7 j) := fun j => by
    have h := hm (leRfl_7 j)
    change 2 * |m (leRfl_7 j)| ≤ m (leRfl_7 j) + m (leRfl_7 j) at h
    linarith [abs_nonneg (m (leRfl_7 j)), le_abs_self (m (leRfl_7 j))]
  have hle : ∀ j, m (leRfl_7 j) ≤ leRfl_4 m := fun j =>
    Finset.single_le_sum (f := fun k => m (leRfl_7 k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

private theorem leRflIdentity (m m' : arithmeticAbelianHeights g → ℤ) :
    leRfl_4 (m + m') = leRfl_4 m + leRfl_4 m' := by
  simp [leRfl_4, Finset.sum_add_distrib]

private theorem expIdentity_54 (d d' : ℕ) (m m' : arithmeticAbelianHeights g → ℤ) (x : arithmeticAbelianHeights_4 g → ℂ) :
    expInProof_22 M (d + d') (m + m') x = expInProof_22 M d m x * expInProof_22 M d' m' x := by
  simp only [expInProof_22, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem addEqSum_11 (hM : 0 < M) {F G : subalgebraOpens g} {d d' : ℕ} (hF : LeRflOpensCondition ⊤ M F)
    (hG : LeRflOpensCondition ⊤ M G) (hHcoordEachIdentity : MatrixOpensCondition d F) (hDLeCard : MatrixOpensCondition d' G) (m : arithmeticAbelianHeights g → ℤ)
    (s : Finset (arithmeticAbelianHeights g → ℤ))
    (hs : ∀ m₁, LeRflCondition m₁ → LeRflCondition (m - m₁) → m₁ ∈ s) :
    toFunCard M (d + d') m (F * G) = ∑ m₁ ∈ s, toFunCard M d m₁ F * toFunCard M d' (m - m₁) G := by
  let T : Set ((ℕ × (arithmeticAbelianHeights g → ℤ)) × (ℕ × (arithmeticAbelianHeights g → ℤ))) :=
    {p | LeRflCondition p.1.2 ∧ LeRflCondition p.2.2}
  have hfin : ∀ D B : ℕ,
      {i : T | i.1.1.1 + i.1.2.1 ≤ D ∧ leRfl_4 (i.1.1.2 + i.1.2.2) ≤ B}.Finite := by
    intro D B
    have prodMulDistribHprod := (Set.finite_Iic D).prod (Set.Finite.pi fun _ : arithmeticAbelianHeights g => Set.finite_Icc (-(B : ℤ)) B)
    refine ((prodMulDistribHprod.prod prodMulDistribHprod).preimage Subtype.val_injective.injOn).subset ?_
    rintro ⟨⟨⟨d₁, m₁⟩, d₂, m₂⟩, h₁, h₂⟩ ⟨hd, hB⟩
    have t₁ := leRflNonneg h₁
    have t₂ := leRflNonneg h₂
    rw [leRflIdentity] at hB
    dsimp only at hd hB t₁ t₂
    exact ⟨⟨show d₁ ≤ D by omega, fun p _ => abs_le.mp ((leRflHdiag h₁ p).trans (by linarith))⟩,
      ⟨show d₂ ≤ D by omega, fun p _ => abs_le.mp ((leRflHdiag h₂ p).trans (by linarith))⟩⟩
  have hsum : ∀ x : opensInProof g,
      HasSum (fun i : T => toFunCard M i.1.1.1 i.1.1.2 F * toFunCard M i.1.2.1 i.1.2.2 G *
        expInProof_22 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1) ((F * G).1 x) ∧
      Summable fun i : T => ‖toFunCard M i.1.1.1 i.1.1.2 F * toFunCard M i.1.2.1 i.1.2.2 G *
        expInProof_22 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1‖ := by
    intro x
    obtain ⟨hstalk, hFn⟩ := hF.normGt_2 hM x
    obtain ⟨hEvalNeZero, hPolynomialDvdG⟩ := hG.normGt_2 hM x
    let submoduleZMod_2 : ℕ × (arithmeticAbelianHeights g → ℤ) → ℂ := fun q => toFunCard M q.1 q.2 F * expInProof_22 M q.1 q.2 x.1
    let subgroupNormSq : ℕ × (arithmeticAbelianHeights g → ℤ) → ℂ := fun q => toFunCard M q.1 q.2 G * expInProof_22 M q.1 q.2 x.1
    have hmul : HasSum (fun p : (ℕ × (arithmeticAbelianHeights g → ℤ)) × (ℕ × (arithmeticAbelianHeights g → ℤ)) => submoduleZMod_2 p.1 * subgroupNormSq p.2)
        (F.1 x * G.1 x) :=
      HasSum.mul (f := submoduleZMod_2) (g := subgroupNormSq) hstalk hEvalNeZero (summable_mul_of_summable_norm (f := submoduleZMod_2) (g := subgroupNormSq) hFn hPolynomialDvdG)
    have hnorm : Summable fun p : (ℕ × (arithmeticAbelianHeights g → ℤ)) × (ℕ × (arithmeticAbelianHeights g → ℤ)) => ‖submoduleZMod_2 p.1 * subgroupNormSq p.2‖ :=
      Summable.mul_norm (f := submoduleZMod_2) (g := subgroupNormSq) hFn hPolynomialDvdG
    have hsupp : Function.support
        (fun p : (ℕ × (arithmeticAbelianHeights g → ℤ)) × (ℕ × (arithmeticAbelianHeights g → ℤ)) => submoduleZMod_2 p.1 * subgroupNormSq p.2) ⊆ T := by
      intro p hp
      refine ⟨?_, ?_⟩
      · by_contra h
        refine hp ?_
        change toFunCard M p.1.1 p.1.2 F * expInProof_22 M p.1.1 p.1.2 x.1 * subgroupNormSq p.2 = 0
        rw [hF.valueEqZero_202 hM _ h, zero_mul, zero_mul]
      · by_contra h
        refine hp ?_
        change submoduleZMod_2 p.1 * (toFunCard M p.2.1 p.2.2 G * expInProof_22 M p.2.1 p.2.2 x.1) = 0
        rw [hG.valueEqZero_202 hM _ h, zero_mul, mul_zero]
    have htermImpl : ∀ i : T, toFunCard M i.1.1.1 i.1.1.2 F * toFunCard M i.1.2.1 i.1.2.2 G *
        expInProof_22 M (i.1.1.1 + i.1.2.1) (i.1.1.2 + i.1.2.2) x.1 = submoduleZMod_2 i.1.1 * subgroupNormSq i.1.2 := by
      intro i
      simp only [submoduleZMod_2, subgroupNormSq]
      rw [expIdentity_54]
      ring
    have hvImpl : (F * G).1 x = F.1 x * G.1 x := rfl
    simp only [htermImpl, hvImpl]
    exact ⟨(hasSum_subtype_iff_of_support_subset hsupp).mpr hmul, hnorm.subtype T⟩
  rw [sumIdentity_70 (I := T) hM (fun i => i.2.1.add i.2.2) hfin hsum (d + d') m]
  let f : (ℕ × (arithmeticAbelianHeights g → ℤ)) × (ℕ × (arithmeticAbelianHeights g → ℤ)) → ℂ := fun p =>
    if p.1.1 + p.2.1 = d + d' ∧ p.1.2 + p.2.2 = m then
      toFunCard M p.1.1 p.1.2 F * toFunCard M p.2.1 p.2.2 G else 0
  have hSupportEqBy_40 : Function.support f ⊆ T := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h
      refine hp ?_
      simp only [f, hF.valueEqZero_202 hM _ h, zero_mul, ite_self]
    · by_contra h
      refine hp ?_
      simp only [f, hG.valueEqZero_202 hM _ h, mul_zero, ite_self]
  have hoff : ∀ p ∉ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p = 0 := by
    rintro ⟨⟨d₁, m₁⟩, d₂, m₂⟩ hp
    simp only [f]
    split_ifs with h
    · obtain ⟨hd, hm⟩ := h
      by_cases h₁ : d₁ = d
      · by_cases h₂ : d₂ = d'
        · by_cases a₁ : LeRflCondition m₁
          · by_cases a₂ : LeRflCondition m₂
            · exfalso
              subst h₁ h₂ hm
              have hsub : m₁ + m₂ - m₁ = m₂ := add_sub_cancel_left m₁ m₂
              refine hp (Finset.mem_image.mpr ⟨m₁, hs m₁ a₁ (by rwa [hsub]), ?_⟩)
              rw [hsub]
            · rw [hG.valueEqZero_202 hM _ a₂, mul_zero]
          · rw [hF.valueEqZero_202 hM _ a₁, zero_mul]
        · rw [valueEqZero_358 hM hG hDLeCard h₂, mul_zero]
      · rw [valueEqZero_358 hM hF hHcoordEachIdentity h₁, zero_mul]
    · rfl
  calc (∑' i : T, if i.1.1.1 + i.1.2.1 = d + d' ∧ i.1.1.2 + i.1.2.2 = m then
          toFunCard M i.1.1.1 i.1.1.2 F * toFunCard M i.1.2.1 i.1.2.2 G else 0)
      = ∑' i : T, f i := rfl
    _ = ∑' p, f p := tsum_subtype_eq_of_support_subset hSupportEqBy_40
    _ = ∑ p ∈ s.image fun m₁ => ((d, m₁), (d', m - m₁)), f p := tsum_eq_sum hoff
    _ = ∑ m₁ ∈ s, f ((d, m₁), (d', m - m₁)) :=
        Finset.sum_image fun a _ b _ h => congrArg (fun p => p.1.2) h
    _ = _ := by
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        simp [f]

end Arithmetic.AbelianHeights.SpecialLinearGroupData

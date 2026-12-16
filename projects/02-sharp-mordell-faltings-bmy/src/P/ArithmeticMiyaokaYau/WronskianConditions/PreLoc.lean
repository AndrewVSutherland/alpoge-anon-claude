import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem preLoc : FamQuantitativeCondition := by
  intro T hAlgebraMapIdentity_8 hW hAnalyticAtLeMax L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS E hE
  have hC := T.evalEqPow.aevalEqAlgebraMap
  have hP := hM.pre
  have sk := T.loc.skel L S
  have grImpl := T.evalEqPow.form.redInProof L Ω F t hB X b S M hP
  have fromBlocksIdentity := (hAlgebraMapIdentity_8 L Ω F t hB X b S M hP 15).1
  have wr := (hW L Ω F t hB X b S M hP).1
  have en : ∀ {β}, β ∈ S.topIdentity ↔ β ∈ S.rangeBound ∧ 0 < S.d β.1 := Finset.mem_filter
  have hValuationIdentity_70 : ∀ (γ : S.endInProof) (y : S.K γ.1), y ≠ 0 → γ.2.valuationIdentity y = 0 → γ.2.val y ≠ 0 := fun γ y h0 h =>
    (γ.2.valuationIdentityIff_2 hC h0 ((γ.2.valuationIdentityIff h0).mpr h.ge)).mpr h
  have key : ∀ q ∈ tailGt X b.1 15, ∀ γ : S.endInProof, ∃ u : S.K γ.1, u ≠ 0 ∧ γ.2.valuationIdentity u = 0 ∧
      idealIdentity_6 X M 15 γ q = M.ratFuncEqTop X ((15 : ℕ) : ℤ) q γ.1 * S.gen γ ^ ((15 : ℕ) : ℤ) * u := by
    intro q hq γ
    obtain ⟨u, u0, u1, -, hu⟩ := (grImpl γ ((15 : ℕ) : ℤ) q).2.2.2
    have e1 := (grImpl γ ((15 : ℕ) : ℤ) q).1
    rw [zpow_natCast] at e1 hu
    exact ⟨u, u0, u1, hu (e1 ▸ ((fromBlocksIdentity q).mp hq γ).2.1)⟩
  have hTailGtIdealIdentity : ∀ q ∈ tailGt X b.1 15, ∀ γ : S.endInProof, idealIdentity_6 X M 15 γ q ≠ 0 → M.ratFuncEqTop X ((15 : ℕ) : ℤ) q γ.1 ≠ 0 := by
    intro q hq γ h h0
    obtain ⟨u, -, -, e⟩ := key q hq γ
    exact h (by rw [e, h0, zero_mul, zero_mul])
  let pt : S.ι → S.endInProof := fun i => ⟨i, (S.placeNotMemRangeBound hC.ratFunc_8 i).nonempty.some⟩
  have mulLeftCommMapDiv : ∀ i, pt i ∉ S.rangeBound := fun i => (S.placeNotMemRangeBound hC.ratFunc_8 i).nonempty.some_mem
  let Z₁ : Finset S.endInProof := S.topIdentity ∪ (Finset.univ.filter fun i => 0 < S.d i).image pt
  have pt₁ : ∀ i, 0 < S.d i → pt i ∈ Z₁ := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem pt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
  have dependsOnInProof_15 : ∀ γ ∈ Z₁, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hi).2
  obtain ⟨s, hs, hs1, -⟩ := hAnalyticAtLeMax L Ω F t hB hg X b S M hM hS Z₁ dependsOnInProof_15
  have hPowEqPowLePowRight_59 := (wr s hs).1
  have hMemSdiff : ∀ i, 0 < S.d i → M.ratFuncEqTop X ((15 : ℕ) : ℤ) s i ≠ 0 := fun i hi =>
    hTailGtIdealIdentity s hPowEqPowLePowRight_59 (pt i) (hs1 (pt i) (pt₁ i hi)).1
  let A : ∀ i, Set (PlaceImpl L (S.K i)) := fun i =>
    {P | 0 < S.d i ∧ (P.valuationIdentity (M.ratFuncEqTop X ((15 : ℕ) : ℤ) s i) ≠ 0 ∨ ((S.X i).K + S.wittVectorRangeBound i) P ≠ 0)}
  have hA : ∀ i, (A i).Finite := by
    intro i
    by_cases hi : 0 < S.d i
    · refine ((hC.ratFunc_4 L (S.K i) _ (hMemSdiff i hi)).union
        ((S.X i).K + S.wittVectorRangeBound i).support.finite_toSet).subset ?_
      rintro P ⟨-, h | h⟩
      · exact Or.inl h
      · exact Or.inr (Finsupp.mem_support_iff.mpr h)
    · exact Set.finite_empty.subset fun P hP => hi hP.1
  let ZsImpl : Set S.endInProof := {γ | γ ∉ S.rangeBound ∧ 0 < S.d γ.1 ∧ γ.2.val (idealIdentity_6 X M 15 γ s) = 0}
  have hZs : ZsImpl.Finite := by
    refine (Set.finite_iUnion fun i => (hA i).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨-, hd, hvImpl⟩
    refine Set.mem_iUnion.mpr ⟨i, P, ⟨hd, ?_⟩, rfl⟩
    by_contra hc
    push Not at hc
    obtain ⟨u, u0, u1, e⟩ := key s hPowEqPowLePowRight_59 ⟨i, P⟩
    obtain ⟨g0Impl, g1⟩ := sk.2.2.1 ⟨i, P⟩
    have tendstoGtAtTop := hMemSdiff i hd
    have h2 : (S.X i).K P + S.wittVectorRangeBound i P = 0 := by simpa using hc.2
    have m0 : M.ratFuncEqTop X ((15 : ℕ) : ℤ) s i * S.gen ⟨i, P⟩ ^ ((15 : ℕ) : ℤ) ≠ 0 :=
      mul_ne_zero tendstoGtAtTop (zpow_ne_zero _ g0Impl)
    refine hValuationIdentity_70 ⟨i, P⟩ _ ?_ ?_ hvImpl
    · rw [e]
      exact mul_ne_zero m0 u0
    · rw [e, hC.unfoldVAdd _ _ P _ _ m0 u0, hC.unfoldVAdd _ _ P _ _ tendstoGtAtTop (zpow_ne_zero _ g0Impl),
        P.valuationIdentityIdentity hC.unfoldVAdd g0Impl]
      simp only at g1
      rw [g1, h2, u1, hc.1]
      simp
  let Z₂ : Finset S.endInProof := (S.topIdentity \ E) ∪ hZs.toFinset
  have hZNotMemLattice : ∀ γ ∈ Z₂, 0 < S.d γ.1 := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with h | h
    · exact (en.mp (Finset.mem_sdiff.mp h).1).2
    · exact ((hZs.mem_toFinset).mp h).2.1
  obtain ⟨r, hr, hr1, hr2Impl⟩ := hAnalyticAtLeMax L Ω F t hB hg X b S M hM hS Z₂ hZNotMemLattice
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < S.d i := by
    by_contra h
    push Not at h
    have h1 := Finset.sum_nonpos (s := Finset.univ) fun i _ => h i
    rw [T.loc.degree L Ω F t hB X b S M hP] at h1
    omega
  have s0 : s ≠ 0 := by
    rintro rfl
    apply (hs1 (pt i₀) (pt₁ i₀ hi₀)).1
    simp only [idealIdentity_6, zero_mul]
    exact hM.toValuationAlgebraMapInjRedData.redEqZero _
  have primrecSucc : ∀ β ∈ S.topIdentity, ∀ y : S.K β.1, CosSinDistCondition β y → β.2.valuationIdentity y = 1 := fun β hβ y h => by
    simpa [(en.mp hβ).1] using h.2
  refine ⟨s, hs, r, hr, ⟨⟨hPowEqPowLePowRight_59, (wr r hr).1, s0⟩, fun β hβ => ⟨(wr s hs).2 β hβ, (wr r hr).2 β hβ⟩,
    fun β hβ => ⟨?_, ?_⟩, fun β hβ hEImpl => ⟨?_, ?_⟩, fun β hn hd => ?_⟩⟩
  · exact primrecSucc β (hE hβ) _ (hs1 β (Finset.mem_union_left _ (hE hβ)))
  · refine hr2Impl β (en.mp (hE hβ)).1 fun h => ?_
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_sdiff.mp h).2 hβ
    · exact ((hZs.mem_toFinset).mp h).1 (en.mp (hE hβ)).1
  · exact primrecSucc β hβ _ (hs1 β (Finset.mem_union_left _ hβ))
  · exact primrecSucc β hβ _ (hr1 β (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hβ, hEImpl⟩)))
  · by_cases hvImpl : β.2.val (idealIdentity_6 X M 15 β s) = 0
    · right
      have h := hr1 β (Finset.mem_union_right _ ((hZs.mem_toFinset).mpr ⟨hn, hd, hvImpl⟩))
      exact hValuationIdentity_70 β _ h.1 (by simpa [hn] using h.2)
    · exact Or.inl hvImpl

end Arithmetic.Parshin.Loc

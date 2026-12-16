import P.TranscendenceValuations.ProjectiveLineMaps.CenterInvariant

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ProjectiveLineDynamics.mvPolynomialInProof_2
open Polynomial NumberField Finset Module
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem valuationDistinct_4 {α : Type} (p : α → Prop) (n : ℕ) (h : ∀ Z : Finset α, (∀ z ∈ Z, p z) → Z.card ≤ n) :
    ∃ Z : Finset α, Z.card ≤ n ∧ ∀ z, p z → z ∈ Z := by
  have hf : {z | p z}.Finite := by
    by_contra hi
    obtain ⟨Z, hZImpl, hc⟩ := Set.Infinite.exists_subset_card_eq hi (n + 1)
    have := h Z fun z hz => hZImpl hz
    omega
  exact ⟨hf.toFinset, h _ fun z hz => hf.mem_toFinset.1 hz, fun z hz => hf.mem_toFinset.2 hz⟩

private theorem splitsSubsetPts {L : Type} [Field L] {G H : L[X][X]} (h : G ∣ H) (x : L) (h0 : ringHomBound H x ≠ 0) :
    ((ringHomBound H x).Splits → (ringHomBound G x).Splits) ∧ pts G x ⊆ pts H x := by
  have hd : ringHomBound G x ∣ ringHomBound H x := Polynomial.map_dvd _ h
  refine ⟨fun hs => hs.of_dvd h0 hd, fun y hy => ?_⟩
  unfold pts at hy ⊢
  exact Multiset.mem_toFinset.2 (Multiset.mem_of_le (roots.le_of_dvd h0 hd) (Multiset.mem_toFinset.1 hy))

theorem e2 : BoxSwapCondition → SubmodulePtsCondition → C2Impl → xMemCard → derivativeEqSubmodule → mvPolynomialInProof_18 → AlgebraicNumbersCondition := by
  intro finitePlace_4 hMap_66 c2 dvdRflMk htFinrankBound s4Impl K L _ _ _ _ S intermediateFieldInProof O₁ O₂ ρ₁ ρ₂ τ₁ τ₂ hD
  obtain ⟨⟨⟨intermediateFieldInProof_131, prodMulDistribHprod, -⟩, -⟩, ⟨c₁, d₁, n₁⟩, ⟨c₂, d₂, n₂⟩, ⟨-, -, X₁, hX₁, r₁⟩, ⟨-, -, X₂, hX₂, r₂⟩, -, -, hNeInProof⟩ := hD
  have equivPerm := fun G : L[X][X] => finitePlace_4 L S.P.m S.P.m 0 0 G 0
  have evalEqCoeff : ∀ (G : L[X][X]) (x y : L), ev (swap G) (y, x) = ev G (x, y) := fun G x y => (equivPerm G).2.2.2.2.2.2.1 (x, y)
  have c₁' := (equivPerm O₁).2.2.2.2.2.2.2.2.2.1 _ c₁
  have c₂' := (equivPerm O₂).2.2.2.2.2.2.2.2.2.1 _ c₂
  have hNatDegreeEqEquivPerm : natDegreeInProof_2 (swap O₂) = mvPolynomialLeOne O₂ := (equivPerm O₂).2.2.2.2.2.2.2.2.1
  have hm := S.P.hMBound
  have hN : 2 * S.P.m ^ 2 * S.P.s₁ ^ 2 ≤ S.P.N := by
    have hM' : 0 < S.P.M' := lt_of_lt_of_le (by have := S.P.hQ; have := S.P.hD; positivity) S.P.hM'
    refine le_trans ?_ S.P.hN
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
    have : 8 * S.P.m ^ 2 * S.P.s₁ ^ 2 = 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) := by ring
    omega
  obtain ⟨hTransLt_4, g₁₁, hTransLt⟩ := s4Impl K L S τ₁ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₂₁, g₂₁, keepInProof⟩ := s4Impl K L S τ₂ O₁ c₁ (hN.trans_lt n₁)
  obtain ⟨G₁₂, g₁₂, signType_9⟩ := s4Impl K L S τ₁ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨hTransLt_2, g₂₂, hTransLt_3⟩ := s4Impl K L S τ₂ O₂ c₂ (hN.trans_lt n₂)
  obtain ⟨B₁, b₁, f₁⟩ := htFinrankBound L S.P.m O₁ c₁
  obtain ⟨B₂, b₂, f₂⟩ := htFinrankBound L S.P.m (swap O₂) c₂'
  obtain ⟨T₁, t₁, z₁⟩ := (dvdRflMk L S.P.m intermediateFieldInProof intermediateFieldInProof_131 prodMulDistribHprod).2
  obtain ⟨T₂, t₂, z₂⟩ := (dvdRflMk L S.P.m (swap intermediateFieldInProof) (by simpa using intermediateFieldInProof_131) ((equivPerm intermediateFieldInProof).2.2.2.1.1 prodMulDistribHprod)).2
  obtain ⟨I, hI, iffIdealMemSpanSingleton⟩ := valuationDistinct_4 (fun z : L × L => ¬ Associated O₁ O₂ ∧ ev O₁ z = 0 ∧ ev O₂ z = 0)
    (S.P.m ^ 2 * (S.P.m + S.P.m)) fun Z hZImpl => by
      rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · simp
      · exact c2 L S.P.m _ _ O₁ O₂ Z c₁ ⟨c₂.2.2.1, c₂.2.2.2.2⟩
          (fun h => (hZImpl z hz).1 (c₁.1.associated_of_dvd c₂.1 h)) fun z hz => (hZImpl z hz).2
  set Z := X₁ ∪ X₂ ∪ hTransLt_4 ∪ G₂₁ ∪ G₁₂ ∪ hTransLt_2 ∪ I with hZImpl
  set matrixInProof_129 := Z.image Prod.snd ∪ B₂ ∪ T₂ with matrixInProof_88
  have maxLeMaxRightMap : S.P.m ≤ S.P.m ^ 3 := Nat.le_self_pow three_ne_zero _
  have hCardEqBy_188 : matrixInProof_129.card ≤ S.P.oneLeMulOfOneLeOfOneLe := by
    have u := fun a b : Finset (L × L) => card_union_le a b
    have a₁ := u X₁ X₂
    have a₂ := u (X₁ ∪ X₂) hTransLt_4
    have a₃ := u (X₁ ∪ X₂ ∪ hTransLt_4) G₂₁
    have a₄ := u (X₁ ∪ X₂ ∪ hTransLt_4 ∪ G₂₁) G₁₂
    have a₅ := u (X₁ ∪ X₂ ∪ hTransLt_4 ∪ G₂₁ ∪ G₁₂) hTransLt_2
    have a₆ : Z.card ≤ _ := u (X₁ ∪ X₂ ∪ hTransLt_4 ∪ G₂₁ ∪ G₁₂ ∪ hTransLt_2) I
    have a₇ : (Z.image Prod.snd).card ≤ Z.card := card_image_le
    have a₈ := card_union_le (Z.image Prod.snd) B₂
    have a₉ : matrixInProof_129.card ≤ _ := card_union_le (Z.image Prod.snd ∪ B₂) T₂
    have e₁ : S.P.oneLeMulOfOneLeOfOneLe = 2 * (8 * S.P.m ^ 4 * S.P.M * S.P.E) + 4 * (2 * S.P.m ^ 2 * S.P.s₁ ^ 2) + 8 * S.P.m ^ 3 := by
      unfold IdealIndRenameBindData.oneLeMulOfOneLeOfOneLe; ring
    have e₂ : S.P.m ^ 2 * (S.P.m + S.P.m) = 2 * S.P.m ^ 3 := by ring
    omega
  refine ⟨matrixInProof_129.biUnion (pts (swap O₁)) ∪ B₁ ∪ T₁, ?_, fun x hx n hd => ?_⟩
  · have a₁ := card_biUnion_le_card_mul matrixInProof_129 (pts (swap O₁)) S.P.m fun y _ => (hMap_66 L _ _ y c₁').2.1.trans c₁'.2.2.2.2
    have a₂ := card_union_le (matrixInProof_129.biUnion (pts (swap O₁))) B₁
    have a₃ := card_union_le (matrixInProof_129.biUnion (pts (swap O₁)) ∪ B₁) T₁
    have a₄ : matrixInProof_129.card * S.P.m ≤ S.P.oneLeMulOfOneLeOfOneLe * S.P.m := Nat.mul_le_mul_right _ hCardEqBy_188
    have a₅ : 8 * S.P.m ^ 3 ≤ S.P.oneLeMulOfOneLeOfOneLe := Nat.le_add_left _ _
    have a₆ : S.P.oneLeMulOfOneLeOfOneLe ≤ S.P.oneLeMulOfOneLeOfOneLe * S.P.m := Nat.le_mul_of_pos_right _ (by omega)
    have e : 3 * S.P.m * S.P.oneLeMulOfOneLeOfOneLe = 3 * (S.P.oneLeMulOfOneLeOfOneLe * S.P.m) := by ring
    omega
  simp only [mem_union, not_or, mem_biUnion, not_exists, not_and] at hx
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨sp, -, dp, -⟩ := (addIffSplits intermediateFieldInProof (n + 1) x).1 hd
  obtain ⟨q₁, q₂⟩ := splitsSubsetPts d₁ x (z₁ x hx₃)
  have hBoxIdentity : ∀ y ∈ pts O₁ x, ev O₁ (x, y) = 0 := fun y hy => ((hMap_66 L _ _ x c₁).2.2 y).1 hy
  have hLamIdentity_9 : ∀ y, ∀ x' ∈ pts (swap O₂) y, ev O₂ (x', y) = 0 := fun y x' h => by
    rw [← evalEqCoeff]; exact ((hMap_66 L _ _ y c₂').2.2 x').1 h
  have off : ∀ y ∈ pts O₁ x, (∀ x', (x', y) ∉ Z) ∧ y ∉ B₂ ∧ y ∉ T₂ := by
    intro y hy
    have : y ∉ matrixInProof_129 := fun h => hx₁ y h (((hMap_66 L _ _ y c₁').2.2 x).2 (by rw [evalEqCoeff]; exact hBoxIdentity y hy))
    simp only [matrixInProof_88, mem_union, not_or] at this
    exact ⟨fun x' h => this.1.1 (mem_image.2 ⟨_, h, rfl⟩), this.1.2, this.2⟩
  have rangeEqD : ∀ y ∈ pts O₁ x, (pts (swap O₂) y).card = mvPolynomialLeOne O₂ ∧ ∀ x' ∈ pts (swap O₂) y, DisjointSubgroupEquivCondition intermediateFieldInProof n x' := by
    intro y hy
    obtain ⟨-, hEqInProof_40, -, hDifferentiableOnGtMul⟩ := (addIffSplits intermediateFieldInProof n y).1 (dp y (q₂ hy))
    obtain ⟨q₃, hEqInProof_50⟩ := splitsSubsetPts (_root_.map_dvd swap d₂) y (z₂ y (off y hy).2.2)
    exact ⟨hNatDegreeEqEquivPerm ▸ f₂ y (off y hy).2.1 (q₃ hEqInProof_40), fun x' h => hDifferentiableOnGtMul x' (hEqInProof_50 h)⟩
  have hCardUnionLe_4 := f₁ x hx₂ (q₁ sp)
  refine ⟨⟨hCardUnionLe_4, fun y hy => (rangeEqD y hy).1⟩, ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (pts O₁ x).card by have := c₁.2.2.2.1; omega)
    by_cases h1 : mvPolynomialLeOne O₂ = 1
    · obtain ⟨x', hx'⟩ := card_pos.1 (show 0 < (pts (swap O₂) y).card by rw [(rangeEqD y hy).1]; omega)
      refine ⟨x', ⟨y, hy, hx'⟩, ?_⟩
      rintro rfl
      exact (off y hy).1 x' (mem_union_right _ (iffIdealMemSpanSingleton _ ⟨fun h => hNeInProof ⟨h1, h⟩, hBoxIdentity y hy, hLamIdentity_9 y x' hx'⟩))
    · obtain ⟨x', hx', h⟩ := exists_mem_ne (show 1 < (pts (swap O₂) y).card by
        have := c₂.2.1; rw [(rangeEqD y hy).1]; omega) x
      exact ⟨x', ⟨y, hy, hx'⟩, h⟩
  · have o := (off y hy).1
    simp only [hZImpl, mem_union, not_or] at o
    refine ⟨⟨r₁ _ (hBoxIdentity y hy) (o x).1.1.1.1.1.1, fun a b =>
      ⟨hTransLt _ (hBoxIdentity y hy) (o x).1.1.1.1.2 a b, keepInProof _ (hBoxIdentity y hy) (o x).1.1.1.2 a b⟩⟩, fun x' hx' =>
      ⟨⟨r₂ _ (hLamIdentity_9 y x' hx') (o x').1.1.1.1.1.2, fun a b =>
        ⟨signType_9 _ (hLamIdentity_9 y x' hx') (o x').1.1.2 a b, hTransLt_3 _ (hLamIdentity_9 y x' hx') (o x').1.2 a b⟩⟩, (rangeEqD y hy).2 x' hx'⟩⟩

end ProjectiveLineDynamics.mvPolynomialInProof_2

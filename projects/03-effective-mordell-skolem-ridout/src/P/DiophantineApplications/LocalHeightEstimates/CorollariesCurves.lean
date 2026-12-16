module
public import P.DiophantineApplications.LocalHeightEstimates.Hcover

@[expose] public section

noncomputable section
namespace Corollaries.Curves.EncardOneLeTwoPowTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Corollaries.Curves Finset

set_option maxHeartbeats 2000000 in
open Classical in
theorem corollariesCurves_13 (hbl : ValuationConditionJumpCondition) (cardUnionLe : MvPolynomialBoundedDegreeCondition) (hgvImpl : CharZeroCardCarrierCondition) {G G' : ℕ → ℕ}
    (hJImpl : ClosedConditionDimCondition 1 G G') (hrep : SubmonoidConditionRepCondition G) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {𝓑 : MatrixIsSymmHermiteHermiteData F K} {P₀ : F[X][X]} {y : K} {g k : ℕ} {H₀ H : ℝ} {M : Type} [Fintype M] [DecidableEq M]
    (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)) (j : 𝓑.CardCarrier ↪ M) (o : M) (a₀ a₁ : 𝓑.CardCarrier) (heightLeFinrank : SizedImpl 𝓑 P₀ y g H₀)
    (hHH : H₀ ≤ H) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) (hg2 : 2 ≤ g)
    (memSpanPair : 0 ≤ H₀) (hH : 0 ≤ H) (hDerivativeIdentity_2 : g ≤ G^[99] g)
    {n₁ : ℕ} {Φ₁ : Fin n₁ → K} {finiteSet_8 : Finset P.L} {B₁ : Set (pointsImpl F K)} (hn₁ : n₁ + finiteSet_8.card ≤ G^[99] g)
    (hΦ₁ : ∀ f, InlCondition F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) (Φ₁ f))
    (hUNeQuotOfSize_2 : ∀ u ∈ finiteSet_8, u ≠ 0 ∧ QuotOfSize (G^[99] g) (fun p : M × Fin n₁ => P.x (.inr p.1) (Φ₁ p.2)) u)
    (hB₁ : B₁.encard ≤ G^[99] g)
    {n₂ : ℕ} {Φ₂ : Fin n₂ → K} {Λ : Finset K} {finiteSet_7 : Finset P.L} {Sc : Finset F} {N : ℕ}
    {B₂ : Set (pointsImpl F K)} (hn₂ : n₂ + finiteSet_7.card ≤ G^[99] (g + k))
    (hΦ₂ : ∀ f, InlCondition F 𝓑.t y (G^[99] (g + k)) (G^[99] (g + k) * (1 + H)) (Φ₂ f)) (hCardLePow_2 : Λ.card ≤ G^[99] g)
    (hUNeQuotOfSize : ∀ u ∈ finiteSet_7, u ≠ 0 ∧ QuotOfSize (G^[99] (g + k)) (fun p : M × Fin n₂ => P.x (.inr p.1) (Φ₂ p.2)) u)
    (hCardLePow_4 : Sc.card ≤ G^[99] g) (hHcBound : ∀ s ∈ Sc, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H)) (inlInr : 0 < N)
    (hN : N ≤ 2 ^ G^[99] (g + k)) (hB₂ : B₂.encard ≤ G^[99] g)
    {finiteSet_2 : Finset K} {S₀ : Finset F} {B₃ : Set (pointsImpl F K)} (hCardLePow_5 : finiteSet_2.card + S₀.card ≤ G^[99] g)
    (hInlConditionDistinct : ∀ u ∈ finiteSet_2, 𝓑.D u ≠ 0 ∧ InlCondition F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) u)
    (hCardIdentity_4 : ∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H₀)) (hEncardLePow : B₃.encard ≤ G^[99] g)
    {finiteSet_11 : Finset K} {submoduleInProof_32 : Finset F} (hCardBound_16 : finiteSet_11.card + submoduleInProof_32.card ≤ G g)
    (minLeMax_2 : ∀ u ∈ finiteSet_11, 𝓑.D u ≠ 0 ∧ InlCondition F 𝓑.t y (G g) (G g * (1 + H₀)) u)
    (hCNeAdd : ∀ c ∈ submoduleInProof_32, c ≠ 0 ∧ ht c ≤ G g * (1 + H₀))
    {pointsInProof_18 : K → Set (pointsImpl F K)} (hMem_39 : ∀ f ∈ Λ, (pointsInProof_18 f).encard ≤ G (G^[99] g))
    {Ξ hyInProof_2 : M → Finset P.L} (hT : FromBlocksDetCondition (P.pd ∘ Sum.inr) Ξ) (hT' : FromBlocksDetCondition (P.pd ∘ Sum.inr) hyInProof_2)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ hyInProof_2 i)
    (toAffinePoint_50 Ψ : Finset K) (hMulLeLam : toAffinePoint_50 = (finiteSet_2 ∪ insert 𝓑.t finiteSet_11) ∪ (finiteSet_2 ∪ insert 𝓑.t finiteSet_11).image 𝓑.D)
    (hΨ : Ψ = (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ toAffinePoint_50)
    (Φ : Fin (n₁ + n₂ + Ψ.card) → K) (castAddCard : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f)
    (castAddCard_2 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f)
    (hMem_55 : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f)
    (natAddInProof_6 : ∀ f, Φ (Fin.natAdd (n₁ + n₂) f) = (Ψ.equivFin.symm f : K))
    (U 𝒰 : Finset P.L) (S : Finset F) (B : Set (pointsImpl F K))
    (hU : U = ((Finset.univ ×ˢ toAffinePoint_50).image fun p : M × K => P.x (.inr p.1) p.2) ∪
      ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
        P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, (Matrix.of fun b c => inlIdentity P (.inr (j c)) b).det} ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => matrixIdentity_3 P j o a₀ a₁ i) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
        P.pd (.inr i) (matrixIdentity_3 P j o a₀ a₁ i)) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => valuationIdentity_5 P j o a₀ a₁ i) ∪
      ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.CardCarrier × M =>
        subalgebraOpensDualNumber P j p.1 p.2))
    (h𝒰 : 𝒰 = finiteSet_8 ∪ finiteSet_7 ∪ U) (hS : S = Sc ∪ submoduleInProof_32 ∪ S₀ ∪ {(N : F)})
    (hB : B = B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, pointsInProof_18 f) :
    n₁ + n₂ + Ψ.card + 𝒰.card + S.card ≤ G' (g + k) ∧
      (∀ f, InlCondition F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' (g + k) * (1 + H)) ∧ B.encard ≤ G' g := by
  set fixInProof_5 : Finset K := insert 𝓑.t finiteSet_11 with hStrict_2
  set dt : P.L := (Matrix.of fun b c => inlIdentity P (.inr (j c)) b).det with hdt
  have hCardUnionLe : ∀ u ∈ fixInProof_5, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.hOneIdentity]; exact one_ne_zero
    · exact (minLeMax_2 u hu).1
  obtain ⟨hTi, hPowBound_175, hPowBound_162, hAevalEqAevalMembership, hPowBound_163, h2g, hExpBound_10, hPowBound_168⟩ := powBoundInProof_500 hbl hJImpl g k
  obtain ⟨hlt, -, -, -, hHmonoArithmetic, -⟩ := hbl G hJImpl.1
  have hPowEqLeRfl_12 : G g ≤ G^[110] g := hPowBound_175 1 (by norm_num) g le_rfl
  have hPowEqLeRfl_13 : G (G g) ≤ G^[110] g := hPowBound_175 2 (by norm_num) g le_rfl
  have hPowEqLeRfl_21 : G^[99] g ≤ G^[110] g := hPowBound_175 99 (by norm_num) g le_rfl
  have hPowEqBy_798 : G (G^[99] g) ≤ G^[110] g := by
    have := hPowBound_175 100 (by norm_num) g le_rfl
    rwa [Function.iterate_succ_apply'] at this
  have hPowEqLeRfl_11 : G^[99] (g + k) ≤ G^[110] (g + k) := hTi 99 (by norm_num) (g + k) le_rfl
  have hPowIdentity_842 : g + 1 ≤ G^[110] g := by omega
  have coefficientNormInProof : 1 ≤ G^[110] (g + k) := by omega
  have hPowIdentity_144 : 1 ≤ G^[110] g := by omega
  have cardInProof_125 : N ≤ G^[110] (g + k) := by
    have h2 : 2 ^ G^[99] (g + k) ≤ G^[99 + 1] (g + k) := (hHmonoArithmetic 99 (g + k) _ _ le_rfl le_rfl).2.2.2.1
    exact hN.trans (h2.trans (hTi 100 (by norm_num) (g + k) le_rfl))
  have hCircleIntegrableEqCongrCodiscrete : Fintype.card 𝓑.CardCarrier ≤ g := heightLeFinrank.card_le
  have hMg : Fintype.card M ≤ g := hM
  have hPowEqBy_639 : g < 2 ^ g := by
    exact Nat.lt_two_pow_self
  have hCardEqBy_81 : Fintype.card 𝓑.CardCarrier + 10 ≤ G^[110] (g + k) := by
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega
  have hT2Impl : G^[110] (g + k) ^ 2 ≤ G^[110] (g + k) ^ 10 := Nat.pow_le_pow_right coefficientNormInProof (by norm_num)
  have hPowEqLeSelfPow_7 : G^[110] (g + k) ≤ G^[110] (g + k) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hPowEqPowLePowRight_184 : G^[110] g ^ 2 ≤ G^[110] g ^ 10 := Nat.pow_le_pow_right hPowIdentity_144 (by norm_num)
  have hPowIdentity_874 : 2 * G^[110] (g + k) ^ 2 ≤ G' (g + k) := by linarith
  have hMulEqLeMulOfOneLeRight_3 : G^[110] (g + k) ≤ G' (g + k) := by linarith
  have hCardEqBy_106 : hcoverInProof (Fintype.card 𝓑.CardCarrier) ≤ G' (g + k) := by
    have := Nat.pow_le_pow_left hCardEqBy_81 10
    unfold hcoverInProof
    linarith
  have hTr : (1 : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast coefficientNormInProof
  have hPowIdentity_303 : ((G g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hPowEqLeRfl_12.trans hPowBound_162
  have hPowIdentity_487 : ((G (G g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hPowEqLeRfl_13.trans hPowBound_162
  have hPowIdentity_695 : ((G^[99] g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hPowEqLeRfl_21.trans hPowBound_162
  have hPowIdentity_783 : ((G (G^[99] g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hPowEqBy_798.trans hPowBound_162
  have hPowIdentity_863 : ((G^[99] (g + k) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hPowEqLeRfl_11
  have hCardUnionLe_6 : g ≤ G g := (hlt g).le
  have hG1Impl : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have hPowIdentity_671 : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have hAddIdentity_329 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  have hPowIdentity_829 : H₀ ≤ G^[99] g * (1 + H₀) := by nlinarith
  have idealSpan_48 := inlCondition_6 hrep hlt heightLeFinrank hg2
  have hInlConditionEqBy_2 : ∀ f ∈ Ψ, InlCondition F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f := by
    intro f hf
    have up : ∀ {a : ℕ} {b : ℝ}, InlCondition F 𝓑.t y a b f → a ≤ G^[110] (g + k) →
        b ≤ G^[110] (g + k) * (1 + G^[110] (g + k) * (1 + H)) →
          InlCondition F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f :=
      fun h ha hb => inlCondition_8 h ha hb hPowIdentity_874 hH
    simp only [hΨ, hMulLeLam, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ((hu | hu) | ⟨u, hu, rfl⟩)
    · exact up (idealSpan_48.2 a).1 (hPowEqLeRfl_12.trans hPowBound_162)
        (addBound_400 (by positivity) hPowIdentity_303 hTr memSpanPair hHH)
    · exact up (idealSpan_48.2 a).2 (hPowEqLeRfl_13.trans hPowBound_162)
        (addBound_379 (by positivity) hPowIdentity_487 (by positivity) hPowIdentity_303 memSpanPair hHH)
    · exact up (hInlConditionDistinct f hu).2 (hPowEqLeRfl_21.trans hPowBound_162)
        (addBound_400 (by positivity) hPowIdentity_695 hTr memSpanPair hHH)
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact up idealSpan_48.1 (by omega)
          (le_trans (by linarith) (addBound_400 zero_le_one hTr hTr memSpanPair hHH))
      · exact up (minLeMax_2 f hu).2 (hPowEqLeRfl_12.trans hPowBound_162)
          (addBound_400 (by positivity) hPowIdentity_303 hTr memSpanPair hHH)
    · rcases hu with hu | hu
      · exact up (inlConditionLeValue hrep heightLeFinrank hDerivativeIdentity_2 hPowIdentity_829 (hInlConditionDistinct u hu).2).1 (hPowEqBy_798.trans hPowBound_162)
          (addBound_379 (by positivity) hPowIdentity_783 (by positivity) hPowIdentity_695 memSpanPair hHH)
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact up (inlConditionLeValue hrep heightLeFinrank le_rfl le_rfl idealSpan_48.1).1 (hPowEqLeRfl_12.trans hPowBound_162)
            (addBound_400 (by positivity) hPowIdentity_303 hTr memSpanPair hHH)
        · exact up (inlConditionLeValue hrep heightLeFinrank hCardUnionLe_6 hAddIdentity_329 (minLeMax_2 u hu).2).1 (hPowEqLeRfl_13.trans hPowBound_162)
            (addBound_379 (by positivity) hPowIdentity_487 (by positivity) hPowIdentity_303 memSpanPair hHH)
  have hCardUnionLe_2 : ∀ b, 𝓑.s b ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hCardUnionLe_5 : ∀ b, 𝓑.D (𝓑.s b) ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => 𝓑.D (𝓑.s a)) (Finset.mem_univ b)))
  have hMemUnionRightIdentity_3 : ∀ f ∈ toAffinePoint_50, f ∈ Ψ := fun f hf => by
    rw [hΨ]
    exact Finset.mem_union_right _ hf
  have hCardUnionLe_3 : 𝓑.t ∈ Ψ := hMemUnionRightIdentity_3 _ (by
    rw [hMulLeLam]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have hMapNeZeroIffDistinct_3 : ∀ f ∈ toAffinePoint_50, f ≠ 0 := by
    intro f hf
    rw [hMulLeLam] at hf
    rcases Finset.mem_union.1 hf with hf | hf
    · intro h0
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (hInlConditionDistinct f hf).1 (by rw [h0, map_zero])
      · exact hCardUnionLe f hf (by rw [h0, map_zero])
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      rcases Finset.mem_union.1 hu with hu | hu
      · exact (hInlConditionDistinct u hu).1
      · exact hCardUnionLe u hu
  have hq : ∀ {u : P.L}, QuotOfSize 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u →
      QuotOfSize (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u :=
    fun h => quotOfSize cardUnionLe (by omega) _ h
  have hCardUnionLe_7 : ∀ i f (hf : f ∈ Ψ),
      QuotOfSize 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) (P.x (.inr i) f) := by
    intro i f hf
    have h := (quotOfSize_16 cardUnionLe (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩))).1
    simp only [hMem_55] at h
    exact h
  have hqt : ∀ i l, QuotOfSize 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) := by
    intro i l
    have h := (quotOfSize_16 cardUnionLe (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, hCardUnionLe_3⟩)) (l, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, hCardUnionLe_3⟩))).2.1
    simp only [hMem_55] at h
    exact h
  have hPowIdentity_65 := hgvImpl F K heightLeFinrank.aevalEqAlgebraMap 𝓑 M P j
  have hLaurentSeriesIdentity : dt ≠ 0 := by
    intro h0
    have hinv : (Matrix.of fun b c => inlIdentity P (.inr (j c)) b)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [show (Matrix.of fun b c => inlIdentity P (.inr (j c)) b).det = 0 from h0]; exact not_isUnit_zero)
    apply hPowIdentity_65.1 a₀ o ho
    simp only [subalgebraOpensDualNumber, matrixInlIdentity, hinv, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have hByIdentity_132 := quotOfSizeNotMemInsert cardUnionLe P j o a₀ a₁ Φ
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, hCardUnionLe_2 b⟩))
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, hCardUnionLe_5 b⟩)) (fun b => hMem_55 _ _) (fun b => hMem_55 _ _) ho hLaurentSeriesIdentity
    hPowIdentity_65.1
  have hnr : ∀ i, i ∉ insert o (Set.range j) → i ∉ Set.range j := fun i hi h => hi (Set.mem_insert_of_mem _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have hCardEqCardInsertLe : fixInProof_5.card ≤ finiteSet_11.card + 1 := Finset.card_insert_le _ _
    have hCardEqBy_121 : toAffinePoint_50.card ≤ 2 * (finiteSet_2.card + fixInProof_5.card) := by
      rw [hMulLeLam]
      have h1 := Finset.card_union_le finiteSet_2 fixInProof_5
      have h2 : ((finiteSet_2 ∪ fixInProof_5).image 𝓑.D).card ≤ (finiteSet_2 ∪ fixInProof_5).card := Finset.card_image_le
      have h3 := Finset.card_union_le (finiteSet_2 ∪ fixInProof_5) ((finiteSet_2 ∪ fixInProof_5).image 𝓑.D)
      omega
    have hCardEqBy_22 : Ψ.card ≤ 2 * Fintype.card 𝓑.CardCarrier + toAffinePoint_50.card := by
      rw [hΨ]
      have h1 : (Finset.univ.image 𝓑.s).card ≤ Fintype.card 𝓑.CardCarrier :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h2 : (Finset.univ.image fun a => 𝓑.D (𝓑.s a)).card ≤ Fintype.card 𝓑.CardCarrier :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h3 := Finset.card_union_le (Finset.univ.image 𝓑.s) (Finset.univ.image fun a => 𝓑.D (𝓑.s a))
      have h4 := Finset.card_union_le (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) toAffinePoint_50
      omega
    have hUc : U.card ≤ Fintype.card M * toAffinePoint_50.card + Fintype.card M * Fintype.card M + 2 +
        Fintype.card M + Fintype.card M + Fintype.card M + Fintype.card 𝓑.CardCarrier * Fintype.card M := by
      have c1 : ((Finset.univ ×ˢ toAffinePoint_50).image fun p : M × K => P.x (.inr p.1) p.2).card ≤
          Fintype.card M * toAffinePoint_50.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_univ])
      have c2 : ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
          P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t).card ≤ Fintype.card M * Fintype.card M :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_prod]))
      have c3Impl : ({1, dt} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have ofNatCond : ∀ φ : M → P.L,
          ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image φ).card ≤ Fintype.card M :=
        fun φ => Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))
      have dvdRflMk : ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image
          fun p : 𝓑.CardCarrier × M => subalgebraOpensDualNumber P j p.1 p.2).card ≤ Fintype.card 𝓑.CardCarrier * Fintype.card M :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])))
      rw [hU]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ dvdRflMk)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (ofNatCond _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (ofNatCond _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (ofNatCond _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ c3Impl)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have hCardEqBy_112 : 𝒰.card ≤ finiteSet_8.card + finiteSet_7.card + U.card := by
      rw [h𝒰]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSc : S.card ≤ Sc.card + submoduleInProof_32.card + S₀.card + 1 := by
      rw [hS]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_singleton _).le)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hCardIdentity_13 : Fintype.card M * toAffinePoint_50.card ≤ G^[110] (g + k) * (6 * G^[110] (g + k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hMulEqOne_2 : Fintype.card M * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hIM : Fintype.card 𝓑.CardCarrier * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : G^[110] (g + k) * G^[110] (g + k) = G^[110] (g + k) ^ 2 := (sq _).symm
    nlinarith
  ·
    intro f
    induction f using Fin.addCases with
    | left f₁₂ =>
      induction f₁₂ using Fin.addCases with
      | left f₁ =>
        rw [castAddCard]
        exact inlCondition_8 (hΦ₁ f₁) (hPowEqLeRfl_21.trans hPowBound_162) (addBound_400 (by positivity) hPowIdentity_695 hTr memSpanPair hHH) hPowIdentity_874 hH
      | right f₂ =>
        rw [castAddCard_2]
        exact inlCondition_8 (hΦ₂ f₂) hPowEqLeRfl_11 (addBound_400 (by positivity) hPowIdentity_863 hTr hH le_rfl) hPowIdentity_874 hH
    | right f₃ =>
      have e : Φ (Fin.natAdd (n₁ + n₂) f₃) = (Ψ.equivFin.symm f₃ : K) := natAddInProof_6 f₃
      rw [e]
      exact hInlConditionEqBy_2 _ (Ψ.equivFin.symm f₃).2
  ·
    intro u hu
    rw [h𝒰] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · refine ⟨(hUNeQuotOfSize_2 u hu).1, quotOfSize cardUnionLe (show G^[99] g ≤ G' (g + k) by omega) _
          (quotOfSize_11 cardUnionLe _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.castAdd n₂ p.2)))
            (fun p => by simp only [castAddCard]) (hUNeQuotOfSize_2 u hu).2)⟩
      · refine ⟨(hUNeQuotOfSize u hu).1, quotOfSize cardUnionLe (show G^[99] (g + k) ≤ G' (g + k) by omega) _
          (quotOfSize_11 cardUnionLe _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.natAdd n₁ p.2)))
            (fun p => by simp only [castAddCard_2]) (hUNeQuotOfSize u hu).2)⟩
    · rw [hU] at hu
      have hqf := fun {v : P.L} (h : QuotOfSize (hcoverInProof (Fintype.card 𝓑.CardCarrier))
          (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) v) =>
        quotOfSize cardUnionLe hCardEqBy_106 _ h
      rcases Finset.mem_union.1 hu with hu | h7
      · rcases Finset.mem_union.1 hu with hu | h6Impl
        · rcases Finset.mem_union.1 hu with hu | h5
          · rcases Finset.mem_union.1 hu with hu | h4
            · rcases Finset.mem_union.1 hu with hu | h3
              · rcases Finset.mem_union.1 hu with h1 | h2
                · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 h1
                  have hf := (Finset.mem_product.1 hp).2
                  exact ⟨(map_ne_zero (P.x (.inr i))).2 (hMapNeZeroIffDistinct_3 f hf), hq (hCardUnionLe_7 i f (hMemUnionRightIdentity_3 f hf))⟩
                · obtain ⟨⟨i, l⟩, hp, rfl⟩ := Finset.mem_image.1 h2
                  have hilImpl : i ≠ l := (Finset.mem_filter.1 hp).2
                  refine ⟨fun h0 => ?_, hq (hqt i l)⟩
                  have hmem := hdiff i l (Ne.symm hilImpl)
                  rcases Finset.mem_union.1 hmem with hm | hm
                  · exact (hT.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
                  · exact (hT'.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
              · rcases Finset.mem_insert.1 h3 with rfl | h3
                · exact ⟨one_ne_zero, hq (quotOfSize_16 cardUnionLe _ (o, Fin.natAdd (n₁ + n₂)
                    (Ψ.equivFin ⟨_, hCardUnionLe_3⟩)) (o, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, hCardUnionLe_3⟩))).2.2⟩
                · rw [Finset.mem_singleton.1 h3]
                  exact ⟨hLaurentSeriesIdentity, hqf hByIdentity_132.1⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h4
              have hi' := (Finset.mem_filter.1 hi).2
              refine ⟨?_, hqf (hByIdentity_132.2.2 i hi').1⟩
              simp only [matrixIdentity_3]
              exact div_ne_zero (div_ne_zero (hPowIdentity_65.1 _ _ (hnr i hi')) (hPowIdentity_65.1 _ _ ho))
                (div_ne_zero (hPowIdentity_65.1 _ _ (hnr i hi')) (hPowIdentity_65.1 _ _ ho))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h5
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨fun h0 => ?_, hqf (hByIdentity_132.2.2 i hi').2.1⟩
            apply (hPowIdentity_65.2 o ho a₀ a₁ ha i hi').1
            simp only [valuationIdentity_5, h0, zero_div]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h6Impl
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨(hPowIdentity_65.2 o ho a₀ a₁ ha i hi').1, hqf (hByIdentity_132.2.2 i hi').2.2⟩
      · obtain ⟨⟨a, i⟩, hp, rfl⟩ := Finset.mem_image.1 h7
        have hi' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
        exact ⟨hPowIdentity_65.1 a i hi', hqf (hByIdentity_132.2.1 a i hi')⟩
  ·
    intro c hc
    rw [hS] at hc
    have hPowIdentity_797 : ((G^[110] (g + k) : ℕ) : ℝ) ≤ G' (g + k) := by exact_mod_cast hMulEqLeMulOfOneLeRight_3
    have hMemFilterIdentity : (1 : ℝ) ≤ 1 + H := by linarith
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_union.1 hc with hc | hc
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact ⟨(hHcBound c hc).1, (hHcBound c hc).2.trans
            (mul_le_mul_of_nonneg_right (hPowIdentity_695.trans hPowIdentity_797) (by linarith))⟩
        · exact ⟨(hCNeAdd c hc).1, (hCNeAdd c hc).2.trans
            (mul_le_mul (hPowIdentity_303.trans hPowIdentity_797) (by linarith) (by linarith) (by positivity))⟩
      · exact ⟨(hCardIdentity_4 c hc).1, (hCardIdentity_4 c hc).2.trans
          (mul_le_mul (hPowIdentity_695.trans hPowIdentity_797) (by linarith) (by linarith) (by positivity))⟩
    · rw [Finset.mem_singleton.1 hc]
      refine ⟨Nat.cast_ne_zero.2 (by omega), (abcStatementLeN N).trans ?_⟩
      have hLogBound : (N : ℝ) ≤ G' (g + k) := by exact_mod_cast cardInProof_125.trans hMulEqLeMulOfOneLeRight_3
      have : (0 : ℝ) ≤ G' (g + k) := by positivity
      nlinarith
  ·
    have hnatImpl : G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) ≤ G' g := by
      have hm : Λ.card * G (G^[99] g) ≤ G^[110] g * G^[110] g :=
        Nat.mul_le_mul (by omega) hPowEqBy_798
      have hsq : G^[110] g * G^[110] g = G^[110] g ^ 2 := (sq _).symm
      have hPowEqLeSelfPow_28 : G^[110] g ≤ G^[110] g ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have hBe : B.encard ≤ ((G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) : ℕ) : ℕ∞) := by
      rw [hB]
      push_cast
      refine (Set.encard_union_le _ _).trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hB₁ hB₂)) hEncardLePow)) ?_)
      refine (Finset.set_encard_biUnion_le Λ pointsInProof_18).trans ?_
      refine (Finset.sum_le_sum fun f hf => hMem_39 f hf).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hBe.trans (by exact_mod_cast hnatImpl)

end Corollaries.Curves.EncardOneLeTwoPowTheory

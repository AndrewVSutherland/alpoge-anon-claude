module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
import P.DiophantineApplications.PlaneModelHeights.Empty
import P.DiophantineApplications.PlaneModelHeights.ContentNatDegreePrimPart

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData
open LiftCondition_41

theorem liftCondition_89 : LiftCondition_41 := by
  intro hvalImpl hspanImpl G G' hlift hrep hdata hcover hSumEqZero N Q err hSLeUniv F K _ _ _ _ P t₀ y₀ g g' hK hgen hmodImpl hdegImpl
    hgg' hQ
  classical
  have hG := hlift.1
  set H := height P with hPInProof_3
  have hH0 : 0 ≤ H := heightNonneg_4 P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, heightLeFinrank, hHdataLeRfl, hHdataLeRfl_2⟩ := hdata F K P t₀ y₀ g H hK hmodImpl hdegImpl le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, powerSeriesCoeff_13, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ heightLeFinrank
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set gBImpl := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := xLeAdd_3 hH₁ (oneBound_190 hG g₁)
  have hAlgebraMapSubalgebraEnd : H₂ ≤ H₃ := xLeAdd_3 (hH₁.trans hH₂) (oneBound_190 hG g₂)
  have hOneBoundIdentity_5 : H₃ ≤ H₄ := xLeAdd_3 ((hH₁.trans hH₂).trans hAlgebraMapSubalgebraEnd) (oneBound_190 hG g₃)
  have hAddBoundIdentity_3 : g₁ ≤ g₂ := addBound_9 hG g₁
  have hHGG : g₂ ≤ g₃ := addBound_9 hG g₂
  have hAddBoundIdentity_7 : g₃ ≤ g₄ := addBound_9 hG g₃
  have hIdealEqBy_5 := heightLeFinrank.model
  have hDt : 𝓑.D 𝓑.t = 1 := 𝓑.hOneIdentity
  obtain ⟨-, hDegreeLeDegree⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ hIdealEqBy_5 hDt (degreeLe heightLeFinrank.degree hAddBoundIdentity_3)
    (heightLeFinrank.height_le.trans hH₂)
  obtain ⟨-, hHeightLe_26⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ hIdealEqBy_5 hDt
    (degreeLe heightLeFinrank.degree (hAddBoundIdentity_3.trans hHGG)) ((heightLeFinrank.height_le.trans hH₂).trans hAlgebraMapSubalgebraEnd)
  obtain ⟨hHeightLe_27, hHeightLe_25⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ hIdealEqBy_5 hDt
    (degreeLe heightLeFinrank.degree ((hAddBoundIdentity_3.trans hHGG).trans hAddBoundIdentity_7)) (((heightLeFinrank.height_le.trans hH₂).trans hAlgebraMapSubalgebraEnd).trans hOneBoundIdentity_5)
  obtain ⟨hli, -, hgleImpl, -, -⟩ := hspanImpl F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans hgleImpl))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have hRangeIdentity_4 : 𝓑.D r ≠ 0 := valueNeZero_255 hK 𝓑.D hDt (transcendentalInProof_32 hK hli ha)
  have hMulEqAddBound_2 : 2 * g₁ ≤ g₂ := (addBound_114 hG g₁).trans' (Nat.le_succ _)
  have hInlConditionIdentity_5 : ∀ a, InlCondition F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := heightLeFinrank.cardBound_5 a.1
    have := inlCondition_4 (hH₁) (heightLeFinrank.basis a.1).2 (a.2 : ℕ)
    exact inlCondition this (by omega) hH₂
  have hInlConditionIdentity : InlCondition F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (hDegreeLeDegree s₀ s₀ (hInlConditionIdentity_5 a₀) (hInlConditionIdentity_5 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have hInlConditionIdentity_6 : InlCondition F 𝓑.t y₁ g₄ H₄ r :=
    (hHeightLe_26 s₁ s₀⁻¹ (inlCondition (hInlConditionIdentity_5 a₁) hHGG hAlgebraMapSubalgebraEnd) hInlConditionIdentity).1 _ (Or.inr (Or.inl rfl))
  have hOneBoundIdentity_11 : 1 ≤ g₄ := oneBound_190 hG g₃
  have hHeightLe_2 : 0 ≤ H₄ := ((hH₁.trans hH₂).trans hAlgebraMapSubalgebraEnd).trans hOneBoundIdentity_5
  have hlev : ∀ f, InlCondition F 𝓑.t y₁ g₁ H₁ f → InlCondition F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    inlCondition hf ((hAddBoundIdentity_3.trans hHGG).trans hAddBoundIdentity_7) ((hH₂.trans hAlgebraMapSubalgebraEnd).trans hOneBoundIdentity_5)
  set ValuationCondition : Set (pointsImpl F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, valueImpl O (𝓑.ω l) ≠ 0 ∧ valueImpl O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (valueImpl O 𝓑.t) ≠ 0 ∧ valueImpl O s₀ ≠ 0 ∧
    ht (valueImpl O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (valueImpl O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (valueImpl O b) ≤ G g₄ * (1 + H₄ + ht (valueImpl O 𝓑.t))} with filterInProof_55
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have hUnivGtGood : ValuationConditionᶜ.encard ≤ β := by
    have hc2Impl : ∀ a, InlCondition F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : pointsImpl F K | valueImpl O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((hHeightLe_25 a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, InlCondition F 𝓑.t y₁ g₄ H₄ a → InlCondition F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : pointsImpl F K | (G g₄ : ℝ) * (1 + H₄ + ht (valueImpl O a)) < ht (valueImpl O b)}.encard ≤ G g₄ :=
      fun a b ha hb hDa => (hHeightLe_25 a b ha hb).2.2 hDa
    have hInlConditionIdentity_4 : ∀ a, InlCondition F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      inlCondition (hInlConditionIdentity_5 a) (hHGG.trans hAddBoundIdentity_7) (hAlgebraMapSubalgebraEnd.trans hOneBoundIdentity_5)
    have hrtImpl : InlCondition F 𝓑.t y₁ g₄ H₄ 𝓑.t := inlCondition_15 hOneBoundIdentity_11 hHeightLe_2
    have hryImpl : InlCondition F 𝓑.t y₁ g₄ H₄ y₁ := inlCondition_9 hOneBoundIdentity_11 hHeightLe_2
    have hSumNonnegIdentity_2 : 𝓑.D 𝓑.t ≠ 0 := by rw [hDt]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← hIdealEqBy_5.natDegree_eq]
      exact heightLeFinrank.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := matrixNeZero_13 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (Arithmetic.CurveFunctionFields.CharZeroCorollariesCondition.detLeCard_4 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact Arithmetic.CurveFunctionFields.CharZeroCorollariesCondition.tableLeMul 𝓑 heightLeFinrank.cardBound_5 l l' 0
    have hroots : {O : pointsImpl F K | p.eval (valueImpl O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : pointsImpl F K | p.eval (valueImpl O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : pointsImpl F K | valueImpl O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : pointsImpl F K | valueImpl O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (hvalImpl F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, InlCondition F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ InlCondition F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨hlev _ (heightLeFinrank.basis l).1, hlev _ (heightLeFinrank.basis l).2⟩
    have hValueNeZero_18 : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have hDualDistinct : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.traceEqRepr l l
      simp [h] at this
    have extInProof : (⋃ l, {O : pointsImpl F K | valueImpl O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => hc2Impl _ (hbasis l).1 (hValueNeZero_18 l)).trans ?_
      simp
    have hU2Impl : (⋃ l, {O : pointsImpl F K | valueImpl O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => hc2Impl _ (hbasis l).2 (hDualDistinct l)).trans ?_
      simp
    set B1Impl := {O : pointsImpl F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set MatrixDetCondition := {O : pointsImpl F K | p.eval (valueImpl O 𝓑.t) = 0}
    set MvPowerSeriesMonomialCondition := {O : pointsImpl F K | valueImpl O s₀ = 0}
    set IntermediateFieldFiniteDimensional_3 := {O : pointsImpl F K | (G g₄ : ℝ) * (1 + H₄ + ht (valueImpl O r)) < ht (valueImpl O 𝓑.t)}
    set C : K → Set (pointsImpl F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (valueImpl O 𝓑.t)) < ht (valueImpl O b)}
    have hsub : ValuationConditionᶜ ⊆ B1Impl ∪ (⋃ l, {O : pointsImpl F K | valueImpl O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : pointsImpl F K | valueImpl O (𝓑.dual l) = 0}) ∪ MatrixDetCondition ∪ MvPowerSeriesMonomialCondition ∪ IntermediateFieldFiniteDimensional_3 ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6Impl⟩, h7⟩, h8Impl⟩, h9Impl⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 h6Impl, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 h8Impl
      · exact not_lt.1 h9Impl
    have key : ∀ (s t : Set (pointsImpl F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have e4 := hc2Impl s₀ (hInlConditionIdentity_4 a₀) hs₀
    have e5 := hc3 r 𝓑.t hInlConditionIdentity_6 hrtImpl hRangeIdentity_4
    have e7Impl := hc3 𝓑.t y₁ hrtImpl hryImpl hSumNonnegIdentity_2
    have e8 := hc3 𝓑.t t₀ hrtImpl (hlev _ hHdataLeRfl) hSumNonnegIdentity_2
    have intermediateFieldIndepConditionMap := hc3 𝓑.t y₀ hrtImpl (hlev _ hHdataLeRfl_2) hSumNonnegIdentity_2
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ hHeightLe_27 extInProof) hU2Impl) hroots) e4) e5) e7Impl) e8) intermediateFieldIndepConditionMap).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have h11Impl : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, h11Impl]
      omega
    exact_mod_cast hβ'
  set toAffinePoint_2 : Set (pointsImpl F K) := {O | G' g * (1 + H + e) < ht (valueImpl O t₀) + ht (valueImpl O y₀)} with cardCondition_62
  by_contra hbig
  rw [not_le] at hbig
  set T := toAffinePoint_2 ∩ ValuationCondition with hT
  have hcountImpl : G (gBImpl + N g') + β ≤ G' (g + N g') ∧ G gBImpl ≤ g' ∧ 64 * (1 + G (g₄ + gBImpl)) ^ 8 ≤ G' g := by
    have hle := addBound_9 hG
    have h2 := addBound_114 hG
    have hmono := hG.1
    have e4 : g₄ = G^[4] g := rfl
    have hgB : gBImpl ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have h6Impl : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have h9Impl : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have h10Impl := Nat.le_mul_self g₃
        rw [h9Impl]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have hCardIdentity_13 : G (g₄ + gBImpl) ≤ G^[6] g := by
      have : g₄ + gBImpl ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + gBImpl) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have hPowEqPowSucc_5 : 9 ≤ G (g₄ + gBImpl) := by
      have := powLePowLeftPowLePowRightLe hG (b := g₄ + gBImpl) (by omega)
      omega
    have hPowEqLeTrans_5 : ∀ b, G^[7] b ≤ G' b := fun b => (powBoundInProof_6 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have hgcImpl : g ≤ c := Nat.le_add_right _ _
      have frameInProof_8 : gBImpl ≤ G^[4] c := hgB.trans ((hmono.iterate 4) hgcImpl)
      have extInProof_11 : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (powBoundInProof_6 hG c (Nat.zero_le 4))
      have hs : gBImpl + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have hMap_14 : G (gBImpl + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have decayLog : 27 ≤ G g₄ := powLePowLeftPowLePowRightLe hG (by have := powLePowLeftPowLePowRightLe hG (b := g₃ + 1) (by omega); omega)
        have hHeightLe_17 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have toIntegerInProof := powBoundInProof_552 (G g₄) (by omega)
        have mvPolynomialInProof_45 := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left hHeightLe_17 3
          have h8Impl : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ hHeightLe_17
          have h9Impl : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have h10Impl : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have h11Impl : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [h11Impl]
          linarith
        have h6Impl : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) hgcImpl
        exact hb.trans (toIntegerInProof.trans (mvPolynomialInProof_45.trans h6Impl))
      have h7 := h2 (G^[6] c)
      have h8Impl : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := hPowEqLeTrans_5 c
      omega
    · have : G gBImpl ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := powBoundInProof_6 hG g (by norm_num)
      have := hPowEqLeTrans_5 g
      omega
    · have h1 := tagLePow _ hPowEqPowSucc_5
      have h3 := hG.2 (G (g₄ + gBImpl))
      have h4 : G (G (g₄ + gBImpl)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono hCardIdentity_13
      have := hPowEqLeTrans_5 g
      omega
  have hTcard : (G (gBImpl + N g') : ℕ∞) < T.encard := by
    have h1 : toAffinePoint_2.encard ≤ T.encard + ValuationConditionᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ ValuationCondition
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (gBImpl + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast hcountImpl.1
    exact absurd ((hbig.trans_le h1).trans_le ((add_le_add hle hUnivGtGood).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with imageInProof_23
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ InlCondition F 𝓑.t y₁ gBImpl H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (powerSeriesCoeff_13 u hu).1 (by rw [h0, map_zero]), inlCondition (powerSeriesCoeff_13 u hu).2 (by omega) hAlgebraMapSubalgebraEnd⟩
    · obtain ⟨v, hvImpl, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(powerSeriesCoeff_13 v hvImpl).1, inlCondition ((hDegreeLeDegree v v (powerSeriesCoeff_13 v hvImpl).2 (powerSeriesCoeff_13 v hvImpl).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have hCardEqCardUnionLe_2 : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have hcardB : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ gBImpl := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, logHeightLeFinrank, hz, hsmImpl⟩ := hSumEqZero N Q err hSLeUniv F K P₁ 𝓑.t y₁ 𝓑.D gBImpl g' H₃ Empty Unit 𝒰
    (emptyInProof_2 𝓑.D) Empty.elim Subtype.val 𝒰 S T hIdealEqBy_5 hDt (degreeLe heightLeFinrank.degree (by omega))
    ((heightLeFinrank.height_le.trans hH₂).trans hAlgebraMapSubalgebraEnd) (fun j => j.elim) hcardB
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, quotOfSize_8 (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans hAlgebraMapSubalgebraEnd⟩) hcountImpl.2.1 hQ hTcard
  obtain ⟨⟨hOL, hHeightLe_24⟩, hΦ, -⟩ := hx ()
  set O := x () with latticeInProof_22
  obtain ⟨⟨hOMembership_3, hyO, hHeightLe_21⟩, hAddIdentity_23, hDetEqUnivMembership, hHeightLe_19, hτ, hb⟩ := hHeightLe_24
  obtain ⟨powerSeriesCoeff_15, hPowerSeriesIdentity_5, hHeightLe_28, hMemOrInvMemIdentity⟩ := (hvalImpl F K).1 O
  have hHeightLe_13 : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have hzval : ∀ f ∈ O.1, z.val f = valueImpl O f := fun f hf => (logHeightLeFinrank.mem (Sum.inr ()) f hf).2
  have hValueDistinct_2 : ∀ u ∈ Ξ, valueImpl O u ≠ 0 ∧ valueImpl O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨hzval u (hHeightLe_13 u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      hzval _ (hHeightLe_13 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have hDualIdentity_8 : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨fMembership_10 (hAddIdentity_23 l).1, fMembership_10 (hAddIdentity_23 l).2⟩
  have hMulMemIdentity_10 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem hOMembership_3 _) (hDualIdentity_8 a.1).2
  have hHeightLe_14 := hMulMemIdentity_10 a₀
  have hHeightLe_9 : s₀⁻¹ ∈ O.1 := hMemOrInvMemIdentity s₀ hHeightLe_19
  have hAbsoluteValueIdentity : valueImpl O r = valueImpl O s₁ / valueImpl O s₀ := by
    rw [hr, valueIdentity_9 hPowerSeriesIdentity_5 (hMulMemIdentity_10 a₁) hHeightLe_9, valueIdentity_8 hPowerSeriesIdentity_5 hHeightLe_14 hHeightLe_9 hs₀, div_eq_mul_inv]
  have hCardEqBy_8 : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ valueImpl O (𝓑.D u / u) = valueImpl O (𝓑.D u) / valueImpl O u := by
    intro u hu
    have hUMemO := hHeightLe_13 u (Finset.mem_union_left _ hu)
    have hMemUnionRightIdentity := hHeightLe_13 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have hUnitsIdentity := hMemOrInvMemIdentity u (hValueDistinct_2 u hu).1
    have hu0 : u ≠ 0 := fun h0 => (powerSeriesCoeff_13 u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hMemUnionRightIdentity hUnitsIdentity, ?_⟩
    rw [div_eq_mul_inv, valueIdentity_9 hPowerSeriesIdentity_5 hMemUnionRightIdentity hUnitsIdentity, valueIdentity_8 hPowerSeriesIdentity_5 hUMemO hUnitsIdentity hu0, div_eq_mul_inv]
  set H' := ht (valueImpl O 𝓑.t) + ht (valueImpl O y₁) + ∑ l, (ht (valueImpl O (𝓑.ω l)) + ht (valueImpl O (𝓑.dual l)))
  have hValueBound : ∀ l, ht (valueImpl O (𝓑.ω l)) + ht (valueImpl O (𝓑.dual l)) ≤
      ∑ l, (ht (valueImpl O (𝓑.ω l)) + ht (valueImpl O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (valueImpl O (𝓑.ω l)) + ht (valueImpl O (𝓑.dual l)))
      (fun _ _ => add_nonneg (valueNonneg_178 _) (valueNonneg_178 _)) (Finset.mem_univ l)
  have hAIdentity_2 : MvPolynomialLenData 𝓑 y₁ H' O := by
    refine ⟨hHeightLe_21, hDetEqUnivMembership, fun f hf => ?_⟩
    have h0 := valueNonneg_178 (valueImpl O 𝓑.t)
    have h1 := valueNonneg_178 (valueImpl O y₁)
    have h2 : 0 ≤ ∑ l, (ht (valueImpl O (𝓑.ω l)) + ht (valueImpl O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (valueNonneg_178 _) (valueNonneg_178 _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨hOMembership_3, by linarith⟩
    · exact ⟨hyO, by linarith⟩
    · have := hValueBound l
      have := valueNonneg_178 (valueImpl O (𝓑.dual l))
      exact ⟨(hDualIdentity_8 l).1, by linarith⟩
    · have := hValueBound l
      have := valueNonneg_178 (valueImpl O (𝓑.ω l))
      exact ⟨(hDualIdentity_8 l).2, by linarith⟩
  have hcov := hloc O H' hAIdentity_2 fun u hu => (hValueDistinct_2 u hu).1
  set E := (G gBImpl : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (valueImpl (x i) 𝓑.t) + ht (valueImpl (x i) y₁))) / (g' + 1) + e
    with hE
  have hsmImpl_2 := hsmImpl (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(powerSeriesCoeff_13 u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have polynomialPadicAlgCl_2 := logBound_447 Ξ (valueImpl O) (fun k => valueImpl O (𝓑.D k)) S (G g₁) E (x₁ := valueImpl O s₁)
    (x₂ := valueImpl O s₀) hHeightLe_19 hValueDistinct_2
    (fun w ν hν hLogHeightEqSumNonneg => by
      obtain ⟨u, hu, hbdImpl⟩ := (hcov w).1 ν hν hLogHeightEqSumNonneg
      exact ⟨u, hu, by rw [← (hCardEqBy_8 u hu).2]; exact hbdImpl a₁, by rw [← (hCardEqBy_8 u hu).2]; exact hbdImpl a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, hbdImpl⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (hbdImpl a₁ a₁).1, (hbdImpl a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := hsmImpl_2 (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (logHeightLeFinrank.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [hzval _ (hHeightLe_13 _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = valueImpl O (𝓑.D k) / valueImpl O k := fun k hk => by
        rw [← (hCardEqBy_8 k hk).2]
        exact hzval _ (hCardEqBy_8 k hk).1
      have ha' : (fun v => valueImpl O (𝓑.D (a v)) / valueImpl O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => valueImpl O (𝓑.D (b w)) / valueImpl O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← hAbsoluteValueIdentity] at polynomialPadicAlgCl_2
  have hunit : ∑ i : Unit, (ht (valueImpl (x i) 𝓑.t) + ht (valueImpl (x i) y₁)) = ht (valueImpl O 𝓑.t) + ht (valueImpl O y₁) := by
    simp [latticeInProof_22]
  rw [hE, hunit] at polynomialPadicAlgCl_2
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + gBImpl) with hMdefImpl
  have hmonImpl := hG.1
  have hGLeM : ∀ b, b ≤ g₄ + gBImpl → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast hmonImpl hb
  have hAddBoundIdentity_9 : g ≤ g₁ := addBound_9 hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := hcountImpl.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast hcountImpl.2.2
  exact liftCondition_123 (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (mvPolynomialInProof_61 := G g₄) (existsSingle_2 := G gBImpl)
    (Nat.cast_nonneg _) hH0 he0
    ⟨Nat.cast_nonneg _, hGLeM _ (by omega)⟩ ⟨Nat.cast_nonneg _, hGLeM _ (by omega)⟩
    ⟨Nat.cast_nonneg _, hGLeM _ (by omega)⟩ ⟨Nat.cast_nonneg _, hGLeM _ (by omega)⟩
    ⟨Nat.cast_nonneg _, hGLeM _ (by omega)⟩ ⟨Nat.cast_nonneg _, hGLeM _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => valueNonneg_178 _) (valueNonneg_178 _) (valueNonneg_178 _) (valueNonneg_178 _) polynomialPadicAlgCl_2 hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) hOL

end Corollaries.Curves

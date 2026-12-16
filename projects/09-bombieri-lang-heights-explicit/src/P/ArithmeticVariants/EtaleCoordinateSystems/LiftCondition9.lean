module
public import P.ArithmeticVariants.EtaleCoordinateSystems.Subst
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

private theorem boundedDegree {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptionalInProof {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, boundedDegree h hb, hz⟩

private theorem boundedDegree_132 {σ : Type} {S : MvPolynomialSmallAevalIsLeftData σ} {g g' : ℕ} (h : g ≤ g') (hS : S.CardNatAbsCondition g) : S.CardNatAbsCondition g' :=
  ⟨hS.1.trans h, fun j => boundedDegree h (hS.2.1 j), fun i => boundedDegree h (hS.2.2 i)⟩

private theorem hXSized {X : EtaleCoordinates} {g g' : ℕ} (h : g ≤ g') (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => exceptionalInProof h (hX.size.1 j), fun l => exceptionalInProof h (hX.size.2.1 l),
    fun i => exceptionalInProof h (hX.size.2.2 i)⟩

private theorem mulLeMulOfNonnegRight_2 {X : EtaleCoordinates} {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (hJImpl : 0 ≤ J) (hX : X.EtaleCoordinatesCondition_2 g J) :
    X.EtaleCoordinatesCondition_2 g₁ J := by
  have hg : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hJImpl
  exact ⟨fun l => (hX.1 l).trans hg, fun i => (hX.2 i).trans hg⟩

private theorem inlExceptional {X : EtaleCoordinates} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.SystemLeadCondition_3 e r) :
    X.SystemLeadCondition_3 e' r' := by
  unfold EtaleCoordinates.SystemLeadCondition_3 at h ⊢
  rcases h with h | ⟨H, h0, hd, hc, hz⟩
  · exact Or.inl (exceptionalInProof he h)
  · exact Or.inr ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem heightNonneg (x : ℚ) : 0 ≤ ht x := by unfold ht; positivity

private theorem addBound_689 {q e m N J s : ℝ} (hN : 0 < N) (hNLeJ : N ≤ J) (hs : s * N ≤ m * J)
    (hq : 0 < q) (he : 0 ≤ e) (hA : q * e * (m + 1) ≤ N) : e * (1 + s) ≤ J / q := by
  rw [le_div_iff₀ hq]
  have hJImpl : 0 ≤ J := hN.le.trans hNLeJ
  have h1 : e * (1 + s) * q * N ≤ J * N :=
    calc e * (1 + s) * q * N = q * e * (N + s * N) := by ring
      _ ≤ q * e * (J + m * J) := mul_le_mul_of_nonneg_left (add_le_add hNLeJ hs) (by positivity)
      _ = q * e * (m + 1) * J := by ring
      _ ≤ N * J := mul_le_mul_of_nonneg_right hA hJImpl
      _ = J * N := mul_comm _ _
  exact le_of_mul_le_mul_right h1 hN

private def sqrtBound (G : ℕ → ℕ) (g i : ℕ) : ℕ := (G^[3])^[i] g

private theorem monotoneSqrtBound {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) : Monotone (sqrtBound G g) :=
  monotone_nat_of_le_succ fun n => by
    simp only [sqrtBound, Function.iterate_succ_apply']
    exact hG.bLePow 3 _

private theorem sqrtBoundLeJump {G : ℕ → ℕ} (hG : ValuationCondition G) {g i : ℕ} (d : ℕ) (hi : i ≤ g) :
    G^[99] (sqrtBound G g i + d) ≤ jump G (g + d) := by
  refine hG.powLeEffectiveForm (x := fun j => sqrtBound G g j + d) ?_ (hG.bLePow 99 (g + d)) fun j _ => ?_
  · have := hG.addLeMax 97 (g + d)
    omega
  · simp only [sqrtBound, Function.iterate_succ_apply']
    have h₁ : G^[3] ((G^[3])^[j] g) ≤ G^[3] ((G^[3])^[j] g + d) :=
      hG.powLeSize le_rfl (Nat.le_add_right _ _)
    have h₂ : d ≤ G^[3] ((G^[3])^[j] g + d) :=
      (Nat.le_add_left _ _).trans (hG.bLePow 3 _)
    exact hG.up (j := 99) (hG.add_memInProof h₁ h₂) (by norm_num)

theorem liftCondition_55 : LiftCondition_58 := by
  intro G G' hJImpl arithmeticEffectiveForm_62 hAddIdentity_69 X g g' J τ _ ω S c hX hT hτ hω hS hA hgg' iffInProof_2 hc
  have hG := hJImpl.1
  have hJ' : ∀ b, jump G b ≤ G' b := fun b => by simpa using hJImpl.2 b
  obtain ⟨d, rfl⟩ : ∃ d, g' = g + d := ⟨g' - g, by omega⟩
  have hJ0Impl : (0 : ℝ) ≤ J := (Nat.cast_nonneg _).trans iffInProof_2.1
  have hq : ((g + d : ℕ) : ℝ) + 1 ≤ G' (g + d) := by
    have := (hG.valuationStrictBound_2 (g + d)).trans_le ((hG.xLeJump _).trans (hJ' _))
    exact_mod_cast this
  have hN : (0 : ℝ) < G' (g + d) := lt_of_lt_of_le (by positivity) hq
  have finsuppSingle_53 : ∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c k) ≤ J := fun k =>
    (mul_le_mul_of_nonneg_right hq (heightNonneg _)).trans (hc k)
  suffices key : ∀ m i (S₁ : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (c₁ : S₁.γ → ℚ), S₁.U.card = m → S₁.U.card + i ≤ g →
      S₁.CardNatAbsCondition (sqrtBound G g i) → HermiteCondition X ω S₁ c₁ → S₁.T = S.T → (∀ k', ∃ k, c₁ k' = c k) →
      X.SystemLeadCondition_3 (G' g) (J / ((g + d : ℕ) + 1)) ∨ X.EtaleCoordinatesDerivationCondition_3 G ω g (G' g) J ∨
        ∃ (S' : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (c' : S'.γ → ℚ), S'.CardNatAbsCondition (G' g) ∧ HermiteCondition X ω S' c' ∧
          (∀ k, ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ J) ∧ S'.T.card < S.T.card from
    key _ 0 S c rfl (by simpa using (Finset.card_le_univ S.U).trans hS.1) hS hA rfl fun k => ⟨k, rfl⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i S₁ c₁ hm hi hS₁ hA₁ hT₁ hc₁
  set s := sqrtBound G g i with hs_defImpl
  have hgs : g ≤ s := monotoneSqrtBound hG g (Nat.zero_le i)
  have hsg : G^[99] s ≤ G' g := by
    have := sqrtBoundLeJump hG (g := g) (i := i) 0 (by omega)
    simpa using this.trans (hJ' g)
  set b := s + d with hcposInProof_3
  have hbg : G^[99] b ≤ G' (g + d) := (sqrtBoundLeJump hG d (by omega)).trans (hJ' _)
  have hsbImpl : s ≤ b := Nat.le_add_right _ _
  have hgb : g + d ≤ b := by omega
  have hnext : sqrtBound G g (i + 1) = G (G (G s)) := by
    simp only [sqrtBound, hs_defImpl, Function.iterate_succ_apply']
    rfl
  have h3 : G (G (G s)) ≤ G^[3] b := hG.powLeSize (i := 3) le_rfl hsbImpl
  have hG1Impl : G s ≤ G' g := (hG.powLeSize (i := 1) (j := 99) (by norm_num) le_rfl).trans hsg
  have hG2Impl : G (G s) ≤ G' g := (hG.powLeSize (i := 2) (j := 99) (by norm_num) le_rfl).trans hsg
  have hG3 : G (G (G s)) ≤ G' g := (hG.powLeSize (i := 3) (j := 99) (by norm_num) le_rfl).trans hsg
  have hDerivativeIdentity_2 : g ≤ G s := hgs.trans (hG.valuationStrictBound_2 s).le
  have infinitePlaceInProof_41 : G (G s + (g + d)) ≤ G' (g + d) := by
    have h₁ : G s ≤ G^[1] b := hG.powLeSize (i := 1) (j := 1) le_rfl hsbImpl
    have h₂ : g + d ≤ G^[1] b := hgb.trans (hG.bLePow 1 b)
    exact (hG.up (hG.powBoundInProof_4 (hG.add_memInProof h₁ h₂)) (by norm_num : 3 ≤ 99)).trans hbg
  have cardExpIdentity : card S₁.γ ≤ s := hS₁.1
  have hprodImpl : ((g + d : ℕ) + 1) * G (G (G s)) * (card S₁.γ + 1) ≤ G' (g + d) := by
    have hb1 : b + 1 ≤ G^[1] b := hG.valuationStrictBound_2 b
    have h₁ : (g + d) + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₂ : card S₁.γ + 1 ≤ G^[3] b := hG.up (le_trans (by omega) hb1) (by norm_num)
    have h₄ : ((g + d) + 1) * G (G (G s)) ≤ G^[4] b := hG.mulLeMax h₁ h3
    have h₅ : card S₁.γ + 1 ≤ G^[4] b := hG.up h₂ (by norm_num)
    exact (hG.up (hG.mulLeMax h₄ h₅) (by norm_num : 5 ≤ 99)).trans hbg
  have hXs : X.s + card τ ≤ G (G s) := by
    have h₁ : X.s ≤ s := (le_trans (by omega) hX.card_le).trans hgs
    have h₂ : X.s + card τ ≤ G^[1] s := hG.add_memInProof (i := 0) h₁ (hτ.trans hgs)
    exact h₂.trans (hG.valuationStrictBound_2 _).le
  obtain ⟨X', ε, hadj, hX', hAevalEqAlgebraMap_3, hLogIdentity_43, hswapInProof⟩ :=
    arithmeticEffectiveForm_62 X s τ ω S₁ c₁ (hXSized hgs hX) (hτ.trans hgs) hS₁ hA₁
  by_cases algebraMapInProof_156 : X'.SystemLeadCondition_3 (G (G s)) (J / ((G s + (g + d) : ℕ) + 1))
  swap
  ·
    refine Or.inr (Or.inl ⟨X', ε, G s, hadj, hDerivativeIdentity_2, hG1Impl, hX', mulLeMulOfNonnegRight_2 hDerivativeIdentity_2 hJ0Impl (hLogIdentity_43 g J hT hω),
      G s + (g + d), by omega, ⟨?_, fun k' => ?_⟩, algebraMapInProof_156⟩)
    · exact (Nat.cast_le.mpr (infinitePlaceInProof_41.trans le_rfl)).trans iffInProof_2.1
    · have hr : ((G (G s + (g + d)) : ℕ) : ℝ) ≤ G' (g + d) := by exact_mod_cast infinitePlaceInProof_41
      rcases hAevalEqAlgebraMap_3 k' with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        exact (mul_le_mul_of_nonneg_right hr (heightNonneg _)).trans   (iffInProof_2.2 k)
      · obtain ⟨k₀, hk₀⟩ := hc₁ k
        rw [hk, hk₀]
        exact (mul_le_mul_of_nonneg_right hr (heightNonneg _)).trans   (hc k₀)
  have hnx := hAddIdentity_69 X (G (G s)) τ ω S₁ c₁ hXs (boundedDegree_132 (hG.bLePow 2 s) hS₁) hA₁
  have hsize' : ∀ S' : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ), S'.CardNatAbsCondition (G (G (G s))) → S'.CardNatAbsCondition (G' g) := fun S' h =>
    boundedDegree_132 hG3 h
  rcases hswapInProof _ _ algebraMapInProof_156 with hE | hR
  · rcases hnx.1 hE with hX₁ | ⟨S', c', hS', hA', hc', hT'⟩
    ·
      refine Or.inl (inlExceptional hG2Impl ?_ hX₁)
      refine addBound_689 hN iffInProof_2.1 (m := card S₁.γ) ?_ (by positivity) (by positivity) ?_
      · rw [Finset.sum_mul]
        calc ∑ k, ht (c₁ k) * G' (g + d) ≤ ∑ _k : S₁.γ, J := Finset.sum_le_sum fun k _ => by
              obtain ⟨k₀, hk₀⟩ := hc₁ k
              rw [hk₀, mul_comm]
              exact hc k₀
          _ = card S₁.γ * J := by simp
      · exact_mod_cast hprodImpl
    rcases hT' with hlt | ⟨hTeqImpl, hValuationEqMapMul⟩
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      obtain ⟨k₁, hk₁⟩ := hc' k
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      rw [hk₁, hk₀]
      exact finsuppSingle_53 k₀
    · refine ih S'.U.card (hm ▸ hValuationEqMapMul) (i + 1) S' c' rfl (by omega) (hnext ▸ hS') hA' (hTeqImpl.trans hT₁) ?_
      intro k'
      obtain ⟨k₁, hk₁⟩ := hc' k'
      obtain ⟨k₀, hk₀⟩ := hc₁ k₁
      exact ⟨k₀, hk₁.trans hk₀⟩
  · have hdivImpl : J / ((G s + (g + d) : ℕ) + 1) ≤ J / ((g + d : ℕ) + 1) :=
      div_le_div_of_nonneg_left hJ0Impl (by positivity) (by push_cast; linarith [(Nat.cast_nonneg (G s) : (0:ℝ) ≤ _)])
    rcases hnx.2 _ hR with hX₁ | ⟨S', c', hS', hA', hc', hlt⟩
    · exact Or.inl (inlExceptional hG2Impl hdivImpl hX₁)
    · refine Or.inr (Or.inr ⟨S', c', hsize' S' hS', hA', fun k => ?_, hT₁ ▸ hlt⟩)
      rcases hc' k with ⟨k₁, hk₁⟩ | hk
      · obtain ⟨k₀, hk₀⟩ := hc₁ k₁
        rw [hk₁, hk₀]
        exact finsuppSingle_53 k₀
      · have hq0Impl : (0 : ℝ) < ((g + d : ℕ) : ℝ) + 1 := by positivity
        calc ((g + d : ℕ) + 1 : ℝ) * ht (c' k) ≤ ((g + d :    ℕ) + 1 : ℝ) * (J / ((g + d : ℕ) + 1)) :=
              mul_le_mul_of_nonneg_left (hk.trans hdivImpl) hq0Impl.le
          _ = J := by field_simp

end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

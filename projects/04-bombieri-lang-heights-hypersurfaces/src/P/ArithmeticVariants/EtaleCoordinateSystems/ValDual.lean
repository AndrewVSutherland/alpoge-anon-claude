module
public import P.ArithmeticVariants.EtaleCoordinateSystems.Subst
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveLogDerivatives
open Fintype (card)

private theorem boundedDegree {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded e P) :
    Bounded e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨P, hP, hb, hz⟩ := ht
  exact ⟨P, hP, boundedDegree h hb, hz⟩

private theorem heightNonneg (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sizeBound_2 {X : EtaleCoordinates} {g g' : ℕ} (h : g ≤ g') (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition g' := by
  have hX' : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h, fun j => exceptionalInProof h (hX'.size.1 j),
    fun l => exceptionalInProof h (hX'.size.2.1 l), fun i => exceptionalInProof h (hX'.size.2.2 i)⟩

private theorem mulLeMulOfNonnegRight_2 {X : EtaleCoordinates} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (hJImpl : 0 ≤ J) (hX : X.EtaleCoordinatesCondition_2 g J) :
    X.EtaleCoordinatesCondition_2 g' J := by
  have hgJ : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hJImpl
  exact ⟨fun l => (hX.1 l).trans hgJ, fun i => (hX.2 i).trans hgJ⟩

private theorem arithmeticInProof_80 {X : EtaleCoordinates} {N N' : ℕ} {J : ℝ} (h : N ≤ N') (hX : X.CharZeroCondition N' J) : X.CharZeroCondition N J :=
  ⟨le_trans (by exact_mod_cast h) hX.1, fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (heightNonneg _)) (hX.2 k)⟩

private theorem inlExceptional {X : EtaleCoordinates} {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (h : X.SystemLeadCondition_3 e r) :
    X.SystemLeadCondition_3 e' r' := by
  rcases h with h | ⟨P, hP, hdegImpl, hc, hz⟩
  · exact Or.inl (exceptionalInProof he h)
  · exact Or.inr ⟨P, hP, hdegImpl.trans he, fun α => (hc α).trans hr, hz⟩

private theorem arithmeticInProof_266 {G : ℕ → ℕ} {X : EtaleCoordinates} {τ : Type} {ω : τ → ℚ} {g g₀ e e₀ : ℕ} {J : ℝ}
    (hg : g ≤ g₀) (he : e₀ ≤ e) (h : X.EtaleCoordinatesDerivationCondition_3 G ω g₀ e₀ J) : X.EtaleCoordinatesDerivationCondition_3 G ω g e J := by
  obtain ⟨X', ε, g₁, hA, h₁, h₂, hD⟩ := h
  exact ⟨X', ε, g₁, hA, hg.trans h₁, h₂.trans he, hD⟩

private theorem addLePow_116 {H : ℕ → ℕ} (hH : ValuationCondition H) (b : ℕ) : 4 * b + 4 ≤ H^[99] b := by
  have h₁ : (b + 2) ^ 2 ≤ H b := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hH.2 b)
  have h₂ : H b ≤ H^[99] b := by simpa using hH.powLeSize (i := 1) (j := 99) (by norm_num) (le_refl b)
  nlinarith

private def univInProof_15 (X : EtaleCoordinates) (τ : Type) [Fintype τ] : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ) where
  γ := Fin X.m
  U := Finset.univ
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem univInProof_17 (X : EtaleCoordinates) (τ : Type) [Fintype τ] {g : ℕ} (h : X.m ≤ g) :
    (univInProof_15 X τ).CardNatAbsCondition g :=
  ⟨by rw [Fintype.card_eq_nat_card]; simpa [univInProof_15] using h, fun _ => ⟨by simp [univInProof_15], by simp [univInProof_15]⟩,
    fun _ => ⟨by simp [univInProof_15], by simp [univInProof_15]⟩⟩

private theorem univGt_16 (X : EtaleCoordinates) {τ : Type} [Fintype τ] (ω : τ → ℚ) :
    HermiteCondition X ω (univInProof_15 X τ) fun k => X.z.val (X.c (X.j k)) :=
  ⟨⟨⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ hvImpl _ => funext fun l => hvImpl l (Finset.mem_univ l)⟩,
      ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ hvImpl _ => funext fun l => hvImpl l (Finset.mem_univ l)⟩⟩,
    fun _ => Finset.mem_univ _, ⟨Function.Embedding.refl _, fun _ => ⟨Finset.mem_univ _, rfl⟩⟩⟩

theorem valDual_2 : LiftCondition_9 := by
  intro G H G' hJImpl level X g J τ _ ω hτ hω hD
  have hH := hJImpl.1
  have hJumpIdentity_2 : ∀ b, jump H b ≤ G' b := fun b => by simpa using hJImpl.2 b
  obtain ⟨hX, hT, g', hg', hS, hE⟩ := hD
  have hJ0Impl : 0 ≤ J := le_trans (Nat.cast_nonneg _) hS.1
  have hcard : X.m + X.s ≤ g := by
    have hc := (show SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w from hX).card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    omega
  obtain ⟨E, hBallIdentity_2⟩ : ∃ E, E = g' + H^[2 * g + 1] g := ⟨_, rfl⟩
  have hgEImpl : ∀ d ≤ 2 * g, ∀ k, H^[d] g ≤ H^[k] E := fun d hd k =>
    ((hH.powLeSize (by omega) le_rfl : H^[d] g ≤ H^[2 * g + 1] g).trans (by omega)).trans (hH.bLePow k E)
  have hPowIdentity_808 : ∀ k, g' ≤ H^[k] E := fun k => (show g' ≤ E by omega).trans (hH.bLePow k E)
  have hsize : ∀ d ≤ 2 * g, H (H^[d] g) ≤ G' g := fun d hd => by
    rw [← Function.iterate_succ_apply' H d g]
    exact (hH.powLeJump_2 (by have := addLePow_116 hH g; omega)).trans (hJumpIdentity_2 g)
  have infinitePlaceInProof_41 : ∀ k ≤ 2 * g, H (H^[k] E) ≤ G' g' := fun k hk => by
    have h₁ : E ≤ H^[2 * g + 1 + 1] g' :=
      hBallIdentity_2 ▸ hH.add_memInProof (hH.bLePow _ _) (hH.powLeSize le_rfl hg')
    rw [← Function.iterate_succ_apply' H k E]
    refine (hH.powBoundInProof_32 (k + 1) h₁).trans ((hH.powLeJump_2 ?_).trans (hJumpIdentity_2 g'))
    have := addLePow_116 hH g'
    omega
  have key : ∀ (k d : ℕ) (S : MvPolynomialSmallAevalIsLeftData (Fin X.s ⊕ τ)) (c : S.γ → ℚ), S.T.card ≤ k → d + k ≤ 2 * g →
      S.CardNatAbsCondition (H^[d] g) → HermiteCondition X ω S c → (∀ j, (H (H^[k] E) : ℝ) * ht (c j) ≤ J) →
      X.EtaleCoordinatesDerivationCondition_3 G ω g (G' g) J := by
    intro k
    induction k with
    | zero =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.bLePow d g
      rcases level X (H^[d] g) (H^[0] E) J τ ω S c (sizeBound_2 hgd hX) (mulLeMulOfNonnegRight_2 hgd hJ0Impl hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) hJ0Impl)) hSd hA
          (hgEImpl d (by omega) 0) (arithmeticInProof_80 (infinitePlaceInProof_41 0 (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', -, -, -, hlt⟩
      · refine absurd (inlExceptional (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left hJ0Impl (by positivity) (by exact_mod_cast Nat.add_le_add_right (hPowIdentity_808 0) 1)
      · exact arithmeticInProof_266 hgd (hsize d (by omega)) hA'
      · omega
    | succ k ih =>
      intro d S c hk hd hSd hA hc
      have hgd := hH.bLePow d g
      rcases level X (H^[d] g) (H^[k + 1] E) J τ ω S c (sizeBound_2 hgd hX) (mulLeMulOfNonnegRight_2 hgd hJ0Impl hT)
          (hτ.trans hgd) (fun t => (hω t).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hgd) hJ0Impl)) hSd hA
          (hgEImpl d (by omega) (k + 1)) (arithmeticInProof_80 (infinitePlaceInProof_41 (k + 1) (by omega)) hS) hc with
        hX' | hA' | ⟨S', c', hS', hA', hc', hlt⟩
      · refine absurd (inlExceptional (hsize d (by omega)) ?_ hX') hE
        exact div_le_div_of_nonneg_left hJ0Impl (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (hPowIdentity_808 (k + 1)) 1)
      · exact arithmeticInProof_266 hgd (hsize d (by omega)) hA'
      · refine ih (d + 1) S' c' (by omega) (by omega) (by rw [Function.iterate_succ_apply']; exact hS') hA' ?_
        intro j
        rw [← Function.iterate_succ_apply' H k E]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (heightNonneg _)) (hc' j)
        linarith
  refine key (X.s + card τ) 0 (univInProof_15 X τ) (fun k => X.z.val (X.c (X.j k)))
    (by simp [univInProof_15]) (by omega) (univInProof_17 X τ (by simpa using (show X.m ≤ g by omega)))
    (univGt_16 X ω) fun j => ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (heightNonneg _)) (hS.2 (X.j j))
  exact_mod_cast infinitePlaceInProof_41 _ (by omega)

end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

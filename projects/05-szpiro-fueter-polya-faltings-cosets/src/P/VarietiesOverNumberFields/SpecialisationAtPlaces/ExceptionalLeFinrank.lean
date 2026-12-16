module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.Specialises

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LangErrCondition
open AbcStatement MvPolynomial NumberField Module Height Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

private def indepInProof_34 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : FieldCharZeroCharZeroQuotData where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem boundedDegree {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded e Q) (he : e ≤ e') :
    Bounded e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem exceptionalInProof {σ K : Type} [CommRing K] {t : σ → K} {e e' : ℕ} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb he, hz⟩

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (e : ℕ) : Bounded e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem boundedDegree_9 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : AlgebraicIndependentAlgOfSize g P T)
    (hg : g ≤ g') : AlgebraicIndependentAlgOfSize g' P T :=
  ⟨h.1.trans hg, h.2.1, fun b => exceptionalInProof (h.2.2.1 b) hg, fun j => boundedDegree (h.2.2.2 j) hg⟩

private theorem addBound_726 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : AlgebraicIndependentAlgOfSize g P T) :
    P.n ≤ g ∧ P.M + 1 ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b hab => h.2.1.injective (congrArg P.x hab)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := h.1
  have h3 := j.pos
  omega

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  simp only [PointImpl.val, zero_mem, ↓reduceDIte]
  exact map_zero z.φ
theorem exceptionalLeFinrank {G : ℕ → ℕ} (hG : ValuationCondition G) (hS : SizeCalculus.ModelCondition G)
    (hH : LangImpl.PairAlgebraicIndependentCondition_2 G) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {σ : Fin (P.n + 1) → P.K}
    (hP : AlgebraicIndependentAlgOfSize g P T) (hσ : ∀ l, AlgOfSize g (P.x ∘ T) (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0)
    {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) (hz : AlgOfSizeCondition (G^[8] g) (P.x ∘ T) z) :
    Exceptional (G^[8] g) (z.val ∘ P.x ∘ T) ∨
      logHeight (z.val ∘ P.x) ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) := by
  classical
  obtain ⟨hn, hM⟩ := addBound_726 hP
  have hAlgOfSizeEqIndep : AlgOfSize (G g) (P.x ∘ T) (σ 0)⁻¹ := (hS.1 (indepInProof_34 P T hP.2.1) g _ _ (hσ 0) (hσ 0)).2.2.2.1
  have infinitePlaceInProof_41 : ∀ l, AlgOfSize (G (G g)) (P.x ∘ T) (σ l / σ 0) := fun l => by
    rw [div_eq_mul_inv]
    exact (hS.1 (indepInProof_34 P T hP.2.1) (G g) _ _ (exceptionalInProof (hσ l) (hG.bLePow 1 g)) hAlgOfSizeEqIndep).2.1
  have hfam : (indepInProof_34 P T hP.2.1).FamImpl (G (G g)) P.x := by
    refine ⟨?_, ?_, fun b => exceptionalInProof (hP.2.2.1 b) (hG.bLePow 2 g)⟩
    · show Fintype.card (Fin P.n) ≤ _
      rw [Fintype.card_fin]
      exact hn.trans (hG.bLePow 2 g)
    · rw [Fintype.card_fin]
      exact hM.trans (hG.bLePow 2 g)
  have hgen : ∀ c : P.K, c ∈ gen P.x := fun c => by
    show c ∈ IntermediateField.adjoin ℚ (Set.range P.x)
    rw [P.hIntermediateFieldEqTop]
    exact IntermediateField.mem_top
  have hquot : ∀ l, QuotOfSize (G (G (G g))) P.x (σ l / σ 0) := fun l =>
    hS.2.2.2.2.1 (indepInProof_34 P T hP.2.1) (G (G g)) (Fin (P.M + 1)) P.x (σ l / σ 0) hfam (infinitePlaceInProof_41 l) (hgen _)
  have h3 : g ≤ G (G (G g)) := hG.bLePow 3 g
  obtain ⟨p, q, hpq, hmainImpl⟩ := hH (G (G (G g))) P T σ (boundedDegree_9 hP h3) hind hquot
  have h4 : G (G (G (G g))) ≤ G^[8] g := hG.up (hG.powBoundInProof_4 (hG.powBoundInProof_4 (hG.powBoundInProof_4 (hG.powBoundInProof_4
    (le_refl (G^[0] g)))))) (by norm_num)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hz _ (exceptionalInProof (hP.2.2.1 b) (hG.bLePow 8 g))
  have hMulEqSubMem : ∀ l, σ l ∈ z.A := fun l => hz _ (exceptionalInProof (hσ l) (hG.bLePow 8 g))
  rcases hmainImpl F (z.val ∘ P.x) (specialisesInProof_7 z hxA) with hE | hle
  · exact Or.inl (exceptionalInProof hE h4)
  right
  have hAlgebraMapIdentity_11 := logHeight_nonneg (z.val ∘ σ)
  have key : logHeight (fun l => aeval (z.val ∘ P.x) (p l)) ≤ logHeight (z.val ∘ σ) := by
    by_cases hq : q = 0
    · have hzeroImpl : (fun l => aeval (z.val ∘ P.x) (p l)) = 0 := by
        funext l
        rw [← mvPolynomialIdentity_3 z hxA, ← (hpq l).2, hq, zero_mul, valueEqZero_2]
        rfl
      rw [hzeroImpl, logHeight_zero]
      exact hAlgebraMapIdentity_11
    · have hQEqAeval : q = aeval P.x (p 0) * (σ 0)⁻¹ := by rw [← (hpq 0).2, mul_inv_cancel_right₀ h0]
      have hp0 : AlgOfSize (G (G (G (G (G g))))) (P.x ∘     T) (aeval P.x (p 0)) :=
        (hS.2.1 (indepInProof_34 P T hP.2.1) (G (G (G (G g))))    (Fin (P.M + 1))).1 P.x _
          (fun b => exceptionalInProof (hP.2.2.1 b) (hG.bLePow      4 g))
          ⟨p 0, 1, (hpq 0).1, boundedDegreeMvPolynomial_2 _, by simp, by      simp only [map_one]; exact one_mul _⟩
      have hAlgOfSizeIdentity_46 : AlgOfSize (G (G (G (G (G g))))) (P.x   ∘ T) (σ 0)⁻¹ :=
        exceptionalInProof hAlgOfSizeEqIndep (hG.powLeSize (i := 1)              (j := 5) (by norm_num) le_rfl)
      have hPowIdentity_29 : AlgOfSize (G (G (G (G (G (G g)))))) (P.x ∘ T) q := by
        rw [hQEqAeval]
        exact (hS.1 (indepInProof_34 P T hP.2.1) _ _ _ hp0 hAlgOfSizeIdentity_46).2.1
      have hLeOrGtIdentity : AlgOfSize (G (G (G (G (G (G (G g))))))) (P.x ∘ T) q⁻¹ :=
        (hS.1 (indepInProof_34 P T hP.2.1) _ _ _ hPowIdentity_29 hPowIdentity_29).2.2.2.1
      have hqA : q ∈ z.A := hz _ (exceptionalInProof hPowIdentity_29     (hG.powLeSize (i := 6) (j := 8) (by norm_num) le_rfl))
      have hValuationEqLtOfNotGe : q⁻¹ ∈ z.A := hz _ (exceptionalInProof hLeOrGtIdentity   (hG.powLeSize (i := 7) (j := 8) (by norm_num) le_rfl))
      have hqz := (eqOrNeInvZeroEq z hqA hValuationEqLtOfNotGe hq).2
      have hsmulImpl : (fun l => aeval (z.val ∘ P.x) (p l)) = z.val q • (z.val ∘ σ) := by
        funext l
        rw [← mvPolynomialIdentity_3 z hxA, ← (hpq l).2, algebraMapInProof_2 z hqA (hMulEqSubMem l)]
        rfl
      rw [hsmulImpl, logHeight_smul_eq_logHeight _ hqz]
  have hC : (G (G (G (G g))) : ℝ) ≤ G^[8] g := by exact_mod_cast h4
  calc logHeight (z.val ∘ P.x) ≤ G (G (G (G g))) * (finrank ℚ F + logHeight fun l => aeval (z.val ∘ P.x) (p l)) := hle
    _ ≤ G^[8] g * (finrank ℚ F + logHeight (z.val ∘ σ)) :=
      mul_le_mul hC (add_le_add le_rfl key) (by positivity) (by positivity)

end Arithmetic.CompleteVarieties.LangErrCondition

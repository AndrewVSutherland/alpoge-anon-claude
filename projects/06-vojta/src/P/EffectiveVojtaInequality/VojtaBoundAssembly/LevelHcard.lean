module
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.PrimeCharPCondition
open AbcStatement NumberField MvPolynomial Module

private theorem boundedDegree {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded e P) :
    Bounded e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem mulLeMulOfNonnegRight {g g' : ℕ} {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} (h : g ≤ g') (hV : LogDiscrCondition g x v) : LogDiscrCondition g' x v := by
  obtain ⟨a, b, ha, hb, hlt⟩ := hV
  refine ⟨a, b, ha, hb, lt_of_le_of_lt ?_ hlt⟩
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun l _ => Height.zero_le_logHeight₁ (x l))
  gcongr

private def univInProof_15 (σ : Type) [Fintype σ] : MvPolynomialSmallAevalIsLeftData σ where
  γ := Empty
  U := ∅
  H := fun _ => 0
  T := Finset.univ
  R := fun _ => 0

private theorem univInProof_17 (σ : Type) [Fintype σ] (g : ℕ) : (univInProof_15 σ).CardNatAbsCondition g :=
  ⟨by show Fintype.card Empty ≤ g; rw [Fintype.card_eq_zero]; exact Nat.zero_le g, fun j => j.elim, fun _ => ⟨by simp [univInProof_15], by simp [univInProof_15]⟩⟩

private theorem univGtElim {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (univInProof_15 σ).RelativeInequalityAt (fun j => j.elim) t :=
  ⟨⟨fun i => i.elim, fun _ _ _ => funext fun i => i.elim⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ hvImpl _ => funext fun l => hvImpl l (Finset.mem_univ l)⟩⟩

private theorem powLeJump_5 {G : ℕ → ℕ} (hG : ValuationCondition G) {g d k : ℕ} (hk : k ≤ g) :
    G^[k + 1] (G^[g] g + d) ≤ jump G (g + d) := by
  have h1 : G^[g] g + d ≤ G^[g + 1] (g + d) :=
    hG.add_memInProof (hG.powLeSize le_rfl (Nat.le_add_right g d)) ((Nat.le_add_left d g).trans (hG.bLePow g _))
  refine (hG.powBoundInProof_32 (k + 1) h1).trans (hG.powLeJump_2 ?_)
  have h2 : (g + d + 1) + (g + d + 1) ≤ G^[2] (g + d) :=
    hG.add_memInProof (by rw [Function.iterate_one]; exact hG.valuationStrictBound_2 (g + d))
      (by rw [Function.iterate_one]; exact hG.valuationStrictBound_2 (g + d))
  have h3 : G^[2] (g + d) ≤ G^[99] (g + d) := hG.powLeSize (by norm_num) le_rfl
  omega

private theorem powLeJump_3 {G : ℕ → ℕ} (hG : ValuationCondition G) {g i : ℕ} (hi : i ≤ g) :
    G^[i + 1] g ≤ jump G g :=
  hG.powLeJump_2 (by have := hG.addLeMax 99 g; omega)

theorem levelHcard : LiftConditionLiftCondition := by
  intro G G' hJImpl level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hT hV hH
  have hG := hJImpl.1
  have hJumpIdentity : ∀ b, jump G b ≤ G' b := fun b => by simpa using hJImpl.2 b
  have hD : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have := Real.log_nonneg h1
    linarith
  have hσ : Fintype.card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  obtain ⟨E, hE⟩ : ∃ E, E = G^[g] g + finrank ℚ F := ⟨_, rfl⟩
  have hm : ∀ k ≤ g, (G (G^[k] E) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) := fun k hk => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hD) hH
    have : G (G^[k] E) ≤ G' (g + finrank ℚ F) := by
      rw [← Function.iterate_succ_apply' G k E, hE]; exact (powLeJump_5 hG hk).trans (hJumpIdentity _)
    exact_mod_cast this
  have hpos : ∀ k, (0 : ℝ) < G^[k] E := fun k => by
    have := hG.bLePow k E
    exact_mod_cast (show 0 < G^[k] E by omega)
  have step : ∀ (k i : ℕ) (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F), k ≤ g → i + S.T.card ≤ g → S.CardNatAbsCondition (G^[i] g) →
      S.RelativeInequalityAt c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional (G^[i + 1] g) (x ∘ .inl) ∨ ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G^[i + 1] g) ∧
        S'.RelativeInequalityAt c' (x ∘ .inl) ∧ (∀ j, ht (c' j) ≤ 1 / (G^[k] E : ℝ) * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card := by
    intro k i S c hk hi hS hc hcj
    have hgi : g ≤ G^[i] g := hG.bLePow i g
    have hd' : G^[i] g + finrank ℚ F ≤ G^[k] E :=
      hE ▸ (Nat.add_le_add_right (hG.powLeSize (by omega) le_rfl) _).trans (hG.bLePow k _)
    have hr : (1 : ℝ) ≤ (G^[k] E : ℕ) * (1 / (G^[k] E : ℝ)) := by rw [mul_one_div_cancel (hpos k).ne']
    rw [Function.iterate_succ_apply']
    exact level (G^[i] g) σ ν ρ S (hcard.trans hgi) (fun l => boundedDegree hgi (hρ l)) hS F (G^[k] E) _ hd' hr
      x v c hT hc (mulLeMulOfNonnegRight hgi hV) (hm k hk) hcj
  have key : ∀ (k i : ℕ) (S : MvPolynomialSmallAevalIsLeftData σ) (c : S.γ → F), k ≤ g → S.T.card ≤ k → i + S.T.card ≤ g →
      S.CardNatAbsCondition (G^[i] g) → S.RelativeInequalityAt c (x ∘ .inl) → (∀ j, G (G^[k] E) * ht (c j) ≤ ∑ l, ht (x l)) →
      Exceptional (G^[g + 1] g) (x ∘ .inl) := by
    intro k
    induction k with
    | zero =>
      intro i S c hk hT0Impl hi hS hc hcj
      rcases step 0 i S c hk hi hS hc hcj with h | ⟨S', c', -, -, -, hlt⟩
      · exact exceptionalInProof (hG.powLeSize (by omega) le_rfl) h
      · omega
    | succ k ih =>
      intro i S c hk ncardInProof_5 hi hS hc hcj
      rcases step (k + 1) i S c hk hi hS hc hcj with h | ⟨S', c', hS', hc', hNormEqBy_7, hlt⟩
      · exact exceptionalInProof (hG.powLeSize (by omega) le_rfl) h
      refine ih (i + 1) S' c' (by omega) (by omega) (by omega) hS' hc' fun j => ?_
      have hNeInProof := (hpos (k + 1)).ne'
      rw [← Function.iterate_succ_apply' G k E]
      calc (G^[k + 1] E : ℝ) * ht (c' j) ≤ (G^[k + 1] E : ℝ) * (1 / (G^[k + 1] E : ℝ) * ∑ l, ht (x l)) :=
            mul_le_mul_of_nonneg_left (hNormEqBy_7 j) (hpos _).le
        _ = ∑ l, ht (x l) := by field_simp
  have h0 := key (Fintype.card σ) 0 (univInProof_15 σ) (fun j => j.elim) hσ (by simp [univInProof_15])
    (by simpa [univInProof_15] using hσ) (univInProof_17 σ _) (univGtElim _) (fun j => j.elim)
  exact exceptionalInProof ((powLeJump_3 hG le_rfl).trans (hJumpIdentity g)) h0

end Arithmetic.V.EffectiveForm.PrimeCharPCondition

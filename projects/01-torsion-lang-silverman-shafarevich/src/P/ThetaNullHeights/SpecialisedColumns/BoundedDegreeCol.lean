module
public import P.ThetaNullHeights.SpecialisedColumns.LiftCondition5Base
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5

open MvPolynomial Matrix Arithmetic.V.EffectiveForm Fintype

section Laws
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem boundedDegree_3 (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_4 (hP : Bounded g P) (n : ℕ) : Bounded (n * g) (P ^ n) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP n

theorem boundedDegreeMvPolynomial_5 [DecidableEq σ] (hP : Bounded g P) (i : σ) : Bounded (2 * g) (pderiv i P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem boundedDegreeRename {τ : Type} (hP : Bounded g P) (f : σ → τ) : Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem boundedDegree_5 (hP : Bounded g P) : Bounded g (-P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.1 hP

theorem boundedDegreeMvPolynomial_2 : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

theorem boundedDegreeMvPolynomial_3 : Bounded g (0 : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ g g 0 0).2.1

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 1 1 0 0).2.2.1 i

theorem boundedDegreeMembership_2 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem boundedDegreeMembership_3 {τ : Type} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (s.card * g) (∏ i ∈ s, f i) :=
  ((boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).2

theorem boundedDegreeCard {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded g (M i j)) : Bounded (card τ * (g + card τ)) M.det :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end Laws

variable {G : ℕ → ℕ} (hG : ValuationCondition G) {𝒞 : Cone} {g s : ℕ} {𝓗 : ConeFintypeDecEqLabelData 𝒞 g} (hS : 𝓗.SizedImpl s) {τ : Type}
  [DecidableEq τ] (a₀ : 𝒞.θ) (E₀ : Fin g → 𝓗.E) {k : ℕ} (col : Fin k → τ × 𝓗.E) (σ : Fin (g - k) ⊕ Fin k ≃ Fin g)
  (T : τ → 𝒞.θ) (idealInProof_3 : 𝒞.θ → MvPolynomial (Option τ) ℤ) (α : 𝒞.A) (f : 𝒞.Φ)

omit [DecidableEq τ] in
theorem finrankLeNcard (hS : 𝓗.SizedImpl s) : card 𝒞.θ ≤ s ∧ card 𝒞.η ≤ s ∧ card 𝒞.Φ ≤ s ∧ card 𝓗.E ≤ s ∧ g ≤ s ∧ 𝒞.k₁ ≤ s := by
  have h := hS.addLtCard
  rw [Fintype.card_sum] at h
  omega

include hG hS

theorem boundedDegree_106 (j : Fin g) (q : τ × 𝓗.E) : Bounded (G^[2] s) (mvPolynomialBase 𝓗 a₀ E₀ j q) := by
  have htermImpl : ∀ c ∈ (Finset.univ : Finset 𝒞.θ),
      Bounded (s + 1) (rename Sum.inl (𝓗.R a₀ (E₀ j) q.2 c) * (X (.inr (q.1, .inl c)) : MvPolynomial (Base 𝒞 τ) ℤ)) :=
    fun c _ => boundedDegree_3 (boundedDegreeRename (hS.formsImpl.2.2.1 _ _ _ _) _) (boundedDegreeMvPolynomial _)
  refine boundedDegree (boundedDegreeMembership_2 _ _ htermImpl) ?_
  rw [Finset.card_univ]
  exact hG.add_memInProof (i := 1) (by simpa using hG.valuationStrictBound_2 s) ((finrankLeNcard hS).1.trans (hG.bLePow 1 s))


theorem boundedDegreeCol_2 (hk : k ≤ g) : Bounded (G^[4] s) (mvPolynomialBase_3 𝓗 a₀ E₀ col σ) := by
  have mulIdentity_8 : k ≤ G^[2] s := hk.trans ((finrankLeNcard hS).2.2.2.2.1.trans (hG.bLePow 2 s))
  refine boundedDegree (boundedDegreeCard _ fun i j => boundedDegree_106 hG hS a₀ E₀ _ _) ?_
  rw [Fintype.card_fin]
  exact hG.mulLeMax (i := 3) (hG.up mulIdentity_8 (by norm_num)) (hG.add_memInProof le_rfl mulIdentity_8)

theorem boundedDegreeCard_3 (hk : k ≤ g) (i j : Fin k) :
    Bounded (G^[4] s) ((matrixInProof_285 (mvPolynomialBase 𝓗 a₀ E₀) col σ).adjugate i j) := by
  have mulIdentity_8 : k ≤ G^[2] s := hk.trans ((finrankLeNcard hS).2.2.2.2.1.trans (hG.bLePow 2 s))
  rw [adjugate_apply]
  refine boundedDegree (boundedDegreeCard (g := G^[2] s) _ fun a b => ?_) ?_
  · rw [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact boundedDegreeMvPolynomial_2
      · exact boundedDegreeMvPolynomial_3
    · exact boundedDegree_106 hG hS a₀ E₀ _ _
  · rw [Fintype.card_fin]
    exact hG.mulLeMax (i := 3) (hG.up mulIdentity_8 (by norm_num)) (hG.add_memInProof le_rfl mulIdentity_8)

theorem boundedDegreeCol_3 (hk : k ≤ g) (i : Fin (g - k)) (j : Fin g) :
    Bounded (G^[6] s) (elimMatrix_2 (mvPolynomialBase 𝓗 a₀ E₀) col σ i j) := by
  have mulIdentity_8 : k ≤ G^[4] s := hk.trans ((finrankLeNcard hS).2.2.2.2.1.trans (hG.bLePow 4 s))
  unfold elimMatrix_2
  rcases σ.symm j with i' | t
  · simp only [Sum.elim_inl]
    split_ifs
    · exact boundedDegree (boundedDegreeCol_2 hG hS a₀ E₀ col σ hk) (hG.powLeSize (by norm_num) le_rfl)
    · exact boundedDegreeMvPolynomial_3
  · simp only [Sum.elim_inr, vecMul, dotProduct]
    refine boundedDegree_5 (boundedDegree (boundedDegreeMembership_2 _ _ fun c _ => boundedDegree_3
      (boundedDegree_106 hG hS a₀ E₀ _ _) (boundedDegreeCard_3 hG hS a₀ E₀ col σ hk c t)) ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.add_memInProof (i := 5) (hG.add_memInProof (hG.up le_rfl (by norm_num)) le_rfl) (hG.up mulIdentity_8 (by norm_num))

theorem boundedDegreeCol_4 (hk : k ≤ g) (I : Fin k → 𝓗.E) : Bounded (G^[8] s) (cardMvPolynomial_2 𝓗 a₀ E₀ col σ I) := by
  have hgs : g ≤ G^[6] s := (finrankLeNcard hS).2.2.2.2.1.trans (hG.bLePow 6 s)
  refine boundedDegree (boundedDegreeCard (g := G^[6] s) _ fun a b => ?_) ?_
  · rcases a with i | i
    · exact boundedDegreeCol_3 hG hS a₀ E₀ col σ hk i _
    · exact boundedDegree (boundedDegreeRename (hS.formsImpl.2.1 _) _) (hG.bLePow 6 s)
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk]
    exact hG.mulLeMax (i := 7) (hG.up hgs (by norm_num)) (hG.add_memInProof le_rfl hgs)

theorem boundedDegreeMemUniv (hk : k ≤ g) (j : VariantsImpl 𝓗 k) : Bounded (G^[9] s) (variantsMvPolynomial 𝓗 a₀ E₀ col σ j) := by
  have hPowEqInvAnti_2 : s ≤ G^[8] s := hG.bLePow 8 s
  rcases j with ⟨i, j⟩ | I | q | c
  · exact boundedDegree (boundedDegreeCol_3 hG hS a₀ E₀ col σ hk i j) (hG.powLeSize (by norm_num) le_rfl)
  · exact boundedDegree (boundedDegree_3 (boundedDegreeRename (hS.formsImpl.2.1 _) _) (boundedDegreeCol_4 hG hS a₀ E₀ col σ hk I))
      (hG.add_memInProof hPowEqInvAnti_2 le_rfl)
  · have hr : g - k ≤ s := (Nat.sub_le g k).trans (finrankLeNcard hS).2.2.2.2.1
    refine boundedDegree (boundedDegreeRename (boundedDegree_3 (hS.formsImpl.2.1 _) (boundedDegree_4 (hS.formsImpl.1 _) _)) _) ?_
    have h1 : (g - k) * s ≤ G^[1] s := hG.mulLeMax (i := 0) hr le_rfl
    exact hG.up (hG.add_memInProof (i := 1) (hG.bLePow 1 s) h1) (by norm_num)
  · exact boundedDegreeMvPolynomial_2

theorem boundedDegreeCol (hk : k ≤ g) (hPc : ∀ c, Bounded (G s) (idealInProof_3 c)) (j : VariantsImpl 𝓗 k) :
    Bounded (G^[9] s) (variantsMvPolynomial_2 𝓗 a₀ E₀ col σ T idealInProof_3 α f j) := by
  have hr : g - k ≤ s := (Nat.sub_le g k).trans (finrankLeNcard hS).2.2.2.2.1
  have mulIdentity_8 : k ≤ s := hk.trans (finrankLeNcard hS).2.2.2.2.1
  rcases j with ⟨i, j⟩ | I | q | c | u
  · exact boundedDegree (boundedDegreeCol_2 hG hS a₀ E₀ col σ hk) (hG.powLeSize (by norm_num) le_rfl)
  · refine boundedDegree (boundedDegree_3 (boundedDegree_4 (boundedDegreeCol_2 hG hS a₀ E₀ col σ hk) _)
      (boundedDegree_4 (boundedDegreeRename (hS.formsImpl.2.1 _) _) _)) ?_
    have h1 : (g - k) * G^[4] s ≤ G^[5] s := hG.mulLeMax (hr.trans (hG.bLePow 4 s)) le_rfl
    have h2 : k * s ≤ G^[5] s := hG.up (hG.mulLeMax (i := 0) mulIdentity_8 le_rfl) (by norm_num)
    exact hG.up (hG.add_memInProof h1 h2) (by norm_num)
  · exact boundedDegreeMvPolynomial_2
  · refine boundedDegree (boundedDegreeRename (boundedDegreeMvPolynomial_5 (hPc c) _) _) ?_
    have h2 : 2 ≤ G^[1] s := by have := hG.addBound_4 s; simp only [Function.iterate_one]; omega
    exact hG.up (hG.mulLeMax (i := 1) h2 le_rfl) (by norm_num)
  · refine boundedDegree (boundedDegreeRename (boundedDegree_3 (boundedDegree_3 (hS.formsImpl.2.2.2 _) (hS.formsImpl.1 _))
      (hS.formsImpl.2.1 _)) _) ?_
    have h1 : s + s ≤ G^[1] s := hG.add_memInProof (i := 0) le_rfl le_rfl
    exact hG.up (hG.add_memInProof (i := 1) h1 (hG.bLePow 1 s)) (by norm_num)

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_5

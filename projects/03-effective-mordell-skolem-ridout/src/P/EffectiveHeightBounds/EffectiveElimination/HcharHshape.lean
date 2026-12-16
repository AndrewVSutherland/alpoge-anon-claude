module
public import P.EffectiveHeightBounds.EffectiveElimination.Equations

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

private theorem lamEqP {n : ℕ} (lam : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) : mvPolynomialInProof_262 lam (rename Fin.castSucc p) = p := by
  unfold mvPolynomialInProof_262
  rw [aeval_rename]
  have h : (Fin.lastCases (∑ l, C (lam l) * X l) X ∘ Fin.castSucc :
      Fin n → MvPolynomial (Fin n) ℤ) = X := by
    funext i
    simp
  rw [h, aeval_X_left_apply]

private theorem existsInductionOnEmpty_3 {α : Type} (t : Finset α) (Q : ℕ → α → Prop)
    (hmono : ∀ a k k', k ≤ k' → Q k a → Q k' a) (h : ∀ a ∈ t, ∃ k, Q k a) :
    ∃ K, ∀ a ∈ t, Q K a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert b t hb ih =>
    obtain ⟨K, hK⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    obtain ⟨k, hk⟩ := h b (Finset.mem_insert_self b t)
    refine ⟨max K k, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hmono _ _ _ (le_max_right _ _) hk
    · exact hmono _ _ _ (le_max_left _ _) (hK c hc)

private theorem powMemJ {R : Type} [CommSemiring R] {J : Ideal R} {x g : R}
    {k k' : ℕ} (hle : k ≤ k') (hk : x ^ k * g ∈ J) : x ^ k' * g ∈ J := by
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact J.mul_mem_left _ hk

theorem hcharHshape : OfListCondition_3 := by
  intro hsep hchar hshapeImpl hsatImpl n ρ coreInProof_3 hI
  classical
  obtain ⟨P, hPmin, hHPminHchar⟩ := hchar n (Ideal.ofList (ρ ++ coreInProof_3)) hI
  have hPprime : P.IsPrime := hPmin.1.1
  have hIP : Ideal.ofList (ρ ++ coreInProof_3) ≤ P := hPmin.1.2
  obtain ⟨s, hs⟩ := hshapeImpl n P hPprime hHPminHchar
  obtain ⟨σ, hCardIdentity_12, hσ⟩ :=
    hsep (MvPolynomial (Fin n) ℤ) (Ideal.ofList (ρ ++ coreInProof_3)) P hPmin
  obtain ⟨hform, hHform_3, hHform_4, hHform_2, hDenEqDvdMulRight, hHform, -⟩ := id hs
  have hPowEqLeMulOfOneLeRight_2 : ∀ f ∈ ρ, f ∈ P := fun f hf =>
    hIP (Ideal.subset_span (List.mem_append_left coreInProof_3 hf))
  obtain ⟨k, hk⟩ := existsInductionOnEmpty_3 ρ.toFinset
    (fun k f => (s.leading * s.denominator) ^ k * rename Fin.castSucc f ∈
      Ideal.span s.equations)
    (fun _ _ _ hle h => powMemJ hle h)
    (fun f hf => hsatImpl n P s hs f (hPowEqLeMulOfOneLeRight_2 f (List.mem_toFinset.1 hf)))
  have hMvPolynomialEqBy_27 : ∀ e ∈ s.equations, mvPolynomialInProof_262 s.mvPolynomialInProof_60 e ∈ P := by
    intro e he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · exact hHform_3
    · exact hHform_4 x hx
  obtain ⟨N, hN⟩ := existsInductionOnEmpty_3
    (insert s.mvPolynomialInProof_165 (s.others.image s.mvPolynomialInProof_270))
    (fun N e => (σ * mvPolynomialInProof_262 s.mvPolynomialInProof_60 e) ^ N ∈ Ideal.ofList (ρ ++ coreInProof_3))
    (fun _ _ _ hle h => Ideal.pow_mem_of_pow_mem _ h hle)
    (fun e he => hσ _ (hMvPolynomialEqBy_27 e (by simpa [MvPolynomialOthersDegreeOfListData.equations] using he)))
  set M := pderiv (Fin.last n) s.mvPolynomialInProof_165 * s.denominator ^ s.others.card with hM
  set Δ := (s.leading * s.denominator) ^ (k + 1) *
    (rename Fin.castSucc σ * s.discriminant * M) with hPeriodPairIdentity_2
  have hΔ : mvPolynomialInProof_262 s.mvPolynomialInProof_60 Δ =
      (mvPolynomialInProof_262 s.mvPolynomialInProof_60 (s.leading * s.denominator) ^ (k + 1) *
        (mvPolynomialInProof_262 s.mvPolynomialInProof_60 s.discriminant * mvPolynomialInProof_262 s.mvPolynomialInProof_60 M)) * σ := by
    simp only [hPeriodPairIdentity_2, map_mul, map_pow, lamEqP]
    ring
  have hderiv : mvPolynomialInProof_262 s.mvPolynomialInProof_60 (pderiv (Fin.last n) s.mvPolynomialInProof_165) ∉ P := by
    intro h
    apply hHform
    rw [← hform.2.2.2.2.2.2.2, map_add, map_mul, map_mul]
    exact P.add_mem (P.mul_mem_left _ hHform_3) (P.mul_mem_left _ h)
  have hAnalyticAtEqContDiffAtImplicit : mvPolynomialInProof_262 s.mvPolynomialInProof_60 (s.leading * s.denominator) ∉ P := by
    rw [map_mul]
    exact fun h => (hPprime.mem_or_mem h).elim hHform_2 hDenEqDvdMulRight
  have hMvPolynomialEqBy_11 : mvPolynomialInProof_262 s.mvPolynomialInProof_60 M ∉ P := by
    rw [hM, map_mul, map_pow]
    intro h
    rcases hPprime.mem_or_mem h with h | h
    · exact hderiv h
    · exact hDenEqDvdMulRight (hPprime.mem_of_pow_mem _ h)
  refine ⟨s, Δ, hform, ?_, ?_, ?_, ?_, ?_, ⟨N, ?_⟩, ?_⟩
  · exact (dvd_pow (dvd_mul_right _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact (dvd_pow (dvd_mul_left _ _) (Nat.succ_ne_zero k)).mul_right _
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro f hf
    have h := powMemJ (Nat.le_succ k) (hk f (List.mem_toFinset.2 hf))
    have hrw : Δ * rename Fin.castSucc f = (rename Fin.castSucc σ * s.discriminant * M) *
        ((s.leading * s.denominator) ^ (k + 1) * rename Fin.castSucc f) := by
      rw [hPeriodPairIdentity_2]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ h
  · intro e he
    have hNe := hN e (by simpa [MvPolynomialOthersDegreeOfListData.equations] using he)
    have hrw : mvPolynomialInProof_262 s.mvPolynomialInProof_60 Δ ^ N * mvPolynomialInProof_262 s.mvPolynomialInProof_60 e ^ N =
        (mvPolynomialInProof_262 s.mvPolynomialInProof_60 (s.leading * s.denominator) ^ (k + 1) *
          (mvPolynomialInProof_262 s.mvPolynomialInProof_60 s.discriminant * mvPolynomialInProof_262 s.mvPolynomialInProof_60 M)) ^ N *
        (σ * mvPolynomialInProof_262 s.mvPolynomialInProof_60 e) ^ N := by
      rw [hΔ]
      ring
    rw [hrw]
    exact Ideal.mul_mem_left _ _ hNe
  · intro hmem
    have h := hIP hmem
    rw [hΔ] at h
    rcases hPprime.mem_or_mem h with h | h
    · rcases hPprime.mem_or_mem h with h | h
      · exact hAnalyticAtEqContDiffAtImplicit (hPprime.mem_of_pow_mem _ h)
      · rcases hPprime.mem_or_mem h with h | h
        · exact hHform h
        · exact hMvPolynomialEqBy_11 h
    · exact hCardIdentity_12 h

end Arithmetic.AbelianHeights

module

public import P.ResidueBoxFamilies.GaloisShiftParameters.QuantitativeLogCondition

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open scoped NNReal

namespace GetEquivOfForallMemListApplyEqIffTheory

theorem existsNodupGetEquivOfForallMemList {α β : Type} (l : List α) (l' : List β) (hl : l.Nodup) (hl' : l'.Nodup)
    (hm : ∀ a, a ∈ l) (hm' : ∀ b, b ∈ l') (hlen : l.length = l'.length) :
    ∃ f : α ≃ β, l' = l.map f := by
  classical
  let e₁ := List.Nodup.getEquivOfForallMemList l hl hm
  let e₂ := List.Nodup.getEquivOfForallMemList l' hl' hm'
  refine ⟨e₁.symm.trans ((finCongr hlen).trans e₂), ?_⟩
  refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
  have hi : i < l.length := hlen ▸ h₁
  have k : e₁.symm l[i] = ⟨i, hi⟩ := by
    rw [Equiv.symm_apply_eq]
    simp [e₁]
  simp [k, e₂]

theorem univIdentity_79 (ν : Type) [Fintype ν] :
    ∃ f : Fin (Fintype.card ν) ≃ ν,
      (Finset.univ : Finset ν).toList = (Finset.univ : Finset (Fin (Fintype.card ν))).toList.map f :=
  existsNodupGetEquivOfForallMemList _ _ (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun _ => Finset.mem_toList.2 (Finset.mem_univ _)) (fun _ => Finset.mem_toList.2 (Finset.mem_univ _))
    (by simp [Finset.length_toList])

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem spanUnivIdentity_13 (w : PairMemDomUpperData L) {σ τ : Type} [Fintype σ] [Fintype τ] (f : τ ≃ σ)
    (hf : (Finset.univ : Finset σ).toList = (Finset.univ : Finset τ).toList.map f) {sc : UltrafilterTendstoAtTopRepData}
    {q : ℕ} [NeZero q] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.MulSemiringActionCarrier sc ((fun _ => q) α) (a α)) (X : ∀ α : σ, MixedSampleSpace → expIdentity w.D ((fun _ => q) α)) :
    w.spanUniv_8 J X = w.spanUniv_8 (fun β => J (f β)) (fun β => X (f β)) := by
  unfold PairMemDomUpperData.spanUniv_8 boxSum
  rw [hf, List.map_map]
  rfl

end GetEquivOfForallMemListApplyEqIffTheory

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
noncomputable def univFilter_15 {ν β : Type} [Fintype ν] (η : ℝ) (detEqFromCols : ν → β) (start : ν → ℕ)
    (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : β) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ n ∈ Finset.univ.filter (fun n => detEqFromCols n = b), polyInProof η (fun j => (ψ n τ j : ℝ)) (start n) u

open Classical in
theorem existsLogNeZero_2 (hl : QuantitativeLogCondition L) (w₀ : PairMemDomUpperData L) {β₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ ≤ 1 / 10) :
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : PairMemDomUpperData L), w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData → ∀ (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), IndepConditionNumberFieldIsGalois w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (ν β : Type) [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] (detEqFromCols : ν → β),
      (Fintype.card ν : ℝ) ≤ x ^ a → (Fintype.card β : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun n => detEqFromCols n = b).card : ℝ) ≤ x) →
    ∀ (start num : ν → ℕ) (ψ : ν → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ n τ j, ψ n τ j ≤ num n) → (∀ n, (num n : ℝ) ≤ x) →
      (∀ n τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ n τ j = 0) →
      (∀ n, (start n : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ n n', n ≠ n' → detEqFromCols n = detEqFromCols n' → ∀ τ, (∃ j, ψ n τ j ≠ 0) → (∃ j, ψ n' τ j ≠ 0) →
        (start n : ℝ) * η + β₀ < start n' * η ∨ (start n' : ℝ) * η + β₀ < start n * η) →
    ∀ D : ℝ, ∀ J : ∀ n : ν, w.MulSemiringActionCarrier sc ((fun _ => q) n) fun τ' =>
        MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 K (start n) (ψ n τ'))) h η,
      SubmoduleExpIdentityCondition_2 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, iicRexp (frobeniusWeight L) K₀ (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, rexpInProof (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) +
          ∑ b, (rexpInProof (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) *
              eNNRealLeMetric (Real.log x) (univFilter_15 L η detEqFromCols start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * rexpInProof (Real.log x) (univFilter_15 L η detEqFromCols start ψ b)) +
          C * ∑ n, (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)) +
          Fintype.card β / Real.sqrt x := by
  obtain ⟨K₀, C, A, hStart⟩ := hl w₀ β₀ hβ₀ hβ₁
  refine ⟨K₀, C, A, fun a => ?_⟩
  obtain ⟨c, hc⟩ := hStart a
  refine ⟨c, fun B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc B
  refine ⟨x₀, ?_⟩
  intro x hx η hη₁ hη₂ K hK w hw sc h hS q _ hq₁ hq₂ ν β _ _ _ _ detEqFromCols hν hβ hAddBound_18 start num ψ hψ hnum hEvalEqZero_2
    hstart hdisj D J hJImpl
  obtain ⟨f, hf⟩ := GetEquivOfForallMemListApplyEqIffTheory.univIdentity_79 ν
  obtain ⟨eB⟩ : Nonempty (β ≃ Fin (Fintype.card β)) := ⟨Fintype.equivFin β⟩
  have hF : ∀ b : Fin (Fintype.card β),
      univFilter_10 L η (fun α => eB (detEqFromCols (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b =
        univFilter_15 L η detEqFromCols start ψ (eB.symm b) := by
    intro b
    funext τ u
    simp only [univFilter_10, univFilter_15, Finset.sum_filter]
    exact Fintype.sum_equiv f _ _ fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply]
  have hclosedInProof : ∀ G : ((L ≃ₐ[ℚ] L) → ℝ → ℝ) → ℝ,
      ∑ b, G (univFilter_10 L η (fun α => eB (detEqFromCols (f α))) (fun α => start (f α)) (fun α => ψ (f α)) b) =
        ∑ b, G (univFilter_15 L η detEqFromCols start ψ b) := fun G =>
    Fintype.sum_equiv eB.symm _ _ fun b => by rw [hF]
  have key := hx₀ x hx η hη₁ hη₂ K hK w hw sc h hS q hq₁ hq₂ (Fintype.card ν) (Fintype.card β)
    (fun α => eB (detEqFromCols (f α))) hν hβ
    (fun b => by
      rw [Finset.card_equiv f (t := Finset.univ.filter fun n => detEqFromCols n = eB.symm b)
        (fun α => by simp [Equiv.apply_eq_iff_eq_symm_apply])]
      exact hAddBound_18 _)
    (fun α => start (f α)) (fun α => num (f α)) (fun α => ψ (f α))
    (fun α τ j => hψ _ τ j) (fun α => hnum _) (fun α τ j => hEvalEqZero_2 _ τ j) (fun α => hstart _)
    (fun α α' hNeInProof hb τ h₁ h₂ => hdisj _ _ (fun e => hNeInProof (f.injective e)) (eB.injective hb) τ h₁ h₂)
    D (fun α => J (f α))
    (by
      intro X hX
      have hY : IsUniformLocal fun o (n : ν) => X (f.symm n) o :=
        ExportDependsOnTheory.submoduleIndep hX (Equiv.arrowCongr f (Equiv.refl _))
      have hX' : (fun α => (fun (n : ν) => X (f.symm n)) (f α)) = X := by
        funext α
        exact congrArg (X : Fin (Fintype.card ν) → MixedSampleSpace → expIdentity w.D q) (f.symm_apply_apply α)
      have e := GetEquivOfForallMemListApplyEqIffTheory.spanUnivIdentity_13 w f hf J fun n => X (f.symm n)
      rw [hX'] at e
      rw [← e, Fintype.card_fin]
      exact hJImpl _ hY)
  rw [hclosedInProof (fun F => iicRexp (frobeniusWeight L) K₀ (Real.log x) F), hclosedInProof (fun F => rexpInProof (Real.log x) F),
    hclosedInProof (fun F => rexpInProof (Real.log x) F * eNNRealLeMetric (Real.log x) F / Fintype.card (L ≃ₐ[ℚ] L) +
      Real.log x ^ 2 * rexpInProof (Real.log x) F),
    Equiv.sum_comp f (fun n => (num n : ℝ) ^ 2 * Real.exp (-((start n : ℝ) * η)))] at key
  exact key

end ArtinLSeries.SubTranscendentalCondition

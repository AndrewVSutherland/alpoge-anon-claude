import P.AbcPolynomialMethod.EtaleChartSizes.ArithmeticVariantsCondition

namespace ExplicitBounds.NumberFieldAbc.ChartSizes
open NumberFieldAbc.FinalStage
open Fintype (card)

namespace EtaleCoordinatesShiftCondition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def analyticAtIdentity_3 (κ : EtaleCoordinates σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem injectiveEtaleCoordinates : Function.Injective (analyticAtIdentity_3 : EtaleCoordinates σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [analyticAtIdentity_3, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def univPiFinset_3 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem memProductMemUnivMem {W : ℕ} {κ : EtaleCoordinates σ s s' r} (h : κ.ShiftCondition W) :
    analyticAtIdentity_3 κ ∈ univPiFinset_3 σ s s' r W := by
  simp only [univPiFinset_3, analyticAtIdentity_3, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
    Finset.mem_Icc, true_and, and_true]
  intro l
  have := h.1 l
  omega

theorem cardBound_110 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem cardBound_127 (W : ℕ) : (univPiFinset_3 σ s s' r W).card ≤ arithmeticVariants_3 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hIccEqIco : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hIccEqIco, Finset.prod_const, Finset.card_univ, hN]
  simp only [univPiFinset_3, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := cardBound_110 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold arithmeticVariants_3
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end EtaleCoordinatesShiftCondition

open EtaleCoordinatesShiftCondition in
theorem etaleCoordinatesInjOn : EtaleCoordinatesShiftCondition := by
  intro σ _ _ s s' r W
  have hsub : analyticAtIdentity_3 '' {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W} ⊆ ↑(univPiFinset_3 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact memProductMemUnivMem hκ
  have hinj : Set.InjOn analyticAtIdentity_3 {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W} := injectiveEtaleCoordinates.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (analyticAtIdentity_3 '' {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W}).ncard ≤
        (↑(univPiFinset_3 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (univPiFinset_3 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ arithmeticVariants_3 (card σ + r) s' W := cardBound_127 W

end ExplicitBounds.NumberFieldAbc.ChartSizes

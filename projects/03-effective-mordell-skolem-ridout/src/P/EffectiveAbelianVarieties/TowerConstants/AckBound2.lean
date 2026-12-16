import P.EffectiveAbelianVarieties.TowerConstants.Natural
import P.EffectiveAbelianVarieties.TowerConstants.TowerConstantsGt

namespace ExplicitAbelianVarieties

private theorem towerConstants_17 : TowerConstantsImpl id 4 naturalInProof_12 :=
  have h : TowerConstantsImpl id 0 fun g : ℕ => g := .algebraMapIdentity .id fun _ => le_rfl
  have h₁ := h.add (.const (c := 1) (by decide))
  .mul (h₁.mono (by decide)) (.pow (h₁.mul (.const (by decide))) (h.mono (by decide)))

private theorem towerConstantsGt_6 :
    TowerConstantsImpl (fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 + x.2.2) 1 fun x => naturalInProof_15 x.1 x.2.1 x.2.2 :=
  .mul (.algebraMapIdentity (ComputableAlgebraicNumbers.affineHeightIdeal.computableGt .snd) fun _ => by omega) (.algebraMapIdentity (ComputableAlgebraicNumbers.affineHeightIdeal.snd .snd) fun _ => by omega)

theorem computableGt_114 : Computable naturalInProof_12 ∧ (Computable fun x : ℕ × ℕ × ℕ => naturalInProof_15 x.1 x.2.1 x.2.2) ∧
    Computable factorialInProof_46 ∧ Computable₂ factorialInProof_61 :=
  ⟨towerConstants_17.1, towerConstantsGt_6.1, towerConstants_7.1, towerConstantsGt_3.1⟩

theorem ackBound_26 {r : ℕ} (hr : 5 ≤ r) : (∀ g, naturalInProof_12 g ≤ ack r (g + 5)) ∧
    (∀ g N k, naturalInProof_15 g N k ≤ ack r (g + N + k + 5)) ∧ (∀ g, factorialInProof_46 g ≤ ack r (g + 5)) ∧
    ∀ g M, factorialInProof_61 g M ≤ ack r (g + M + 5) :=
  ⟨fun g => (towerConstants_17.ackBound_20 (by decide) g).trans (ack_mono_left _ hr),
    fun g N k => (towerConstantsGt_6.ackBound_20 (by decide) (g, N, k)).trans (ack_mono_left _ hr),
    fun g => (towerConstants_7.ackBound_20 (by decide) g).trans (ack_mono_left _ hr),
    fun g M => (towerConstantsGt_3.ackBound_20 (by decide) (g, M)).trans (ack_mono_left _ hr)⟩

end ExplicitAbelianVarieties

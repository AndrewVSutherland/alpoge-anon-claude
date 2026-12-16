module

public import P.GaloisResidueFamilies.GaloisStepSchedules.Submodule

@[expose] public section

noncomputable section
namespace ArtinLSeries.ResidueInvariance.InjOnOfNodupMapIdxOfGetElemTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem univEqToList {α : Type} (s : Finset α) :
    ∃ σ : Fin s.card → α, (Finset.univ : Finset (Fin s.card)).toList.map σ = s.toList := by
  have hl : (Finset.univ : Finset (Fin s.card)).toList.Nodup := Finset.nodup_toList _
  have hlen : (Finset.univ : Finset (Fin s.card)).toList.length = s.toList.length := by
    simp [Finset.length_toList]
  refine ⟨fun i => s.toList[(Finset.univ : Finset (Fin s.card)).toList.idxOf i]'(by
    rw [← hlen]; exact List.idxOf_lt_length_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))), ?_⟩
  refine List.ext_getElem (by simp [Finset.length_toList]) fun j h1 h2 => ?_
  simp only [List.getElem_map, hl.idxOf_getElem]

theorem spanIdentity_124 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {α : Type} {s : Finset α} {n : ℕ}
    {σ : Fin n → α} (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (u : α → X) :
    boxSum s u = boxSum Finset.univ (u ∘ σ) := by
  unfold boxSum
  rw [← List.map_map, h]

theorem injectiveInProof_116 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) : Function.Injective σ := by
  intro i j hij
  have hd : ((Finset.univ : Finset (Fin n)).toList.map σ).Nodup := h ▸ Finset.nodup_toList s
  exact List.inj_on_of_nodup_map hd (Finset.mem_toList.2 (Finset.mem_univ i))
    (Finset.mem_toList.2 (Finset.mem_univ j)) hij

theorem sMembership_33 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) (i : Fin n) : σ i ∈ s := by
  rw [← Finset.mem_toList, ← h]
  exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))

theorem aIdentity_107 {α : Type} {s : Finset α} {n : ℕ} {σ : Fin n → α}
    (h : (Finset.univ : Finset (Fin n)).toList.map σ = s.toList) {a : α} (ha : a ∈ s) : ∃ i, σ i = a := by
  rw [← Finset.mem_toList, ← h, List.mem_map] at ha
  obtain ⟨i, -, hi⟩ := ha
  exact ⟨i, hi⟩

end ArtinLSeries.ResidueInvariance.InjOnOfNodupMapIdxOfGetElemTheory

module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

private lemma vEqZero_16 {K : Type} [Field K] {n : ℕ} (N : Submodule K (Fin n → K)) :
    ∃ S : Finset (Fin n), (∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i) ∧
      ∀ v ∈ N, (∀ i ∈ S, v i = 0) → v = 0 := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset (Fin n) => ∀ t : Fin n → K, ∃ w ∈ N, ∀ i ∈ S, w i = t i)
    Finset.card ⟨∅, by simpa using ⟨0, N.zero_mem⟩⟩
  rw [Finset.mem_filter] at hS
  refine ⟨S, hS.2, fun v hvImpl hvSImpl => ?_⟩
  by_contra hNeInProof
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hNeInProof
  have hiS : i ∉ S := fun h => hi (hvSImpl i h)
  have hP : ∀ t : Fin n → K, ∃ w ∈ N, ∀ j ∈ insert i S, w j = t j := by
    intro t
    obtain ⟨w, hw, hwS⟩ := hS.2 t
    refine ⟨w + ((t i - w i) / v i) • v, N.add_mem hw (N.smul_mem _ hvImpl), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hi]
      ring
    · simp [hwS j hj, hvSImpl j hj]
  have hle := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
  rw [Finset.card_insert_of_notMem hiS] at hle
  omega

theorem sumEqZero_12 {K : Type} [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ K K) (N : Submodule K (Fin n → K))
    (hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * D l (u p)) ∈ N) :
    ∃ (m : ℕ) (e : Fin m → Fin n → K) (σ : Fin m → Fin n), (∀ s, e s ∈ N) ∧
      (∀ s s', e s (σ s') = if s = s' then 1 else 0) ∧ (∀ v ∈ N, v = ∑ s, v (σ s) • e s) ∧
      ∀ v ∈ N, ∀ s p, ∑ l, v l * D l (e s p) = 0 := by
  classical
  obtain ⟨S, hsurj, hinj⟩ := vEqZero_16 N
  obtain ⟨σ, hInjectiveIdentity_4, hinclInProof, ballInProof_13⟩ : ∃ σ : Fin S.card → Fin n, Function.Injective σ ∧
      (∀ s, σ s ∈ S) ∧ ∀ i ∈ S, ∃ s, σ s = i :=
    ⟨fun s => (S.equivFin.symm s : Fin n), fun a b h => S.equivFin.symm.injective (Subtype.ext h),
      fun s => (S.equivFin.symm s).2, fun i hi => ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩
  have hVIdentity_3 : ∀ v ∈ N, (∀ s, v (σ s) = 0) → v = 0 := fun v hvImpl h => hinj v hvImpl fun i hi => by
    obtain ⟨s, rfl⟩ := ballInProof_13 i hi
    exact h s
  choose e he hHrange_2 using fun s : Fin S.card => hsurj fun i => if i = σ s then 1 else 0
  have hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0 := by
    intro s s'
    rw [hHrange_2 s (σ s') (hinclInProof s')]
    exact if_congr (hInjectiveIdentity_4.eq_iff.trans eq_comm) rfl rfl
  have hspanImpl : ∀ v ∈ N, v = ∑ s, v (σ s) • e s := by
    intro v hvImpl
    have hmem : v - ∑ s, v (σ s) • e s ∈ N :=
      N.sub_mem hvImpl (N.sum_mem fun s _ => N.smul_mem _ (he s))
    refine sub_eq_zero.mp (hVIdentity_3 _ hmem fun s' => ?_)
    simp [Finset.sum_apply, hδ]
  refine ⟨S.card, e, σ, he, hδ, hspanImpl, fun v hvImpl s p => ?_⟩
  have sumApply : ∀ s', ∑ l, v l * D l (e s (σ s')) = 0 := by
    intro s'
    rw [hδ]
    split_ifs <;> simp
  have h0 : (fun p => ∑ l, v l * D l (e s p)) = 0 := by
    rw [hspanImpl _ (hN v hvImpl (e s) (he s))]
    exact Finset.sum_eq_zero fun s' _ => by simp only [sumApply, zero_smul]
  exact congrFun h0 p

end Corollaries.GeneratedCotangent

import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

open IntermediateField Module
open scoped NNReal

namespace Arithmetic.FunctionFieldCurves.HNNLinearTheory

section Linear

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem appendSumUnivAdd_3 {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    {e' : Fin s → V} (h : UnivSupCondition b ν (Fin.append e e')) : UnivSupCondition b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [Fin.sum_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
    | right i => simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun j => b (Fin.append a 0 j)) (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem vEqZero_16 {r : ℕ} (U : Submodule Ω (Fin r → Ω)) :
    ∃ (s : ℕ) (u : Fin s → Fin r → Ω) (p : Fin s → Fin r), (∀ k, u k ∈ U) ∧
      (∀ x ∈ U, x = ∑ k, x (p k) • u k) ∧ ∀ k l, u k (p l) = if k = l then 1 else 0 := by
  classical
  obtain ⟨P, hHPdeg_2, hPmax⟩ : ∃ P : Finset (Fin r), (∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ P, x j = y j) ∧
      ∀ Q : Finset (Fin r), (∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ Q, x j = y j) → Q.card ≤ P.card := by
    have hNeInProof : (Finset.univ.filter fun P : Finset (Fin r) =>
        ∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ P, x j = y j).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨0, U.zero_mem, by simp⟩⟩⟩
    obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ Finset.card hNeInProof
    exact ⟨P, (Finset.mem_filter.mp hP).2,
      fun Q hQ => hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)⟩
  have hinj : ∀ x ∈ U, (∀ j ∈ P, x j = 0) → x = 0 := by
    intro x hx hP
    by_contra hNeInProof
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by simpa using Function.ne_iff.mp hNeInProof
    have hValuationEqBy_3 : j ∉ P := fun h => hj (hP j h)
    have hgood : ∀ y : Fin r → Ω, ∃ z ∈ U, ∀ i ∈ insert j P, z i = y i := by
      intro y
      obtain ⟨z, hz, hzy⟩ := hHPdeg_2 y
      refine ⟨z + ((y j - z j) / x j) • x, U.add_mem hz (U.smul_mem _ hx), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hj]
        ring
      · simp [hzy i hi, hP i hi]
    have := hPmax _ hgood
    rw [Finset.card_insert_of_notMem hValuationEqBy_3] at this
    omega
  let p : Fin P.card → Fin r := fun k => (P.equivFin.symm k).1
  have hInjectiveEqEquivFin : Function.Injective p := fun k l h => P.equivFin.symm.injective (Subtype.ext h)
  choose u hu hupImpl using fun k => hHPdeg_2 (Pi.single (p k) 1)
  have sumApply : ∀ k l, u k (p l) = if k = l then 1 else 0 := by
    intro k l
    rw [hupImpl k (p l) (P.equivFin.symm l).2, Pi.single_apply]
    by_cases existsDenCast : k = l
    · simp [existsDenCast]
    · have hp : p l ≠ p k := fun h => existsDenCast (hInjectiveEqEquivFin h).symm
      simp [existsDenCast, hp]
  refine ⟨P.card, u, p, hu, fun x hx => ?_, sumApply⟩
  have hy : x - ∑ k, x (p k) • u k ∈ U :=
    U.sub_mem hx (U.sum_mem fun k _ => U.smul_mem _ (hu k))
  refine (sub_eq_zero.mp (hinj _ hy fun j hj => ?_))
  obtain ⟨l, rfl⟩ : ∃ l, p l = j := ⟨P.equivFin ⟨j, hj⟩, by simp [p]⟩
  simp [Finset.sum_apply, sumApply]

end Linear

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem oneNeZeroInProof_6 (x : Ω) : CharZeroIsHomogeneousCondition (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  classical
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun b hb => hb.le⟩

theorem keyInductionOnGt {ι : Type} [Fintype ι]
    (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    {p : ι → FieldPointAbsoluteValueStrictData L t → Prop} (h : ∀ i, CharZeroIsHomogeneousCondition (p i)) : CharZeroIsHomogeneousCondition fun b => ∀ i, p i b := by
  classical
  have key : ∀ S : Finset ι, CharZeroIsHomogeneousCondition fun b => ∀ i ∈ S, p i b := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j S hj ih =>
      obtain ⟨a, ha, h'⟩ := hA _ _ (h j) ih
      refine ⟨a, ha, fun b hb i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (h' b hb).1
      · exact (h' b hb).2 i hi
  obtain ⟨a, ha, h'⟩ := key Finset.univ
  exact ⟨a, ha, fun b hb i => h' b hb i (Finset.mem_univ i)⟩

end Arithmetic.FunctionFieldCurves.HNNLinearTheory

namespace Arithmetic.FunctionFieldCurves

open HNNLinearTheory in
theorem vHspan : ValuationConditionVSubmodule_4 := by
  intro hN hM L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν W W' hW hle
  classical
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, s, e, e', hs, -, appendInProof_8⟩ := (hN Ω V V b.1).sub (ν b) W W' (hW.1 b) hle
    exact ⟨r, e, hs, appendSumUnivAdd_3 appendInProof_8⟩
  obtain ⟨N, r, e, hspanImpl, logHeightLeNum, hae⟩ := hW.2
  have hML := hM L Ω t hB
  obtain ⟨s, u, p, hu, hUspan, sumApply⟩ := vEqZero_16 (W'.comap (Fintype.linearCombination Ω e))
  have hu' : ∀ k, ∑ j, u k j • e j ∈ W' := fun k => by
    simpa [Fintype.linearCombination_apply] using hu k
  obtain ⟨N', hNN', hmem, -⟩ :=
    hML.level N (Finset.univ.image fun mulEqAdd : Fin s × Fin r => u mulEqAdd.1 mulEqAdd.2)
  have hmemImpl : ∀ k j, u k j ∈ N'.1 := fun k j =>
    hmem _ (Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩)
  have hsum : ∀ a : Fin s → Ω, ∑ k, a k • ∑ j, u k j • e j = ∑ j, (∑ k, a k * u k j) • e j := by
    intro a
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨N', s, fun k => ∑ j, u k j • e j, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hu' k
    · intro y hy
      have hyWImpl : y ∈ Submodule.span Ω (Set.range e) := hspanImpl ▸ hle hy
      obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hyWImpl
      have hxU : x ∈ W'.comap (Fintype.linearCombination Ω e) := by
        simpa [Fintype.linearCombination_apply] using hy
      have hx : ∑ j, x j • e j = ∑ k, x (p k) • ∑ j, u k j • e j := by
        rw [hsum]
        conv_lhs => rw [hUspan x hxU]
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hx]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro γ b b' algebraMapInProof_147 a
    let γ₀ : Ω ≃ₐ[N.1] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv)
      (fun x => γ.commutes ⟨x.1, hNN' x.2⟩)
    have hHNN : b.MatrixAlgCondition γ₀ b' := fun a => algebraMapInProof_147 a
    simp only [hsum]
    rw [logHeightLeNum γ₀ b b' hHNN]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hfix : ∀ k, γ (u k j) = u k j := fun k => γ.commutes ⟨u k j, hmemImpl k j⟩
    have linkInProof_2 : ∀ x, γ₀ x = γ x := fun _ => rfl
    simp [linkInProof_2, map_sum, map_mul, hfix]
  · have hNormLeX : CharZeroIsHomogeneousCondition (L := L) (t := t) fun b => ∀ mulEqAdd : Fin s × Fin r, b.1 (u mulEqAdd.1 mulEqAdd.2) ≤ 1 :=
      keyInductionOnGt hML.both fun mulEqAdd => oneNeZeroInProof_6 (u mulEqAdd.1 mulEqAdd.2)
    obtain ⟨c, hc0, hc⟩ := hML.both _ _ hae hNormLeX
    refine ⟨c, hc0, fun b hb a => ?_⟩
    obtain ⟨appendInProof_8, hle1⟩ := hc b hb
    rw [hsum, appendInProof_8]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      apply Valuation.map_sum_le
      intro k _
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right (by positivity) (hle1 (k, j))).trans
        (Finset.le_sup (f := fun l => b.1 (a l)) (Finset.mem_univ k))
    · apply Finset.sup_le
      intro k _
      have hk : ∑ l, a l * u l (p k) = a k := by simp [sumApply]
      have := Finset.le_sup (f := fun j => b.1 (∑ l, a l * u l j)) (Finset.mem_univ (p k))
      simpa [hk] using this

end Arithmetic.FunctionFieldCurves

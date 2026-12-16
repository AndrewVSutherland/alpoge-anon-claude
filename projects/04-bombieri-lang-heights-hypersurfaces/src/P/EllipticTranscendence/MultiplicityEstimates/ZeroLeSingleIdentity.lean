import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.IsComplQuotientAddGroup
import P.EllipticTranscendence.MultiplicityEstimates.NLePow

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z Module

noncomputable section

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem latticeEq {i : Fin 4} (hi : (i : ℕ) < 2) : Λ.detEqFromCols i = Λ.L1 := by
  simp [PeriodPairMatrixPrimData.detEqFromCols, hi]

theorem latticeEq_2 {i : Fin 4} (hi : ¬ (i : ℕ) < 2) : Λ.detEqFromCols i = Λ.L2 := by
  simp [PeriodPairMatrixPrimData.detEqFromCols, hi]

theorem singleMembership_6 (j : Fin 4) {t : ℂ} (ht : t ∈ (Λ.detEqFromCols j).lattice) :
    Pi.single j t ∈ Λ.submoduleRatFunc := by
  rw [PeriodPairMatrixPrimData.submoduleRatFunc, AddSubgroup.mem_pi]
  intro i _
  by_cases hij : i = j
  · subst hij; simpa using ht
  · simp [hij]

theorem latticeMembership_3 {J : Finset (Fin 4)} {x : Fin 4 → ℂ} (hx : x ∈ addSubgroupInProof_27 Λ J) (i : Fin 4) :
    x i ∈ (Λ.detEqFromCols i).lattice := by
  have h1 : x ∈ Λ.submoduleRatFunc := (AddSubgroup.mem_inf.mp hx).1
  rw [PeriodPairMatrixPrimData.submoduleRatFunc, AddSubgroup.mem_pi] at h1
  exact h1 i (Set.mem_univ i)

theorem matrixNeZero_3 (hN : Λ.N ≠ 0) : (Λ.M.det : ℂ) ≠ 0 := by
  have : Λ.M.det ≠ 0 := fun h => hN (by simp [PeriodPairMatrixPrimData.N, h])
  exact_mod_cast this

theorem matrixEqAdd_20 (u : Fin 2 → ℂ) :
    Matrix.toLin' Λ.continuousMultilinearMap u = ![(Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1,
      (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1, u 0, u 1] := by
  funext k
  fin_cases k <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, PeriodPairMatrixPrimData.continuousMultilinearMap, Fin.sum_univ_two]

theorem mLeK_3 (m K s : ℕ) (hs : 1 ≤ s) (h : m * (K ^ 2 + 1) ^ s ≤ K ^ 3) : m ≤ K := by
  have h1 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ s := Nat.le_self_pow (by omega) _
  have h2 : m * (K ^ 2 + 1) ≤ K ^ 3 := le_trans (Nat.mul_le_mul_left _ h1) h
  by_contra hc
  push Not at hc
  have : (K + 1) * (K ^ 2 + 1) ≤ m * (K ^ 2 + 1) := Nat.mul_le_mul_right _ hc
  nlinarith

theorem powBoundInProof_1306 (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (v : Fin 4 → ℂ) (hv0Impl : v ≠ 0) (hvW : v ∈ Λ.subgroupAdicCompletion) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (subringMvPowerSeries_2 J) (ℂ ∙ v)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ addSubgroupInProof_27 Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  let f : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then ‖v k‖ ^ 2 else (Λ.N : ℝ) * ‖v k‖ ^ 2
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  have rEqZero : ∀ k, f k = 0 → v k = 0 := by
    intro k hk
    simp only [f] at hk
    split_ifs at hk
    · simpa using hk
    · have : ‖v k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
  have hDerivIdentity_2 : ∀ k, 0 ≤ f k := fun k => by
    simp only [f]; split_ifs <;> positivity
  have hvj : v j ≠ 0 := by
    intro hvj
    apply hv0Impl
    funext k
    apply rEqZero
    have h1 := hj k (Finset.mem_univ k)
    have h2 : f j = 0 := by simp [f, hvj]
    linarith [hDerivIdentity_2 k]
  set J := Finset.univ.erase j with hJImpl
  have hjJImpl : j ∉ J := Finset.notMem_erase j _
  have hmemJ : ∀ y : Fin 4 → ℂ, y j = 0 → y ∈ subringMvPowerSeries_2 J := by
    intro y hy k hk
    have : k = j := by
      by_contra hkj
      exact hk (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    rw [this, hy]
  have hc : IsCompl (subringMvPowerSeries_2 J) (ℂ ∙ v) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxv
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      have : a * v j = 0 := by simpa using hx j hjJImpl
      rcases mul_eq_zero.mp this with h | h
      · rw [h, zero_smul]
      · exact absurd h hvj
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨x - (x j / v j) • v, hmemJ _ ?_, (x j / v j) • v,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v), by abel⟩
      simp [hvj]
  have hproj : ∀ x, proj hc x = x - (x j / v j) • v := by
    intro x
    apply projEqY hc (hmemJ _ (by simp [hvj]))
    rw [sub_sub_cancel]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  have hWV : ¬ Λ.subgroupAdicCompletion ≤ ℂ ∙ v := by
    intro hle
    have := Submodule.finrank_mono hle
    rw [finrankIdentity_62, finrank_span_singleton hv0Impl] at this
    omega
  have hs := sigPosInProof Λ hc hWV
  have hJcImpl : J.card = 3 := by
    rw [hJImpl, Finset.card_erase_of_mem (Finset.mem_univ j)]; rfl
  obtain ⟨m, hm1, hMultiplicityEqBy, hmkImpl⟩ := eeInProof Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hJcImpl] at hMultiplicityEqBy
  have hMinpolyIdentity := mLeK_3 m K _ hs hMultiplicityEqBy
  obtain ⟨u, hu⟩ := hvW
  rw [matrixEqAdd_20] at hu
  have evalIffAeval_2 : v 0 = (Λ.M 0 0 : ℂ) * u 0 + (Λ.M 0 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have aevalEqOptionEquivLeft : v 1 = (Λ.M 1 0 : ℂ) * u 0 + (Λ.M 1 1 : ℂ) * u 1 := by rw [← hu]; rfl
  have optionEquivLeftEqAeval_2 : v 2 = u 0 := by rw [← hu]; rfl
  have subringGt_3 : v 3 = u 1 := by rw [← hu]; rfl
  have hdetImpl := matrixNeZero_3 Λ hN
  have hotherImpl : ∃ i : Fin 4, ((i : ℕ) < 2 ↔ ¬ (j : ℕ) < 2) ∧ v i ≠ 0 := by
    by_cases hCase_8 : (j : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : v 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : v 3 = 0 := hno 3 (by simp <;> omega)
      apply hv0Impl
      rw [optionEquivLeftEqAeval_2] at h2
      rw [subringGt_3] at h3
      funext k
      fin_cases k
      · simp [evalIffAeval_2, h2, h3]
      · simp [aevalEqOptionEquivLeft, h2, h3]
      · simp [optionEquivLeftEqAeval_2, h2]
      · simp [subringGt_3, h3]
    · by_contra hno
      push Not at hno
      have h0 : v 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : v 1 = 0 := hno 1 (by simp <;> omega)
      apply hv0Impl
      rw [evalIffAeval_2] at h0
      rw [aevalEqOptionEquivLeft] at h1
      rw [Matrix.det_fin_two] at hdetImpl
      push_cast at hdetImpl
      have hu0 : u 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * h0 - (Λ.M 0 1 : ℂ) * h1
        exact (mul_eq_zero.mp this).resolve_left hdetImpl
      have hu1 : u 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * u 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * h1 - (Λ.M 1 0 : ℂ) * h0
        exact (mul_eq_zero.mp this).resolve_left hdetImpl
      funext k
      fin_cases k
      · simp [evalIffAeval_2, hu0, hu1]
      · simp [aevalEqOptionEquivLeft, hu0, hu1]
      · simp [optionEquivLeftEqAeval_2, hu0]
      · simp [subringGt_3, hu1]
  obtain ⟨i, hib, hviImpl⟩ := hotherImpl
  have hij : i ≠ j := by
    rintro rfl
    tauto
  have hβ : ∀ t ∈ (Λ.detEqFromCols j).lattice, ((m : ℂ) * v i / v j) * t ∈ (Λ.detEqFromCols i).lattice := by
    intro t ht
    have := latticeMembership_3 Λ (hmkImpl _ (singleMembership_6 Λ j ht)) i
    rw [hproj] at this
    have e : (((m : ℂ) • ((Pi.single j t : Fin 4 → ℂ) - ((Pi.single j t : Fin 4 → ℂ) j / v j) • v) :
        Fin 4 → ℂ) i) =
        -(((m : ℂ) * v i / v j) * t) := by
      simp [Pi.single_apply, hij]
      ring
    rw [e] at this
    simpa using (Λ.detEqFromCols i).lattice.neg_mem this
  have hNeInProof : ((m : ℂ) * v i / v j) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hviImpl) hvj
  have hfi := hj i (Finset.mem_univ i)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hMinpolyIdentity 2
  by_cases hCase_8 : (j : ℕ) < 2
  · have hLattice_5 : ¬ (i : ℕ) < 2 := fun h => (hib.mp h) hCase_8
    rw [latticeEq Λ hCase_8, latticeEq_2 Λ hLattice_5] at hβ
    obtain ⟨k, hk⟩ := kIdentity_6 Λ hN hE _ hβ
    have hk0Impl : k ≠ 0 := by rintro rfl; exact hNeInProof (by rw [hk]; simp)
    simp only [f, if_pos hCase_8, if_neg hLattice_5] at hfi
    exact le_trans (nLePow_10 m Λ.N k _ _ hvj hk.symm hk0Impl hfi) hmm
  · have hLattice_5 : (i : ℕ) < 2 := hib.mpr hCase_8
    rw [latticeEq_2 Λ hCase_8, latticeEq Λ hLattice_5] at hβ
    obtain ⟨k, hk, integerInProof_15⟩ := existsPeriodPairMemLattice Λ hE _ hβ
    have hk0Impl : k ≠ 0 := by rintro rfl; exact hNeInProof (by rw [hk]; simp)
    simp only [f, if_neg hCase_8, if_pos hLattice_5] at hfi
    exact le_trans (nLePow_6 m Λ.N k _ _ hvj hk.symm hk0Impl integerInProof_15 (Nat.one_le_iff_ne_zero.mpr hN) hfi) hmm

end

end IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

namespace IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z Module

noncomputable section

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem singleIdentity_164 (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (k : Fin 4) (t : ℂ) :
    ℓ (Pi.single k t) = t * ℓ (Pi.single k 1) := by
  have : (Pi.single k t : Fin 4 → ℂ) = t • Pi.single k 1 := by
    funext i
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [this, map_smul, smul_eq_mul]

theorem aevalIdentity_64 (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (x : Fin 4 → ℂ) :
    ℓ x = ∑ k, x k * ℓ (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => singleIdentity_164 ℓ k (x k)

theorem powBoundInProof_1058 (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (ℓ : Module.Dual ℂ (Fin 4 → ℂ)) (hℓ : ℓ ≠ 0) (hW : Λ.subgroupAdicCompletion ≤ LinearMap.ker ℓ) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (subringMvPowerSeries_2 J) (LinearMap.ker ℓ)) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ addSubgroupInProof_27 Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  set c : Fin 4 → ℂ := fun k => ℓ (Pi.single k 1) with hCEqAdd
  have hLogEqMulLeMulOfNonnegLeft_5 : ∀ x, ℓ x = ∑ k, x k * c k := aevalIdentity_64 ℓ
  let g : Fin 4 → ℝ := fun k => if (k : ℕ) < 2 then (Λ.N : ℝ) * ‖c k‖ ^ 2 else ‖c k‖ ^ 2
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ g ⟨0, Finset.mem_univ 0⟩
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hg0 : ∀ k, g k = 0 → c k = 0 := by
    intro k hk
    simp only [g] at hk
    split_ifs at hk
    · have : ‖c k‖ ^ 2 = 0 := by
        rcases mul_eq_zero.mp hk with h | h
        · linarith
        · exact h
      simpa using this
    · simpa using hk
  have hDivNonnegIdentity_2 : ∀ k, 0 ≤ g k := fun k => by
    simp only [g]; split_ifs <;> positivity
  have hci : c i ≠ 0 := by
    intro hci
    apply hℓ
    refine LinearMap.ext fun x => ?_
    rw [hLogEqMulLeMulOfNonnegLeft_5]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h1 := hi k (Finset.mem_univ k)
    have h2 : g i = 0 := by simp [g, hci]
    rw [hg0 k (by linarith [hDivNonnegIdentity_2 k]), mul_zero]
  have hw1 := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.continuousMultilinearMap) ![1, 0])
  have hw2Impl := hW (LinearMap.mem_range_self (Matrix.toLin' Λ.continuousMultilinearMap) ![0, 1])
  rw [LinearMap.mem_ker, hLogEqMulLeMulOfNonnegLeft_5, matrixEqAdd_20] at hw1 hw2Impl
  simp [Fin.sum_univ_four] at hw1 hw2Impl
  have hdetImpl := matrixNeZero_3 Λ hN
  rw [Matrix.det_fin_two] at hdetImpl
  push_cast at hdetImpl
  have hotherImpl : ∃ j : Fin 4, ((j : ℕ) < 2 ↔ ¬ (i : ℕ) < 2) ∧ c j ≠ 0 := by
    by_cases hLattice_5 : (i : ℕ) < 2
    · by_contra hno
      push Not at hno
      have h2 : c 2 = 0 := hno 2 (by simp <;> omega)
      have h3 : c 3 = 0 := hno 3 (by simp <;> omega)
      rw [h2] at hw1
      rw [h3] at hw2Impl
      have hc0 : c 0 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 0 = 0 := by
          linear_combination (Λ.M 1 1 : ℂ) * hw1 - (Λ.M 1 0 : ℂ) * hw2Impl
        exact (mul_eq_zero.mp this).resolve_left hdetImpl
      have hc1 : c 1 = 0 := by
        have : ((Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0) * c 1 = 0 := by
          linear_combination (Λ.M 0 0 : ℂ) * hw2Impl - (Λ.M 0 1 : ℂ) * hw1
        exact (mul_eq_zero.mp this).resolve_left hdetImpl
      apply hci
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact hc0
      · exact hc1
    · by_contra hno
      push Not at hno
      have h0 : c 0 = 0 := hno 0 (by simp <;> omega)
      have h1 : c 1 = 0 := hno 1 (by simp <;> omega)
      rw [h0, h1] at hw1 hw2Impl
      simp at hw1 hw2Impl
      apply hci
      have : i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl
      · exact hw1
      · exact hw2Impl
  obtain ⟨j, hjb, hcj⟩ := hotherImpl
  have hij : j ≠ i := by
    rintro rfl
    tauto
  set J : Finset (Fin 4) := {i} with hJImpl
  have hmemJ : ∀ y : Fin 4 → ℂ, (∀ k, k ≠ i → y k = 0) → y ∈ subringMvPowerSeries_2 J := by
    intro y hy k hk
    exact hy k (by simpa [hJImpl] using hk)
  have hsingImpl : ∀ x : Fin 4 → ℂ, x ∈ subringMvPowerSeries_2 J → ℓ x = x i * c i := by
    intro x hx
    rw [hLogEqMulLeMulOfNonnegLeft_5, Finset.sum_eq_single i]
    · intro k _ hki
      rw [hx k (by simpa [hJImpl] using hki), zero_mul]
    · simp
  have hc : IsCompl (subringMvPowerSeries_2 J) (LinearMap.ker ℓ) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxk
      rw [LinearMap.mem_ker, hsingImpl x hx] at hxk
      have hxi : x i = 0 := (mul_eq_zero.mp hxk).resolve_right hci
      funext k
      by_cases hki : k = i
      · rw [hki, hxi]; rfl
      · exact hx k (by simpa [hJImpl] using hki)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      refine Submodule.mem_sup.mpr ⟨(ℓ x / c i) • Pi.single i 1, hmemJ _ ?_,
        x - (ℓ x / c i) • Pi.single i 1, ?_, by abel⟩
      · intro k hk; simp [hk]
      · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
        simp only [c] at hci ⊢
        field_simp
        ring
  have hproj : ∀ x, proj hc x = (ℓ x / c i) • Pi.single i 1 := by
    intro x
    apply projEqY hc (hmemJ _ (fun k hk => by simp [hk]))
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    simp only [c] at hci ⊢
    field_simp
    ring
  have hs := sigEqZero Λ hc hW
  obtain ⟨m, hm1, hMultiplicityEqBy, hmkImpl⟩ := eeInProof Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  rw [hs, pow_zero, mul_one, hJImpl, Finset.card_singleton, pow_one] at hMultiplicityEqBy
  have hβ : ∀ t ∈ (Λ.detEqFromCols j).lattice, ((m : ℂ) * c j / c i) * t ∈ (Λ.detEqFromCols i).lattice := by
    intro t ht
    have := latticeMembership_3 Λ (hmkImpl _ (singleMembership_6 Λ j ht)) i
    rw [hproj, singleIdentity_164] at this
    have e : (((m : ℂ) • ((t * ℓ (Pi.single j 1) / c i) • (Pi.single i 1 : Fin 4 → ℂ)) :
        Fin 4 → ℂ) i) = ((m : ℂ) * c j / c i) * t := by
      simp [c]
      ring
    rwa [e] at this
  have hNeInProof : ((m : ℂ) * c j / c i) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_ne_zero (mul_ne_zero this hcj) hci
  have hgjImpl := hi j (Finset.mem_univ j)
  have hmm : m ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hMultiplicityEqBy 2
  by_cases hLattice_5 : (i : ℕ) < 2
  · have hCase_8 : ¬ (j : ℕ) < 2 := fun h => (hjb.mp h) hLattice_5
    rw [latticeEq_2 Λ hCase_8, latticeEq Λ hLattice_5] at hβ
    obtain ⟨k, hk, integerInProof_15⟩ := existsPeriodPairMemLattice Λ hE _ hβ
    have hk0Impl : k ≠ 0 := by rintro rfl; exact hNeInProof (by rw [hk]; simp)
    simp only [g, if_neg hCase_8, if_pos hLattice_5] at hgjImpl
    exact le_trans (nLePow_6 m Λ.N k _ _ hci hk.symm hk0Impl integerInProof_15 (Nat.one_le_iff_ne_zero.mpr hN) hgjImpl) hmm
  · have hCase_8 : (j : ℕ) < 2 := hjb.mpr hLattice_5
    rw [latticeEq Λ hCase_8, latticeEq_2 Λ hLattice_5] at hβ
    obtain ⟨k, hk⟩ := kIdentity_6 Λ hN hE _ hβ
    have hk0Impl : k ≠ 0 := by rintro rfl; exact hNeInProof (by rw [hk]; simp)
    simp only [g, if_pos hCase_8, if_neg hLattice_5] at hgjImpl
    exact le_trans (nLePow_10 m Λ.N k _ _ hci hk.symm hk0Impl hgjImpl) hmm

end

end IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

namespace IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z Module

noncomputable section

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem detDvdMul (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k)
    (m : ℕ) (x : ℤ) (hx : ∀ t ∈ Λ.L1.lattice, ((m : ℂ) * x / Λ.M.det) * t ∈ Λ.L2.lattice) :
    Λ.M.det ∣ (m : ℤ) * x := by
  obtain ⟨k, hk⟩ := kIdentity_6 Λ hN hE _ hx
  have hd := matrixNeZero_3 Λ hN
  refine ⟨k, ?_⟩
  rw [div_eq_iff hd] at hk
  have : (((m : ℤ) * x : ℤ) : ℂ) = ((Λ.M.det * k : ℤ) : ℂ) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hk]; ring
  exact Int.cast_injective this

theorem powBoundInProof_1607 (hN : Λ.N ≠ 0)
    (hE : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) (K : ℕ)
    (H : ∀ (J : Finset (Fin 4)) (h : IsCompl (subringMvPowerSeries_2 J) Λ.subgroupAdicCompletion) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ addSubgroupInProof_27 Λ J → γ = γ') →
        Γ.card * (K ^ 2 + 1) ^ sig Λ h ≤ K ^ J.card) :
    Λ.N ≤ K ^ 2 := by
  classical
  have hd := matrixNeZero_3 Λ hN
  have hdd : (Λ.M.det : ℂ) = (Λ.M 0 0 : ℂ) * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 := by
    rw [Matrix.det_fin_two]; push_cast; ring
  set Δ : ℂ := (Λ.M.det : ℂ) with hΔ
  set a : ℂ := (Λ.M 0 0 : ℂ)
  set b : ℂ := (Λ.M 0 1 : ℂ)
  set c : ℂ := (Λ.M 1 0 : ℂ)
  set d : ℂ := (Λ.M 1 1 : ℂ)
  set J : Finset (Fin 4) := {2, 3} with hJImpl
  have hmemJ : ∀ y : Fin 4 → ℂ, y 0 = 0 → y 1 = 0 → y ∈ subringMvPowerSeries_2 J := by
    intro y h0 h1 k hk
    fin_cases k
    · exact h0
    · exact h1
    · exact absurd (by simp [hJImpl]) hk
    · exact absurd (by simp [hJImpl]) hk
  have hWmem : ∀ u : Fin 2 → ℂ, ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1] ∈ Λ.subgroupAdicCompletion := by
    intro u
    have := LinearMap.mem_range_self (Matrix.toLin' Λ.continuousMultilinearMap) u
    rwa [matrixEqAdd_20] at this
  have hc : IsCompl (subringMvPowerSeries_2 J) Λ.subgroupAdicCompletion := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxW
      obtain ⟨u, hu⟩ := hxW
      rw [matrixEqAdd_20] at hu
      have h0 : a * u 0 + b * u 1 = 0 := by rw [← hx 0 (by simp [hJImpl]), ← hu]; rfl
      have h1 : c * u 0 + d * u 1 = 0 := by rw [← hx 1 (by simp [hJImpl]), ← hu]; rfl
      have hu0 : u 0 = 0 := by
        have : Δ * u 0 = 0 := by rw [hdd]; linear_combination d * h0 - b * h1
        exact (mul_eq_zero.mp this).resolve_left hd
      have hu1 : u 1 = 0 := by
        have : Δ * u 1 = 0 := by rw [hdd]; linear_combination a * h1 - c * h0
        exact (mul_eq_zero.mp this).resolve_left hd
      rw [← hu]
      funext k
      fin_cases k <;> simp [hu0, hu1]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      set u : Fin 2 → ℂ := ![(d * x 0 - b * x 1) / Δ, (-(c * x 0) + a * x 1) / Δ]
      refine Submodule.mem_sup.mpr ⟨x - ![a * u 0 + b * u 1, c * u 0 + d * u 1, u 0, u 1],
        hmemJ _ ?_ ?_, _, hWmem u, by abel⟩
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [hdd]; ring
      · simp only [Pi.sub_apply, u]
        simp
        field_simp
        rw [hdd]; ring
  have hs := sigEqZero Λ hc le_rfl
  obtain ⟨m, hm1, hMultiplicityEqBy, hmkImpl⟩ := eeInProof Λ hc _ _ (Nat.one_le_pow _ _ (by omega)) (H J hc)
  have hJcImpl : J.card = 2 := by rw [hJImpl]; rfl
  rw [hs, pow_zero, mul_one, hJcImpl] at hMultiplicityEqBy
  have hL1Impl : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.detEqFromCols 0).lattice := fun t ht => by
    rw [latticeEq Λ (by decide)]; exact ht
  have hLogEqLogNonneg_39 : ∀ t, t ∈ Λ.L1.lattice → t ∈ (Λ.detEqFromCols 1).lattice := fun t ht => by
    rw [latticeEq Λ (by decide)]; exact ht
  have hB2 : (Λ.detEqFromCols 2) = Λ.L2 := latticeEq_2 Λ (by decide)
  have frameInProof_3 : (Λ.detEqFromCols 3) = Λ.L2 := latticeEq_2 Λ (by decide)
  have hp0 : ∀ t : ℂ, proj hc (Pi.single 0 t) = ![0, 0, -(d * t / Δ), c * t / Δ] := by
    intro t
    apply projEqY hc (hmemJ _ rfl rfl)
    have := hWmem ![d * t / Δ, -(c * t / Δ)]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [hdd] <;> ring
  have hp1 : ∀ t : ℂ, proj hc (Pi.single 1 t) = ![0, 0, b * t / Δ, -(a * t / Δ)] := by
    intro t
    apply projEqY hc (hmemJ _ rfl rfl)
    have := hWmem ![-(b * t / Δ), a * t / Δ]
    convert this using 1
    funext k
    fin_cases k <;> simp <;> field_simp <;> rw [hdd] <;> ring
  have hRangeNotMem : ∀ i j, Λ.M.det ∣ (m : ℤ) * Λ.M i j := by
    intro i j
    apply detDvdMul Λ hN hE m
    intro t ht
    have h0 := hmkImpl _ (singleMembership_6 Λ 0 (hL1Impl t ht))
    have h1 := hmkImpl _ (singleMembership_6 Λ 1 (hLogEqLogNonneg_39 t ht))
    rw [hp0] at h0
    rw [hp1] at h1
    have hLinearCombinationIdentity_2 := latticeMembership_3 Λ h0 2
    have hLinearCombinationIdentity := latticeMembership_3 Λ h0 3
    have hAddCommIdentity := latticeMembership_3 Λ h1 2
    have hAddCommIdentity_2 := latticeMembership_3 Λ h1 3
    rw [hB2] at hLinearCombinationIdentity_2 hAddCommIdentity
    rw [frameInProof_3] at hLinearCombinationIdentity hAddCommIdentity_2
    simp at hLinearCombinationIdentity_2 hLinearCombinationIdentity hAddCommIdentity hAddCommIdentity_2
    fin_cases i <;> fin_cases j
    · convert hAddCommIdentity_2 using 1; simp only [a, Δ]; simp; ring
    · convert hAddCommIdentity using 1; simp only [b, Δ]; simp; ring
    · convert hLinearCombinationIdentity using 1; simp only [c, Δ]; simp; ring
    · convert hLinearCombinationIdentity_2 using 1; simp only [d, Δ]; simp; ring
  have h1 := aDvdN Λ (m : ℤ) Λ.M.det hRangeNotMem
  have h2 : (Λ.N : ℤ) ∣ (m : ℤ) := Int.natAbs_dvd.mpr h1
  have h3 : Λ.N ∣ m := Int.natCast_dvd_natCast.mp h2
  exact le_trans (Nat.le_of_dvd (by omega) h3) hMultiplicityEqBy

end

end IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

namespace IsogenyEstimates.TranscendenceMethod.Z

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory Module

theorem zeroLeSingleIdentity : ContainsSpecialLinearCardCondition_11 := by
  intro l Λ D V hV hE H
  classical
  by_cases hN : Λ.N = 0
  · rw [hN]; exact Nat.zero_le _
  set K := 144 * D with hLogIdentity_4
  have hK : 1 ≤ K := by
    by_contra hK0
    have hFinProdFinEquiv : K = 0 := by omega
    obtain ⟨J0Impl, h0⟩ := singleIdentity_43 V
    have hJ0Impl : J0Impl.card ≠ 0 := by
      intro hc
      rw [Finset.card_eq_zero] at hc
      subst hc
      apply hV
      have := h0.sup_eq_top
      rwa [emptyEqBot_4, bot_sup_eq] at this
    have := H J0Impl h0 {0}
      (fun γ hγ => ⟨0, Λ.submoduleRatFunc.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [hFinProdFinEquiv] at this
    simp [zero_pow hJ0Impl] at this
  suffices h2 : Λ.N ≤ K ^ 2 from le_trans h2 (Nat.pow_le_pow_right hK (by norm_num))
  by_cases hWV : Λ.subgroupAdicCompletion ≤ V
  · by_cases hVW : V ≤ Λ.subgroupAdicCompletion
    · obtain rfl : V = Λ.subgroupAdicCompletion := le_antisymm hVW hWV
      exact powBoundInProof_1607 Λ hN hE K H
    · obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top V (lt_top_iff_ne_top.mpr hV)
      have hlt : Λ.subgroupAdicCompletion < V := lt_of_le_of_ne hWV (fun h => hVW (h ▸ le_rfl))
      have h3 : 3 ≤ finrank ℂ V := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rw [finrankIdentity_62] at this
        omega
      have hkerImpl : LinearMap.ker ℓ ≠ ⊤ := fun h => hℓ (LinearMap.ker_eq_top.mp h)
      have h4 : finrank ℂ (LinearMap.ker ℓ) ≤ 3 := by
        have := Submodule.finrank_lt hkerImpl
        simp at this
        omega
      have hVeqImpl : V = LinearMap.ker ℓ := Submodule.eq_of_le_of_finrank_le hle (by omega)
      subst hVeqImpl
      exact powBoundInProof_1058 Λ hN hE ℓ hℓ hWV K H
  · obtain ⟨J0Impl, h0⟩ := singleIdentity_43 V
    have hs := sigPosInProof Λ h0 hWV
    have hb := H J0Impl h0 {0}
      (fun γ hγ => ⟨0, Λ.submoduleRatFunc.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    rw [Finset.card_singleton, one_mul] at hb
    have idealCondition : 3 ≤ J0Impl.card := by
      by_contra hlt
      push Not at hlt
      have h1 : K ^ J0Impl.card ≤ K ^ 2 := Nat.pow_le_pow_right hK (by omega)
      have h2 : K ^ 2 + 1 ≤ (K ^ 2 + 1) ^ sig Λ h0 := Nat.le_self_pow (by omega) _
      omega
    have hdim := Submodule.finrank_add_eq_of_isCompl h0
    rw [finrankEqCard_5, Module.finrank_fin_fun] at hdim
    have hV1 : finrank ℂ V ≤ 1 := by omega
    have hBotDistinct_2 : Λ.subgroupAdicCompletion ⊓ V ≠ ⊥ := by
      intro hbot
      rw [sigIdentity_5 Λ h0 hbot] at hb
      have extInProof_18 : J0Impl.card ≤ 4 := by
        have := Finset.card_le_univ J0Impl
        simpa using this
      have h1 : K ^ J0Impl.card ≤ K ^ 4 := Nat.pow_le_pow_right hK extInProof_18
      nlinarith
    obtain ⟨v, hSubmoduleNeBotIff, hv0Impl⟩ := (Submodule.ne_bot_iff _).mp hBotDistinct_2
    have submoduleMatrix_217 : v ∈ V := (Submodule.mem_inf.mp hSubmoduleNeBotIff).2
    have hvW : v ∈ Λ.subgroupAdicCompletion := (Submodule.mem_inf.mp hSubmoduleNeBotIff).1
    have hVeqImpl : V = ℂ ∙ v := by
      symm
      apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr submoduleMatrix_217)
      rw [finrank_span_singleton hv0Impl]
      exact hV1
    subst hVeqImpl
    exact powBoundInProof_1306 Λ hN hE v hv0Impl hvW K H

end IsogenyEstimates.TranscendenceMethod.Z

import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValueNonneg

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.MapEqOfSubLtLevelTheory

open IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem injectiveLeMul (hB : ElimInrCondition L t) (hM : BothOffVData L t) (N : GenElimCondition L t) (b : FieldPointAbsoluteValueStrictData L t) :
    ∃ (m : ℕ) (f : Fin m → (N.1 →ₐ[L⟮t⟯] Ω)), Function.Injective f ∧
      (∀ j (c : N.1), b.1 (f j c) = b.1 c) ∧ 1 ≤ m * b.mvPolynomialIdentity N := by
  classical
  obtain ⟨M, hNM, -, hG⟩ := hM.level N ∅
  obtain ⟨-, ⟨w, hw, valuationInProof_86⟩, -⟩ := hM.valuationIdentity_2 GenElimCondition.numberFieldEqOne b
  obtain ⟨e, u, ζ, γ, he, -, -, algebraMapInProof_147, -, hpowImpl, -, -, happ⟩ := hM.powDvdIdeal GenElimCondition.numberFieldEqOne M b w hw valuationInProof_86
  let γ' : Ω ≃ₐ[L⟮t⟯] Ω := γ.restrictScalars L⟮t⟯
  have hcoe : ∀ j (a : Ω), (γ' ^ j) a = (⇑γ')^[j] a := fun j a => by rw [AlgEquiv.coe_pow]
  have hgb : ∀ j (a : Ω), b.1 ((⇑γ')^[j] a) = b.1 a := by
    intro j
    induction j with
    | zero => intro a; rfl
    | succ j ih => intro a; rw [Function.iterate_succ_apply']; exact (algebraMapInProof_147 _).symm.trans (ih a)
  have hGLeM : ∀ j, ∀ a ∈ M.1, (⇑γ')^[j] a ∈ M.1 := by
    intro j
    induction j with
    | zero => intro a ha; exact ha
    | succ j ih => intro a ha; rw [Function.iterate_succ_apply']; exact normalIffForallMapLeToNormalMem hB M hG γ' (ih a ha)
  have hex : ∃ j, 0 < j ∧ ∀ c ∈ N.1, (⇑γ')^[j] c = c :=
    ⟨e, he, fun c hc => by have h := hpowImpl c (hNM hc); rw [AlgEquiv.coe_pow] at h; exact h⟩
  set m := Nat.find hex with hMulEqUnits
  have hm : 0 < m ∧ ∀ c ∈ N.1, (⇑γ')^[m] c = c := Nat.find_spec hex
  have hminImpl : ∀ j, 0 < j → j < m → ¬∀ c ∈ N.1, (⇑γ')^[j] c = c :=
    fun j hj hjm h => Nat.find_min hex hjm ⟨hj, h⟩
  obtain ⟨hpos, ⟨π, hπ, hExpIdentity_14⟩, -⟩ := hM.valuationIdentity_2 N b
  have hValueNeZero : π ≠ 0 := by rintro rfl; rw [map_zero, valueEqZero_57] at hExpIdentity_14; linarith
  set P := ∏ j ∈ Finset.range m, (⇑γ')^[j] π with lmulCharpoly_5
  have hPowBound_76 : P ∈ M.1 := prod_mem fun j _ => hGLeM j π (hNM hπ)
  have hgPImpl : γ' P = P := by
    have h1 : γ' P = ∏ j ∈ Finset.range m, (⇑γ')^[j + 1] π := by
      rw [lmulCharpoly_5, map_prod]
      exact Finset.prod_congr rfl fun j _ => (Function.iterate_succ_apply' _ j π).symm
    have h2 : (∏ j ∈ Finset.range m, (⇑γ')^[j + 1] π) * π = P * π := by
      have h3 := Finset.prod_range_succ' (fun j => (⇑γ')^[j] π) m
      have h4 := Finset.prod_range_succ (fun j => (⇑γ')^[j] π) m
      simp only [Function.iterate_zero, id_eq] at h3
      rw [← h3, h4, hm.2 π hπ]
    rw [h1]
    exact mul_right_cancel₀ hValueNeZero h2
  have hBNotMemRoots : b.1 P = b.1 π ^ m := by
    rw [lmulCharpoly_5, map_prod]
    simp only [hgb, Finset.prod_const, Finset.card_range]
  have hValuationDistinct_10 : b.1 π ≠ 0 := (Valuation.ne_zero_iff _).2 hValueNeZero
  have hPowPosIdentity_3 : 0 < b.1 P := by rw [hBNotMemRoots]; exact pow_pos (pos_iff_ne_zero.2 hValuationDistinct_10) m
  obtain ⟨a', ha', hlt⟩ := happ P hPowBound_76 hgPImpl (b.1 P) hPowPosIdentity_3
  have hba : b.1 a' = b.1 P := by
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap]
    exact hlt
  obtain ⟨n, hn⟩ := nIdentity_23 hB b (xMembership_28 ha')
  have hmuImpl : (m : ℝ) * b.mvPolynomialIdentity N = n := by rw [← hn, hba, hBNotMemRoots, subEqCard_2, hExpIdentity_14]
  have hn0Impl : (0 : ℝ) < n := by rw [← hmuImpl]; exact mul_pos (by exact_mod_cast hm.1) hpos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast hn0Impl)
  refine ⟨m, fun j => (γ' ^ (j : ℕ)).toAlgHom.comp N.1.val, ?_, ?_, by rw [hmuImpl]; exact hn1⟩
  · intro i j hij
    have hc : ∀ c ∈ N.1, (⇑γ')^[(i : ℕ)] c = (⇑γ')^[(j : ℕ)] c := fun c hc => by
      have h : (γ' ^ (i : ℕ)) c = (γ' ^ (j : ℕ)) c := DFunLike.congr_fun hij ⟨c, hc⟩
      rwa [hcoe, hcoe] at h
    have key : ∀ i j : ℕ, i < j → j < m → (∀ c ∈ N.1, (⇑γ')^[i] c = (⇑γ')^[j] c) → False := by
      intro i j hij hjm h
      refine hminImpl (j - i) (Nat.sub_pos_of_lt hij) (by omega) fun c hc => ?_
      have h1 := h c hc
      rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at h1
      exact (Function.Injective.iterate γ'.injective i h1).symm
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact (key _ _ h j.2 hc).elim
    · exact Fin.ext h
    · exact (key _ _ h i.2 fun c hc' => (hc c hc').symm).elim
  · intro j c
    show b.1 ((γ' ^ (j : ℕ)) c) = b.1 c
    rw [hcoe, hgb]

end Arithmetic.FunctionFieldCurves.Pair.MapEqOfSubLtLevelTheory

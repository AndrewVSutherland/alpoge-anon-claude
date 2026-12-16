import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace MemISupFinsetIffExistsSumPowInjTheory

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IrreducibleSubmoduleCondition L K]

theorem valuationIdentityIdentity_98 (hC : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl L K) {a b : K} (ha : a ≠ 0) (hb : P.oneLeFinrank (P.valuationIdentity a + 1) b) :
    P.valuationIdentity (a + b) = P.valuationIdentity a := by
  rcases hb with hb | hb
  · rw [hb, add_zero]
  · by_cases hb0Impl : b = 0
    · rw [hb0Impl, add_zero]
    · exact P.valuationIdentityIdentity_9 hC ha (by omega)

theorem mulEqDiagonal_2 (hC : CardInjectiveSupportMonomialPrimes) (toBlocksInProof_3 : ClosedAppSubAppData) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : PlaceImpl L K)
    (h : arithmeticActionImpl φ P = P) (c : L) (v : K) (hvImpl : v ≠ 0) (hT : pull X φ v = c • v) :
    c = aevalIdentity_12 φ P ^ (P.valuationIdentity v + 2 * X.K P + 2) := by
  obtain ⟨-, -, hA⟩ := toBlocksInProof_3 L K X
  have := ((hA φ φ).2.2.2.2.2.2 P h).2.1 v hvImpl
  rw [hT, Algebra.smul_def, mul_div_assoc, div_self hvImpl, mul_one,
    P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at this
  exact this.2

end MemISupFinsetIffExistsSumPowInjTheory

theorem hordBoundPull : CardConditionSchemeSettingCondition_2 := by
  classical
  intro hC hE toBlocksInProof_3 hordBound subfieldInvFun L K _ _ _ _ X E φ e ζ d s hP P k O hfix matrixZMod_46 hO
  have hR := (subfieldInvFun L K X E φ e ζ d s hP).1
  obtain ⟨-, hsup, hind⟩ := hE L K e ζ (pull X φ) (X.R 2 E) hR
  have periodPair : ∀ j ∈ O, ∃ v ∈ X.R 2 E, v ≠ 0 ∧ P.valuationIdentity v + 2 * X.K P + 2 = j ∧
      pull X φ v = ζ ^ (j * k) • v := by
    intro j hj
    obtain ⟨q, hq, hq0Impl, hQMembership_3⟩ := hO j hj
    rw [← hsup] at hq
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ q).1 hq
    have hAevalEqCol : ∀ i, (μ i : K) ∈ X.R 2 E := fun i => (Submodule.mem_inf.1 (μ i).2).1
    have hPderivIdentity_2 : ∀ i, pull X φ (μ i) = ζ ^ i • (μ i : K) := fun i =>
      Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 (μ i).2).2
    have hdist : ∀ i ∈ range e, ∀ i' ∈ range e, (μ i : K) ≠ 0 → (μ i' : K) ≠ 0 →
        P.valuationIdentity (μ i : K) = P.valuationIdentity (μ i' : K) → i = i' := by
      intro i hi i' hi' h0 h0Impl ho
      have e1 := MemISupFinsetIffExistsSumPowInjTheory.mulEqDiagonal_2 hC toBlocksInProof_3 X φ P hfix _ _ h0 (hPderivIdentity_2 i)
      have e2 := MemISupFinsetIffExistsSumPowInjTheory.mulEqDiagonal_2 hC toBlocksInProof_3 X φ P hfix _ _ h0Impl (hPderivIdentity_2 i')
      rw [ho, ← e2] at e1
      exact hP.prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') e1
    have h1 : ∑ i ∈ (range e).filter (fun i => (μ i : K) ≠ 0), (μ i : K) = q :=
      (Finset.sum_filter_of_ne fun x _ hx => hx).trans hμ
    have hNeInProof : ((range e).filter (fun i => (μ i : K) ≠ 0)).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at h1
      exact hq0Impl h1.symm
    obtain ⟨i0, hi0Impl, hminImpl⟩ :=
      ((range e).filter (fun i => (μ i : K) ≠ 0)).exists_min_image (fun i => P.valuationIdentity (μ i : K)) hNeInProof
    have hm0 := Finset.mem_filter.1 hi0Impl
    have hrestImpl : P.oneLeFinrank (P.valuationIdentity (μ i0 : K) + 1)
        (∑ i ∈ ((range e).filter (fun i => (μ i : K) ≠ 0)).erase i0, (μ i : K)) := by
      apply P.sumMembership hC.addValuationWithTop
      intro i hi
      obtain ⟨hii, his⟩ := Finset.mem_erase.1 hi
      have hm := Finset.mem_filter.1 his
      right
      have h2 := hminImpl i his
      have h3 : P.valuationIdentity (μ i : K) ≠ P.valuationIdentity (μ i0 : K) := fun h => hii (hdist i hm.1 i0 hm0.1 hm.2 hm0.2 h)
      omega
    have hordImpl : P.valuationIdentity q = P.valuationIdentity (μ i0 : K) := by
      rw [← h1, ← Finset.add_sum_erase _ _ hi0Impl]
      exact MemISupFinsetIffExistsSumPowInjTheory.valuationIdentityIdentity_98 hC P hm0.2 hrestImpl
    refine ⟨μ i0, hAevalEqCol i0, hm0.2, by rw [← hordImpl]; exact hQMembership_3, ?_⟩
    rw [hPderivIdentity_2 i0]
    congr 1
    have e1 := MemISupFinsetIffExistsSumPowInjTheory.mulEqDiagonal_2 hC toBlocksInProof_3 X φ P hfix _ _ hm0.2 (hPderivIdentity_2 i0)
    rw [← hordImpl, hQMembership_3, matrixZMod_46, zpow_natCast] at e1
    rw [e1, ← pow_mul, mul_comm]
  choose! v hvW hv0Impl hvo hvT using periodPair
  have hli : LinearIndependent L (fun j : ↥O => v j) := by
    apply (hordBound L K P).1
    · intro j
      exact hv0Impl j j.2
    · intro a b h
      change P.valuationIdentity (v a) = P.valuationIdentity (v b) at h
      have ha := hvo a a.2
      have hb := hvo b b.2
      apply Subtype.ext
      have : ((a : ℕ) : ℤ) = (b : ℕ) := by rw [← ha, ← hb, h]
      exact_mod_cast this
  have := (hind ↥O (fun j : ↥O => v j) (fun j => j * k) hli (fun j => hvW j j.2) (fun j => hvT j j.2)).1
  exact (Finset.sum_coe_sort O (fun j => ((j * k % e : ℕ) : ℝ) / e)).symm.trans_le this

end Arithmetic.FunctionFieldCurves.AutomorphismAge

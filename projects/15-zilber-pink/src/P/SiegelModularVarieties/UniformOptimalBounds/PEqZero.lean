import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.UniformOptimalBounds.MvPolynomialEqAeval

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.U
open SiegelModularVarieties MvPolynomial

theorem qEqZero_9 (k1Impl : F.submoduleMatrix_9) (k2Impl : F.ModelClosedConditionCondition_2) (kroneckerMapEqTrace : F.ModelClosedConditionCondition) (minpolyIdentity : CharZeroCardCondition) {g M : ℕ} {V : Set (Pt g)} (lv : subringInProof g M) (hV : Sub M V) :
    ∃ J : Fin (zilberPinkConjectureEqToL M V + 1) → toLexInProof g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (zilberPinkConjectureEqToL M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (spanBound M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have finsuppAntidiagIffDegree := minpolyIdentity g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ pNeEval g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (finsuppAntidiagIffDegree.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((k2Impl _ _ _ _ _ finsuppAntidiagIffDegree).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have autInProof : zilberPinkConjectureEqToL M V = _ := (kroneckerMapEqTrace _ _ _ _ _ finsuppAntidiagIffDegree).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := k1Impl _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 autInProof.le
  have mem : ∀ P, (∀ τ ∈ V, spanBound M τ c₀ ≠ 0 → aeval (F.totalDegreeEqAeval (spanBound M) c₀ τ) P = 0) → P ∈ F.existsDifferentiableOnMetric (spanBound M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear autInProof a1
  generalize zilberPinkConjectureEqToL M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have intermediateFieldFrame := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.aevalIdentity_33 hQ (spanBound M τ c₀)⁻¹ (spanBound M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → toLexInProof g M))
    rw [show aeval (spanBound M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.totalDegreeEqAeval] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.qMemV hQ h0 0
  have e := key (Fin.tail x)
  rw [intermediateFieldFrame, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem pEqZero (fx : subgroupRingAut) {g M : ℕ} {V : Set (Pt g)} (lv : subringInProof g M) (hV : Sub M V) :
    ∃ J : Fin (zilberPinkConjectureEqToL M V + 1) → toLexInProof g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (zilberPinkConjectureEqToL M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (spanBound M τ ∘ J) Q = 0) → Q = 0 :=
  qEqZero_9 fx.submoduleMatrix_25 fx.coeffX_3 fx.coeffX_2 fx.coeffX_7 lv hV

end SiegelOptimalBounds.U

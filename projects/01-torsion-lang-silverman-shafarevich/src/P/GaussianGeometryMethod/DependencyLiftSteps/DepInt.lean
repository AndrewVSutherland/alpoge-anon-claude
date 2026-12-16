import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open Arithmetic.E.RuleSystemTransfer (SubmoduleLiftCondition)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepMatrixDepCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} (K : RealDepData A n)

theorem rowEqOne (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [RealDepData.row, K.hMonEqOne]

theorem emptyIdentity_6 {σ : Type} [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α γ : σ) :
    K.mvPolynomialIffEval σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [RealDepData.mvPolynomialIffEval]
  split_ifs <;> simp [rowEqOne]

theorem rowIdentity_9 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (v : σ × K.C → ℤ) :
    natDegreeIdentity (K.mvPolynomialIffEval σ) α v = ∑ I, K.row (IntMetricSpaceMulActionDepClass.int α) I * (v (α, I) : A.idealMvPowerSeries) := by
  simp only [natDegreeIdentity, RealDepData.mvPolynomialIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem emptyIdentity_5 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {α : σ}
    (h : IntMetricSpaceMulActionDepClass.int α = true) (v : σ × K.C → ℤ) : natDegreeIdentity (K.mvPolynomialIffEval σ) α v = v (α, ∅) := by
  simp [rowIdentity_9, RealDepData.row, h]

theorem matrixEqTop_4 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    natDegreeIdentity (matrixInProof_31 top bot e w) α v = natDegreeIdentity w α v + ∑ β with top β = α, e β * natDegreeIdentity w (bot β) v := by
  simp only [natDegreeIdentity, matrixInProof_31, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem topBotIdentity_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : topBot_2 top bot c v l = v l := by
  simp [topBot_2, h]

theorem topBotIdentity {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    topBot_2 top bot c' (topBot_2 top bot c v) = topBot_2 top bot (c + c') v := by
  funext l
  simp only [topBot_2, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem topBotEqV {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : topBot_2 top bot 0 v = v := by
  funext l
  simp [topBot_2]

theorem topBotTop {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : ValuationSubringFintyCondition (topBot_2 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨topBot_2 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [topBot_2, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [topBotIdentity h, neg_add_cancel, topBotEqV]

theorem topNeBot {σ B : Type} [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {B : Type} [Fintype B]

theorem topBotEqTop {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : natDegreeIdentity (K.mvPolynomialIffEval σ) α (topBot_2 top bot c v) =
      natDegreeIdentity (K.mvPolynomialIffEval σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.idealMvPowerSeries) := by
  rw [rowIdentity_9, rowIdentity_9]
  simp only [topBot_2, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [RealDepData.val, Finset.sum_mul, RealDepData.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem topBotGtAdd {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.idealMvPowerSeries) : TopBotCondition (topBot_2 top bot c) (matrixInProof_31 top bot e (K.mvPolynomialIffEval σ))
      (matrixInProof_31 top bot (fun β => e β + K.val (c β)) (K.mvPolynomialIffEval σ)) := by
  refine ⟨topBotTop (topNeBot hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), natDegreeIdentity (K.mvPolynomialIffEval σ) (bot β) u = u (bot β, ∅) :=
    fun β u => emptyIdentity_5 K (hk β).2 u
  have hs : ∀ β, topBot_2 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    topBotIdentity_2 top bot c v fun β' => topNeBot hk β' β
  rw [matrixEqTop_4, matrixEqTop_4, topBotEqTop K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] in
theorem matrixCondition_37 {𝒜 : Type} (P : A.PrImpl) (w : σ → 𝒜 → A.idealMvPowerSeries)
    (h : ∀ g : σ → ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    MatrixCondition_2 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem topBot_4 {σ : Type} [Finite σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (e : B → A.idealMvPowerSeries) (P : A.PrImpl) :
    MatrixCondition_2 P (matrixInProof_31 top bot e (K.mvPolynomialIffEval σ)) := by
  have hbot : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine matrixCondition_37 P _ fun g hg => ?_
  have h1 : ∀ γ, IntMetricSpaceMulActionDepClass.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [matrixInProof_31, emptyIdentity_6, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : IntMetricSpaceMulActionDepClass.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [matrixInProof_31, emptyIdentity_6, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : IntMetricSpaceMulActionDepClass.int α
    · simp [h1 α hα']
    · simp [matrixInProof_31, emptyIdentity_6, Ne.symm hα, htop _ α hα']
  · simp

theorem frameMatrixCondition : FrameInjectiveIntBotData K σ where
  frame P := by
    refine matrixCondition_37 P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [emptyIdentity_6, Ne.symm hα]) (by simp)] at this
    simpa [emptyIdentity_6] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change natDegreeIdentity (K.mvPolynomialIffEval σ) (f β) v = _
    rw [rowIdentity_9, rowIdentity_9, hk]
    rfl
  add α γ u hNeInProof hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨powNeZero (updateTop α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [powNeZero, updateTop, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [powNeZero, updateTop, Function.update_apply, hNeInProof.symm]
      · simp [powNeZero, updateTop, Function.update_apply, h1]
    · simp only [matrixEqTop_4, rowIdentity_9]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, powNeZero, updateTop,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [powNeZero, updateTop, hβ, Ne.symm hβ]
  mvPolynomialDvdAeval top bot c hsep := by
    refine ⟨fun v => ?_, topBotTop (fun β β' => hsep.2 β β') c, fun hk e => topBotGtAdd K hk c e⟩
    rw [topBotIdentity (fun β β' => hsep.2 β β'), add_neg_cancel, topBotEqV]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem matrixDepEqMatrix (z : ι → K.C → ℤ) : matrixDep_4 K dep z = matrixInProof_31 (fun β : FamElimInrDepNilData dep => ((β, false) : matrixInProof_2 dep))
    (fun β => (β, true)) (fun β => K.val (z (Arithmetic.G.FamElimInrDepNilData.submatrixIdentity β))) (K.mvPolynomialIffEval (matrixInProof_2 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [matrixDep_4, Arithmetic.G.finrankIdentity, matrixInProof_31]

theorem addNePadicValRat (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [RealDepData.val, add_mul, Finset.sum_add_distrib]

end DepMatrixDepCondition

open DepMatrixDepCondition in
theorem depInt : DepConditionCondition_25 := by
  intro A n K
  refine ⟨fun σ _ _ _ => frameMatrixCondition K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : FamElimInrDepNilData dep, IntMetricSpaceMulActionDepClass.int (((β, false) : matrixInProof_2 dep)) = false ∧
      IntMetricSpaceMulActionDepClass.int (((β, true) : matrixInProof_2 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := topNeBot hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, matrixDepEqMatrix K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [matrixDep_4, Arithmetic.G.finrankIdentity, RealDepData.val]
  · funext v l
    simp [matrixDep_3, topBot_2]
  · simp only [matrixDep_3]
    rw [topBotIdentity hsep]
    have h0 : ((fun β : FamElimInrDepNilData dep => z (Arithmetic.G.FamElimInrDepNilData.submatrixIdentity β)) + fun β => (-z) (Arithmetic.G.FamElimInrDepNilData.submatrixIdentity β)) = 0 := by
      funext β I
      simp
    rw [h0, topBotEqV]
  · have he : (fun β : FamElimInrDepNilData dep => K.val ((z' + z) (Arithmetic.G.FamElimInrDepNilData.submatrixIdentity β))) =
        fun β => K.val (z' (Arithmetic.G.FamElimInrDepNilData.submatrixIdentity β)) + K.val (z (Arithmetic.G.FamElimInrDepNilData.submatrixIdentity β)) := by
      funext β
      rw [Pi.add_apply, addNePadicValRat]
    rw [matrixDepEqMatrix, matrixDepEqMatrix, he]
    exact topBotGtAdd K hk _ _
  · rw [matrixDepEqMatrix]
    exact topBot_4 K hk _ P

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl

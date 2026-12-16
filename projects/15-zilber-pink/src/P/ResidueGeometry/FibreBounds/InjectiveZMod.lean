import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition3

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

private theorem evalIdentityCons {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    evalIdentity_7 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have h01Impl : N 0 ≠ N 1 := hN.ne (by simp)
  unfold evalIdentity_7
  refine (ResidueGeometry.offRangeConditionEq p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (ResidueGeometry.injInjectiveEq p _ s h01Impl).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem distBound_164 {p : ℕ} [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N) (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (evalIdentity_7 p N z s) (evalIdentity_7 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold evalIdentity_7
  refine (ResidueGeometry.distBound_8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem injectiveZMod_4 : PrimeNeZeroCondition_70 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => onePointAlgebraicClosure (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have pairInProof_27 := evalIdentityCons W hK (u 0) (u 1) (onePointSubfield_2 s)
  calc dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s)) (u 0 ⊞₂ u 1)
      = dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s))
          (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u' (onePointSubfield_2 s)) := by rw [pairInProof_27]
    _ ≤ ∑ v, dist (u v) (u' v) := distBound_164 W hK u u' _
    _ = ∑ v : Fin k, RadialMetricAction.radius (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', RadialMetricAction.radius]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds

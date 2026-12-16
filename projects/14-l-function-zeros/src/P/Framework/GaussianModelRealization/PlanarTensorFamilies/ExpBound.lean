module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules
import P.Framework.GaussianModelRealization.PlanarTensorFamilies.Slice

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory
open kroneckerMapTraceEnd SumFiberwiseProdNeZeroIffTheory
open Flat (Vleft)

theorem expBound_135 {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G)
    (h : G ≤ g) (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) :
    ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg : 0 < g := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hγ (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) = ∑ i, Real.exp (γ i / g) * Real.exp (γ i * (1 / G - 1 / g)) :=
        sum_congr rfl fun i _ => by rw [← Real.exp_add]; ring_nf
    _ ≤ (∑ i, Real.exp (γ i / g)) * Real.exp (Γ * (1 / G - 1 / g)) := by
        rw [sum_mul]; gcongr with i; exact hγ i
    _ ≤ Real.exp (Γ / G) := by
        grw [hs]; rw [← Real.exp_add]; ring_nf; rfl

theorem expBound_52 (F : Flat) (a : kroneckerMapTraceEnd) {M ι : Type} [DecidableEq M] [Fintype ι]
    (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ Vleft fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0)
    (he : Function.Injective e) :
    ∑ i, Real.exp ((a.evalIffShift fun x => if c v₀ (x v₀) = e i then a.T x else 0).zMod_7 F / G) ≤
      Real.exp (a.zMod_7 F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  have hg : 0 < F.g fun v : S => a.y v := by rw [vleftIdentity]; exact hG.trans_le h
  have key := SumFiberwiseProdNeZeroIffTheory.logLeSSup (S := S) (m₀ := i₀) F.toTensorValuation a.y hT hg
    (fun v z => a.wt v z.1)
  have hp := (polynomialGNonneg F.toTensorValuation a.y).sSupBound_9 (T := a.T) (valueNeZero_118 (m₀ := i₀) ⟨v₀, h₀⟩
      (T := fun i x => if c v₀ (x v₀) = e i then a.T x else 0) (hT i₀))
    (fun v z => if v ∈ S then c v z.1 = e z.2 else z.2 = i₀) (fun _ => Prod.fst) ?_ ?_ a.wt
  · have hs := (Real.log_le_iff_le_exp (sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)).1
      ((le_div_iff₀ hg).2 (by linarith [key.trans hp]))
    have := expBound_135 hG (by rwa [vleftIdentity]) hs
    simp only [zMod_7, evalIffShift, add_div, Real.exp_add, ← sum_mul]
    gcongr; exact this
  · intro z hz
    rw [sumEqSingleIteEqRightNotMem h₀]
    by_cases hx : a.T (fun v => (z v).1) = 0
    · simp [hx]
    have hvImpl (u) (hu : u ∈ S) : c u (z u).1 = e (z u).2 := by simpa [hu] using hz u
    rw [ite_eq_left ⟨fun u hu => he ((hvImpl u hu).symm.trans ((hc _ hx u hu v₀ h₀).trans (hvImpl v₀ h₀))),
      fun u hu => by simpa [hu] using hz u⟩]
    simp [hvImpl v₀ h₀]
  · intro z hz v
    rw [sumEqSingleIteEqRightNotMem h₀] at hz
    split_ifs at hz with tryAbsurd hv0Impl <;> try exact absurd rfl hz
    split_ifs with hvSImpl
    · rw [tryAbsurd.1 v hvSImpl, ← hv0Impl]; exact hc _ hz v hvSImpl v₀ h₀
    · exact tryAbsurd.2 v hvSImpl

end ArithmeticProofFramework.FlatRealization.IteNeRightIffFlatTheory

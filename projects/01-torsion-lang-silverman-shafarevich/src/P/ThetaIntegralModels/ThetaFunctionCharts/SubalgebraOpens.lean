module
public import P.ThetaIntegralModels.ThetaFunctionCharts.DerivationSubalgebraOpens
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic.MatrixConditionSubmonoidSingleData

def subalgebraOpens_23 (g : ℕ) : subalgebraOpens_11 g →ₐ[ℂ] subalgebraOpens g :=
  subalgebraInProof_12.preimageImpl (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : arithmeticAbelianHeights_4 g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : arithmeticAbelianHeights_4 g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem subalgebraOpensEqF (F : subalgebraOpens g) : subalgebraOpens_23 g (subalgebraOpens_12 g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem subalgebraOpensEqExp_3 (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_23 g (subalgebraOpens_2 M c) = expInProof_5 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * prodCexp 0 M (matrixInProof_68 fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * prodCexp 0 M (matrixInProof_68 x.1) 0 c
  rw [one_smul]
  rfl

private def elimInProof_133 (w : Fin g → ℂ) : arithmeticAbelianHeights_35 g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def elimInProof_146 (y : arithmeticAbelianHeights_4 g → ℂ) : arithmeticAbelianHeights_35 g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem elimMemOpens_3 {y : arithmeticAbelianHeights_4 g → ℂ} (hy : y ∈ opensInProof g) (w : Fin g → ℂ) (t : ℂ) :
    elimInProof_146 y + t • elimInProof_133 w ∈ opensInProof_3 g := by
  have h : (fun s => (elimInProof_146 y + t • elimInProof_133 w) (.inl s)) = y := by
    funext s
    simp [elimInProof_146, elimInProof_133]
  show (fun s => (elimInProof_146 y + t • elimInProof_133 w) (.inl s)) ∈ opensInProof g
  rw [h]
  exact hy

private theorem subalgebraEqSum_2 (w : Fin g → ℂ) (G : subalgebraOpens_11 g) :
    subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (elimInProof_133 w) G =
      ∑ j, (2 * Real.pi * I * w j) • derivationSubalgebraOpens j G := by
  have hvImpl : elimInProof_133 w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : arithmeticAbelianHeights_35 g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [elimInProof_133, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (subalgebraInProof_12.castSuccEqLast G) x (elimInProof_133 w) =
    subalgebraInProof_12.valueImpl x (∑ j, (2 * Real.pi * I * w j) • derivationSubalgebraOpens j G)
  rw [map_sum, hvImpl, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : subalgebraInProof_12.valueImpl x (derivationSubalgebraOpens j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (subalgebraInProof_12.castSuccEqLast G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (subalgebraInProof_12.castSuccEqLast G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem hasDerivAtGtMatrix (G : subalgebraOpens_11 g) (x v : arithmeticAbelianHeights_35 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ opensInProof_3 g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => subalgebraInProof_12.castSuccEqLast G (x + s • v))
      (subalgebraInProof_12.castSuccEqLast (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v G) (x + t • v)) t := by
  rw [show subalgebraInProof_12.castSuccEqLast _ (x + t • v) = _ from
    subalgebraInProof_12.subalgebraIdentity (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v G) ⟨x + t • v, hx t⟩,
    subalgebraInProof_12.fderivIdentity_9]
  have hG : HasFDerivAt (subalgebraInProof_12.castSuccEqLast G) (fderiv ℂ (subalgebraInProof_12.castSuccEqLast G) (x + t • v)) (x + t • v) :=
    (subalgebraInProof_12.differentiableAtSubalgebra G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem fderivGt_6 (x v : arithmeticAbelianHeights_35 g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ opensInProof_3 g)
    (k : ℕ) (G : subalgebraOpens_11 g) :
    iteratedDeriv k (fun s : ℂ => subalgebraInProof_12.castSuccEqLast G (x + s • v)) =
      fun s => subalgebraInProof_12.castSuccEqLast ((subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v G)]
    congr 1
    funext t
    exact (hasDerivAtGtMatrix G x v hx t).deriv

private theorem subalgebraEqZero_6 (G : subalgebraOpens_11 g) (x v : arithmeticAbelianHeights_35 g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ opensInProof_3 g)
    (h : ∀ k, subalgebraInProof_12.castSuccEqLast ((subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v)^[k] G) x = 0) (t : ℂ) :
    subalgebraInProof_12.castSuccEqLast G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => subalgebraInProof_12.castSuccEqLast G (x + s • v)) :=
    fun s => (hasDerivAtGtMatrix G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => subalgebraInProof_12.castSuccEqLast G (x + s • v)) 0 = 0 := fun n => by
    rw [fderivGt_6 x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def subalgebraOpens_39 (l : List (Fin g)) : subalgebraOpens_11 g →ₗ[ℂ] subalgebraOpens_11 g :=
  l.foldr (fun j L => (derivationSubalgebraOpens j).toLinearMap ∘ₗ L) LinearMap.id

private theorem subalgebraOpensEqFoldr (l : List (Fin g)) (G : subalgebraOpens_11 g) :
    subalgebraOpens_39 l G = l.foldr (fun j G => derivationSubalgebraOpens j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => derivationSubalgebraOpens j G) ih

private theorem subalgebraOpensEqZero_7 {G : subalgebraOpens_11 g}
    (h : ∀ l : List (Fin g), subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G)
      (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (elimInProof_133 w) G)) = 0 := by
  rw [← subalgebraOpensEqFoldr, subalgebraEqSum_2, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, subalgebraOpensEqFoldr, smul_eq_zero]
  exact Or.inr hj

private theorem subalgebraOpensEqZero_6 {G : subalgebraOpens_11 g}
    (h : ∀ l : List (Fin g), subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G)
      ((subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (elimInProof_133 w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact subalgebraOpensEqZero_7 ih w

theorem fEqZero_10 {m : ℕ} {F : subalgebraOpens_11 g}
    (hF : ∀ x x' : opensInProof_3 g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), subalgebraOpens_23 g (l.foldr (fun j G => derivationSubalgebraOpens j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : opensInProof_3 g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x hNormEqLeMaxLeft
    have hyo : (fun s => x.1 (.inl s)) ∈ opensInProof g := x.2
    have hmem := elimMemOpens_3 hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = elimInProof_146 (fun s => x.1 (.inl s)) + (1 : ℂ) • elimInProof_133 fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [elimInProof_146, elimInProof_133]
      · simp [elimInProof_146, elimInProof_133, hNormEqLeMaxLeft]
      · simp [elimInProof_146, elimInProof_133]
    have hz0Impl : elimInProof_146 (fun s => x.1 (.inl s)) ∈ opensInProof_3 g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := subalgebraEqZero_6 F _ _ hmem (fun k => ?_) 1
    · rw [← hx, subalgebraInProof_12.subalgebraIdentity] at hz
      exact hz
    · have h0 := congrArg (fun G : subalgebraOpens g => G.1 ⟨_, hyo⟩) (subalgebraOpensEqZero_6 h (fun j => x.1 (.inr (some j))) k [])
      exact (subalgebraInProof_12.subalgebraIdentity _ ⟨_, hz0Impl⟩).trans h0
  have hpos : ∀ x : opensInProof_3 g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ opensInProof_3 g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ opensInProof g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : subalgebraOpens_12 g (subalgebraOpens_8 g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have hNeInProof : subalgebraOpens_12 g (subalgebraOpens_8 g) ≠ 0 := by
    obtain ⟨t, ht⟩ := siegelMatrix (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : arithmeticAbelianHeights_35 g → ℂ) ∈ opensInProof_3 g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : subalgebraOpens_11 g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left hNeInProof

end Arithmetic.AbelianHeights

module
public import P.ThetaIntegralModels.ThetaConstants.MatrixOpensCondition
import P.ThetaIntegralModels.ThetaFunctionCharts.ProdCexpEqCexp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic.MatrixConditionSubmonoidSingleData TopologicalSpace

abbrev arithmeticAbelianHeights_35 (g : ℕ) := arithmeticAbelianHeights_4 g ⊕ Option (Fin g)

def opensInProof_3 (g : ℕ) : Opens (arithmeticAbelianHeights_35 g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ opensInProof g},
    (opensInProof g).isOpen.preimage (f := fun (x : arithmeticAbelianHeights_35 g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev subalgebraOpens_11 (g : ℕ) := subalgebraInProof_12 (opensInProof_3 g)

instance : IsDomain (subalgebraOpens_11 g) := by
  refine subalgebraInProof_12.isDomainImpl (fun x hx y hy a b ha hb hab => convexMatrix hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def subalgebraOpens_12 (g : ℕ) : subalgebraOpens g →ₐ[ℂ] subalgebraOpens_11 g :=
  subalgebraInProof_12.preimageImpl (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem matrixGt_76 (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : arithmeticAbelianHeights_35 g → ℂ =>
      prodCexp s M (matrixInProof_68 fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (opensInProof_3 g) := by
  have hf : ContDiff ℂ ∞ (fun x : arithmeticAbelianHeights_35 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : arithmeticAbelianHeights_35 g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (opensInProof_3 g) {x | SiegelImpl (matrixInProof_117 x.1)} := fun x hx => hx
  exact ((prodCexpGt s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def subalgebraOpens_21 (g : ℕ) : subalgebraOpens_11 g := subalgebraInProof_12.subalgebraInProof_96 (fun x => x (.inr none)) (by fun_prop)

def subalgebraOpens_20 (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : CharZeroDerivationRankGermData g M) : subalgebraOpens_11 g :=
  subalgebraInProof_12.subalgebraInProof_96 _ (matrixGt_76 s M c r)

def subalgebraOpens_2 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : subalgebraOpens_11 g := subalgebraOpens_21 g * subalgebraOpens_20 0 M 1 c

def derivationSubalgebraOpens (j : Fin g) : Derivation ℂ (subalgebraOpens_11 g) (subalgebraOpens_11 g) :=
  (2 * Real.pi * I : ℂ)⁻¹ • subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr (some j)) 1)

def derivationSubalgebraOpens_2 (t : arithmeticAbelianHeights_4 g) : Derivation ℂ (subalgebraOpens_11 g) (subalgebraOpens_11 g) :=
  subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inl t) 1)

private theorem inlIdentity_106 (x : arithmeticAbelianHeights_35 g → ℂ) (u : ℂ) (t : arithmeticAbelianHeights_4 g) :
    (fun s => (x + u • Pi.single (.inl t) 1 : arithmeticAbelianHeights_35 g → ℂ) (.inl s)) =
      (fun s => x (.inl s)) + u • Pi.single t 1 := by
  funext s
  simp [Pi.single_apply]

private theorem inlIdentity_93 (x : arithmeticAbelianHeights_35 g → ℂ) (u : ℂ) (o : Option (Fin g)) :
    (fun s => (x + u • Pi.single (.inr o) 1 : arithmeticAbelianHeights_35 g → ℂ) (.inl s)) = fun s => x (.inl s) := by
  funext s
  simp

private theorem matrixIdentity_1253 (y : arithmeticAbelianHeights_4 g → ℂ) (t : ℂ) (p : arithmeticAbelianHeights g) :
    matrixInProof_68 (y + t • Pi.single (some p) 1) = matrixInProof_68 y + t • matrixInProof_67 p := by
  simp only [matrixInProof_68, matrixInProof_117, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem subalgebraEqZero_9 (v : arithmeticAbelianHeights_35 g → ℂ) (f : subalgebraOpens_11 g)
    {F : (arithmeticAbelianHeights_35 g → ℂ) → ℂ}
    (h : ∀ x : opensInProof_3 g, f.1 x = F x) (hF : ∀ x (t : ℂ), F (x + t • v) = F x) :
    subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) v f = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine subalgebraInProof_12.subalgebraEqD _ _ h x ?_
  simp only [hF]
  exact hasDerivAt_const _ _

private theorem subalgebraOpensEqSubalgebra (F : subalgebraOpens g) (x : opensInProof_3 g) :
    (subalgebraOpens_12 g F).1 x = subalgebraInProof_12.castSuccEqLast F fun s => x.1 (.inl s) :=
  (subalgebraInProof_12.subalgebraIdentity F ⟨fun s => x.1 (.inl s), x.2⟩).symm

theorem injectiveSubalgebraOpens_2 : Function.Injective (subalgebraOpens_12 g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : subalgebraOpens_11 g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

theorem subalgebraOpensEqZero_2 (j : Fin g) (F : subalgebraOpens g) : derivationSubalgebraOpens j (subalgebraOpens_12 g F) = 0 := by
  rw [derivationSubalgebraOpens, Derivation.smul_apply, subalgebraEqZero_9 _ _
    (F := fun y => subalgebraInProof_12.castSuccEqLast F fun s => y (.inl s)) (subalgebraOpensEqSubalgebra F)
    fun x t => by rw [inlIdentity_93], smul_zero]

theorem subalgebraOpensIdentity_2 (t : arithmeticAbelianHeights_4 g) (F : subalgebraOpens g) :
    derivationSubalgebraOpens_2 t (subalgebraOpens_12 g F) =
      subalgebraOpens_12 g (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) F) := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : (fun s => x.1 (.inl s)) ∈ opensInProof g := x.2
  refine subalgebraInProof_12.subalgebraEqD _ _
    (F := fun y => subalgebraInProof_12.castSuccEqLast F fun s => y (.inl s)) (subalgebraOpensEqSubalgebra F) x ?_
  have hl : HasDerivAt (fun u : ℂ => (fun s => x.1 (.inl s)) + u • (Pi.single t 1 : arithmeticAbelianHeights_4 g → ℂ))
      (Pi.single t 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single t 1 : arithmeticAbelianHeights_4 g → ℂ)).const_add
      (fun s => x.1 (.inl s))
  have hF : HasFDerivAt (subalgebraInProof_12.castSuccEqLast F) (fderiv ℂ (subalgebraInProof_12.castSuccEqLast F) fun s => x.1 (.inl s))
      ((fun s => x.1 (.inl s)) + (0 : ℂ) • (Pi.single t 1 : arithmeticAbelianHeights_4 g → ℂ)) := by
    simpa using (subalgebraInProof_12.differentiableAtSubalgebra F hx).hasFDerivAt
  simp only [inlIdentity_106]
  exact hF.comp_hasDerivAt (0 : ℂ) hl

theorem subalgebraOpensEqZero (j : Fin g) : derivationSubalgebraOpens j (subalgebraOpens_21 g) = 0 := by
  rw [derivationSubalgebraOpens, Derivation.smul_apply, subalgebraEqZero_9 _ _ (F := fun x => x (.inr none))
    (fun _ => rfl) fun x t => by simp, smul_zero]

theorem subalgebraOpensEqZero_5 (t : arithmeticAbelianHeights_4 g) : derivationSubalgebraOpens_2 t (subalgebraOpens_21 g) = 0 := by
  exact subalgebraEqZero_9 _ _ (F := fun x => x (.inr none)) (fun _ => rfl) fun x t => by simp

theorem subalgebraOpensIdentity (j : Fin g) (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    derivationSubalgebraOpens j (subalgebraOpens_20 s M 1 c) = subalgebraOpens_20 (j ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : SiegelImpl (matrixInProof_68 fun t => x.1 (.inl t)) := x.2
  have hD : (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr (some j)) 1) (subalgebraOpens_20 s M 1 c)).1 x =
      2 * Real.pi * I * (subalgebraOpens_20 (j ::ₘ s) M 1 c).1 x := by
    refine subalgebraInProof_12.subalgebraEqD _ _ (F := fun y =>
      prodCexp s M (matrixInProof_68 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
    have h := hasDerivAtGtSum s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
      (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) (Pi.single j 1) 0
    simp only [zero_smul, add_zero] at h
    simp only [prodCexp, inlIdentity_93]
    convert h using 1
    · funext u
      congr 1
      funext i
      simp [Pi.single_apply]
      ring
    · simp [Pi.single_apply, prodCexp, subalgebraOpens_20, subalgebraInProof_12.subalgebraInProof_96]
  show (2 * Real.pi * I : ℂ)⁻¹ *
    (subalgebraInProof_12.derivationAdicCompletion (opensInProof_3 g) (Pi.single (.inr (some j)) 1) (subalgebraOpens_20 s M 1 c)).1 x = _
  rw [hD, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

theorem subalgebraOpensEqZero_4 (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    derivationSubalgebraOpens_2 none (subalgebraOpens_20 s M 1 c) = 0 := by
  refine subalgebraEqZero_9 _ _ (F := fun y =>
    prodCexp s M (matrixInProof_68 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) ?_
  intro x t
  simp only [inlIdentity_106]
  simp [matrixInProof_68]

theorem subalgebraOpensIdentity_5 (p : arithmeticAbelianHeights g) (s : Multiset (Fin g)) (M : ℕ)
    (c : CharZeroDerivationRankGermData g M) : derivationSubalgebraOpens_2 (some p) (subalgebraOpens_20 s M 1 c) =
      (2 * Real.pi * I : ℂ) • subalgebraOpens_20 (p.1.1 ::ₘ p.1.2 ::ₘ s) M 1 c := by
  refine Subtype.ext (funext fun x => ?_)
  have hx : SiegelImpl (matrixInProof_68 fun t => x.1 (.inl t)) := x.2
  refine subalgebraInProof_12.subalgebraEqD _ _ (F := fun y =>
    prodCexp s M (matrixInProof_68 fun t => y (.inl t)) ((1 : ℂ) • fun i => y (.inr (some i))) c) (fun _ => rfl) x ?_
  have h := hasDerivAtGtAdd_2 s hx (fun i => ((c.1 i : ℕ) : ℝ) / M)
    (fun i => ((1 : ℂ) • fun i => x.1 (.inr (some i))) i + ((c.2 i : ℕ) : ℂ) / M) p
  simp only [prodCexp, inlIdentity_106, matrixIdentity_1253]
  convert h using 1
  · funext u
    congr 1
    funext i
    simp
  · rfl

theorem subalgebraOpensIdentity_4 (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    subalgebraOpens_20 s M 0 c = subalgebraOpens_12 g (subalgebraOpens_9 s M c) := by
  refine Subtype.ext (funext fun x => ?_)
  show prodCexp s M _ ((0 : ℂ) • fun j => x.1 (.inr (some j))) c = prodCexp s M _ 0 c
  rw [zero_smul]

theorem subalgebraOpensNeZero_4 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : subalgebraOpens_2 M c ≠ 0 := by
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  have hτ : SiegelImpl (matrixInProof_117 t) := ht
  obtain ⟨z₀, hz₀⟩ := prodCexpNeZero hτ
  have key := prodCexpEqCexp hτ.1 0 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (z₀ - matrixInProof_117 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ))
  rw [zero_add, sub_add_cancel] at key
  set w : Fin g → ℂ := z₀ - (matrixInProof_117 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) -
    fun j => ((c.2 j : ℕ) : ℂ) / M with hw
  have hx : (Sum.elim (fun o => o.elim 1 t) fun o => o.elim 1 w : arithmeticAbelianHeights_35 g → ℂ) ∈ opensInProof_3 g := hτ
  intro h
  have h1 := congrArg (fun f : subalgebraOpens_11 g => f.1 ⟨_, hx⟩) h
  have hvalImpl : (subalgebraOpens_2 M c).1 ⟨_, hx⟩ = prodCexp_2 0 (matrixInProof_117 t) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (z₀ - matrixInProof_117 t *ᵥ fun j => (((c.1 j : ℕ) : ℝ) / M : ℝ)) := by
    show 1 * prodCexp 0 M _ ((1 : ℂ) • w) c = _
    rw [one_mul, one_smul, prodCexp]
    congr 1
    funext j
    simp [hw]
  have hNeInProof : (subalgebraOpens_2 M c).1 ⟨_, hx⟩ ≠ 0 := by
    rw [hvalImpl, key]
    exact mul_ne_zero (Complex.exp_ne_zero _) hz₀
  exact hNeInProof h1

end Arithmetic.AbelianHeights

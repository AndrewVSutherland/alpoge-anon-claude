module
public import P.ThetaIntegralModels.ThetaConstants.Matrix
public import P.ThetaIntegralModels.ThetaConstants.ContDiffOnFderiv

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic.MatrixConditionSubmonoidSingleData TopologicalSpace

abbrev arithmeticAbelianHeights_4 (g : ℕ) := Option (arithmeticAbelianHeights g)

def matrixInProof_68 (x : arithmeticAbelianHeights_4 g → ℂ) : Matrix (Fin g) (Fin g) ℂ := matrixInProof_117 fun p => x (some p)

def opensInProof (g : ℕ) : Opens (arithmeticAbelianHeights_4 g → ℂ) :=
  ⟨{x | SiegelImpl (matrixInProof_68 x)},
    isOpenSiegel.preimage (f := fun (x : arithmeticAbelianHeights_4 g → ℂ) p => x (some p)) (by fun_prop)⟩

abbrev subalgebraOpens (g : ℕ) := subalgebraInProof_12 (opensInProof g)

instance : IsDomain (subalgebraOpens g) := by
  refine subalgebraInProof_12.isDomainImpl (fun x hx y hy a b ha hb hab => convexMatrix hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := siegelMatrix (g := g)
  exact ⟨fun o => o.elim 0 t, ht⟩

theorem matrixIdentity_48 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (κ : ℂ) :
    ∃ x : opensInProof g, matrixInProof_68 x.1 = τ ∧ x.1 none = κ := by
  obtain ⟨t, ht⟩ := matrixIdentity_772 hτ.1
  have hx : SiegelImpl (matrixInProof_68 fun o => o.elim κ t) := by
    change SiegelImpl (matrixInProof_117 t)
    rw [ht]
    exact hτ
  exact ⟨⟨fun o => o.elim κ t, hx⟩, ht, rfl⟩

theorem matrixGt_82 (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    ContDiffOn ℂ ∞ (fun x : arithmeticAbelianHeights_4 g → ℂ => prodCexp s M (matrixInProof_68 x) 0 c) (opensInProof g) := by
  have hf : ContDiff ℂ ∞ (fun x : arithmeticAbelianHeights_4 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : arithmeticAbelianHeights_4 g → ℂ =>
      ((fun p => x (some p)), fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)) (opensInProof g)
      {x | SiegelImpl (matrixInProof_117 x.1)} := fun x hx => hx
  have h := (prodCexpGt s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm
  refine h.congr fun x _ => ?_
  simp only [Function.comp_apply, prodCexp, matrixInProof_68]

def subalgebraOpens_8 (g : ℕ) : subalgebraOpens g := subalgebraInProof_12.subalgebraInProof_96 (fun x => x none) (by fun_prop)

def subalgebraOpens_9 (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) : subalgebraOpens g :=
  subalgebraInProof_12.subalgebraInProof_96 _ (matrixGt_82 s M c)

def expInProof_5 (M : ℕ) (c : CharZeroDerivationRankGermData g M) : subalgebraOpens g := subalgebraOpens_8 g * subalgebraOpens_9 0 M c

def matrixDet_5 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → CharZeroDerivationRankGermData g M) : ℂ :=
  (Matrix.of fun i j => prodCexp {j} M τ 0 (E i)).det

def subalgebraOpens_4 (M : ℕ) (E : Fin g → CharZeroDerivationRankGermData g M) : subalgebraOpens g :=
  subalgebraOpens_8 g ^ (g + 2) * (Matrix.of fun i j => subalgebraOpens_9 {j} M (E i)).det

def subalgebraOpens_5 (F : arithmeticAbelianHeights_4 g → subalgebraOpens g) : subalgebraOpens g :=
  ((2 * Real.pi * I) ^ Fintype.card (arithmeticAbelianHeights g))⁻¹ • (subalgebraOpens_8 g ^ (2 * g + 3) * subalgebraInProof_12.matrixDependent F)

def subalgebraOpens_3 (M : ℕ) (f : Frame g M) : subalgebraOpens g := subalgebraOpens_5 fun s => expInProof_5 M (f s)

def MatrixOpensCondition (d : ℕ) (F : subalgebraOpens g) : Prop :=
  ∃ f : Matrix (Fin g) (Fin g) ℂ → ℂ, ∀ x : opensInProof g, F.1 x = x.1 none ^ d * f (matrixInProof_68 x.1)

private theorem detIdentity_18 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n (subalgebraOpens g)) (x : opensInProof g) :
    A.det.1 x = (A.map fun F => F.1 x).det :=
  RingHom.map_det (subalgebraInProof_12.valueImpl x).toRingHom A

private theorem cardEqAdd_2 (g : ℕ) : Fintype.card (arithmeticAbelianHeights g) = g * (g + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm]

private theorem matrixIdentity_919 (x : arithmeticAbelianHeights_4 g → ℂ) (t : ℂ) (p : arithmeticAbelianHeights g) :
    matrixInProof_68 (x + t • Pi.single (some p) 1) = matrixInProof_68 x + t • matrixInProof_67 p := by
  simp only [matrixInProof_68, matrixInProof_117, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

theorem expEqMatrix (M : ℕ) (c : CharZeroDerivationRankGermData g M) (x : opensInProof g) :
    (expInProof_5 M c).1 x = x.1 none * expInProof M (matrixInProof_68 x.1) c := by
  rw [expInProof, tsumCongrMultisetEq]
  rfl

theorem subalgebraOpensEqMatrixDet (M : ℕ) (E : Fin g → CharZeroDerivationRankGermData g M) (x : opensInProof g) :
    (subalgebraOpens_4 M E).1 x = x.1 none ^ (g + 2) * matrixDet_5 M (matrixInProof_68 x.1) E := by
  have hvImpl : ∀ F : subalgebraOpens g, F.1 x = subalgebraInProof_12.valueImpl x F := fun _ => rfl
  rw [hvImpl, subalgebraOpens_4, map_mul, map_pow, AlgHom.map_det]
  rfl

theorem subalgebraEqZero (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) :
    subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single none 1) (subalgebraOpens_9 s M c) = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine subalgebraInProof_12.subalgebraEqD _ _
    (F := fun y => prodCexp s M (matrixInProof_68 y) 0 c) (fun _ => rfl) x ?_
  have h : (fun t : ℂ => prodCexp s M (matrixInProof_68 (x.1 + t • Pi.single none 1)) 0 c) =
      fun _ => prodCexp s M (matrixInProof_68 x.1) 0 c := by
    funext t
    simp [matrixInProof_68]
  exact h ▸ hasDerivAt_const _ _

theorem subalgebraEqSubalgebraOpens (s : Multiset (Fin g)) (M : ℕ) (c : CharZeroDerivationRankGermData g M) (p : arithmeticAbelianHeights g) :
    subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single (some p) 1) (subalgebraOpens_9 s M c) =
      (2 * Real.pi * I : ℂ) • subalgebraOpens_9 (p.1.1 ::ₘ p.1.2 ::ₘ s) M c := by
  refine Subtype.ext (funext fun x => ?_)
  refine subalgebraInProof_12.subalgebraEqD _ _
    (F := fun y => prodCexp s M (matrixInProof_68 y) 0 c) (fun _ => rfl) x ?_
  have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
  have h := hasDerivAtGtAdd_2 s hx (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) p
  simp only [matrixIdentity_919]
  exact h

theorem subalgebraIdentity_5 (t : arithmeticAbelianHeights_4 g) :
    subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (subalgebraOpens_8 g) = if t = none then 1 else 0 := by
  refine Subtype.ext (funext fun x => ?_)
  refine subalgebraInProof_12.subalgebraEqD _ _ (F := fun y => y none) (fun _ => rfl) x ?_
  have h := ((hasDerivAt_id (0 : ℂ)).mul_const ((Pi.single t 1 : arithmeticAbelianHeights_4 g → ℂ) none)).const_add (x.1 none)
  rw [one_mul] at h
  show HasDerivAt (fun s : ℂ => x.1 none + id s * (Pi.single t 1 : arithmeticAbelianHeights_4 g → ℂ) none) _ 0
  convert h using 1
  split_ifs with ht
  · subst ht
    rw [Pi.single_eq_same]
    rfl
  · rw [Pi.single_apply, ite_eq_right (Ne.symm ht)]
    rfl

private theorem subalgebraEqElim_3 (M : ℕ) (c : CharZeroDerivationRankGermData g M) (t : arithmeticAbelianHeights_4 g) (x : opensInProof g) :
    (subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M c)).1 x =
      (t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) *
        t.elim (expInProof M (matrixInProof_68 x.1) c) fun p => derivExp M (matrixInProof_68 x.1) c p := by
  have hx : SiegelImpl (matrixInProof_68 x.1) := x.2
  rw [expInProof_5, Derivation.leibniz, subalgebraIdentity_5]
  cases t with
  | none =>
    rw [subalgebraEqZero, ite_eq_left rfl, smul_zero, zero_add, smul_eq_mul, mul_one]
    show _ = 1 * expInProof M (matrixInProof_68 x.1) c
    rw [one_mul, expInProof, tsumCongrMultisetEq]
    rfl
  | some p =>
    rw [subalgebraEqSubalgebraOpens, ite_eq_right (Option.some_ne_none p), smul_zero, add_zero]
    show _ = x.1 none * (2 * Real.pi * I) * derivExp M (matrixInProof_68 x.1) c p
    rw [derivExpEqProdCexp M hx c p]
    show x.1 none * ((2 * Real.pi * I) * prodCexp (p.1.1 ::ₘ p.1.2 ::ₘ 0) M (matrixInProof_68 x.1) 0 c) = _
    exact (mul_assoc _ _ _).symm

theorem subalgebraOpensEqMatrix (M : ℕ) (f : Frame g M) (x : opensInProof g) :
    (subalgebraOpens_3 M f).1 x = x.1 none ^ arithmeticAbelianHeights_2 g * genFinsuppMembership M (matrixInProof_68 x.1) f := by
  have hJImpl : (subalgebraInProof_12.matrixDependent fun s => expInProof_5 M (f s)).1 x =
      (x.1 none * (2 * Real.pi * I)) ^ Fintype.card (arithmeticAbelianHeights g) * genFinsuppMembership M (matrixInProof_68 x.1) f := by
    rw [subalgebraInProof_12.matrixDependent, detIdentity_18]
    have hA : (Matrix.of fun s t : arithmeticAbelianHeights_4 g =>
        subalgebraInProof_12.derivationAdicCompletion (opensInProof g) (Pi.single t 1) (expInProof_5 M (f s))).map (fun F => F.1 x) =
        Matrix.of fun s t => (fun t : arithmeticAbelianHeights_4 g => t.elim 1 fun _ => x.1 none * (2 * Real.pi * I)) t *
          (Matrix.of fun s t : arithmeticAbelianHeights_4 g => t.elim (expInProof M (matrixInProof_68 x.1) (f s))
            fun p => derivExp M (matrixInProof_68 x.1) (f s) p) s t := by
      ext s t
      rw [Matrix.map_apply, Matrix.of_apply, subalgebraEqElim_3]
      rfl
    rw [hA, Matrix.det_mul_row, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ]
    rfl
  have hvImpl : ∀ F : subalgebraOpens g, F.1 x = subalgebraInProof_12.valueImpl x F := fun _ => rfl
  have hκ : subalgebraInProof_12.valueImpl x (subalgebraOpens_8 g) = x.1 none := rfl
  have hn : arithmeticAbelianHeights_2 g = Fintype.card (arithmeticAbelianHeights g) + (2 * g + 3) := by
    rw [cardEqAdd_2, arithmeticAbelianHeights_2]
    ring
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (arithmeticAbelianHeights g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  rw [hvImpl, subalgebraOpens_3, subalgebraOpens_5, map_smul, map_mul, map_pow, hκ, ← hvImpl, hJImpl, hn, smul_eq_mul, mul_pow,
    pow_add]
  field_simp
  ring

end Arithmetic.AbelianHeights

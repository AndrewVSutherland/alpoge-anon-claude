import Mathlib

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.CoeRingHomHyperfilterTheory

open Filter Polynomial

abbrev GermHyperfilterCarrier (β : Type) : Type := Germ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) β

variable {A B : Type}

def toFunGerm [Semiring A] [Semiring B] (φ : ℕ → A →+* B) : GermHyperfilterCarrier A →+* GermHyperfilterCarrier B where
  toFun g := Germ.map₂ (fun (ψ : A →+* B) a => ψ a) (φ : GermHyperfilterCarrier (A →+* B)) g
  map_one' := congrArg (fun g : ℕ → B => (g : GermHyperfilterCarrier B)) (funext fun n => map_one (φ n))
  map_mul' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : GermHyperfilterCarrier B)) (funext fun n => map_mul (φ n) (a n) (b n))
  map_zero' := congrArg (fun g : ℕ → B => (g : GermHyperfilterCarrier B)) (funext fun n => map_zero (φ n))
  map_add' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : GermHyperfilterCarrier B)) (funext fun n => map_add (φ n) (a n) (b n))

theorem arithmeticSubringConditionGt [Semiring A] [Semiring B] (φ : ℕ → A →+* B) (a : ℕ → A) :
    toFunGerm φ (a : GermHyperfilterCarrier A) = ((fun n => φ n (a n) : ℕ → B) : GermHyperfilterCarrier B) := rfl

def wittVector_3 (A : Type) [Semiring A] : A →+* GermHyperfilterCarrier A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ℕ A)

theorem wittVector_77 [Semiring A] (a : A) : wittVector_3 A a = ((fun _ => a : ℕ → A) : GermHyperfilterCarrier A) := rfl

theorem injectiveInProof_176 [Semiring A] [Semiring B] (φ : ℕ → A →+* B)
    (h : ∀ n, Function.Injective (φ n)) : Function.Injective (toFunGerm φ) := by
  intro a b
  refine Germ.inductionOn₂ a b fun a b hab => ?_
  rw [arithmeticSubringConditionGt, arithmeticSubringConditionGt, Germ.coe_eq] at hab
  exact Germ.coe_eq.mpr (hab.mono fun n hn => h n hn)

theorem arithmeticSubringConditionGt_2 {F : Type} [Field F] (a b : ℕ → F) :
    ((fun n => a n / b n : ℕ → F) : GermHyperfilterCarrier F) = (a : GermHyperfilterCarrier F) / b := rfl

theorem infiniteIdentity {a b : ℕ → A} (h : (a : GermHyperfilterCarrier A) = b) : {n | a n = b n}.Infinite :=
  fun hf => hf.notMem_hyperfilter (Germ.coe_eq.mp h)

def evalRingHomInProof_5 (A : Type) [CommSemiring A] : (GermHyperfilterCarrier A)[X] →+* GermHyperfilterCarrier A[X] :=
  eval₂RingHom (toFunGerm fun _ => C) (wittVector_3 _ X)

theorem germEqCoeff [CommSemiring A] (p : (GermHyperfilterCarrier A)[X]) (k : ℕ) :
    Germ.map (fun q : A[X] => q.coeff k) (evalRingHomInProof_5 A p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq]
    refine Germ.inductionOn₂ (evalRingHomInProof_5 A p) (evalRingHomInProof_5 A q) fun a b => ?_
    exact congrArg (fun g : ℕ → A => (g : GermHyperfilterCarrier A)) (funext fun n => coeff_add _ _ _)
  | monomial m a =>
    refine Germ.inductionOn a fun a => ?_
    rw [evalRingHomInProof_5, coe_eval₂RingHom, eval₂_monomial, arithmeticSubringConditionGt, wittVector_77, ← Germ.coe_pow,
      ← Germ.coe_mul, Germ.map_coe, coeff_monomial]
    by_cases hk : m = k
    · subst hk
      simp only [↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : GermHyperfilterCarrier A)) (funext fun n => by simp)
    · simp only [hk, ↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : GermHyperfilterCarrier A)) (funext fun n => by simp [coeff_X_pow, Ne.symm hk])

theorem injectiveInProof_256 [CommRing A] : Function.Injective (evalRingHomInProof_5 A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  rw [← germEqCoeff, hp, Polynomial.coeff_zero]
  exact congrArg (fun g : ℕ → A => (g : GermHyperfilterCarrier A)) (funext fun _ => Polynomial.coeff_zero k)

theorem injectiveGtAlgebraMap {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) :
    Function.Injective (eval₂RingHom (toFunGerm fun _ => algebraMap Ω F) (t : GermHyperfilterCarrier F)) := by
  have he : eval₂RingHom (toFunGerm fun _ => algebraMap Ω F) (t : GermHyperfilterCarrier F) =
      (toFunGerm fun n => eval₂RingHom (algebraMap Ω F) (t n)).comp (evalRingHomInProof_5 Ω) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · refine Germ.inductionOn a fun a => ?_
      simp [evalRingHomInProof_5, arithmeticSubringConditionGt]
    · simp [evalRingHomInProof_5, wittVector_77, arithmeticSubringConditionGt]
  rw [he]
  refine (injectiveInProof_176 _ fun n => ?_).comp injectiveInProof_256
  have := transcendental_iff_injective.mp (ht n)
  exact fun a b h => this (by simpa [aeval_def] using h)

end Arithmetic.FunctionFieldCurves.FieldOfModuli.CoeRingHomHyperfilterTheory

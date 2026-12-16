module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates

public section

noncomputable section

namespace Arithmetic.CompleteVarieties

namespace IdealDerivationCondition

variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)

theorem submoduleIffPow_2 (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem powMembership_61 (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ, mul_comm y]
      exact Ideal.mul_mem_mul (ih x hx) hy
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem submoduleIdentity_247 {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, submoduleIffPow_2] at h ⊢
  rw [← map_sub]
  exact powMembership_61 I d n _ h

def hshiftInProof {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose

theorem submoduleEqQ {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (hshiftInProof I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec

def existsLogCard (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (hshiftInProof I (x.val (n + 1))))

theorem submoduleIdentity_20 (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    existsLogCard I d x n = Submodule.Quotient.mk (d a) :=
  submoduleIdentity_247 I d ((submoduleEqQ I _).trans ha.symm)

theorem adicCompletionIdentity_4 (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (existsLogCard I d x n) = existsLogCard I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [submoduleIdentity_20 I d x n a ha, submoduleIdentity_20 I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl

def castSuccEqLast (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨existsLogCard I d x, fun hmn => adicCompletionIdentity_4 I d x hmn⟩

theorem submoduleIdentity_264 (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl

theorem addIdentity_309 (x y : AdicCompletion I R) : castSuccEqLast I d (x + y) = castSuccEqLast I d x + castSuccEqLast I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show existsLogCard I d (x + y) n = existsLogCard I d x n + existsLogCard I d y n
  rw [submoduleIdentity_20 I d (x + y) n (a + b) ?_, submoduleIdentity_20 I d x n a ha, submoduleIdentity_20 I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl

theorem mulEqAdd_28 (x y : AdicCompletion I R) :
    castSuccEqLast I d (x * y) = x • castSuccEqLast I d y + y • castSuccEqLast I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show existsLogCard I d (x * y) n = x.val n * existsLogCard I d y n + y.val n * existsLogCard I d x n
  rw [submoduleIdentity_20 I d (x * y) n (a * b) ?_, submoduleIdentity_20 I d x n a ha, submoduleIdentity_20 I d y n b hb,
    submoduleIdentity_264 I x n a ha, submoduleIdentity_264 I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl

def derivationAdicCompletion : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (castSuccEqLast I d) (addIdentity_309 I d)).toIntLinearMap (mulEqAdd_28 I d)

theorem algebraMapIdentity_560 (a : R) :
    derivationAdicCompletion I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show existsLogCard I d (algebraMap R _ a) n = _
  rw [submoduleIdentity_20 I d _ n a rfl]
  rfl

end IdealDerivationCondition

theorem adicCompletionInProof : IdealDerivationCondition := by
  intro R _ I d
  exact ⟨IdealDerivationCondition.derivationAdicCompletion I d, IdealDerivationCondition.algebraMapIdentity_560 I d⟩

end Arithmetic.CompleteVarieties

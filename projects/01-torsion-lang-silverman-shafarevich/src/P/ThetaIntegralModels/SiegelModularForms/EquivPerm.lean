module
public import P.ThetaIntegralModels.SiegelModularForms.SubmoduleSubalgebraOpens
public import P.ThetaIntegralModels.SiegelModularForms.HboundUnfold

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic.MatrixConditionSubmonoidSingleData

def ContDiffOnContDiffOnOpensPermData.equivPerm_13 {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) : Equiv.Perm (CharZeroDerivationRankGermData g M) ×
    (CharZeroDerivationRankGermData g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2) :=
  (Γ.perm, fun a => (Γ.exponent a : ZMod (8 * M ^ 2)), (Γ.naturalInProof_10 : ZMod (8 * M ^ 2)),
    (Γ.naturalInProof_9 : ZMod (8 * M ^ 2)))

private theorem valueNeZero_577 (M : ℕ) : expInProof_7 M ≠ 0 := exp_ne_zero _

private theorem powEqOne_29 {M : ℕ} (hM : 0 < M) : expInProof_7 M ^ (8 * M ^ 2) = 1 := by
  have hN : ((8 * M ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 8 * M ^ 2 ≠ 0)
  rw [expInProof_7, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem powIdentity_751 {M : ℕ} (hM : 0 < M) {n m : ℕ}
    (h : (n : ZMod (8 * M ^ 2)) = m) : expInProof_7 M ^ n = expInProof_7 M ^ m := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [← Nat.div_add_mod n (8 * M ^ 2), ← Nat.div_add_mod m (8 * M ^ 2), pow_add, pow_add,
    pow_mul (expInProof_7 M) (8 * M ^ 2), pow_mul (expInProof_7 M) (8 * M ^ 2), powEqOne_29 hM, one_pow, one_pow, h]

private theorem fEqG_30 {M n : ℕ} {F G : subalgebraOpens g}
    (h : expInProof_7 M ^ n • F = expInProof_7 M ^ n • G) : F = G := by
  have hc : expInProof_7 M ^ n ≠ 0 := pow_ne_zero n (valueNeZero_577 M)
  have h' := congrArg (fun H : subalgebraOpens g => (expInProof_7 M ^ n)⁻¹ • H) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h'

private theorem preimageIdentity_6 {M : ℕ} (hM : 0 < M) {Γ Γ' : ContDiffOnContDiffOnOpensPermData g M}
    (h : Γ.equivPerm_13 = Γ'.equivPerm_13) (b : CharZeroDerivationRankGermData g M) :
    Γ.preimageImpl (expInProof_5 M b) = Γ'.preimageImpl (expInProof_5 M b) := by
  have permInProof_11 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have hexpImpl : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  set a := Γ.perm.symm b
  have h1 := Γ.expEqExponent a
  have h2 := Γ'.expEqExponent a
  have hb : Γ.perm a = b := Γ.perm.apply_symm_apply b
  have hb' : Γ'.perm a = b := permInProof_11 ▸ hb
  rw [hb] at h1
  rw [hb', ← powIdentity_751 hM (hexpImpl a)] at h2
  exact fEqG_30 (h1.symm.trans h2)

private theorem preimageIdentity_4 {M : ℕ} (hM : 0 < M) {Γ Γ' : ContDiffOnContDiffOnOpensPermData g M}
    (h : Γ.equivPerm_13 = Γ'.equivPerm_13) (E : Fin g → CharZeroDerivationRankGermData g M) :
    Γ.preimageImpl (subalgebraOpens_4 M E) = Γ'.preimageImpl (subalgebraOpens_4 M E) := by
  have permInProof_11 : Γ.perm = Γ'.perm := congrArg Prod.fst h
  have hexpImpl : ∀ a, (Γ.exponent a : ZMod (8 * M ^ 2)) = Γ'.exponent a := fun a =>
    congrFun (congrArg (fun k => k.2.1) h) a
  have evalPderiv_4 : (Γ.naturalInProof_10 : ZMod (8 * M ^ 2)) = Γ'.naturalInProof_10 := congrArg (fun k => k.2.2.1) h
  set E' := Γ.perm.symm ∘ E
  have h1 := Γ.subalgebraOpensEqExponent E'
  have h2 := Γ'.subalgebraOpensEqExponent E'
  have hb : Γ.perm ∘ E' = E := funext fun j => Γ.perm.apply_symm_apply (E j)
  have hb' : Γ'.perm ∘ E' = E := permInProof_11 ▸ hb
  have hsum : ((Γ.naturalInProof_10 + ∑ i, Γ.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) =
      ((Γ'.naturalInProof_10 + ∑ i, Γ'.exponent (E' i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rw [evalPderiv_4]
    simp only [hexpImpl]
  rw [hb] at h1
  rw [hb', ← powIdentity_751 hM hsum] at h2
  exact fEqG_30 (h1.symm.trans h2)

theorem ContDiffOnContDiffOnOpensPermData.preimageIdentity {M : ℕ} (hM : 0 < M) {Γ Γ' : ContDiffOnContDiffOnOpensPermData g M}
    (h : Γ.equivPerm_13 = Γ'.equivPerm_13) {F : subalgebraOpens g} (hF : F ∈ subalgebraSubalgebraOpens g M) : Γ.preimageImpl F = Γ'.preimageImpl F := by
  have hvol : (Γ.naturalInProof_9 : ZMod (8 * M ^ 2)) = Γ'.naturalInProof_9 := congrArg (fun k => k.2.2.2) h
  refine subalgebraSubalgebraOpensMem (p := fun F => Γ.preimageImpl F = Γ'.preimageImpl F) ?_ ?_ ?_ ?_ ?_ ?_ ?_ F hF
  · rw [AlgHom.commutes, AlgHom.commutes]
  · intro q
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (subalgebraOpens g), AlgHom.commutes, AlgHom.commutes]
  · exact preimageIdentity_6 hM h
  · exact preimageIdentity_4 hM h
  · intro F G _ _ hF hG
    simp only [map_add, hF, hG]
  · intro F G _ _ hF hG
    simp only [map_mul, hF, hG]
  · intro F _ hF f i
    set v := Function.update (fun s => expInProof_5 M (f s)) i F
    have hvImpl : (fun s => Γ.preimageImpl (v s)) = fun s => Γ'.preimageImpl (v s) := by
      funext s
      rcases eq_or_ne s i with rfl | hs
      · simp only [v, Function.update_self, hF]
      · simp only [v, Function.update_of_ne hs]
        exact preimageIdentity_6 hM h (f s)
    have h1 := Γ.subalgebraOpensEqPreimage v
    have h2 := Γ'.subalgebraOpensEqPreimage v
    rw [hvImpl, h2, powIdentity_751 hM hvol] at h1
    exact fEqG_30 h1.symm

end Arithmetic.AbelianHeights

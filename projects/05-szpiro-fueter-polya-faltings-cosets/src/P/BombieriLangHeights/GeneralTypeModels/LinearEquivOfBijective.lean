module
public import P.BombieriLangHeights.GeneralTypeModels.IdealCondition
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Module.LinearMap.Rat

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open Module

variable {k K : Type} [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K]

private theorem algebraMapEqZero_5 (d : Derivation ℚ K K) (a : k) :
    d (algebraMap k K a) = 0 := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hsep : (minpoly ℚ a).Separable := (minpoly.irreducible hint).separable
  have oneLeExpExp : Polynomial.aeval (algebraMap k K a) (minpoly ℚ a) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have h := d.map_aeval (minpoly ℚ a) (algebraMap k K a)
  rw [oneLeExpExp, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero oneLeExpExp)

private noncomputable def derivationInProof_21 (d : Derivation ℚ K K) : Derivation k K K :=
  Derivation.mk'
    { toFun := d
      map_add' := d.map_add
      map_smul' := fun c x => by
        rw [Algebra.smul_def, d.leibniz, algebraMapEqZero_5, smul_zero, add_zero,
          RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
    (fun a b => d.leibniz a b)

private theorem derivationInProof_61 (d : Derivation ℚ K K) (x : K) :
    derivationInProof_21 (k := k) d x = d x := rfl

private noncomputable def derivationInProof_75 (d : Derivation k K K) : Derivation ℚ K K :=
  Derivation.mk' (d : K →ₗ[k] K).toAddMonoidHom.toRatLinearMap (fun a b => d.leibniz a b)

variable (k) in
private noncomputable def submoduleSubfieldZMod_3 {n : ℕ} (aevalEqPolynomial : Fin n → Derivation ℚ K K) (j : Fin n) :
    Ω[K⁄k] →ₗ[K] K :=
  (derivationInProof_21 (aevalEqPolynomial j)).liftKaehlerDifferential

private theorem kaehlerDifferentialIdentity_17 {n : ℕ} (aevalEqPolynomial : Fin n → Derivation ℚ K K) (j : Fin n) (z : K) :
    submoduleSubfieldZMod_3 k aevalEqPolynomial j (KaehlerDifferential.D k K z) = aevalEqPolynomial j z := by
  simp [submoduleSubfieldZMod_3, derivationInProof_61]

private theorem dualEqAlgebraMap {n : ℕ} (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K))
    (φ : Dual K (Ω[K⁄k])) : φ = ∑ j, aevalEqPolynomial.repr
      (derivationInProof_75 (φ.compDer (KaehlerDifferential.D k K))) j • submoduleSubfieldZMod_3 k aevalEqPolynomial j := by
  apply Derivation.liftKaehlerDifferential_unique
  ext z
  set d := derivationInProof_75 (φ.compDer (KaehlerDifferential.D k K))
  have h : d z = ∑ j, aevalEqPolynomial.repr d j * aevalEqPolynomial j z := by
    calc d z = (∑ j, aevalEqPolynomial.repr d j • aevalEqPolynomial j) z := by rw [aevalEqPolynomial.sum_repr]
      _ = ∑ j, aevalEqPolynomial.repr d j * aevalEqPolynomial j z := by
        rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
        simp
  show φ (KaehlerDifferential.D k K z) =
    (∑ j, aevalEqPolynomial.repr d j • submoduleSubfieldZMod_3 k aevalEqPolynomial j) (KaehlerDifferential.D k K z)
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, kaehlerDifferentialIdentity_17, smul_eq_mul]
  exact h

private theorem linearIndependentInProof_26 {n : ℕ} (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)) :
    LinearIndependent K (submoduleSubfieldZMod_3 k aevalEqPolynomial) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hd : ∑ j, g j • aevalEqPolynomial j = 0 := by
    ext z
    have := LinearMap.congr_fun hg (KaehlerDifferential.D k K z)
    simpa [kaehlerDifferentialIdentity_17] using this
  exact Fintype.linearIndependent_iff.mp aevalEqPolynomial.linearIndependent g hd

variable (k) in
private noncomputable def zMod_87 {n : ℕ} (aevalEqPolynomial : Fin n → Derivation ℚ K K) :
    Ω[K⁄k] →ₗ[K] (Fin n → K) :=
  LinearMap.pi (submoduleSubfieldZMod_3 k aevalEqPolynomial)

private theorem zModIdentity_318 {n : ℕ} (aevalEqPolynomial : Fin n → Derivation ℚ K K) (z : K) :
    zMod_87 k aevalEqPolynomial (KaehlerDifferential.D k K z) = fun j => aevalEqPolynomial j z := by
  ext j
  simp [zMod_87, kaehlerDifferentialIdentity_17]

private theorem injectiveZMod_10 {n : ℕ} (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Injective (zMod_87 k aevalEqPolynomial) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine (forall_dual_apply_eq_zero_iff K w).mp fun φ => ?_
  rw [dualEqAlgebraMap aevalEqPolynomial φ]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congr_fun hw j
  simp only [zMod_87, LinearMap.pi_apply, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem bijectiveZMod_3 {n : ℕ} (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (zMod_87 k aevalEqPolynomial) := by
  have hinj := injectiveZMod_10 (k := k) aevalEqPolynomial
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  have hle : finrank K (Ω[K⁄k]) ≤ n := by
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  have hgeImpl : n ≤ finrank K (Ω[K⁄k]) := by
    have := (linearIndependentInProof_26 (k := k) aevalEqPolynomial).fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq] at this
  refine ⟨hinj, ?_⟩
  rwa [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  simp only [finrank_fin_fun]
  omega

variable (k) in
private noncomputable def exteriorPowerAlternatingMapLinear_3 {n : ℕ} (aevalEqPolynomial : Fin n → Derivation ℚ K K) :
    ⋀[K]^n (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (zMod_87 k aevalEqPolynomial))

private theorem wedgeDEqMatrix_3 {n : ℕ} (aevalEqPolynomial : Fin n → Derivation ℚ K K) (z : Fin n → K) :
    exteriorPowerAlternatingMapLinear_3 k aevalEqPolynomial (wedgeD k n z) = (Matrix.of fun i j => aevalEqPolynomial j (z i)).det := by
  rw [exteriorPowerAlternatingMapLinear_3, wedgeD, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  simp only [zModIdentity_318]
  rfl

private theorem bijectiveInProof_15 {n : ℕ} (aevalEqPolynomial : Basis (Fin n) K (Derivation ℚ K K)) :
    Function.Bijective (exteriorPowerAlternatingMapLinear_3 k aevalEqPolynomial) := by
  obtain ⟨hinj, hsurj⟩ := bijectiveZMod_3 (k := k) aevalEqPolynomial
  have : FiniteDimensional K (Ω[K⁄k]) := Module.Finite.of_injective _ hinj
  let e := LinearEquiv.ofBijective (zMod_87 k aevalEqPolynomial) ⟨hinj, hsurj⟩
  have hrank : finrank K (Ω[K⁄k]) = n := by simpa using e.finrank_eq
  have honeImpl : exteriorPowerAlternatingMapLinear_3 k aevalEqPolynomial (exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1)) = 1 := by
    rw [exteriorPowerAlternatingMapLinear_3, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.compLinearMap_apply]
    have : (fun i => zMod_87 k aevalEqPolynomial (e.symm (Pi.single i 1))) = (1 : Matrix (Fin n) (Fin n) K) := by
      ext i j
      change e (e.symm (Pi.single i 1)) j = _
      rw [e.apply_symm_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij, Ne.symm hij]
    rw [this]
    exact Matrix.det_one
  have hs : Function.Surjective (exteriorPowerAlternatingMapLinear_3 k aevalEqPolynomial) := fun y =>
    ⟨y • exteriorPower.ιMulti K n fun i => e.symm (Pi.single i 1), by
      rw [map_smul, honeImpl, smul_eq_mul, mul_one]⟩
  refine ⟨?_, hs⟩
  rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
  rw [exteriorPower.finrank_eq, hrank, Nat.choose_self, finrank_self]

theorem linearEquivOfBijective : NumberFieldCharZeroCondition_2 := by
  intro k K _ _ _ _ _ n m aevalEqPolynomial
  let φ := LinearEquiv.ofBijective (exteriorPowerAlternatingMapLinear_3 k aevalEqPolynomial) (bijectiveInProof_15 aevalEqPolynomial)
  let ev : PluriForm k K n m ≃ₗ[K] K :=
    (PiTensorProduct.congr fun _ => φ).trans
      (PiTensorProduct.constantBaseRingEquiv (Fin m) K).toLinearEquiv
  refine ⟨ev.toLinearMap, ev.injective, fun z => ?_⟩
  simp only [ev, LinearEquiv.coe_coe, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    AlgEquiv.toLinearEquiv_apply, PiTensorProduct.constantBaseRingEquiv_tprod]
  exact Finset.prod_congr rfl fun e _ => wedgeDEqMatrix_3 aevalEqPolynomial (z e)

end Arithmetic.V.SchemeSetting

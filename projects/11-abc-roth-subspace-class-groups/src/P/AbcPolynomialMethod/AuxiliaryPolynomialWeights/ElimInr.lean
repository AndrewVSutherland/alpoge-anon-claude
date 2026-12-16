import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ExplicitBoundsCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

theorem wittVectorIdentity_79 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S']
    (f : S →+* S')
    (w : WittVector p S) : WittVector.constantCoeff (WittVector.map f w) =
        f (WittVector.constantCoeff w) :=
  WittVector.map_coeff f w 0

def elimInr_16 {κ : Type} (m : ℕ) (l : κ) : elimInr fun _ : κ => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

theorem finsuppEqOne (p : ℕ) [Fact p.Prime] {κ : Type} (m : ℕ) (l : κ) :
    asIdealEqP p (1 : κ → ℝ) (Finsupp.single (elimInr_16 m l) (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, elimInr_16, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem grpOverEqWittVector_2 (p : ℕ) [Fact p.Prime] (m : ℕ) (R : Type) [CommRing R]
    (σ : R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)) {ι κ : Type} (i : κ) (f : MvPolynomial ι R) :
    grpOver p (fun _ : ι × κ => m + 1) (ResidueGeometry.PrimeFieldClosure p)
            (map ((iterateFrobenius (ResidueGeometry.PrimeFieldClosure p) p m).comp ((WittVector.constantCoeff).comp σ))
              (rename (fun l => (l, i)) f)) =
      (WittVector.constantCoeff (eval₂ ((WittVector.map C).comp σ)
        (fun l => aevalIdentity p (fun _ : ι × κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (l, i)) f)) ^ p ^ m := by
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  haveI : CharP (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι × κ => m + 1) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι × κ => m + 1) p :=
      ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : ι × κ => m + 1) (ResidueGeometry.PrimeFieldClosure p)).toRingHom.comp
      ((map ((iterateFrobenius (ResidueGeometry.PrimeFieldClosure p) p m).comp ((WittVector.constantCoeff).comp σ))).comp
        (rename (fun l => (l, i))).toRingHom) =
      (iterateFrobenius (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ι × κ => m + 1) p m).comp
        ((WittVector.constantCoeff).comp (eval₂Hom ((WittVector.map C).comp σ)
          (fun l => aevalIdentity p (fun _ : ι × κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (l, i)))) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_C, map_C, eval₂Hom_C, wittVectorIdentity_79, iterateFrobenius_def, grpOver, aeval_C,
        MvPolynomial.algebraMap_eq, map_pow]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom,
        rename_X, map_X, eval₂Hom_X', iterateFrobenius_def, grpOver, aeval_X, Nat.add_sub_cancel]
      rfl
  have := RingHom.congr_fun h f
  simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def, coe_eval₂Hom] using this

theorem elimInrHsupp_2 : PrimeWittVectorCondition_24 := by
  intro N q d t u p _ R _ σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ x i hk
  let v := elimInr_16 (explicitBounds_10 N q t) (x, i)
  have hsupp : (X v ^ p ^ explicitBounds_10 N q t :
      idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrierCarrier_3 N q d × Fin d => explicitBounds_10 N q t + 1).support =
      {Finsupp.single v (p ^ explicitBounds_10 N q t)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl := finsuppEqOne p (explicitBounds_10 N q t) (x, i)
  refine Submodule.mem_map.2 ⟨X v ^ p ^ explicitBounds_10 N q t, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegImpl.ge
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegImpl]
    exact_mod_cast hk
  · rw [grpOverEqWittVector_2]
    simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff]
    rfl

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial

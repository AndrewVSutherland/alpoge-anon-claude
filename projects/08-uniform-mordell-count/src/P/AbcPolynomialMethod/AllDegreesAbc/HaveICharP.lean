import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem aevalEqGrpOver {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (aevalIdentity p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      grpOver p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (idealMvPowerSeries K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (idealMvPowerSeries K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (idealMvPowerSeries K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalIdentity p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((grpOver p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (idealMvPowerSeries K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalIdentity p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm

theorem finsuppEqOne_2 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : elimInr (fun _ : σ => m + 1))
    (hvImpl : v.1.2 = 0) : asIdealEqP p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [asIdealEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natDegreeBound, hvImpl, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp

theorem haveICharP_2 : MvPolynomialPrimeCondition_5 := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (ResidueGeometry.PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResidueGeometry.PrimeFieldClosure p)).injective p
  have hEqInProof_34 := aevalEqGrpOver p (ResidueGeometry.PrimeFieldClosure p) n (mvPolynomialInProof_53 (s := s) n k τ ρ u i)
  refine ⟨hEqInProof_34, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkH : 1 ≤ traceEqMul k := by
    have h8Impl := Nat.one_le_pow 8 k hk
    unfold traceEqMul
    omega
  let v : elimInr (fun _ : ArithmeticCarrier_3 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier_3 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegImpl := finsuppEqOne_2 (σ := ArithmeticCarrier_3 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupport_3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegImpl.ge
  · refine (depIffSupport (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegImpl]
    exact_mod_cast hkH
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff, Nat.add_sub_cancel]
    rfl

end Arithmetic.E.ConstantHAbcStatementCondition

import P.PadicFrobeniusMethod.WeightSupportedMatrices.AlgebIdentity
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hInlGt
open Matrix FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

section AddMonoidAlgebraCondition
variable {W K : Type} [CommRing W] [Field K] {n : ℕ} {ι : W →+* K} {σ₀ : W →+* W} {σ : K →+* K} {π z : K} {Δ γ : IntermediateFieldBaseSubmoduleSum n W} {μ η : (IntermediateFieldBaseSubmoduleSum n K)ˣ}
variable (n K) in
def subgroupInProof_32 : Subgroup (IntermediateFieldBaseSubmoduleSum n K)ˣ where
  carrier := {g | ∃ d, g.1 = diagonal d}
  one_mem' := ⟨_, rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [Units.val_mul, a, b, diagonal_mul_diagonal]⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, by rw [coe_units_inv, a, inv_diagonal]⟩
theorem subgroupMembership_4 (x) (h : x ∈ subgroupInProof_32 K n) : mulNotMemNonunits σ x ∈ subgroupInProof_32 K n := let ⟨_, a⟩ := h; ⟨_, by rw [matrixRingHomEq, a, diagonal_map (map_zero σ)]⟩
theorem residueIdentity (ϖ : Kˣ) {w : ℤ} (h : |w| ≤ 1) : ϖ.1 ^ (1 - w).toNat = ϖ.1 * (ϖ ^ (-w)).1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 h).2), sub_eq_add_neg, _root_.zpow_one_add, Units.val_mul]
theorem mulEqB {h x : (IntermediateFieldBaseSubmoduleSum n K)ˣ} {b : IntermediateFieldBaseSubmoduleSum n K} (e : h.1⁻¹ * b * h.1.map σ = x.1) : (h * x * (mulNotMemNonunits σ h)⁻¹).1 = b := by
  rw [Units.val_mul, Units.val_mul, ← e, ← matrixRingHomEq, ← coe_units_inv, mul_assoc, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
theorem mulIff_23 (hμ : Δ.map ι = π • μ⁻¹.1) (p0 : π ≠ 0) (b h : (IntermediateFieldBaseSubmoduleSum n K)ˣ) (g : (IntermediateFieldBaseSubmoduleSum n W)ˣ) :
    b.1 * h.1.map σ * (Δ * g.1).map ι = π • h.1 ↔ h⁻¹ * b * mulNotMemNonunits σ h = (mulNotMemNonunits ι g)⁻¹ * μ := by
  rw [Matrix.map_mul, hμ, smul_mul_assoc, mul_smul_comm, (smul_right_injective _ p0).eq_iff, ← matrixRingHomEq, ← matrixRingHomEq, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, mul_assoc h⁻¹, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, _root_.mul_inv_rev, inv_inv]
theorem commuteElimCard_2 (hι : Function.Injective ι) (hσ : σ.comp ι = ι.comp σ₀) (hμ : Δ.map ι = π • μ⁻¹.1) (hγ : γ.map ι = z • η⁻¹.1) (hz : σ z = z)
    {g g' : (IntermediateFieldBaseSubmoduleSum n W)ˣ} (E : η⁻¹ * ((mulNotMemNonunits ι g)⁻¹ * μ) * mulNotMemNonunits σ η = (mulNotMemNonunits ι g')⁻¹ * μ) : Δ * g'.1 * γ = γ.map σ₀ * (Δ * g.1) :=
  Matrix.map_injective hι (by
    simp only [Matrix.map_mul, ← ofRealIdentity_4 hσ, hμ, hγ, sumIdentity_106, hz, smul_mul_assoc, mul_smul_comm, smul_comm z π]
    exact congrArg (fun x : (IntermediateFieldBaseSubmoduleSum n K)ˣ => π • z • x.1) (show μ⁻¹ * mulNotMemNonunits ι g' * η⁻¹ = mulNotMemNonunits σ η⁻¹ * (μ⁻¹ * mulNotMemNonunits ι g) by
      rw [← inv_inv (mulNotMemNonunits ι g'), ← _root_.mul_inv_rev, ← E, map_inv]; group))
theorem toRingHomEqX (τ : K ≃+* K) (x : (IntermediateFieldBaseSubmoduleSum n K)ˣ) : mulNotMemNonunits τ.toRingHom (mulNotMemNonunits τ.symm.toRingHom x) = x :=
  Units.ext (Matrix.ext fun _ _ => τ.apply_symm_apply _)
end AddMonoidAlgebraCondition

variable {n l p N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {Λ : ChevalleyGroups.LtImpl l} {R R' : Type} [CommRing R] [CommRing R'] {A : Subring R} {A' : Subring R'}
theorem generalLinearGroupMembership (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : ∀ a ∈ A, φ a ∈ A') {g : FlipCondition n R} (hg : g ∈ ChevalleyGroups.G H Λ A) : g.map φ ∈ ChevalleyGroups.G H Λ A' :=
  (sup_le (ChevalleyGroups.maxBound fun ν u a b => Submonoid.mem_comap.2 (by
      rw [ChevalleyGroups.mapMatrixEqUnits]; exact ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem ν (h _ a) (h _ b))))
    (ChevalleyGroups.monotoneLe fun i a b c d => Submonoid.mem_comap.2 (by rw [ChevalleyGroups.mapMatrixIdentity_3 φ h2]; exact ChevalleyGroups.leSupRightMvPolynomialMem a b (h _ d))) :
      _ ≤ (ChevalleyGroups.G H Λ A').comap φ.mapMatrix) hg
theorem lieInProof_4 (γ : ChevalleyGroups.TwoFamGenSymData H R) {g : FlipCondition n R} (hg : g ∈ ChevalleyGroups.G H Λ A) : DerivationSubmoduleDiagonalCondition H Λ g :=
  ⟨γ.lieInProof_4 hg, fun i j e => by_contra fun z => e ((γ.submoduleBound_2 hg).2 i j z)⟩
theorem subringIdentity_2 {φ : R →+* R'} (hφ : Function.Injective φ) (γ : ChevalleyGroups.TwoFamGenSymData H R) (h : ∀ a ∈ A', ∃ b, φ b = a) {g : (FlipCondition n R')ˣ}
    (hg : g.1 ∈ ChevalleyGroups.G H Λ A') : ∃ k : (FlipCondition n R)ˣ, DerivationSubmoduleDiagonalCondition H Λ k.1 ∧ mulNotMemNonunits φ k = g := by
  have : ChevalleyGroups.G H Λ A' ≤ (ChevalleyGroups.G H Λ ⊤).map φ.mapMatrix := sup_le (ChevalleyGroups.maxBound fun ν u a b => by
    obtain ⟨x, hx⟩ := h _ a
    obtain ⟨y, hy⟩ := h _ b
    exact ⟨H.finrankEqSubmodule ν (Units.mkOfMulEqOne x y (hφ (by rw [map_mul, hx, hy, map_one, u.mul_inv]))), ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem ν trivial trivial),
      (ChevalleyGroups.mapMatrixEqUnits φ ν _).trans (congrArg _ (Units.ext hx))⟩) (ChevalleyGroups.monotoneLe fun i a b c d => by
    obtain ⟨x, rfl⟩ := h _ d
    exact ⟨_, ChevalleyGroups.leSupRightMvPolynomialMem a b trivial, ChevalleyGroups.mapMatrixIdentity_3 φ γ.two i x⟩)
  obtain ⟨k, a, e⟩ := this hg
  obtain ⟨k, rfl⟩ := (γ.lieInProof_4 a).1
  exact ⟨k, lieInProof_4 γ a, Units.ext e⟩
variable (Λ A) in
def subgroupInProof_50 (γ : ChevalleyGroups.TwoFamGenSymData H R) : Subgroup (FlipCondition n R)ˣ where
  carrier := {g | g.1 ∈ ChevalleyGroups.G H Λ A}
  one_mem' := (ChevalleyGroups.G H Λ A).one_mem
  mul_mem' := (ChevalleyGroups.G H Λ A).mul_mem
  inv_mem' := fun h => let ⟨_, a, b, _⟩ := γ.mulEqOne h; Eq.mpr (congrArg (· ∈ ChevalleyGroups.G H Λ A) (Units.inv_eq_of_mul_eq_one_right b)) a
variable (H) in
def subalgebraUnits (ν : Fin l → ℤ) (u : Rˣ) : (FlipCondition n R)ˣ :=
  ⟨H.finrankEqSubmodule ν u, H.finrankEqSubmodule (-ν) u, by rw [ChevalleyGroups.singleEqMul]; simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule], by rw [ChevalleyGroups.singleEqMul]; simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule]⟩
theorem subalgebraUnitsIdentity_2 (ν μ) (u : Rˣ) : subalgebraUnits H (ν + μ) u = subalgebraUnits H ν u * subalgebraUnits H μ u := Units.ext (ChevalleyGroups.singleEqMul ν μ u).symm
theorem subalgebraUnitsIdentity (φ : R →+* R') (ν) (u : Rˣ) : mulNotMemNonunits φ (subalgebraUnits H ν u) = subalgebraUnits H ν (Units.map φ u) := Units.ext (ChevalleyGroups.mapMatrixEqUnits φ ν u)
theorem polynomialConditionArithmetic {φ : R →+* R'} (hφ : Function.Injective φ) (k : IsUnit (isKillingDistinct H.L R).det) {η : (FlipCondition n R')ˣ} (a : DerivationSubmoduleDiagonalCondition H Λ η.1) {γ' : FlipCondition n R}
    (e' : γ'.map φ = (p : R') ^ N • η.1) : ∃ γ : FlipCondition n R, γ.map φ = (p : R') ^ N • η⁻¹.1 ∧ mvPolynomialInProof_6 p H Λ N γ := by
  obtain ⟨γ, e⟩ : ∃ γ : FlipCondition n R, γ.map φ = (p : R') ^ N • η⁻¹.1 := ⟨(isKillingDistinct H.L R)⁻¹ * (γ'ᵀ * isKillingDistinct H.L R), by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, e', mapMatrixIdentity_6, transpose_smul, smul_mul_assoc, mulIdentity_338 a, mul_smul_comm, ← mul_assoc,
      ← mapMatrixIdentity_6 φ, ← Matrix.map_mul, nonsing_inv_mul _ k, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul, coe_units_inv]⟩
  have b := isAlgebraicValuation a
  rw [← coe_units_inv] at b
  refine ⟨γ, e, fun x => Matrix.map_injective hφ ?_, ⟨γ', Matrix.map_injective hφ ?_⟩, fun i j z => b.2 i j fun t => z (hφ ?_)⟩
  · simp only [sumIdentity_106, Matrix.map_mul, ← algebraMapIdentity_2, ← ringHomMapMulVecEq, e, smul_mulVec, L.matrixMapSmulEq, smul_mul_assoc, mul_smul_comm, b.1.2, map_pow, map_natCast]
  · simp only [sumIdentity_106, Matrix.map_mul, e, e', smul_mul_smul_comm, Units.inv_mul, map_pow, map_natCast, two_mul, pow_add, map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [map_zero, ← map_apply (f := φ), e, Matrix.smul_apply, t, smul_zero]
theorem toSubringMembership (e : Loc p) (a : e.K) : e.σ a ∈ e.W ↔ a ∈ e.W :=
  (e.valuationLePow_2 _).trans ((iff_of_eq (congrArg (· ≤ 1) ((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1))).trans (e.valuationLePow_2 _).symm)
theorem derivationSubmoduleEqSubalgebra (e : Loc p) : (derivationSubmodule p e.H e.μ e.W).map e.W.subtype = (p : e.K) • (subalgebraUnits e.H e.μ e.ϖ)⁻¹.1 := by
  rw [derivationSubmoduleIdentity, derivationSubmodule, ← e.hϖ]
  refine (congrArg diagonal (funext fun i => ?_)).trans (diagonal_smul _ _)
  rw [residueIdentity _ (finsuppLeN e.tosubmoduleInProof_7 i), ← dotProduct_neg]; rfl
theorem toRingHomEqSubalgebraUnits (e : Loc p) (ν) : mulNotMemNonunits e.σ.toRingHom (subalgebraUnits e.H ν e.ϖ) = subalgebraUnits e.H ν e.ϖ :=
  (subalgebraUnitsIdentity _ ν _).trans (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))

end PureShimura.PadicFrobenius.hInlGt

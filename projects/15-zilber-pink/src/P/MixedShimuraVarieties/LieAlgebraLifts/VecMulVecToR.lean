import P.PureShimuraVarieties.GeneralPosition.YU
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.InstNoIndexOfNat
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.MatrixMulTraceMulCycle
import P.SiegelThetaBounds.ThetaCharacteristics.HfImageCongr

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.arithmeticActionSubring
open Matrix SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (matrixSymplecticGroup Pt idealMvPowerSeries_2 submoduleAddSubmonoid SubringIsHomogeneousOneData pNeEval ofRealIdentity derivationInProof toR CoreCondition coefficientNormImpl TendstoFilterCondition ModelSequenceOfBlowupsCondition)
variable {g n : ℕ}
section
variable {R : Type} [CommRing R]
theorem normIdentity_5 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B :=
  mvPolynomialIdentity_4 fun _ v => congrArg _ (h v)
def subringIdentity : (idealMvPowerSeries_2 g → R) →ₗ[R] (idealMvPowerSeries_2 g → R) →ₗ[R] R := Matrix.toBilin' (J (Fin g) R)
theorem subringIdentityEqInr (u v : idealMvPowerSeries_2 g → R) : subringIdentity u v = u ⬝ᵥ J (Fin g) R *ᵥ v := toBilin'_apply' _ u v
theorem subringIdentityIdentity_22 (u v : idealMvPowerSeries_2 g → R) : subringIdentity u v = -subringIdentity v u := by
  rw [subringIdentityEqInr, subringIdentityEqInr, dotProduct_mulVec u, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem subringIdentityEqInl (u v : idealMvPowerSeries_2 g → R) : subringIdentity u (J (Fin g) R *ᵥ v) = -(u ⬝ᵥ v) := by
  rw [subringIdentityEqInr, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg]
theorem subringIff_10 {A : matrixSymplecticGroup g R} : SubringIsHomogeneousOneData A ↔ ∀ u v, subringIdentity (A *ᵥ u) v = -subringIdentity u (A *ᵥ v) := by
  have e : ∀ u v, u ⬝ᵥ (Aᵀ * J (Fin g) R + J (Fin g) R * A) *ᵥ v = subringIdentity (A *ᵥ u) v + subringIdentity u (A *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose, subringIdentityEqInr, subringIdentityEqInr]
  exact ⟨fun h u v => eq_neg_of_add_eq_zero_left (by rw [← e, h, zero_mulVec, dotProduct_zero]),
    fun h => mvPolynomialIdentity_4 fun u v => by rw [e, h, neg_add_cancel, zero_mulVec, dotProduct_zero]⟩
variable (g R) in
def submoduleInProof_150 : Submodule R (matrixSymplecticGroup g R) where
  carrier := {A | SubringIsHomogeneousOneData A}
  add_mem' := fun {A B} (a : SubringIsHomogeneousOneData A) (b : SubringIsHomogeneousOneData B) => show SubringIsHomogeneousOneData (A + B) by
    unfold SubringIsHomogeneousOneData at *; rw [transpose_add]; linear_combination (norm := noncomm_ring) a + b
  zero_mem' := show SubringIsHomogeneousOneData 0 by simp [SubringIsHomogeneousOneData]
  smul_mem' := fun c A (a : SubringIsHomogeneousOneData A) => show SubringIsHomogeneousOneData (c • A) by
    unfold SubringIsHomogeneousOneData at *; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
theorem transposeSubTransposeMul {A B : matrixSymplecticGroup g R} (a : SubringIsHomogeneousOneData A) (b : SubringIsHomogeneousOneData B) : SubringIsHomogeneousOneData (A * B - B * A) := by
  unfold SubringIsHomogeneousOneData at *
  rw [transpose_sub, transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) Bᵀ * a - Aᵀ * b + a * B - b * A
theorem mulIdentity_253 : SubringIsHomogeneousOneData (J (Fin g) R) := by rw [SubringIsHomogeneousOneData, J_transpose, neg_mul, neg_add_cancel]
theorem mapMatrixIdentity_5 {S : Type} [CommRing S] (f : R →+* S) {A : matrixSymplecticGroup g R} (a : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (A.map f) := by
  have := congrArg f.mapMatrix a
  rw [map_add, map_mul, map_mul, map_zero] at this
  have e : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  rwa [e] at this
theorem vecMulVecIdentity_2 (u v w : idealMvPowerSeries_2 g → R) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := funext fun i => by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
def sNeMass (u v : idealMvPowerSeries_2 g → R) : matrixSymplecticGroup g R := (vecMulVec u v + vecMulVec v u) * J (Fin g) R
theorem subringIdentityIdentity_30 (u v z : idealMvPowerSeries_2 g → R) : sNeMass u v *ᵥ z = subringIdentity v z • u + subringIdentity u z • v := by
  rw [sNeMass, ← mulVec_mulVec, add_mulVec, vecMulVecIdentity_2, vecMulVecIdentity_2, subringIdentityEqInr, subringIdentityEqInr]
theorem sq_comm (u v : idealMvPowerSeries_2 g → R) : sNeMass u v = sNeMass v u := by rw [sNeMass, sNeMass, add_comm]
theorem subringIffMapAdd (u v : idealMvPowerSeries_2 g → R) : SubringIsHomogeneousOneData (sNeMass u v) := subringIff_10.2 fun a b => by
  simp only [subringIdentityIdentity_30, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [subringIdentityIdentity_22 a u, subringIdentityIdentity_22 a v]; ring
theorem mulEqAdd_37 {A : matrixSymplecticGroup g R} (a : SubringIsHomogeneousOneData A) (u v : idealMvPowerSeries_2 g → R) : A * sNeMass u v - sNeMass u v * A = sNeMass (A *ᵥ u) v + sNeMass u (A *ᵥ v) :=
  normIdentity_5 fun z => by
    simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, subringIdentityIdentity_30, mulVec_add, mulVec_smul, subringIff_10.1 a]
    module
theorem mulEqSubringIdentity_3 (u : idealMvPowerSeries_2 g → R) (A : matrixSymplecticGroup g R) : sNeMass u u * A * sNeMass u u = (2 * subringIdentity u (A *ᵥ u)) • sNeMass u u := normIdentity_5 fun z => by
  simp only [smul_mulVec, ← mulVec_mulVec, subringIdentityIdentity_30, mulVec_add, mulVec_smul, map_add, map_smul, smul_eq_mul]
  module
theorem algebraMapIdentity_165 (u u' v : idealMvPowerSeries_2 g → R) : sNeMass (u - u') v = sNeMass u v - sNeMass u' v := normIdentity_5 fun z => by
  simp only [sub_mulVec, subringIdentityIdentity_30, map_sub, LinearMap.sub_apply]; module
theorem normIdentitySmulMulVecEq (c : R) (u v : idealMvPowerSeries_2 g → R) : sNeMass (c • u) v = c • sNeMass u v := normIdentity_5 fun z => by
  simp only [smul_mulVec, subringIdentityIdentity_30, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

variable (R) in
def rangeInclusion (b : Fin n → matrixSymplecticGroup g ℤ) : MatrixMvPolynomialCondition n R →ₗ[R] matrixSymplecticGroup g R := Fintype.linearCombination R fun i => (b i).map (Int.cast : ℤ → R)
variable {b : Fin n → matrixSymplecticGroup g ℤ}
theorem rangeInclusionCast (x : MatrixMvPolynomialCondition n R) : rangeInclusion R b x = ∑ i, x i • (b i).map (Int.cast : ℤ → R) := rfl
theorem rangeInclusionIdentity_2 {S : Type} [CommRing S] (f : R →+* S) (x : MatrixMvPolynomialCondition n R) : (rangeInclusion R b x).map f = rangeInclusion S b (f ∘ x) := by
  ext p q; simp [rangeInclusionCast, Matrix.sum_apply]
end
structure LtImpl (L : LieLattice n) (b : Fin n → matrixSymplecticGroup g ℤ) : Prop where
  inj : Function.Injective (rangeInclusion ℤ b)
  sp : ∀ i, SubringIsHomogeneousOneData (b i)
  surjectiveMulVec : ∀ A, SubringIsHomogeneousOneData A → ∃ a, rangeInclusion ℤ b a = A
  lie : ∀ i j, b i * b j - b j * b i = ∑ k, L.c i k j • b k

theorem weierstrassPIdentity (g : ℕ) : ∃ (n : ℕ) (L : LieLattice n) (b : Fin n → matrixSymplecticGroup g ℤ), LtImpl L b := by
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (matrixSymplecticGroup g ℤ)) (submoduleInProof_150 g ℤ)
  let b : Fin n → matrixSymplecticGroup g ℤ := fun i => (B i).1
  have e : ∀ a, rangeInclusion ℤ b a = (B.equivFun.symm a).1 := fun a => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl
  have inj : Function.Injective (rangeInclusion ℤ b) := fun x y h => B.equivFun.symm.injective (Subtype.ext (by rw [← e, ← e, h]))
  have surjectiveMulVec : ∀ A, SubringIsHomogeneousOneData A → ∃ a, rangeInclusion ℤ b a = A := fun A a => ⟨B.equivFun ⟨A, a⟩, by rw [e, LinearEquiv.symm_apply_apply]⟩
  choose c hc using fun i j => surjectiveMulVec (b i * b j - b j * b i) (transposeSubTransposeMul (B i).2 (B j).2)
  have z : ∀ x, rangeInclusion ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, rangeInclusion ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * rangeInclusion ℤ b x - rangeInclusion ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨n, ⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => normIdentity_5 fun x => inj ?_⟩, b, inj, fun i => (B i).2, surjectiveMulVec, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring

section
variable {L : LieLattice n} {b : Fin n → matrixSymplecticGroup g ℤ} (h : LtImpl L b)
include h
section
variable {R : Type} [CommRing R]
theorem LtImpl.colIdentity (x y : MatrixMvPolynomialCondition n R) : rangeInclusion R b (ad L R x *ᵥ y) = rangeInclusion R b x * rangeInclusion R b y - rangeInclusion R b y * rangeInclusion R b x :=
  SymplecticEmbeddingZilberPink.B.colIdentity _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y
theorem LtImpl.castMatrix (x : MatrixMvPolynomialCondition n R) : SubringIsHomogeneousOneData (rangeInclusion R b x) :=
  rangeInclusionCast (b := b) x ▸ (submoduleInProof_150 g R).sum_mem fun i _ => (submoduleInProof_150 g R).smul_mem (x i) (mapMatrixIdentity_5 (Int.castRingHom R) (h.sp i))
end
theorem LtImpl.injectiveRangeInclusion_2 {N : ℕ} (p : 0 < N) : Function.Injective (rangeInclusion (ZMod N) b) := (injective_iff_map_eq_zero _).2 fun x e => by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  have : ∀ i j, ∃ c, rangeInclusion ℤ b a i j = N * c := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1
    (congrFun₂ ((rangeInclusionIdentity_2 (Int.castRingHom (ZMod N)) a).trans ((congrArg _ (funext ha)).trans e)) i j)
  choose B hB using this
  have e' : rangeInclusion ℤ b a = (N : ℤ) • of B := Matrix.ext hB
  obtain ⟨a', q⟩ := h.surjectiveMulVec (of B) (by
    have := h.castMatrix a
    rw [e', SubringIsHomogeneousOneData, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at this
    exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 p.ne'))
  rw [← q, ← map_smul] at e'
  ext i
  rw [← ha, h.inj e']
  simp
variable {R : Type} [Field R] [CharZero R]
theorem LtImpl.injectiveRangeInclusion : Function.Injective (rangeInclusion R b) := by
  have a : LinearIndependent ℤ fun i (p : idealMvPowerSeries_2 g × idealMvPowerSeries_2 g) => b i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x e =>
    congrFun (h.inj (a₁ := x) (a₂ := 0) (Matrix.ext fun p q => by
      simpa [rangeInclusionCast, Matrix.sum_apply, -zsmul_eq_mul] using congrFun e (p, q)))
  refine (injective_iff_map_eq_zero _).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [rangeInclusionCast, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem LtImpl.rangeInclusionEqA {A : matrixSymplecticGroup g R} (a : SubringIsHomogeneousOneData A) : ∃ x, rangeInclusion R b x = A := by
  have e : ∀ S : matrixSymplecticGroup g R, S - J (Fin g) R * -Sᵀ * J (Fin g) R ∈ (rangeInclusion R b).range := fun S => by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q u v => simpa only [transpose_add, neg_add, mul_add, add_mul, add_sub_add_comm] using add_mem u v
    | h_std_basis i j x =>
      obtain ⟨c, hc⟩ := h.surjectiveMulVec (single i j 1 - J (Fin g) ℤ * -(single i j 1)ᵀ * J (Fin g) ℤ) (by
        have := J_squared (Fin g) ℤ
        rw [SubringIsHomogeneousOneData, transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, J_transpose]
        generalize (single i j 1 : matrixSymplecticGroup g ℤ)ᵀ = T
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * single i j 1 * this + this * T * J (Fin g) ℤ)
      refine ⟨x • (Int.castRingHom R ∘ c), ?_⟩
      have j0Impl : (Int.castRingHom R).mapMatrix (J (Fin g) ℤ) = J (Fin g) R := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have s0 : ∀ i j, x • (Int.castRingHom R).mapMatrix (single i j 1 : matrixSymplecticGroup g ℤ) = single i j x := fun i j => by
        ext p q; simp [single_apply]
      rw [map_smul, ← rangeInclusionIdentity_2, hc, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, map_neg, j0Impl, transpose_single,
        transpose_single, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, smul_neg, s0, s0]
  obtain ⟨x, hx⟩ := e A
  refine ⟨(2 : R)⁻¹ • x, ?_⟩
  have := J_squared (Fin g) R
  unfold SubringIsHomogeneousOneData at a
  rw [map_smul, hx, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  linear_combination (norm := noncomm_ring) J (Fin g) R * a - this * A
end
section
variable {R : Type} [Field R] [CharZero R]
theorem subringIdentityEqZero_3 (u : idealMvPowerSeries_2 g → R) : subringIdentity u u = 0 := CharZero.eq_neg_self_iff.1 (subringIdentityIdentity_22 u u)
omit [CharZero R] in
theorem subringIdentityEqOne_4 {w : idealMvPowerSeries_2 g → R} (h : w ≠ 0) : ∃ z, subringIdentity w z = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨J (Fin g) R *ᵥ Pi.single i (-(w i)⁻¹), by rw [subringIdentityEqInl, dotProduct_single, mul_neg, neg_neg, mul_inv_cancel₀ hi]⟩
theorem rEqZero_4 {r w : idealMvPowerSeries_2 g → R} (h : w ≠ 0) (e : sNeMass r w = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := subringIdentityEqOne_4 h
  have a := subringIdentityIdentity_30 r w z
  rw [e, zero_mulVec, hz, one_smul] at a
  have := congrArg (subringIdentity · z) a
  simp only [map_zero, map_add, map_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, smul_eq_mul,
    mul_one] at this
  rwa [add_self_eq_zero.1 this.symm, zero_smul, add_zero, eq_comm] at a
theorem xEqZero_4 {A : matrixSymplecticGroup g R} (a : SubringIsHomogeneousOneData A) (h : ∀ u, u ≠ 0 → A * sNeMass u u - sNeMass u u * A = 0) : A = 0 := normIdentity_5 fun u => by
  by_cases z : u = 0
  · rw [z, mulVec_zero, mulVec_zero]
  have := h u z
  rw [mulEqAdd_37 a, sq_comm u, ← two_smul R] at this
  rw [rEqZero_4 z ((smul_eq_zero.1 this).resolve_left two_ne_zero), zero_mulVec]
end

theorem derivationEqRangeInclusion {b : Fin n → matrixSymplecticGroup g ℤ} (a : MatrixMvPolynomialCondition n ℤ) : derivationInProof (rangeInclusion ℤ b a) = rangeInclusion ℚ b (zeroLocusGt a) := rangeInclusionIdentity_2 (Int.castRingHom ℚ) a
theorem toREqRangeInclusion {b : Fin n → matrixSymplecticGroup g ℤ} (a : MatrixMvPolynomialCondition n ℚ) : toR (rangeInclusion ℚ b a) = rangeInclusion ℝ b (isAdicCompleteIdeal a) := rangeInclusionIdentity_2 (Rat.castHom ℝ) a
theorem injectiveInProof_6 : Function.Injective (derivationInProof : matrixSymplecticGroup g ℤ → _) := Matrix.map_injective Int.cast_injective
theorem injectiveToR : Function.Injective (toR : matrixSymplecticGroup g ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem aMemSpectrum {B : matrixSymplecticGroup g ℤ} (h : SubringIsHomogeneousOneData (derivationInProof B)) : SubringIsHomogeneousOneData B := injectiveInProof_6 (by
  have e : (Int.castRingHom ℚ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply]
  change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_add, map_mul, map_mul, map_zero, e]
  exact h)
theorem rangeInclusionEqDerivation {b : Fin n → matrixSymplecticGroup g ℤ} (i : Fin n) : rangeInclusion ℚ b (Pi.single i 1) = derivationInProof (b i) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
theorem derivationCast {R : Type} [Field R] [CharZero R] (B : matrixSymplecticGroup g ℤ) : (derivationInProof B).map (Rat.cast : ℚ → R) = B.map (Int.cast : ℤ → R) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
structure AlgebraicNumbersMatrixIntermediate (D : Dt) (b : Fin D.n → matrixSymplecticGroup g ℤ) (π : Pt g → MatrixMvPolynomialCondition D.n ℝ) : Prop extends LtImpl D.L b where
  bij : Set.BijOn π (pNeEval g) D.X
  ofRealIdentity : ∀ τ ∈ pNeEval g, ofRealIdentity τ = (2 : ℝ) • rangeInclusion ℝ b (π τ)
theorem rangeInclusionIdentity {D : Dt} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] matrixSymplecticGroup g ℚ} {π} (h : InjectiveLinearMapCondition D ρ π) : ∃ b, ρ = rangeInclusion ℚ b ∧ AlgebraicNumbersMatrixIntermediate D b π := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := h
  choose b hb using fun i => (h3 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [zeroLocusGt, e]⟩
  obtain rfl : ρ = rangeInclusion ℚ b := (Pi.basisFun ℚ _).ext fun i => by rw [Pi.basisFun_apply, hb, rangeInclusionEqDerivation]
  refine ⟨b, rfl, ⟨fun x y e => funext fun i => Int.cast_injective (congrFun (h1 (a₁ := zeroLocusGt x) (a₂ := zeroLocusGt y) (by
    rw [← derivationEqRangeInclusion, ← derivationEqRangeInclusion, e])) i), fun i => aMemSpectrum ((h2 _).2 ⟨_, hb i⟩), fun A a => ?_, fun i j => injectiveInProof_6 ?_⟩, h5,
    fun τ t => (h6Impl τ t).trans (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hb, toR, derivationCast]))⟩
  · obtain ⟨x, hx⟩ := (h2 _).1 (mapMatrixIdentity_5 (Int.castRingHom ℚ) a)
    obtain ⟨c, rfl⟩ := (h3 x).2 ⟨A, hx⟩
    exact ⟨c, injectiveInProof_6 ((derivationEqRangeInclusion c).trans hx)⟩
  · have := h4 (Pi.single i 1) (Pi.single j 1)
    rw [hb, hb, ← SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12, ← SiegelModularVarieties.colIdentityMemValuationSubring.mulIdentity_12] at this
    refine ((map_sub (Int.castRingHom ℚ).mapMatrix _ _).trans (this.symm.trans (congrArg _ ?_))).trans
      (derivationEqRangeInclusion (b := b) fun k => D.L.c i k j).symm
    rw [matrixIdentity_13, matrixInProof_14, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl

theorem spanIdentity_13 (l1 : coefficientNormImpl) (logLeMul : ModelSequenceOfBlowupsCondition) (pt : SymplecticEmbeddingZilberPink.FamIsAlgClosedCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) : DerivationCondition_3 := fun g => by
  obtain ⟨n, L, b, h⟩ := weierstrassPIdentity g
  have p0 : ∀ τ, ∃ x, τ ∈ pNeEval g → ofRealIdentity τ = (2 : ℝ) • rangeInclusion ℝ b x := fun τ => by
    by_cases t : τ ∈ pNeEval g
    · obtain ⟨x, hx⟩ := h.rangeInclusionEqA ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition L (π τ₀) g 0 := ⟨fun i => derivationInProof (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.injectiveRangeInclusion (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => mapMatrixIdentity_5 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, rangeInclusionCast]; simp only [derivationCast])⟩
  have io : ∀ x, c.matrixInProof_73 x = (2 : ℝ) • rangeInclusion ℝ b x := fun x => by
    rw [cardEqAdd, castInProof_10, Fin.sum_univ_zero, add_zero, castInProof_3, rangeInclusionCast]; simp only [c, derivationCast]
  have pMemIdeal : ∀ τ ∈ pNeEval g, c.subringMvPolynomial_3 τ (π τ) := fun τ t => matrixMembershipSubIff c l1 t ((hπ τ t).trans (io _).symm)
  have o := pMemIdeal _ t₀
  have m : π τ₀ ∈ pts L := open SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory in
    ⟨expIdentity c (matrixIdentity_453 l1 o), .of_dotProduct_mulVec_pos (wIdentity_2 matrixCastEq (addEqZero _)) fun y y0Impl => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, traceIdentity, ← trace_neg, ← mul_neg]
      refine tracePos (posDefInProof_10 l1 logLeMul o) ?_ fun e => y0Impl (h.injectiveRangeInclusion ((xEqZero_4 (h.castMatrix y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := addEqZero_5 c y
        have b := matrixIdentity_316 c (matrixIdentity_453 l1 o) y
        change _ = _ * -ad L ℝ (polynomialMvPolynomial L _ *ᵥ y)
        generalize ad L ℝ (polynomialMvPolynomial L _ *ᵥ y) = E at *
        generalize polynomialMvPolynomial L _ = θ at *
        linear_combination (norm := noncomm_ring) aevalMemSubmodule_2 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.rangeInclusionEqA (subringIffMapAdd u u)
        rw [← hx, ← h.colIdentity, e, zero_mulVec, map_zero]⟩
  refine ⟨⟨n, L, π τ₀, m⟩, rangeInclusion ℚ b, π, h.injectiveRangeInclusion, fun A => ⟨h.rangeInclusionEqA, fun ⟨x, e⟩ => e ▸ h.castMatrix x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (derivationEqRangeInclusion c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.colIdentity,
    ⟨fun τ t => SymplecticEmbeddingZilberPink.VecDotProductVecVecEqZeroIffTheory.xMembership_13 pt m (pMemIdeal τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [rangeInclusionEqDerivation, toR, derivationCast]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.surjectiveMulVec B (aMemSpectrum (e ▸ h.castMatrix a))
    exact ⟨c, h.injectiveRangeInclusion (e.trans (derivationEqRangeInclusion c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, injectiveMatrix_4 c ((pMemIdeal τ o.1.1).2.symm.trans o.2)⟩

end PureShimura.AdelicGaloisAction.arithmeticActionSubring

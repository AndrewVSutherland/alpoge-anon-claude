import P.PureShimuraVarieties.AdelicGaloisAction.ProdGt

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.E.TraceCompCommExtIffMulVecTheory
open Matrix Module PureShimura.L PureShimura.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : LieLattice n} {L' : LieLattice m} {ε : FlipCondition n F}
  {P : Matrix (Fin n) (Fin m) F}

abbrev elimSubmodule (F : Type) [Field F] : 𝓞 F →+* F := algebraMap (𝓞 F) F
abbrev isAlgebraicIff (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem algebraMapIdentity_2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : MatrixMvPolynomialCondition n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem mapMatrixIdentity {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : MatrixMvPolynomialCondition n R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec A x i
theorem mvPolynomialCast_3 (A : Matrix (Fin m) (Fin k) ℤ) : mvPolynomialInProof_5 F (isAlgebraicIff A) = A.map (Int.cast : ℤ → F) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem castMulCastSubEq (c : ℚ) (x : MatrixMvPolynomialCondition m ℚ) : subIffIdeal F (c • x) = (c : F) • subIffIdeal F x := funext fun _ => Rat.cast_mul _ _
theorem subIdentity_130 (x y : MatrixMvPolynomialCondition m ℚ) : subIffIdeal F (x - y) = subIffIdeal F x - subIffIdeal F y := funext fun _ => Rat.cast_sub _ _
variable (L ε P) in
structure LtImpl : Prop where
  cf : ε ∈ prodGt L F
  id : ε * ε = ε
  int : ∃ P₀ : Matrix (Fin n) (Fin m) (𝓞 F), P = ε * P₀.map (elimSubmodule F)
  inj : ∀ x, P *ᵥ subIffIdeal F x = 0 → x = 0
  gEqInl : ∀ v : MatrixMvPolynomialCondition n (𝓞 F), ∃ x, P *ᵥ subIffIdeal F (zeroLocusGt x) = ε *ᵥ (elimSubmodule F ∘ v)
theorem weierstrassPIdentity (c : ε ∈ prodGt L F) (i : ε * ε = ε) : ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) F), m ≤ n * finrank ℚ F ∧ LtImpl L ε P := by
  let π : MatrixMvPolynomialCondition n (𝓞 F) →ₗ[ℤ] MatrixMvPolynomialCondition n F := (ε.mulVecLin.toAddMonoidHom.comp ((elimSubmodule F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
  let b := finBasis ℤ (LinearMap.range π)
  choose v hvImpl using fun k => LinearMap.mem_range.1 (b k).2
  have li : LinearIndependent ℚ fun k => (b k).1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (LinearMap.range π).subtype (Submodule.ker_subtype _))
  have e : ∀ x, (of fun i k => (b k).1 i) *ᵥ subIffIdeal F x = ∑ k, x k • (b k).1 := fun x => funext fun i => by
    simp only [mulVec, dotProduct, of_apply, subIffIdeal, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  refine ⟨_, of fun i k => (b k).1 i, π.finrank_range_le.trans_eq ?_, c, i, ⟨of fun i k => v k i, Matrix.ext fun i k =>
    (congrFun (hvImpl k) i).symm⟩, fun x z => funext (Fintype.linearIndependent_iff.1 li x ((e x).symm.trans z)), fun w => ?_⟩
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, RingOfIntegers.rank, smul_eq_mul]
  · refine ⟨b.repr ⟨π w, w, rfl⟩, (e _).trans (Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨π w, w, rfl⟩)))⟩
    simp only [zeroLocusGt, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

namespace LtImpl
variable (h : LtImpl L ε P)
include h
theorem aevalEqU : ε * P = P := by
  obtain ⟨P₀, e⟩ := h.int
  rw [e, ← Matrix.mul_assoc, h.id]
theorem xEqY_12 {x y : MatrixMvPolynomialCondition m ℚ} (e : P *ᵥ subIffIdeal F x = P *ᵥ subIffIdeal F y) : x = y :=
  sub_eq_zero.1 (h.inj _ (by rw [subIdentity_130, mulVec_sub, e, sub_self]))
theorem injectiveMatrixZMod {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * mvPolynomialInProof_5 F A = P * mvPolynomialInProof_5 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.xEqY_12 (by rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22, mulVec_mulVec, mulVec_mulVec, e])
theorem existsInlInrExistsIntegralMultiples (w : MatrixMvPolynomialCondition n F) : ∃ x, P *ᵥ subIffIdeal F x = ε *ᵥ w := by
  classical
  obtain ⟨N, inlInr_2, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image w)
  obtain ⟨x, e⟩ := h.gEqInl fun i => ⟨N • w i, hN _ (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩
  refine ⟨(N : ℚ)⁻¹ • zeroLocusGt x, ?_⟩
  rw [castMulCastSubEq, mulVec_smul, e, ← mulVec_smul]
  refine congrArg _ (funext fun i => ?_)
  change _ * (N • w i) = _
  rw [zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 inlInr_2)]
theorem mvPolynomialEqMul (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * mvPolynomialInProof_5 F B = ε * A := by
  choose x hx using fun j => h.existsInlInrExistsIntegralMultiples fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem mvPolynomialEqElimSubmodule (A : Matrix (Fin n) (Fin k) (𝓞 F)) :
    ∃ B : Matrix (Fin m) (Fin k) ℤ, P * mvPolynomialInProof_5 F (isAlgebraicIff B) = ε * A.map (elimSubmodule F) := by
  choose x hx using fun j => h.gEqInl fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem mulIdentity_295 (v : MatrixMvPolynomialCondition n F) : ad L F (ε *ᵥ v) * P = ad L F v * P := by
  rw [polynomialEqCastHom h.cf, mvPolynomialIff_2.1 h.cf, Matrix.mul_assoc, h.aevalEqU]
theorem lieSub : ∃ L' : LieLattice m, SubalgebraMatrixCondition_2 L' L P := by
  obtain ⟨P₀, e⟩ := h.int
  choose c hc using fun i => h.mvPolynomialEqElimSubmodule (ad L (𝓞 F) (fun a => P₀ a i) * P₀)
  have c2 : ∀ i, P * (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ Pi.single i 1) * P := fun i => by
    have q : P *ᵥ Pi.single i 1 = ε *ᵥ (elimSubmodule F ∘ fun a => P₀ a i) := by
      rw [e, ← mulVec_mulVec, mulVec_single_one]; rfl
    refine ((congrArg (P * ·) (mvPolynomialCast_3 _).symm).trans (hc i)).trans ?_
    rw [q, h.mulIdentity_295, Matrix.map_mul, algebraMapIdentity_2, ← Matrix.mul_assoc, mvPolynomialIff_2.1 h.cf, Matrix.mul_assoc, ← e]
  have smImpl : ∀ x : MatrixMvPolynomialCondition m F, P * ∑ i, x i • (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ x) * P := fun x => by
    rw [congrArg P.mulVec (pi_eq_sum_univ' x)]
    simp only [matrixIdentity_13, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, P *ᵥ subIffIdeal F (zeroLocusGt fun a => c i a j) = ad L F (P *ᵥ Pi.single i 1) *ᵥ P *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, ← c2, ← mulVec_mulVec, mulVec_single_one, ← mvPolynomialCast_3 (F := F)]; rfl
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) (h.injectiveMatrixZMod ?_)⟩, smImpl⟩
  · have : (zeroLocusGt fun a => c i a j) = (-1 : ℚ) • zeroLocusGt fun a => c j a i := h.xEqY_12 (by
      rw [castMulCastSubEq, mulVec_smul, hw, hw, mulVecDotProductEq, Rat.cast_neg, Rat.cast_one, neg_one_smul])
    have := congrFun this a
    rw [Pi.smul_apply, neg_one_smul, zeroLocusGt, zeroLocusGt] at this
    exact_mod_cast this
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → F) = ∑ a, subIffIdeal F (zeroLocusGt fun a => c i a j) a • (c a).map (Int.cast : ℤ → F) :=
      Matrix.ext fun p q => by
        simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, subIffIdeal, zeroLocusGt, Rat.cast_intCast]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → F) = (c i).map (Int.cast : ℤ → F) * (c j).map (Int.cast : ℤ → F) -
        (c j).map (Int.cast : ℤ → F) * (c i).map (Int.cast : ℤ → F) := Matrix.ext fun p q => by simp [mul_apply]
    rw [mvPolynomialCast_3, mvPolynomialCast_3, s, t, smImpl, hw, mulIdentity_3, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2,
      Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
theorem algebraicIndependentEqZero {A : FlipCondition n F} {B : FlipCondition m ℚ} (e : P * mvPolynomialInProof_5 F B = A * P) (e' : A * ε = A) : B.trace = Algebra.trace ℚ F A.trace := by
  let T : MatrixMvPolynomialCondition m ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  have hT : ∀ x, T x = P *ᵥ subIffIdeal F x := fun _ => rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ subIffIdeal F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ subIffIdeal F x)
    rw [mulVec_mulVec _ A, ← e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.aevalEqU, mvPolynomialIdentity_22, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← linearMapEqTrace]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ subIffIdeal F (S (ε *ᵥ w)) = A *ᵥ w
  obtain ⟨x, hx⟩ := h.existsInlInrExistsIntegralMultiples w
  rw [← hx, s, hx, mulVec_mulVec, e']
variable (l : SubalgebraMatrixCondition_2 L' L P)
include l
theorem algebraMapMemV (u v : MatrixMvPolynomialCondition m ℚ) : u ⬝ᵥ isKillingDistinct L' ℚ *ᵥ v = Algebra.trace ℚ F ((P *ᵥ subIffIdeal F u) ⬝ᵥ isKillingDistinct L F *ᵥ P *ᵥ subIffIdeal F v) := by
  rw [traceIdentity, traceIdentity]
  refine h.algebraicIndependentEqZero ?_ ?_
  · rw [mvPolynomialIdentity_15, ← mvPolynomialIdentity_24, ← mvPolynomialIdentity_24, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l, Matrix.mul_assoc]
  · rw [mul_assoc, ← mvPolynomialIff_2.1 h.cf, ← polynomialEqCastHom h.cf, mulVec_mulVec _ ε, h.aevalEqU]
theorem evalIdentity_3 {u : MatrixMvPolynomialCondition m ℚ} {i : Fin n} {t : F} (e : P *ᵥ subIffIdeal F u = ε *ᵥ Pi.single i t) (x : MatrixMvPolynomialCondition m ℚ) :
    u ⬝ᵥ isKillingDistinct L' ℚ *ᵥ x = Algebra.trace ℚ F ((isKillingDistinct L F *ᵥ P *ᵥ subIffIdeal F x) i * t) := by
  rw [h.algebraMapMemV l, e, traceIdentityMulAssocEq h.cf, mulVec_mulVec _ ε, h.aevalEqU, single_dotProduct, mul_comm]
theorem det {J : MatrixMvPolynomialCondition n ℝ} (p : J ∈ pts L) : (isKillingDistinct L' ℚ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  refine x0 (h.inj x (eq_zero_of_mulVec_eq_zero (detNeZero p) (funext fun i => by_contra fun w => ?_)))
  obtain ⟨u, hu⟩ := h.existsInlInrExistsIntegralMultiples (Pi.single i ((isKillingDistinct L F *ᵥ P *ᵥ subIffIdeal F x) i)⁻¹)
  have := h.evalIdentity_3 l hu x
  rw [e, dotProduct_zero, mul_inv_cancel₀ w, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_one] at this
  exact finrank_pos.ne' (Nat.cast_eq_zero.1 this.symm)
theorem den {x : MatrixMvPolynomialCondition m ℚ} {z : MatrixMvPolynomialCondition m ℤ} (e : isKillingDistinct L' ℚ *ᵥ x = zeroLocusGt z) : ∃ x', zeroLocusGt x' = ((discr F * (isKillingDistinct L ℤ).det : ℤ) : ℚ) • x := by
  have : ∀ i, ∃ b : 𝓞 F, (discr F : F) * (isKillingDistinct L F *ᵥ P *ᵥ subIffIdeal F x) i = b := fun i => isIntegralFinrank fun b => by
    obtain ⟨u, hu⟩ := h.gEqInl (Pi.single i b)
    rw [show elimSubmodule F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
      by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
    exact ⟨u ⬝ᵥ z, by rw [← h.evalIdentity_3 l hu, e]; simp [dotProduct, zeroLocusGt]⟩
  choose b hb using this
  obtain ⟨x', q⟩ := h.gEqInl ((isKillingDistinct L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F) *ᵥ b)
  refine ⟨x', h.xEqY_12 ?_⟩
  have s : elimSubmodule F ∘ b = (discr F : F) • (isKillingDistinct L ℤ).map (Int.cast : ℤ → F) *ᵥ P *ᵥ subIffIdeal F x := funext fun i => (hb i).symm
  have t : ((isKillingDistinct L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F)).map (elimSubmodule F) = (isKillingDistinct L ℤ).adjugate.map (Int.cast : ℤ → F) :=
    Matrix.ext fun _ _ => map_intCast (elimSubmodule F) _
  rw [q, mapMatrixIdentity, s, t, mulVec_smul, ← countableLeIntermediateField, smul_smul, mulVec_smul, mulVec_mulVec _ ε, h.aevalEqU, castMulCastSubEq, mulVec_smul,
    Rat.cast_intCast, Int.cast_mul]
theorem bound {J : MatrixMvPolynomialCondition n ℝ} (p : J ∈ pts L) : (isKillingDistinct L' ℤ).det.natAbs ≤ ((discr F).natAbs * (isKillingDistinct L ℤ).det.natAbs) ^ m := by
  choose x hx using fun i => h.den l (x := (isKillingDistinct L' ℚ)⁻¹ *ᵥ zeroLocusGt (Pi.single i 1)) (z := Pi.single i 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec])
  have e : isKillingDistinct L' ℤ * of (fun a i => x i a) = (discr F * (isKillingDistinct L ℤ).det) • 1 := Matrix.ext fun a i => by
    have := congrFun (congrArg (isKillingDistinct L' ℚ).mulVec (hx i)) a
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec] at this
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ (this.trans ?_))
    · simp [mul_apply, mulVec, dotProduct, zeroLocusGt, isKillingDistinct]
    · simp only [zeroLocusGt, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
  have d : (isKillingDistinct L ℤ).det ≠ 0 := fun z => detNeZero (R := ℚ) p ((Int.cast_det (isKillingDistinct L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  refine Int.natAbs_le_of_dvd_ne_zero ⟨(of fun a i => x i a).det, ?_⟩ (pow_ne_zero _ (mul_ne_zero (discr_ne_zero F) d))
  rw [← det_mul, e, det_smul, det_one, mul_one, Fintype.card_fin]
end LtImpl

end PureShimura.E.TraceCompCommExtIffMulVecTheory

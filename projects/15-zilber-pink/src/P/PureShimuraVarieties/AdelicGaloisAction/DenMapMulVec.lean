import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.SiegelThetaBounds.ThetaCharacteristics.LinearMapMulRight

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AdelicGaloisAction
open Matrix Module PureShimura.L
variable {n m k N : ℕ}

open TensorProduct in
theorem detLog (B : Type) [CommRing B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (f : B →+* A),
    ∀ b, f b = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ d • b = 0 :=
  ⟨ℚ ⊗[ℤ] B, inferInstance, inferInstance, (Algebra.TensorProduct.includeRight : B →ₐ[ℤ] ℚ ⊗[ℤ] B).toRingHom, fun _ =>
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ B 1)).trans
      ⟨fun ⟨s, h⟩ => ⟨s, nonZeroDivisors.coe_ne_zero s, h⟩, fun ⟨d, a, h⟩ => ⟨⟨d, mem_nonZeroDivisors_of_ne_zero a⟩, h⟩⟩⟩
structure DerivationSubgroupCondition where
  A : Type
  [r : CommRing A]
  [a : Algebra ℚ A]
  h : (ℕ → ℤ) →+* A
  z : ∀ x, h x = 0 ↔ ∃ d : ℤ, d ≠ 0 ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ d * x N
theorem detLogZMod : Nonempty DerivationSubgroupCondition := by
  obtain ⟨A, _, _, f, h⟩ := detLog (∀ N : ℕ+, ZMod N)
  refine ⟨⟨A, f.comp (Pi.ringHom fun N : ℕ+ => (Int.castRingHom (ZMod N)).comp (Pi.evalRingHom (fun _ : ℕ => ℤ) N)), fun x =>
    (h _).trans (exists_congr fun d => and_congr_right fun _ => ?_)⟩⟩
  have e : ∀ N : ℕ, d • (x N : ZMod N) = 0 ↔ (N : ℤ) ∣ d * x N := fun N => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, zsmul_eq_mul]
  exact ⟨fun a N p => (e N).1 (congrFun a ⟨N, p⟩), fun a => funext fun N => (e N).2 (a N N.2)⟩
def AdImpl : Type := detLogZMod.some.A
instance : CommRing AdImpl := detLogZMod.some.r
instance : Algebra ℚ AdImpl := detLogZMod.some.a
def hat : (ℕ → ℤ) →+* AdImpl := detLogZMod.some.h
theorem z1Impl (x : ℕ → ℤ) (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ x N) : hat x = 0 :=
  (detLogZMod.some.z x).2 ⟨1, one_ne_zero, fun N p => (h N p).mul_left 1⟩
theorem z2Impl (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') (h : hat x = 0) (N : ℕ) (p : 0 < N) :
    (N : ℤ) ∣ x N := by
  obtain ⟨d, a, h⟩ := (detLogZMod.some.z x).1 h
  have q := Nat.mul_pos (Int.natAbs_pos.2 a) p
  have e : d * N ∣ ((d.natAbs * N : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _
  simpa using dvd_add (c N _ q (Dvd.intro_left _ rfl)) ((mul_dvd_mul_iff_left a).1 (e.trans (h _ q)))
instance : Nontrivial AdImpl := ⟨1, 0, fun h =>
  absurd (show (2 : ℤ) ∣ 1 from z2Impl 1 (fun _ _ _ _ => by simp) ((map_one hat).trans h) 2 two_pos) (by decide)⟩
theorem algebraMapIdentity_344 (a : ℤ) : hat (fun _ => a) = algebraMap ℚ AdImpl a := (map_intCast hat a).trans (map_intCast _ a).symm

abbrev PrimrecConstCondition (m n : ℕ) (R : Type) := Matrix (Fin m) (Fin n) R
abbrev isAlgebraicIff (A : PrimrecConstCondition m n ℤ) : PrimrecConstCondition m n ℚ := A.map (Int.cast : ℤ → ℚ)
section
variable {A B C : PrimrecConstCondition m n ℤ}
theorem expSymIffCastRingHom : expSym N A B ↔ A.map (Int.castRingHom (ZMod N)) = B.map (Int.castRingHom (ZMod N)) :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
theorem expSym_3 : expSym N A A := expSymIffCastRingHom.2 rfl
theorem isSymmInProof (h : expSym N A B) : expSym N B A := expSymIffCastRingHom.2 (expSymIffCastRingHom.1 h).symm
theorem expSym_2 (h : expSym N A B) (h' : expSym N B C) : expSym N A C := expSymIffCastRingHom.2 ((expSymIffCastRingHom.1 h).trans (expSymIffCastRingHom.1 h'))
theorem expSym_5 {A' B' : PrimrecConstCondition n k ℤ} (h : expSym N A B) (h' : expSym N A' B') : expSym N (A * A') (B * B') := expSymIffCastRingHom.2 (by
  rw [Matrix.map_mul, Matrix.map_mul, expSymIffCastRingHom.1 h, expSymIffCastRingHom.1 h'])
theorem expSym_4 {N' : ℕ} (d : N ∣ N') (h : expSym N' A B) : expSym N A B := fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem subDivisibility (h : expSym N A B) (a : MatrixMvPolynomialCondition n ℤ) (i : Fin m) : (N : ℤ) ∣ (A *ᵥ a - B *ᵥ a) i := by
  rw [← sub_mulVec, mulVec, dotProduct]; exact Finset.dvd_sum fun j _ => (h i j).mul_right _
end
def ExpSymMatrixCondition (u : ℕ → PrimrecConstCondition m n ℤ) : Prop := ∀ N N', 0 < N' → N ∣ N' → expSym N (u N) (u N')
def mvPolynomialIsHomogeneous_2 (u : ℕ → PrimrecConstCondition m n ℤ) : PrimrecConstCondition m n AdImpl := (Matrix.of fun i j N => u N i j).map hat
def hvImpl (x : ℕ → MatrixMvPolynomialCondition n ℤ) : MatrixMvPolynomialCondition n AdImpl := hat ∘ fun i N => x N i
def idealSpan_2 : PrimrecConstCondition m n ℚ →ₗ[ℚ] PrimrecConstCondition m n AdImpl := (Algebra.linearMap ℚ AdImpl).mapMatrix
def matrixInProof_10 : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n AdImpl := (Algebra.linearMap ℚ AdImpl).compLeft (Fin n)
variable {u v : ℕ → PrimrecConstCondition m n ℤ}
theorem ExpSymMatrixCondition.const (A : PrimrecConstCondition m n ℤ) : ExpSymMatrixCondition fun _ => A := fun _ _ _ _ => expSym_3
theorem ExpSymMatrixCondition.mul {w : ℕ → PrimrecConstCondition n k ℤ} (a : ExpSymMatrixCondition u) (b : ExpSymMatrixCondition w) : ExpSymMatrixCondition fun N => u N * w N :=
  fun N N' p d => expSym_5 (a N N' p d) (b N N' p d)
theorem ExpSymMatrixCondition.intermediateFieldGt (a : ExpSymMatrixCondition u) (b : ExpSymMatrixCondition v) : ExpSymMatrixCondition fun N => u N - v N := fun N N' p d i j => by
  have := dvd_sub (a N N' p d i j) (b N N' p d i j)
  rwa [Matrix.sub_apply, Matrix.sub_apply, sub_sub_sub_comm] at this
theorem mulEqSurjective (u : ℕ → PrimrecConstCondition m n ℤ) (w : ℕ → PrimrecConstCondition n k ℤ) : mvPolynomialIsHomogeneous_2 (fun N => u N * w N) = mvPolynomialIsHomogeneous_2 u * mvPolynomialIsHomogeneous_2 w := by
  rw [mvPolynomialIsHomogeneous_2, mvPolynomialIsHomogeneous_2, mvPolynomialIsHomogeneous_2, ← Matrix.map_mul]; congr 1; ext i j N; simp [mul_apply]
theorem subIdentity_53 (u v : ℕ → PrimrecConstCondition m n ℤ) : mvPolynomialIsHomogeneous_2 (fun N => u N - v N) = mvPolynomialIsHomogeneous_2 u - mvPolynomialIsHomogeneous_2 v :=
  Matrix.ext fun i j => map_sub hat (fun N => u N i j) fun N => v N i j
theorem ofRealHomInProof (A : PrimrecConstCondition m n ℤ) : mvPolynomialIsHomogeneous_2 (fun _ => A) = idealSpan_2 (isAlgebraicIff A) := Matrix.ext fun i j => algebraMapIdentity_344 (A i j)
theorem mapMatrixEqMul (h : ∀ N, 0 < N → expSym N (u N) (v N)) : mvPolynomialIsHomogeneous_2 u = mvPolynomialIsHomogeneous_2 v :=
  sub_eq_zero.1 ((subIdentity_53 u v).symm.trans (Matrix.ext fun i j => z1Impl _ fun N p => h N p i j))
theorem subalgebraIffIdeal (a : ExpSymMatrixCondition u) (b : ExpSymMatrixCondition v) : (∀ N, 0 < N → expSym N (u N) (v N)) ↔ mvPolynomialIsHomogeneous_2 u = mvPolynomialIsHomogeneous_2 v :=
  ⟨mapMatrixEqMul, fun h N p i j => z2Impl (fun N => (u N - v N) i j) (fun N N' p d => a.intermediateFieldGt b N N' p d i j)
    (congrFun₂ ((subIdentity_53 u v).trans (sub_eq_zero.2 h)) i j) N p⟩
theorem mulMemMapMul (u : ℕ → PrimrecConstCondition m n ℤ) (x : ℕ → MatrixMvPolynomialCondition n ℤ) : hvImpl (fun N => u N *ᵥ x N) = mvPolynomialIsHomogeneous_2 u *ᵥ hvImpl x := funext fun i => by
  refine .trans (congrArg hat ?_) (hat.map_mulVec (Matrix.of fun i j N => u N i j) (fun j N => x N j) i)
  ext N; simp [mulVec, dotProduct]
theorem matrixIdentity_435 (a : MatrixMvPolynomialCondition n ℤ) : hvImpl (fun _ => a) = matrixInProof_10 (zeroLocusGt a) := funext fun i => algebraMapIdentity_344 (a i)
theorem subEqZeroMapSubEq {x y : ℕ → MatrixMvPolynomialCondition n ℤ} (h : ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (x N - y N) i) : hvImpl x = hvImpl y := funext fun i =>
  sub_eq_zero.1 ((map_sub hat (fun N => x N i) fun N => y N i).symm.trans (z1Impl _ fun N p => h N p i))
theorem subIffMatrix (c : ExpSymMatrixCondition u) {a : MatrixMvPolynomialCondition n ℤ} {b : MatrixMvPolynomialCondition m ℤ} :
    (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - b) i) ↔ mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 (zeroLocusGt a) = matrixInProof_10 (zeroLocusGt b) := by
  rw [← matrixIdentity_435, ← matrixIdentity_435, ← mulMemMapMul]
  exact ⟨subEqZeroMapSubEq, fun h N p i => z2Impl (fun N => (u N *ᵥ a - b) i) (fun N N' p d => by simpa using subDivisibility (c N N' p d) a i)
    ((map_sub hat (fun N => (u N *ᵥ a) i) fun _ => b i).trans (sub_eq_zero.2 (congrFun h i))) N p⟩
theorem aevalIff_16 : zeroLocusGt (0 : MatrixMvPolynomialCondition n ℤ) = 0 := funext fun _ => Int.cast_zero
theorem injectiveMatrix : Function.Injective (zeroLocusGt : MatrixMvPolynomialCondition n ℤ → _) := fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)
theorem castInProof (A : PrimrecConstCondition m n ℤ) (a : MatrixMvPolynomialCondition n ℤ) : zeroLocusGt (A *ᵥ a) = isAlgebraicIff A *ᵥ zeroLocusGt a :=
  funext fun i => (Int.castRingHom ℚ).map_mulVec A a i
theorem gamEqZero_5 (c : ExpSymMatrixCondition u) {a : MatrixMvPolynomialCondition n ℤ} : (∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a) i) ↔ mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 (zeroLocusGt a) = 0 := by
  have := subIffMatrix c (a := a) (b := 0)
  simpa only [sub_zero, aevalIff_16, map_zero] using this
theorem idealSpanIdentity (α : PrimrecConstCondition m n ℚ) (β : PrimrecConstCondition n k ℚ) : idealSpan_2 (α * β) = idealSpan_2 α * idealSpan_2 β := Matrix.map_mul (f := algebraMap ℚ AdImpl)
theorem idealSpanEqOne : idealSpan_2 (1 : FlipCondition n ℚ) = 1 := Matrix.map_one _ (map_zero (algebraMap ℚ AdImpl)) (map_one (algebraMap ℚ AdImpl))
theorem submonoidDepCondition : mvPolynomialIsHomogeneous_2 (fun _ => (1 : FlipCondition n ℤ)) = 1 := by rw [ofRealHomInProof, isAlgebraicIff, Matrix.map_one _ Int.cast_zero Int.cast_one, idealSpanEqOne]
theorem idealSpanEqMatrix (α : PrimrecConstCondition m n ℚ) (x : MatrixMvPolynomialCondition n ℚ) : idealSpan_2 α *ᵥ matrixInProof_10 x = matrixInProof_10 (α *ᵥ x) :=
  funext fun i => ((algebraMap ℚ AdImpl).map_mulVec α x i).symm
theorem matrixIdentity_52 : Function.Injective (matrixInProof_10 : MatrixMvPolynomialCondition n ℚ → MatrixMvPolynomialCondition n AdImpl) :=
  fun _ _ h => funext fun i => (algebraMap ℚ AdImpl).injective (congrFun h i)
theorem injectiveIdealSpan : Function.Injective (idealSpan_2 : PrimrecConstCondition m n ℚ → PrimrecConstCondition m n AdImpl) :=
  fun _ _ h => Matrix.ext fun i j => (algebraMap ℚ AdImpl).injective (congrFun₂ h i j)
theorem matrixEqSingle (j : Fin n) : matrixInProof_10 (zeroLocusGt (Pi.single j 1)) = Pi.single j 1 := by
  ext i; by_cases h : i = j <;> simp [matrixInProof_10, zeroLocusGt, h]
theorem bMemO (x : ℕ → ℤ) (c : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ x N - x N') {q : ℚ} (h : hat x = algebraMap ℚ AdImpl q) :
    ∃ z : ℤ, q = z := by
  have e : hat ((fun _ => (q.den : ℤ)) * x - fun _ => q.num) = 0 := by
    rw [map_sub, map_mul, algebraMapIdentity_344, algebraMapIdentity_344, h, ← map_mul, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num, sub_self]
  obtain ⟨z, a⟩ := z2Impl _ (fun N N' p d => by simpa [mul_sub] using (c N N' p d).mul_left (q.den : ℤ)) e q.den q.den_pos
  refine ⟨x q.den - z, mul_right_cancel₀ (Nat.cast_ne_zero.2 q.den_nz) ?_⟩
  have : (q.den : ℚ) * x q.den - q.num = q.den * z := by exact_mod_cast (show (q.den : ℤ) * x q.den - q.num = q.den * z from a)
  rw [Rat.mul_den_eq_num]; push_cast; linear_combination -this
theorem existsNumMatrix (c : ExpSymMatrixCondition u) {β : PrimrecConstCondition m n ℚ} (h : mvPolynomialIsHomogeneous_2 u = idealSpan_2 β) : ∃ B, β = isAlgebraicIff B := by
  choose B e using fun i j => bMemO (fun N => u N i j) (fun N N' p d => c N N' p d i j) (q := β i j) (congrFun₂ h i j)
  exact ⟨Matrix.of B, Matrix.ext e⟩
theorem bIdentity_14 (c : ExpSymMatrixCondition u) {a : MatrixMvPolynomialCondition n ℤ} {b : MatrixMvPolynomialCondition m ℚ} (h : mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 (zeroLocusGt a) = matrixInProof_10 b) : ∃ B, b = zeroLocusGt B := by
  rw [← matrixIdentity_435, ← mulMemMapMul] at h
  choose B e using fun i => bMemO (fun N => (u N *ᵥ a) i) (fun N N' p d => subDivisibility (c N N' p d) a i) (q := b i) (congrFun h i)
  exact ⟨B, funext e⟩
theorem overEqLift {M : Type} [AddCommGroup M] [Module ℚ M] {d : ℕ} (h : 0 < d) {x y : M} : (d : ℚ) • x = (d : ℚ) • y ↔ x = y :=
  (Nat.cast_ne_zero.2 h.ne').isUnit.smul_left_cancel
theorem existsElimInl (x : MatrixMvPolynomialCondition n ℚ) (x' : MatrixMvPolynomialCondition m ℚ) : ∃ (d : ℕ) (A : MatrixMvPolynomialCondition n ℤ) (A' : MatrixMvPolynomialCondition m ℤ), 0 < d ∧ zeroLocusGt A = (d : ℚ) • x ∧
    zeroLocusGt A' = (d : ℚ) • x' := by
  obtain ⟨d, p, r, h⟩ := SiegelModularVarieties.colIdentityMemValuationSubring.cardIdentityEqSingle (Sum.elim x x')
  exact ⟨d, r ∘ .inl, r ∘ .inr, p, funext fun i => (h (.inl i)).symm, funext fun i => (h (.inr i)).symm⟩
theorem existsElimInl_2 (α β : PrimrecConstCondition m n ℚ) : ∃ (d : ℕ) (A B : PrimrecConstCondition m n ℤ), 0 < d ∧ isAlgebraicIff A = (d : ℚ) • α ∧ isAlgebraicIff B = (d : ℚ) • β := by
  obtain ⟨d, p, r, h⟩ := SiegelModularVarieties.colIdentityMemValuationSubring.cardIdentityEqSingle (Sum.elim (fun p : Fin m × Fin n => α p.1 p.2) fun p : Fin m × Fin n => β p.1 p.2)
  exact ⟨d, of fun i j => r (.inl (i, j)), of fun i j => r (.inr (i, j)), p, Matrix.ext fun i j => (h (.inl (i, j))).symm,
    Matrix.ext fun i j => (h (.inr (i, j))).symm⟩

end PureShimura.AdelicGaloisAction

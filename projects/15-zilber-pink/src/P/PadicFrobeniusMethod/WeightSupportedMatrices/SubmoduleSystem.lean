import P.PadicFrobeniusMethod.LocalFrobeniusData.RelativeInequalityAt
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
variable {n l p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : FlipCondition n A} {x y Z Z' : MatrixMvPolynomialCondition n A} {S T U : Set (Fin l → ℤ)}

variable (H) in
def submoduleAddSubmonoid (S : Set (Fin l → ℤ)) (g : FlipCondition n A) : Prop := ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ S
variable (H) in
def submoduleInProof_32 (S : Set (Fin l → ℤ)) (x : MatrixMvPolynomialCondition n A) : Prop := ∀ i, x i ≠ 0 → H.wt i ∈ S
theorem submoduleAddSubmonoid.mul (a : submoduleAddSubmonoid H S g) (b : submoduleAddSubmonoid H T g') (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : submoduleAddSubmonoid H U (g * g') := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * g' c j ≠ 0 from e)
  exact sub_add_sub_cancel (H.wt i) (H.wt c) (H.wt j) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ _ (right_ne_zero_of_mul e))
theorem submoduleAddSubmonoid.valuationStrictBound (a : submoduleAddSubmonoid H S g) (b : submoduleInProof_32 H T x) (h : ∀ s ∈ S, ∀ t ∈ T, s + t ∈ U) : submoduleInProof_32 H U (g *ᵥ x) := fun i e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c, g i c * x c ≠ 0 from e)
  exact sub_add_cancel (H.wt i) (H.wt c) ▸ h _ (a _ _ (left_ne_zero_of_mul e)) _ (b _ (right_ne_zero_of_mul e))
theorem submoduleAddSubmonoid.add (a : submoduleAddSubmonoid H S g) (b : submoduleAddSubmonoid H S g') : submoduleAddSubmonoid H S (g + g') := fun i j e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i j z)) (by_contra fun z => c (b i j z))).trans (add_zero 0))
theorem submoduleAddSubmonoid.smul (a : submoduleAddSubmonoid H S g) (c : A) : submoduleAddSubmonoid H S (c • g) := fun i j e => a i j (right_ne_zero_of_mul e)
theorem submoduleAddSubmonoid.map (a : submoduleAddSubmonoid H S g) (τ : A →+* B) : submoduleAddSubmonoid H S (g.map τ) := fun i j e => a i j fun z => e ((congrArg τ z).trans (map_zero τ))
theorem submoduleInProof_32.add (a : submoduleInProof_32 H S x) (b : submoduleInProof_32 H S y) : submoduleInProof_32 H S (x + y) := fun i e => by
  by_contra c
  exact e ((congrArg₂ (· + ·) (by_contra fun z => c (a i z)) (by_contra fun z => c (b i z))).trans (add_zero 0))
theorem submoduleInProof_32.smul (a : submoduleInProof_32 H S x) (c : A) : submoduleInProof_32 H S (c • x) := fun i e => a i (right_ne_zero_of_mul e)
theorem submoduleInProof_32.existsCharZeroIsAlgClosed (a : submoduleInProof_32 H S x) : submoduleInProof_32 H S (-x) := fun i e => a i (neg_ne_zero.1 e)
theorem submoduleInProof_32.map (a : submoduleInProof_32 H S x) (τ : A →+* B) : submoduleInProof_32 H S (τ ∘ x) := fun i e => a i fun z => e ((congrArg τ z).trans (map_zero τ))
theorem diagonalInProof_2 (h : 0 ∈ S) (d : Fin n → A) : submoduleAddSubmonoid H S (diagonal d) := fun i j e => by
  obtain rfl : i = j := by_contra fun c => e (diagonal_apply_ne d c)
  rwa [sub_self]
theorem sumIdentity_18 (x : MatrixMvPolynomialCondition n A) (i j : Fin n) : ad H.L A x i j = ∑ c, x c * H.L.c c i j := by simp [ad, Matrix.sum_apply]
theorem submoduleInProof_32.ad (a : submoduleInProof_32 H S x) : submoduleAddSubmonoid H S (ad H.L A x) := fun i j e => by
  obtain ⟨c, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero (sumIdentity_18 x i j ▸ e)
  rw [H.grImpl c j i fun z => e (by rw [z, Int.cast_zero, mul_zero]), add_sub_cancel_right]
  exact a c (left_ne_zero_of_mul e)
theorem submoduleAddSubmonoid.equivEqZero (M : AddSubmonoid (Fin l → ℤ)) (a : submoduleAddSubmonoid H M g) (r : IsRegular g.det) (b : submoduleAddSubmonoid H S (k * g))
    (h : ∀ s ∈ S, ∀ t ∈ M, s + t ∈ S) : submoduleAddSubmonoid H S k := by
  have m : ∀ q : Polynomial A, submoduleAddSubmonoid H M (Polynomial.aeval g q) := fun q => by
    induction q using Polynomial.induction_on with
    | C c => rw [Polynomial.aeval_C]; exact diagonalInProof_2 M.zero_mem _
    | add _ _ u v => rw [map_add]; exact u.add v
    | monomial j c u => rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]; exact u.mul a fun _ s _ t => M.add_mem s t
  have e := congrArg (Polynomial.aeval g) (Polynomial.X_mul_divX_add g.charpoly)
  rw [aeval_self_charpoly, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at e
  have s := b.mul (m g.charpoly.divX) h
  rw [mul_assoc, eq_neg_of_add_eq_zero_left e, Algebra.algebraMap_eq_smul_one, mul_neg, mul_smul_comm, mul_one] at s
  refine fun i j z => s i j (neg_ne_zero.2 fun c => z (r.left.mul_left_eq_zero_iff.1 ?_))
  rw [det_eq_sign_charpoly_coeff, mul_assoc]
  exact (congrArg _ c).trans (mul_zero _)
theorem submoduleAddSubmonoid.fderivIdentity (M : AddSubmonoid (Fin l → ℤ)) (a : submoduleAddSubmonoid H M g) (u : IsUnit g.det) : submoduleAddSubmonoid H M g⁻¹ :=
  a.equivEqZero M u.isRegular (by rw [nonsing_inv_mul _ u]; exact diagonalInProof_2 M.zero_mem _) fun _ s _ t => M.add_mem s t
variable (μ) in
def aIdentity : AddSubmonoid (Fin l → ℤ) where
  carrier := {s | 0 ≤ s ⬝ᵥ μ}
  zero_mem' := (zero_dotProduct μ).ge
  add_mem' {a b} s t := (add_nonneg (show 0 ≤ a ⬝ᵥ μ from s) (show 0 ≤ b ⬝ᵥ μ from t)).trans_eq (add_dotProduct _ _ _).symm
theorem blockTriangularIff : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g ↔ submoduleAddSubmonoid H (aIdentity μ) g := forall₂_congr fun i j => by
  show _ ↔ (_ → 0 ≤ _ ⬝ᵥ μ)
  rw [sub_dotProduct, sub_nonneg, ← not_lt, not_imp_not]
theorem mulEqSubmodule (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g') : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * g') :=
  blockTriangularIff.2 ((blockTriangularIff.1 a).mul (blockTriangularIff.1 b) fun _ s _ t => (aIdentity μ).add_mem s t)
theorem insertDistinct (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (u : IsUnit g.det) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g⁻¹ := blockTriangularIff.2 ((blockTriangularIff.1 a).fderivIdentity _ u)
theorem aIdentityAddMem (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (r : IsRegular g.det) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (k * g)) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k :=
  blockTriangularIff.2 ((blockTriangularIff.1 a).equivEqZero _ r (blockTriangularIff.1 b) fun _ s _ t => (aIdentity μ).add_mem s t)
theorem kerRange (a : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (τ : A →+* B) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g.map τ) := fun i j h => (congrArg τ (a i j h)).trans (map_zero τ)
theorem algebraMapIdentity_2 (τ : A →+* B) (v : MatrixMvPolynomialCondition n A) : ad H.L B (τ ∘ v) = (ad H.L A v).map τ := by
  ext i j; simp [sumIdentity_18]
theorem ringHomMapMulVecEq (τ : A →+* B) (G : FlipCondition n A) (v : MatrixMvPolynomialCondition n A) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem mulIdentity_161 (τ : A →+* B) {c : A} (h : ∀ x, c • (g * ad H.L A x) = ad H.L A (g *ᵥ x) * g) (v : MatrixMvPolynomialCondition n B) :
    τ c • (g.map τ * ad H.L B v) = ad H.L B (g.map τ *ᵥ v) * g.map τ := by
  have q : ∀ i, τ c • (g.map τ * ad H.L B (Pi.single i 1)) = ad H.L B (g.map τ *ᵥ Pi.single i 1) * g.map τ := fun i => by
    rw [show (Pi.single i 1 : MatrixMvPolynomialCondition n B) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      ringHomMapMulVecEq, algebraMapIdentity_2, algebraMapIdentity_2, ← Matrix.map_mul, ← Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => (map_mul τ _ _).symm
  rw [pi_eq_sum_univ' v]
  simp only [mulVec_sum, mulVec_smul, L.sumIdentity_2, L.matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    Finset.smul_sum, smul_comm (τ c), q]
theorem analyticAtGtDet (a : DerivationSubmoduleDiagonalCondition H Λ g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 a.1.1
theorem isUnitOneDiagonal : DerivationSubmoduleDiagonalCondition H Λ (1 : FlipCondition n A) := ⟨⟨isUnit_one, fun x => by simp⟩, diagonalInProof_2 (H := H) (S := Λ) Λ.zero_mem _⟩
theorem addMemIsUnitNonsingInvIff (a : DerivationSubmoduleDiagonalCondition H Λ g) (b : DerivationSubmoduleDiagonalCondition H Λ g') : DerivationSubmoduleDiagonalCondition H Λ (g * g') :=
  ⟨⟨a.1.1.mul b.1.1, L.MvPolynomialIsHomogeneousCondition.mul a.1.2 b.1.2⟩, submoduleAddSubmonoid.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 b.2 fun _ s _ t => Λ.add_mem s t⟩
theorem isAlgebraicValuation (a : DerivationSubmoduleDiagonalCondition H Λ g) : DerivationSubmoduleDiagonalCondition H Λ g⁻¹ := ⟨⟨isUnit_nonsing_inv_iff.2 a.1.1, L.MvPolynomialIsHomogeneousCondition.fderivIdentity a.1.2 (mul_nonsing_inv _ (analyticAtGtDet a))⟩,
  submoduleAddSubmonoid.fderivIdentity Λ.toAddSubmonoid a.2 (analyticAtGtDet a)⟩
theorem aevalIdentity_7 (a : DerivationSubmoduleDiagonalCondition H Λ g) (τ : A →+* B) : DerivationSubmoduleDiagonalCondition H Λ (g.map τ) := ⟨⟨a.1.1.map τ.mapMatrix, fun v => by
  simpa using mulIdentity_161 τ (c := 1) (fun x => (one_smul _ _).trans (a.1.2 x)) v⟩, submoduleAddSubmonoid.map (H := H) (S := Λ) a.2 τ⟩
theorem evalIff_3 (u : IsUnit g.det) (τ : A →+* B) : g⁻¹.map τ = (g.map τ)⁻¹ :=
  (inv_eq_left_inv (by rw [← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one _ (map_zero τ) (map_one τ)])).symm
theorem derivationSubmoduleIdentity (τ : A →+* B) : (derivationSubmodule p H μ A).map τ = derivationSubmodule p H μ B := by
  rw [derivationSubmodule, diagonal_map (map_zero τ)]; simp only [map_pow, map_natCast]; rfl
theorem gIdentity_3 (r : IsRegular (p : A)) (e : derivationSubmodule p H μ A * g = derivationSubmodule p H μ A * g') : g = g' := Matrix.ext fun i j =>
  (r.pow _).left ((diagonal_mul _ g i j).symm.trans ((congrFun₂ e i j).trans (diagonal_mul _ g' i j)))
theorem gIdentity_2 {c : A} (r : IsRegular c) (e : c • g = c • g') : g = g' := Matrix.ext fun i j => r.left (congrFun₂ e i j)

variable (H μ A) in
structure TwoFamGenSymData : Prop where
  k : IsUnit (isKillingDistinct H.L A).det
  powEqDet : IsUnit (6 : A)
  w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1
theorem mapMatrixIdentity_6 (τ : A →+* B) : (isKillingDistinct H.L A).map τ = isKillingDistinct H.L B := Matrix.ext fun _ _ => map_intCast τ _
theorem algebIdentity (s : ChevalleyGroups.Std H) : ∃ c, 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TwoFamGenSymData H μ A := by
  refine ⟨(isKillingDistinct H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (isKillingDistinct H.L A).det = (isKillingDistinct H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (mapMatrixIdentity_6 _))).symm
  exact ⟨d A ▸ u _ (fun z => s.isKillingDistinct (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
variable (H μ) in
def arithmeticInProof_3 (A : Type) [CommRing A] : FlipCondition n A := diagonal fun i => ((H.wt i ⬝ᵥ μ : ℤ) : A)
variable (H μ) in
def matrixInProof_40 (A : Type) [CommRing A] : FlipCondition n A := diagonal fun i => if H.wt i ⬝ᵥ μ = -1 then 1 else 0
variable (H μ) in
def renameEqCoeff (g : FlipCondition n A) : FlipCondition n A := matrixInProof_40 H μ A * g * matrixInProof_40 H μ A + (1 - matrixInProof_40 H μ A)
theorem weightProjectionIdempotent : matrixInProof_40 H μ A * matrixInProof_40 H μ A = matrixInProof_40 H μ A := by
  rw [matrixInProof_40, diagonal_mul_diagonal]; congr; ext i; split_ifs <;> simp
theorem matrixMembership (a b c : Fin n → A) (h : ∀ q i j, H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ → a i = b q * c j) (x : MatrixMvPolynomialCondition n A) :
    diagonal a * ad H.L A x = ad H.L A (diagonal b *ᵥ x) * diagonal c := Matrix.ext fun i j => by
  rw [diagonal_mul, mul_diagonal, sumIdentity_18, sumIdentity_18, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  · rw [mulVec_diagonal, h q i j (by rw [H.grImpl q j i z, add_dotProduct])]; ring
theorem matrixIdentity_273 : (matrixInProof_40 H (-μ) A)ᵀ * isKillingDistinct H.L A = isKillingDistinct H.L A * matrixInProof_40 H μ A := Matrix.ext fun i j => by
  rw [matrixInProof_40, matrixInProof_40, diagonal_transpose, diagonal_mul, mul_diagonal, mul_comm]
  by_cases z : (H.L.c i * H.L.c j).trace = 0
  · simp [isKillingDistinct, z]
  obtain ⟨a, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a, ∑ b, H.L.c i a b * H.L.c j b a ≠ 0 from z)
  obtain ⟨b, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  have e := congrArg (· ⬝ᵥ μ) ((H.grImpl i b a (left_ne_zero_of_mul z)).trans (congrArg _ (H.grImpl j a b (right_ne_zero_of_mul z))))
  simp only [add_dotProduct] at e
  rw [dotProduct_neg, show -(H.wt i ⬝ᵥ μ) = H.wt j ⬝ᵥ μ by omega]

namespace TwoFamGenSymData
variable (G : TwoFamGenSymData H μ A)
include G
theorem map (τ : A →+* B) : TwoFamGenSymData H μ B := ⟨(τ.map_det (isKillingDistinct H.L A)).trans (congrArg det (mapMatrixIdentity_6 τ)) ▸ G.k.map τ, map_ofNat τ 6 ▸ G.powEqDet.map τ, G.w⟩
theorem existsCharZeroIsAlgClosed : TwoFamGenSymData H (-μ) A := ⟨G.k, G.powEqDet, fun i => by rw [dotProduct_neg, abs_neg]; exact G.w i⟩
theorem starIdentity : Ring.inverse (2 : A) * 2 = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.powEqDet))
theorem matrixInProof_78 (h : ∀ y, y ⬝ᵥ isKillingDistinct H.L A *ᵥ x = 0) : x = 0 := by
  rw [← one_mulVec x, ← nonsing_inv_mul _ G.k, ← mulVec_mulVec, show isKillingDistinct H.L A *ᵥ x = 0 from
    funext fun i => (single_one_dotProduct i _).symm.trans (h _), mulVec_zero]
theorem inj (e : ad H.L A x = ad H.L A y) : x = y := sub_eq_zero.1 (G.matrixInProof_78 fun z => by
  rw [L.traceIdentity, L.subIdentity, e, sub_self, mul_zero, trace_zero])
theorem mvPolynomialInProof_9 (a : submoduleAddSubmonoid H S (ad H.L A x)) : submoduleInProof_32 H S x := by
  classical
  have : (fun c => if H.wt c ∈ S then x c else 0) = x := G.inj (Matrix.ext fun i j => by
    by_cases m : H.wt i - H.wt j ∈ S
    · rw [sumIdentity_18, sumIdentity_18]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases z : H.L.c c i j = 0
      · simp [z]
      · rw [H.grImpl c j i z, add_sub_cancel_right] at m
        simp [m]
    · exact (by_contra fun z => m (submoduleInProof_32.ad (fun c e => by_contra fun q => e (by simp [q])) i j z)).trans
        (by_contra fun z => m (a i j (Ne.symm z))))
  exact fun i e => by_contra fun q => e (by rw [← this]; simp [q])
theorem valueNeZero_15 : ∃ h, ad H.L A h = arithmeticInProof_3 H μ A := by
  obtain ⟨h, e⟩ : ∃ h, isKillingDistinct H.L A *ᵥ h = fun i => (ad H.L A (Pi.single i 1) * arithmeticInProof_3 H μ A).trace :=
    ⟨(isKillingDistinct H.L A)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ G.k, one_mulVec]⟩
  have t : ∀ x, (ad H.L A x * (ad H.L A h - arithmeticInProof_3 H μ A)).trace = 0 := fun x => by
    rw [mul_sub, trace_sub, ← L.traceIdentity, e, sub_eq_zero]
    conv_rhs => rw [pi_eq_sum_univ' x]
    simp only [L.sumIdentity_2, L.matrixMapSmulEq, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul, dotProduct]
  have d : ∀ x, ad H.L A (arithmeticInProof_3 H μ A *ᵥ x) = arithmeticInProof_3 H μ A * ad H.L A x - ad H.L A x * arithmeticInProof_3 H μ A := fun x => Matrix.ext fun i j => by
    rw [arithmeticInProof_3, Matrix.sub_apply, diagonal_mul, mul_diagonal, sumIdentity_18, sumIdentity_18, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases z : H.L.c q i j = 0
    · simp [z]
    · rw [mulVec_diagonal, H.grImpl q j i z, add_dotProduct]; push_cast; ring
  refine ⟨h, sub_eq_zero.1 (Matrix.ext_of_mulVec_single fun j => (G.matrixInProof_78 fun y => ?_).trans (zero_mulVec _).symm)⟩
  rw [← t (ad H.L A (Pi.single j 1) *ᵥ y), L.traceIdentity, sub_mulVec, L.subIdentity, d, L.mulIdentity_3, L.mulIdentity_3]
  simp only [mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm (ad H.L A (Pi.single j 1))]
def h : MatrixMvPolynomialCondition n A := G.valueNeZero_15.choose
theorem submoduleMvPolynomialEq : ad H.L A G.h = arithmeticInProof_3 H μ A := G.valueNeZero_15.choose_spec
theorem submoduleInProof_174 : submoduleInProof_32 H {0} G.h := G.mvPolynomialInProof_9 (G.submoduleMvPolynomialEq ▸ diagonalInProof_2 (Set.mem_singleton 0) _)
theorem injDiagonalMapEq (τ : A →+* B) (G' : TwoFamGenSymData H μ B) : τ ∘ G.h = G'.h := G'.inj (by
  rw [algebraMapIdentity_2, submoduleMvPolynomialEq, submoduleMvPolynomialEq, arithmeticInProof_3, diagonal_map (map_zero τ)]; simp only [map_intCast]; rfl)
theorem spanIdentity_13 (a : submoduleAddSubmonoid H {s | s ⬝ᵥ μ < -2} g) : g = 0 := Matrix.ext fun i j => by_contra fun z => by
  have := a i j z; have := abs_le.1 (G.w i); have := abs_le.1 (G.w j)
  simp only [Set.mem_setOf, sub_dotProduct] at *; omega
omit G in
theorem lo (a : SubmoduleCondition H μ Λ Z) : submoduleAddSubmonoid H {s | s ⬝ᵥ μ = -1} (ad H.L A Z) := submoduleInProof_32.ad fun i e => (a i e).1
theorem differentiableOnIdentity (a : SubmoduleCondition H μ Λ Z) (b : SubmoduleCondition H μ Λ Z') : ad H.L A Z *ᵥ Z' = 0 := funext fun i => by_contra fun z => by
  have := (lo a).valuationStrictBound (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ = -2}) (fun i e => (b i e).1)
    (fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) i z
  have := abs_le.1 (G.w i)
  simp only [Set.mem_setOf] at *; omega
theorem triImpl {Z'' : MatrixMvPolynomialCondition n A} (a : SubmoduleCondition H μ Λ Z) (b : SubmoduleCondition H μ Λ Z') (c : SubmoduleCondition H μ Λ Z'') :
    ad H.L A Z * (ad H.L A Z' * ad H.L A Z'') = 0 := G.spanIdentity_13 ((lo a).mul ((lo b).mul (U := {s | s ⬝ᵥ μ = -2}) (lo c)
  fun _ s _ t => (add_dotProduct _ _ _).trans (congrArg₂ _ s t)) fun _ s _ t =>
    ((add_dotProduct _ _ _).trans (congrArg₂ _ s t)).trans_lt (by norm_num))
theorem addEqMul (a : SubmoduleCondition H μ Λ Z) (b : SubmoduleCondition H μ Λ Z') : ex H (Z + Z') = ex H Z * ex H Z' := by
  have c : ad H.L A Z' * ad H.L A Z = ad H.L A Z * ad H.L A Z' := by rw [← sub_eq_zero, ← L.mulIdentity_3, G.differentiableOnIdentity b a, L.valueEqZero]
  simp only [ex, L.addIdentity_2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, c, G.triImpl a a b,
    G.triImpl a b b, mul_zero, smul_zero, add_zero]
  linear_combination (norm := module) G.starIdentity • (ad H.L A Z * ad H.L A Z')
omit G in
theorem oneIdentity : ex H (0 : MatrixMvPolynomialCondition n A) = 1 := by simp [ex, L.valueEqZero]
theorem unfoldExpNegEq (a : SubmoduleCondition H μ Λ Z) : ex H (-Z) * ex H Z = 1 := by
  rw [← G.addEqMul (submoduleInProof_32.existsCharZeroIsAlgClosed (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) a) a, neg_add_cancel, oneIdentity]
theorem expIdentity_6 (τ : A →+* B) (Z : MatrixMvPolynomialCondition n A) : (ex H Z).map τ = ex H (τ ∘ Z) := by
  have : τ (Ring.inverse 2) = Ring.inverse 2 := by
    linear_combination Ring.inverse 2 * ((congrArg (τ _ * ·) (map_ofNat τ 2)).symm.trans ((map_mul τ _ _).symm.trans
      ((congrArg τ G.starIdentity).trans (map_one τ)))) - τ (Ring.inverse 2) * (G.map τ).starIdentity
  rw [ex, ex, algebraMapIdentity_2, ← this, sq, sq, ← Matrix.map_mul]
  generalize ad H.L A Z * ad H.L A Z = M
  ext i j
  simp [one_apply, apply_ite τ]
theorem submoduleIsUnitIffIsUnitDet (a : SubmoduleCondition H μ Λ Z) : DerivationSubmoduleDiagonalCondition H Λ (ex H Z) := by
  have s : submoduleAddSubmonoid H Λ (ad H.L A Z) := submoduleInProof_32.ad fun i e => (a i e).2
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (G.unfoldExpNegEq a)), fun x => ?_⟩, ((diagonalInProof_2 (H := H) (S := Λ) Λ.zero_mem _).add s).add
    (submoduleAddSubmonoid.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  have t := G.triImpl a a a
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.mulIdentity_3, zero_mulVec, L.valueEqZero] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.addIdentity_2, L.matrixMapSmulEq, L.mulIdentity_3]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := gIdentity_2 G.powEqDet.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.starIdentity • (a * (b * a) - b * (a * a))
theorem mulEqComap (a : SubmoduleCondition H μ Λ Z) (b : SubmoduleCondition H μ Λ Z') : ex H Z *ᵥ Z' = Z' := by
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, G.differentiableOnIdentity a b, mulVec_zero, smul_zero, add_zero]
theorem addIdentity_65 (a : SubmoduleCondition H μ Λ Z) : ex H Z *ᵥ G.h = G.h + Z := by
  have : ad H.L A Z *ᵥ G.h = Z := by
    rw [L.mulVecDotProductEq, submoduleMvPolynomialEq]
    ext i
    by_cases z : Z i = 0
    · simp [arithmeticInProof_3, mulVec_diagonal, z]
    · simp [arithmeticInProof_3, mulVec_diagonal, (a i z).1]
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, this, G.differentiableOnIdentity a a, smul_zero, add_zero]
end TwoFamGenSymData

end PureShimura.PadicFrobenius.FrobeniusMatrices

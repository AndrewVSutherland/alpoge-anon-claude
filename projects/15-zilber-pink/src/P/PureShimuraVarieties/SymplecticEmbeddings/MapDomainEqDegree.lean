import P.PureShimuraVarieties.SymplecticEmbeddings.Submodule3
import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomialImpl
open Lie (colIdentity)
section
variable {n : ℕ} {ι : Type} (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] Matrix ι ι ℚ) {U : CoeffConstantZeroCondition n} {L : LieLattice n}
def matrixInProof_30 (K : Type) [Field K] [CharZero K] : MatrixMvPolynomialCondition n K →ₗ[K] Matrix ι ι K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
theorem matrixEqCast (K : Type) [Field K] [CharZero K] (x : MatrixMvPolynomialCondition n ℚ) : matrixInProof_30 ρ K (fun i => x i) = (ρ x).map Rat.cast := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b
  simp [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem matrixEqCast_3 (x : MatrixMvPolynomialCondition n ℚ) : matrixInProof_30 ρ ℝ (isAdicCompleteIdeal x) = (ρ x).map Rat.cast := matrixEqCast ρ ℝ x
theorem matrixIdentity_176 (x : MatrixMvPolynomialCondition n ℝ) : matrixInProof_30 ρ ℂ (comapIdentity x) = (matrixInProof_30 ρ ℝ x).map ofReal := by
  ext a b; simp [matrixInProof_30, Fintype.linearCombination_apply, Matrix.sum_apply, comapIdentity]
theorem comapIdentityEqCastHom (x : MatrixMvPolynomialCondition n ℚ) : comapIdentity (isAdicCompleteIdeal x) = fun i => (x i : ℂ) := funext fun _ => ofReal_ratCast _
theorem comapIdentityMemIntegralBound {x : MatrixMvPolynomialCondition n ℝ} : comapIdentity x ∈ integralBound U ↔ x ∈ submoduleInProof_2 U :=
  ⟨fun h => toRMemSubmodule.2 fun φ => toCMemIntegralBound.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
    fun h => toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 h (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩
theorem integralBoundLeLinearMap {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ x ∈ U, comapIdentity (isAdicCompleteIdeal x) ∈ W) : integralBound U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem integralBoundMembership_5 (τ : ℂ ≃+* ℂ) {x : MatrixMvPolynomialCondition n ℂ} (h : x ∈ integralBound U) : τ ∘ x ∈ integralBound U :=
  toCMemIntegralBound.2 fun φ => toCMemIntegralBound.1 h (φ ∘ₗ τ.toAddMonoidHom.toRatLinearMap)
theorem colIdentityVecMulTransposeEq (τ : ℂ ≃+* ℂ) (x y : MatrixMvPolynomialCondition n ℂ) : τ ∘ colIdentity L ℂ x y = colIdentity L ℂ (τ ∘ x) (τ ∘ y) := funext fun i => by
  simp [colIdentity, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem comapIdentityIdentity_8 (u v : MatrixMvPolynomialCondition n ℝ) : comapIdentity (ad L ℝ u *ᵥ v) = colIdentity L ℂ (comapIdentity u) (comapIdentity v) := by rw [colIdentity, comapIdentityEqOfRealHom, comapIdentityEqOfReal]
theorem submoduleMembership_93 {s : Set (MatrixMvPolynomialCondition n ℂ)} {W : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} (h : ∀ x ∈ s, ∀ y ∈ s, colIdentity L ℂ x y ∈ W) :
    ∀ x ∈ Submodule.span ℂ s, ∀ y ∈ Submodule.span ℂ s, colIdentity L ℂ x y ∈ W := fun x a y b => by
  induction a using Submodule.span_induction with
  | mem x a => exact Submodule.span_le (p := W.comap (ad L ℂ x).mulVecLin).2 (fun z c => h x a z c) b
  | zero => rw [colIdentity, valueEqZero, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ p q => rw [colIdentity, addIdentity_2, add_mulVec]; exact add_mem p q
  | smul c _ _ p => rw [colIdentity, matrixMapSmulEq, smul_mulVec]; exact W.smul_mem c p
end
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
theorem lieSub_4 (h : D.Sub U) : Lie.Sub D.L (integralBound U) := submoduleMembership_93 (by
  rintro _ ⟨x, a, rfl⟩ _ ⟨z, b, rfl⟩
  rw [← comapIdentityIdentity_8, matrixIdentityMapNegEq_2]; exact comapIdentityMemIntegralBound.2 (submoduleMembership (h x a z b)))
theorem mulSelfEqOneIffImpEq {z : MatrixMvPolynomialCondition D.n ℂ} {s : ℂ} (s1 : s * s = 1) (h : D.ofRealIdentity_2 y *ᵥ z = (I * s) • z) : D.natDegreeNeEval_2 y *ᵥ z = z ∨ D.pm y *ᵥ z = z := by
  refine (mul_self_eq_one_iff.1 s1).imp (fun e => ?_) fun e => ?_ <;> subst e <;>
    simp only [Dt.natDegreeNeEval_2, Dt.pm, neg_mulVec, smul_mulVec, add_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul] <;>
    match_scalars <;> linear_combination -I_mul_I

section
variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {P : Type} [Ring P] [Algebra ℂ P]
  (j : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] P) (T : (ℂ ≃+* ℂ) → P →+* P) (T1 : ∀ τ x, T τ (j x) = j (τ ∘ x)) (t : D.valuationPrimes U y)
  (hb : ∀ x ∈ integralBound U, ∀ z ∈ integralBound U, j (colIdentity D.L ℂ x z) = j x * j z - j z * j x)
  (hs : ∀ x ∈ integralBound U, D.natDegreeNeEval_2 y *ᵥ x = x ∨ D.pm y *ᵥ x = x → j x ^ 2 = 0)
include fx T1 t hb hs
theorem integralBoundEqSubmodule_2 : integralBound U = Submodule.span ℂ {x ∈ integralBound U | j x ^ 2 = 0} := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun _ a => a.1)
  generalize e : Submodule.span ℂ {x ∈ integralBound U | j x ^ 2 = 0} = W
  have m : ∀ x ∈ integralBound U, j x ^ 2 = 0 → x ∈ W := fun x a b => e ▸ Submodule.subset_span ⟨a, b⟩
  have s := lieSub_4 t.1.2.1
  have a1 : ∀ x ∈ integralBound U, j x ^ 2 = 0 → ∀ z ∈ integralBound U, j z ^ 2 = 0 →
      z + colIdentity D.L ℂ x z + (2 : ℂ)⁻¹ • colIdentity D.L ℂ x (colIdentity D.L ℂ x z) ∈ W := fun x a b z c d => by
    refine m _ (add_mem (add_mem c (s x a z c)) (Submodule.smul_mem _ _ (s x a _ (s x a z c)))) ?_
    rw [map_add, map_add, map_smul, hb x a _ (s x a z c), hb x a z c]
    generalize j x = X, j z = Z at b d
    rw [show X * (X * Z - Z * X) - (X * Z - Z * X) * X = (2 : ℂ) • -(X * Z * X) by
      rw [two_smul]; linear_combination (norm := noncomm_ring) b * Z + Z * b, inv_smul_smul₀ two_ne_zero]
    linear_combination (norm := noncomm_ring) (1 + X) * d * (1 - X) - (1 + X) * Z * b * Z * (1 - X)
  have w : Lie.Sub D.L W := fun x a z b => submoduleMembership_93 (by
    rintro x ⟨a, b⟩ z ⟨c, d⟩
    have := W.smul_mem 2⁻¹ (sub_mem (a1 x a b z c d) (a1 (-x) (neg_mem a) (by rw [map_neg, neg_sq, b]) z c d))
    simp only [colIdentity, matrixMapNegEq, neg_mulVec, mulVec_neg, neg_neg] at this ⊢
    convert this using 1; module) x (e ▸ a) z (e ▸ b)
  obtain ⟨U', u⟩ : ∃ U' : CoeffConstantZeroCondition D.n, ∀ x, x ∈ U' ↔ comapIdentity (isAdicCompleteIdeal x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [comapIdentityEqCastHom]; rfl⟩
  have d : W ≤ integralBound U' := algebraMapIdentity_4 fx (fun τ x a => by
    rw [← e] at a
    induction a using Submodule.span_induction with
    | mem x a => exact m _ (integralBoundMembership_5 τ a.1) (by rw [← T1, ← map_pow, a.2, map_zero])
    | zero => rw [show τ ∘ (0 : MatrixMvPolynomialCondition D.n ℂ) = 0 from funext fun _ => map_zero τ]; exact zero_mem _
    | add x z _ _ a b => exact (show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _) ▸ add_mem a b
    | smul c x _ a => exact (show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _) ▸ W.smul_mem _ a)
    fun q a => by rw [← comapIdentityEqCastHom] at a ⊢; exact comapIdentityMemIntegralBound.2 (submoduleMembership ((u q).2 a))
  refine integralBoundLeLinearMap fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => comapIdentityMemIntegralBound.1 (d ?_)) a)
  · rw [← matrixIdentityMapNegEq_2, comapIdentityIdentity_8]; exact w _ ((u x).1 a) _ ((u z).1 b)
  have k : ∀ s : ℂ, s * s = 1 → comapIdentity x - (I * s) • comapIdentity (ad D.L ℝ y *ᵥ x) ∈ W := fun s s1 => by
    have c := sub_mem (comapIdentityMemIntegralBound.2 a.1) (Submodule.smul_mem _ (I * s) (comapIdentityMemIntegralBound.2 (wMembership t.1.2.2 x a.1)))
    refine m _ c (hs _ c (mulSelfEqOneIffImpEq s1 ?_))
    rw [Dt.ofRealIdentity_2, mulVec_sub, mulVec_smul, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, mulVecLinApplyMulVecMulVecEq t.1.1 a.2,
      show comapIdentity (-x) = -comapIdentity x from funext fun _ => ofReal_neg _]
    match_scalars
    · linear_combination s * s * I_mul_I - s1
    · ring
  convert W.smul_mem 2⁻¹ (add_mem (k 1 (one_mul 1)) (k (-1) (by simp))) using 1; module
theorem adjoinEqSubsetAdjoin (T2Impl : ∀ τ (c : ℂ) a, T τ (c • a) = τ c • T τ a) : ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] FlipCondition m ℚ)
    (v₀ : Fin m → ℂ) (Λ : Algebra.adjoin ℂ (j '' integralBound U) →ₐ[ℂ] FlipCondition m ℂ), Function.Bijective (fun a => Λ a *ᵥ v₀) ∧
      ∀ x (h : x ∈ integralBound U), matrixInProof_30 ρ ℂ x = Λ ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := by
  classical
  obtain ⟨s, s1, s2, s3Impl⟩ := exists_linearIndependent ℂ {x ∈ integralBound U | j x ^ 2 = 0}
  rw [← integralBoundEqSubmodule_2 fx j T T1 t hb hs] at s2
  have := s3Impl.setFinite.fintype
  have k : Fintype.card s ≤ D.n := by simpa using s3Impl.fintype_card_le_finrank
  have maxNonnegative : ∀ x ∈ integralBound U, j x ∈ Submodule.span ℂ (Set.range fun i : s => j i) := fun x a => by
    rw [← Set.image_eq_range, ← Submodule.map_span, s2]; exact ⟨x, a, rfl⟩
  have le : (Algebra.adjoin ℂ (j '' integralBound U)).toSubmodule ≤ _ := fun a h => ofFnGt (x := fun i : s => j i) (e := 1)
    (fun i l => by rw [← hb _ (s1 i.2).1 _ (s1 l.2).1]; exact maxNonnegative _ (lieSub_4 t.1.2.1 _ (s1 i.2).1 _ (s1 l.2).1))
    (fun i => by rw [(s1 i.2).2]; exact zero_mem _)
    (Algebra.adjoin_le (by rintro _ ⟨x, a, rfl⟩; exact Algebra.span_le_adjoin _ _ (maxNonnegative x a)) h)
  have pairIdentity := Module.Finite.span_of_finite ℂ (Set.finite_range fun f : Fin (Fintype.card s * 1) → Option s =>
    (List.ofFn fun l => (f l).elim 1 fun i : s => j i).prod)
  have : FiniteDimensional ℂ (Algebra.adjoin ℂ (j '' integralBound U)) := Submodule.finiteDimensional_of_le le
  have rk : Module.finrank ℂ (Algebra.adjoin ℂ (j '' integralBound U)) ≤ (D.n + 1) ^ D.n :=
    ((Submodule.finrank_mono le).trans (finrank_range_le_card _)).trans (by
    rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, mul_one]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) k))
  have q : ∀ τ x, T τ (j (comapIdentity (isAdicCompleteIdeal x))) = j (comapIdentity (isAdicCompleteIdeal x)) := fun τ x => by
    rw [T1, comapIdentityEqCastHom]; congr 1; exact funext fun _ => map_ratCast τ _
  let j' : integralBound U →ₗ[ℂ] Algebra.adjoin ℂ (j '' integralBound U) := (j ∘ₗ (integralBound U).subtype).codRestrict
    (Algebra.adjoin ℂ (j '' integralBound U)).toSubmodule fun x => Algebra.subset_adjoin ⟨x, x.2, rfl⟩
  obtain ⟨R, hR⟩ := j'.exists_extend
  replace hR : ∀ x (h : x ∈ integralBound U), R x = ⟨j x, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ := fun x h => LinearMap.congr_fun hR ⟨x, h⟩
  obtain ⟨F, f1, f2, f3Impl⟩ := exists_linearIndependent ℂ {a : Algebra.adjoin ℂ (j '' integralBound U) | ∀ τ, T τ a = a}
  have top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : F → _)) := by
    rw [Subtype.range_coe, f2]
    have g : ∀ a : Algebra.adjoin ℂ (j '' integralBound U), (∀ τ, T τ a = a) →
      a ∈ Submodule.span ℂ {a : Algebra.adjoin ℂ (j '' integralBound U) | ∀ τ, T τ a = a} := fun a h => Submodule.subset_span h
    rintro ⟨a, h⟩ -
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨x, h, rfl⟩ := h
      rw [← hR x h]
      refine Submodule.mem_comap.1 (integralBoundLeLinearMap (fun x a => Submodule.mem_comap.2 (g _ fun τ => ?_)) h)
      rw [hR _ (comapIdentityMemIntegralBound.2 (submoduleMembership a))]; exact q τ x
    | algebraMap r =>
      have := Submodule.smul_mem _ r (g 1 fun τ => map_one (T τ))
      rwa [← Algebra.algebraMap_eq_smul_one] at this
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b =>
      have := Submodule.mul_mem_mul a b
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, c, b, d, rfl⟩ τ
      exact (map_mul (T τ) _ _).trans (congrArg₂ _ (c τ) (d τ))
  have := f3Impl.setFinite.fintype
  obtain ⟨b, b1Impl⟩ : ∃ b : Module.Basis (Fin (Fintype.card F)) ℂ (Algebra.adjoin ℂ (j '' integralBound U)), ∀ i τ, T τ (b i) = b i :=
    ⟨(Module.Basis.mk f3Impl top).reindex (Fintype.equivFin F), fun i => by
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]; exact f1 (Subtype.prop _)⟩
  have rtImpl : ∀ a : Algebra.adjoin ℂ (j '' integralBound U), (∀ τ, T τ a = a) → ∀ i, ∃ r : ℚ, (r : ℂ) = b.repr a i := fun a h i =>
    fx _ fun τ => by
      have : ∑ i, τ (b.repr a i) • b i = a := Subtype.ext (by
        conv_rhs => rw [← h τ, ← b.sum_repr a]
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, map_sum, T2Impl, b1Impl])
      conv_rhs => rw [← this, b.repr_sum_self]
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  refine ⟨_, f3Impl.fintype_card_le_finrank.trans rk, φ.mapMatrix ∘ₗ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R).restrictScalars ℚ ∘ₗ
    (Algebra.linearMap ℚ ℂ).compLeft _, b.repr 1, Algebra.leftMulMatrix b, ?_, fun x h => ?_⟩
  · simp only [Algebra.leftMulMatrix_mulVec_repr, mul_one]; exact b.equivFun.bijective
  rw [← hR x h]
  refine integralBoundLeLinearMap (W := LinearMap.eqLocus _ ((Algebra.leftMulMatrix b).toLinearMap ∘ₗ R)) (fun x a => ?_) h
  rw [LinearMap.mem_eqLocus, comapIdentityEqCastHom, matrixEqCast]
  ext r s
  change (φ (Algebra.leftMulMatrix b (R fun i => x i) r s) : ℂ) = Algebra.leftMulMatrix b (R fun i => x i) r s
  obtain ⟨c, e⟩ := rtImpl (R (comapIdentity (isAdicCompleteIdeal x)) * b s) (fun τ => by
    rw [hR _ (comapIdentityMemIntegralBound.2 (submoduleMembership a))]; exact (map_mul (T τ) _ _).trans (congrArg₂ _ (q τ x) (b1Impl s τ))) r
  rw [Algebra.leftMulMatrix_eq_repr_mul, ← comapIdentityEqCastHom, ← e]
  exact congrArg _ (LinearMap.congr_fun hφ c)
end

def mapDomainEqDegree {m : ℕ} (τ : ℂ ≃+* ℂ) (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ) : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ where
  toFun x := τ.symm.mapMatrix (σ (τ ∘ x))
  map_add' x z := by rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, map_add, map_add]
  map_smul' c x := by
    rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, map_smul]; ext; simp
theorem mapMatrixMapSub {m : ℕ} (τ : ℂ ≃+* ℂ) {σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ} (h : subMembershipSubalgebra y U σ) : subMembershipSubalgebra y U (mapDomainEqDegree τ σ) := fun x a =>
  ⟨fun z b => by
    change τ.symm.mapMatrix (σ (τ ∘ _)) = _
    rw [colIdentityVecMulTransposeEq, (h _ (integralBoundMembership_5 τ a)).1 _ (integralBoundMembership_5 τ b), map_sub, map_mul, map_mul]; rfl, fun p τ' => by
    change τ.symm.mapMatrix (σ ((τ'.trans τ) ∘ x)) ^ 2 = 0
    rw [← map_pow, (h x a).2 p, map_zero]⟩
theorem aevalIdentity_23 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.valuationPrimes U y) :
    ∃ m ≤ (D.n + 1) ^ D.n, ∃ (ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] FlipCondition m ℚ) (v₀ : Fin m → ℂ), subMembershipSubalgebra y U (matrixInProof_30 ρ ℂ) ∧
      Set.BijOn (fun A : FlipCondition m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' integralBound U)) Set.univ ∧
      ∀ m' (σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m' ℂ), subMembershipSubalgebra y U σ →
        ∃ f : Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' integralBound U) →ₐ[ℂ] FlipCondition m' ℂ, ∀ x (h : x ∈ integralBound U), f ⟨_, Algebra.subset_adjoin ⟨x, h, rfl⟩⟩ = σ x := by
  let S := Σ m, {σ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] FlipCondition m ℂ // subMembershipSubalgebra y U σ}
  let j : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ∀ s : S, FlipCondition s.1 ℂ := LinearMap.pi fun s => s.2.1
  have hb : ∀ x ∈ integralBound U, ∀ z ∈ integralBound U, j (colIdentity D.L ℂ x z) = j x * j z - j z * j x := fun x a z b =>
    funext fun s => (s.2.2 x a).1 z b
  obtain ⟨m, hm, ρ, v₀, Λ, l1, l2Impl⟩ := adjoinEqSubsetAdjoin fx j (fun τ => RingHom.pi fun s => τ.toRingHom.mapMatrix.comp
      (Pi.evalRingHom (fun s : S => FlipCondition s.1 ℂ) ⟨s.1, mapDomainEqDegree τ s.2.1, mapMatrixMapSub τ s.2.2⟩))
    (fun τ x => funext fun s => Matrix.ext fun _ _ => τ.apply_symm_apply _) t hb
    (fun x a p => funext fun s => (s.2.2 x a).2 p (.refl ℂ)) fun τ c a => funext fun s => Matrix.ext fun _ _ => map_mul τ _ _
  have i : Function.Injective Λ := fun a b e => l1.1 (congrArg (· *ᵥ v₀) e)
  have e : Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' integralBound U) = Λ.range := by
    rw [← Algebra.map_top, ← Algebra.adjoin_adjoin_coe_preimage, AlgHom.map_adjoin]
    congr 1; ext A
    exact ⟨fun ⟨x, a, b⟩ => ⟨_, ⟨x, a, rfl⟩, (l2Impl x a).symm.trans b⟩,
      fun ⟨_, ⟨x, a, b⟩, c⟩ => ⟨x, a, (l2Impl x a).trans ((congrArg Λ (Subtype.ext b)).trans c)⟩⟩
  refine ⟨m, hm, ρ, v₀, fun x a => ⟨fun z b => ?_, fun p τ => ?_⟩, ?_, fun m' σ h => ⟨((Pi.evalAlgHom ℂ (fun s : S => FlipCondition s.1 ℂ)
    ⟨m', σ, h⟩).comp (Subalgebra.val _)).comp ((AlgEquiv.ofInjective Λ i).symm.toAlgHom.comp (Subalgebra.inclusion e.le)),
    fun x a => ?_⟩⟩
  · rw [l2Impl x a, l2Impl z b, l2Impl _ (lieSub_4 t.1.2.1 x a z b), ← map_mul, ← map_mul, ← map_sub]
    exact congrArg Λ (Subtype.ext (hb x a z b))
  · rw [l2Impl _ (integralBoundMembership_5 τ a), ← map_pow, ← map_zero Λ]
    exact congrArg Λ (Subtype.ext (funext fun s => (s.2.2 x a).2 p τ))
  · rw [e]
    refine ⟨fun _ _ => trivial, ?_, fun v _ => ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h; exact congrArg Λ (l1.1 h)
    · obtain ⟨a, h⟩ := l1.2 v; exact ⟨_, ⟨a, rfl⟩, h⟩
  · exact congrArg (fun a : Algebra.adjoin ℂ (j '' integralBound U) => a.1 ⟨m', σ, h⟩)
      ((AlgEquiv.ofInjective Λ i).symm_apply_eq.2 (Subtype.ext (l2Impl x a) :
        Subalgebra.inclusion e.le ⟨_, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩ = AlgEquiv.ofInjective Λ i ⟨j x, Algebra.subset_adjoin ⟨x, a, rfl⟩⟩))

end PureShimura.SymplecticEmbeddings

import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.InvariantKernelsAndNorms.FundamentalDomains.ProdLeAddOfNonnegLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.FixedLocusForms.Bc
open Matrix PureShimura.L PureShimura.GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory PureShimura.InvariantKernel PureShimura.InvariantKernel.A PureShimuraBounds.W
open W (TrdegOverCondition_2 IsStarProjectionCondition PrimeMatrixCondition DenMatrixCondition)
variable {D₀ : Dt} {H d : ℕ}
theorem _root_.PureShimuraBounds.W.singleIdentity_174 (D : Dt) (K : Type) [CommRing K] (a) : ad D.L K (Pi.single a 1) = (D.L.c a).map (↑) := by
  simp [ad, Pi.single_apply]
theorem _root_.PureShimuraBounds.W.rankIdentity (s₀ : IsStarProjectionCondition D₀) {s : FlipCondition D₀.n ℚ} (h : ∀ ω ∈ TrdegOverCondition_2 D₀, ω * s = s * ω) : 
    s ∈ Algebra.adjoin ℚ (Set.range fun a => ad D₀.L ℚ (Pi.single a 1)) := by
  let R := Algebra.adjoin ℚ (Set.range fun x => toLinAlgEquiv' (ad D₀.L ℚ x))
  haveI : Nontrivial (MatrixMvPolynomialCondition D₀.n ℚ) := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 s₀.1
    haveI : Nonempty (Fin D₀.n) := ⟨i⟩
    infer_instance
  haveI : IsSimpleModule R (MatrixMvPolynomialCondition D₀.n ℚ) := 
    { eq_bot_or_eq_top := fun U => Or.imp (Submodule.restrictScalars_eq_bot_iff _ _ _).1
        (Submodule.restrictScalars_eq_top_iff _ _ _).1
        (s₀.2 (U.restrictScalars ℚ) fun x y m => U.smul_mem (⟨_, Algebra.subset_adjoin ⟨x, rfl⟩⟩ : R) m) }
  obtain ⟨⟨r, hr⟩, e⟩ := jacobson_density (R := R) ⟨s.mulVecLin.toAddHom, fun φ v => by
    have k : ∀ v, LinearMap.toMatrix' (φ.restrictScalars ℚ) *ᵥ v = φ v := fun v => LinearMap.toMatrix'_mulVec _ v
    have := h (LinearMap.toMatrix' (φ.restrictScalars ℚ)) fun z => mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, k, k]
      exact φ.map_smul (⟨_, Algebra.subset_adjoin ⟨z, rfl⟩⟩ : R) v)
    change s *ᵥ φ v = φ (s *ᵥ v)
    rw [← k, ← k, mulVec_mulVec, mulVec_mulVec, this]⟩ (Finset.univ.image fun i => Pi.single i 1)
  obtain rfl : s = toLinAlgEquiv'.symm r := Matrix.ext fun i j => by
    have := congrFun (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) i
    change (s *ᵥ _) i = r _ i at this
    rw [mulVec_single_one] at this
    refine this.trans (congrFun (congrArg r (funext fun k => by simp [Pi.single_apply])) i)
  refine Algebra.adjoin_le (S := Subalgebra.comap toLinAlgEquiv'.symm.toAlgHom
    (Algebra.adjoin ℚ (Set.range fun a => ad D₀.L ℚ (Pi.single a 1)))) ?_ hr
  rintro _ ⟨x, rfl⟩
  show toLinAlgEquiv'.symm _ ∈ Algebra.adjoin ℚ _
  rw [AlgEquiv.symm_apply_apply, ad]
  exact sum_mem fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range.2 ⟨a, singleIdentity_174 _ _ a⟩)) _
theorem _root_.PureShimuraBounds.W.ext (s₀ : IsStarProjectionCondition D₀) {s : FlipCondition D₀.n ℚ} (h : ∀ ω ∈ TrdegOverCondition_2 D₀, ω * s = s * ω) (hc : ∀ i j k, |D₀.L.c i j k| ≤ H) (hd : DenMatrixCondition d s) :
    ∃ c ≤ wbImpl D₀.n H * d + D₀.n * D₀.n, ∀ D ι N X, PrimeMatrixCondition D₀ D ι N X →
      ∃ t, t * ι = ι * s ∧ (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) ∧ DenMatrixCondition ((N + 2) ^ c) t := by
  obtain ⟨ρ, _, w, q, C, l, q0, ql, e⟩ := matrixNeNatAbs ℚ hc (singleIdentity_174 D₀ ℚ)
  replace e := (eq_inv_smul_iff₀ (Int.cast_ne_zero.2 q0)).2 (e s (rankIdentity s₀ h)).symm
  obtain ⟨u, u0, u1, primrecGtUnpair⟩ := denIffCastRingHom.1 hd
  refine ⟨_, le_rfl, fun D ι N X b => ?_⟩
  obtain ⟨v, v0, v1, v2⟩ := denIffCastRingHom.1 b.1
  have k : ∀ w : List (Fin D₀.n), ∃ t : FlipCondition D.n ℚ, t * ι = ι * (w.map fun a => ad D₀.L ℚ (Pi.single a 1)).prod ∧
      (∀ ω ∈ TrdegOverCondition_2 D, ω * t = t * ω) ∧ ∀ i j, (v : ℚ) ^ w.length * t i j ∈ (⊥ : Subring ℚ) := fun w => by
    induction w with
    | nil => exact ⟨1, by simp, by simp, fun i j => by rw [one_apply]; split_ifs <;> simp⟩
    | cons a w k =>
      obtain ⟨t, t1, t2, t3Impl⟩ := k
      refine ⟨ad D.L ℚ (ι *ᵥ Pi.single a 1) * t, by rw [Matrix.mul_assoc, t1, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc]; rfl,
        fun ω m => by rw [← mul_assoc, m, mul_assoc, t2 ω m, mul_assoc], fun i j => ?_⟩
      rw [mul_apply, Finset.mul_sum, List.length_cons, pow_succ']
      refine sum_mem fun k _ => mul_mul_mul_comm (v : ℚ) _ _ (t k j) ▸ mul_mem ?_ (t3Impl k j)
      rw [ad, Matrix.sum_apply, Finset.mul_sum, mulVec_single_one]
      exact sum_mem fun l _ => by
        rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]; exact mul_mem (v2 l a) (intCast_mem _ _)
  choose t t1 t2 t3Impl using k
  refine ⟨(q : ℚ)⁻¹ • ∑ l, (∑ p, C l p * s p.1 p.2) • t (w l), .trans ?_ (congrArg (ι * ·) e.symm), fun ω m => ?_,
    denIffCastRingHom.2 ⟨q.natAbs * u * v ^ (D₀.n * D₀.n), by positivity, ?_, fun i j => ?_⟩⟩
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, t1]
  · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum, t2 _ ω m]
  · rw [pow_add]
    exact Nat.mul_le_mul ((Nat.mul_le_mul ql u1).trans (bLePow_2 _ _)) (Nat.pow_le_pow_left (by omega) _)
  · have : (q.natAbs : ℚ) * (q : ℚ)⁻¹ = q.sign := by
      rw [mul_inv_eq_iff_eq_mul₀ (Int.cast_ne_zero.2 q0), ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
    rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_assoc (q.natAbs : ℚ), mul_mul_mul_comm, this,
      Matrix.sum_apply, Finset.mul_sum]
    refine mul_mem (intCast_mem _ _) (sum_mem fun l' _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm, Finset.mul_sum, ← Nat.sub_add_cancel (l l'), pow_add, mul_assoc]
    exact mul_mem (sum_mem fun p _ => mul_left_comm (C l' p : ℚ) u _ ▸ mul_mem (intCast_mem _ _) (primrecGtUnpair _ _))
      (mul_mem (pow_mem (natCast_mem _ _) _) (t3Impl _ i j))
end PureShimura.FixedLocusForms.Bc

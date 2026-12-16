import P.PadicFrobeniusMethod.FrobeniusEigenvalues.IsNilpotentCommute
import P.PureShimuraVarieties.LieLattices.Std
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups.Jm
open Matrix PureShimura.L
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
section
variable (u : (isKillingDistinct L K).det ≠ 0)
include u
theorem rep (φ : MatrixMvPolynomialCondition n K →ₗ[K] K) : ∃ y, ∀ x, x ⬝ᵥ isKillingDistinct L K *ᵥ y = φ x := ⟨(isKillingDistinct L K)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
  rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
  exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
theorem mulEqZero {y : MatrixMvPolynomialCondition n K} (h : ∀ x, x ⬝ᵥ isKillingDistinct L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem subringExtEqCastHom {y : MatrixMvPolynomialCondition n K} (h : ad L K y = 0) : y = 0 := mulEqZero u fun x => by rw [traceIdentity, h, mul_zero, trace_zero]
theorem valuationBound_6 {δ : FlipCondition n K} (d : ∀ x, ad L K (δ *ᵥ x) = δ * ad L K x - ad L K x * δ) : ∃ y, δ = ad L K y := by
  obtain ⟨y, e⟩ := rep u (traceLinearMap _ K K ∘ₗ LinearMap.mulRight K δ ∘ₗ matrixInProof_14 L K)
  refine ⟨y, ((isUnit_iff_isUnit_det _).2 u.isUnit).mul_left_cancel (mvPolynomialIdentity_4 fun a b => ?_)⟩
  have : _ = (ad L K (ad L K b *ᵥ a) * δ).trace := e (ad L K b *ᵥ a)
  rw [traceIdentity, mulIdentity_3] at this
  rw [← mulVec_mulVec, ← mulVec_mulVec, traceIdentity, traceIdentity, d, mulIdentity_3]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L K a) _ (ad L K b)] at this ⊢
  exact this.symm
theorem mulEqE_2 {e : MatrixMvPolynomialCondition n K} (h : IsNilpotent (ad L K e)) : ∃ z, (ad L K e * ad L K e) *ᵥ z = e := by
  by_contra f
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L K e * ad L K e).mulVecLin) f inferInstance
  obtain ⟨y, hy⟩ := rep u φ
  have z : ad L K e *ᵥ ad L K e *ᵥ y = 0 := mulEqZero u fun x => by
    have : φ ((ad L K e * ad L K e) *ᵥ x) = 0 := (Submodule.eq_bot_iff _).1 q _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rwa [← hy, ← mulVec_mulVec, vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq, neg_neg] at this
  refine p ?_
  rw [← hy, traceIdentity, trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent (isNilpotentInProof_9 K (Y := ad L K (ad L K e *ᵥ y)) h (by rw [mulIdentity_3, add_sub_cancel])
    (sub_eq_zero.1 (by rw [← mulIdentity_3, z, valueEqZero])))).eq_zero
end
theorem lowerTriple (u : (isKillingDistinct L K).det ≠ 0) {e : MatrixMvPolynomialCondition n K} (h : IsNilpotent (ad L K e)) {s : FlipCondition n K} (hs : MvPolynomialIsHomogeneousCondition L s)
    (ssImpl : Module.End.IsSemisimple (toLin' s)) (starIdentity_2 : s *ᵥ e = e) : ∃ h f, s *ᵥ f = f ∧ ad L K e *ᵥ f = h ∧ ad L K h *ᵥ e = (2 : K) • e ∧
      ad L K h *ᵥ f = -((2 : K) • f) := by
  have c : ∀ v, s *ᵥ ad L K e *ᵥ v = ad L K e *ᵥ s *ᵥ v := fun v => by rw [hs.colIdentity, starIdentity_2]
  obtain ⟨z, z1Impl, z2Impl⟩ : ∃ z, ad L K e *ᵥ ad L K e *ᵥ z = -((2 : K) • e) ∧ s *ᵥ z = z := by
    obtain ⟨z, hz⟩ := mulEqE_2 u h
    have m : ∀ v, toLin' (ad L K e * ad L K e) v = ad L K e *ᵥ ad L K e *ᵥ v := fun v => by rw [toLin'_apply, mulVec_mulVec]
    obtain ⟨q, q1Impl, q2Impl, q3Impl⟩ := vIdentity_18 ssImpl (toLin' (ad L K e * ad L K e)) fun v f => by
      rw [m] at f ⊢; rw [toLin'_apply, ← c, ← c, f, mulVec_zero]
    obtain ⟨w, a, b⟩ := q3Impl (-((2 : K) • z))
    rw [m, map_neg, map_smul, toLin'_apply, hz] at b
    exact ⟨w, b, sub_eq_zero.1 (q2Impl _ (sub_mem (q1Impl w a) a) (by
      rw [map_sub, m, m, ← c, ← c, b, mulVec_neg, mulVec_smul, starIdentity_2, sub_self]))⟩
  obtain ⟨t, ht⟩ : ∃ t, ad L K e *ᵥ z = t := ⟨_, rfl⟩
  have st : s *ᵥ t = t := by rw [← ht, c, z2Impl]
  have r1 : ad L K e * ad L K z = ad L K z * ad L K e + ad L K t := by rw [← ht, mulIdentity_3, add_sub_cancel]
  rw [ht] at z1Impl
  have r2 : ad L K e * ad L K t = ad L K t * ad L K e - (2 : K) • ad L K e := by
    rw [← matrixMapSmulEq, sub_eq_add_neg, ← matrixMapNegEq, ← z1Impl, mulIdentity_3, add_sub_cancel]
  have addBound : ∀ v, ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = ad L K t *ᵥ ad L K e *ᵥ v := fun v => by
    rw [mulVec_add, mulVec_mulVec, r2, sub_mulVec, smul_mulVec, mulVec_smul, sub_add_cancel, mulVec_mulVec]
  have inj : ∀ v, ad L K e *ᵥ v = 0 → ad L K t *ᵥ v + (2 : K) • v = 0 → v = 0 := fun v a b => by
    have : ∀ i : ℕ, ∃ w, ad L K e ^ i *ᵥ w = v := fun i => by
      induction i with
      | zero => exact ⟨v, by simp⟩
      | succ i ih =>
        obtain ⟨w, hw⟩ := ih
        have := congrArg (· *ᵥ w) (powIdentity_106 r1 r2 i)
        have a' : ad L K e ^ (i + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
        simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, eq_neg_of_add_eq_zero_left b] at this
        have p : (i + 1 : K) ≠ 0 := by exact_mod_cast i.succ_ne_zero
        have p' : (i + 2 : K) ≠ 0 := by exact_mod_cast (i + 1).succ_ne_zero
        refine ⟨(-((i + 1) * (i + 2) : K)⁻¹) • ad L K z *ᵥ w, ?_⟩
        rw [mulVec_smul, this]
        match_scalars; field_simp; ring
    obtain ⟨k, hk⟩ := h
    obtain ⟨w, hw⟩ := this k
    rw [← hw, hk, zero_mulVec]
  obtain ⟨⟨y, y1Impl⟩, y2⟩ := (LinearMap.injective_iff_surjective (f := ((ad L K t).mulVecLin + (2 : K) • LinearMap.id).restrict
    (p := LinearMap.ker (ad L K e).mulVecLin) (q := LinearMap.ker (ad L K e).mulVecLin) fun v a =>
      show ad L K e *ᵥ (ad L K t *ᵥ v + (2 : K) • v) = 0 by rw [addBound, show ad L K e *ᵥ v = 0 from a, mulVec_zero])).1
    ((injective_iff_map_eq_zero _).2 fun v a => Subtype.ext (inj v.1 v.2 (congrArg Subtype.val a)))
    ⟨ad L K t *ᵥ z + (2 : K) • z, show ad L K e *ᵥ _ = 0 by rw [addBound, ht, valueEqZero_5]⟩
  have y1Impl : ad L K e *ᵥ y = 0 := y1Impl
  have y2 : ad L K t *ᵥ y + (2 : K) • y = ad L K t *ᵥ z + (2 : K) • z := congrArg Subtype.val y2
  have f1 : ad L K e *ᵥ (z - y) = t := by rw [mulVec_sub, y1Impl, ht, sub_zero]
  have f2 : ad L K t *ᵥ (z - y) = -((2 : K) • (z - y)) := by rw [mulVec_sub]; linear_combination (norm := module) -y2
  refine ⟨t, z - y, sub_eq_zero.1 (inj _ ?_ ?_), f1, by rw [mulVecDotProductEq, z1Impl, neg_neg], f2⟩
  · rw [mulVec_sub, ← c, f1, st, sub_self]
  · have := hs.colIdentity t (z - y)
    rw [st, f2, mulVec_neg, mulVec_smul] at this
    rw [mulVec_sub, ← this, f2]; module
abbrev submoduleInProof_29 (n : ℕ) (K : Type) [Field K] := MatrixMvPolynomialCondition n K →ₗ[K] FlipCondition n K
def matrixInProof_89 : FlipCondition n K →ₗ[K] Module.End K (submoduleInProof_29 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulLeft K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) (fun _ _ _ => LinearMap.ext fun _ => smul_mul_assoc _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def matrixInProof_60 : FlipCondition n K →ₗ[K] Module.End K (submoduleInProof_29 n K) := LinearMap.mk₂ K (fun A β => LinearMap.mulRight K A ∘ₗ β)
  (fun _ _ _ => LinearMap.ext fun _ => mul_add _ _ _) (fun _ _ _ => LinearMap.ext fun _ => mul_smul_comm _ _ _)
  (fun _ _ _ => LinearMap.ext fun _ => add_mul _ _ _) fun _ _ _ => LinearMap.comp_smul _ _ _
def endInProof_4 : FlipCondition n K →ₗ[K] Module.End K (submoduleInProof_29 n K) := LinearMap.mk₂ K (fun A β => β ∘ₗ toLin' A)
  (fun _ _ _ => by rw [map_add, LinearMap.comp_add]) (fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])
  (fun _ _ _ => rfl) fun _ _ _ => rfl
theorem matrixEqMul_15 (A : FlipCondition n K) (β x) : matrixInProof_89 A β x = A * β x := rfl
theorem matrixEqMul_11 (A : FlipCondition n K) (β x) : matrixInProof_60 A β x = β x * A := rfl
theorem toLin'ApplyEndEq (A : FlipCondition n K) (β x) : endInProof_4 A β x = β (A *ᵥ x) := congrArg β (toLin'_apply A x)
theorem aEqB_11 {a b : Module.End K (submoduleInProof_29 n K)} (h : ∀ β x, a β x = b β x) : a = b := LinearMap.ext fun β => LinearMap.ext (h β)
theorem germInProof : fromBlocksInProof (matrixInProof_89 (n := n) (K := K)) := ⟨aEqB_11 fun _ _ => by rw [matrixEqMul_15, one_mul]; rfl, fun _ => aEqB_11 fun _ _ => by
  simp only [Module.End.mul_apply, matrixEqMul_15, mul_assoc]⟩
theorem mulOneEnd : fromBlocksInProof (matrixInProof_60 (n := n) (K := K)) := ⟨aEqB_11 fun _ _ => by rw [matrixEqMul_11, mul_one]; rfl, fun c => aEqB_11 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, matrixEqMul_11, mul_assoc]⟩
theorem fromBlocksInProof_2 : fromBlocksInProof (endInProof_4 (n := n) (K := K)) := ⟨aEqB_11 fun _ _ => by rw [toLin'ApplyEndEq, one_mulVec]; rfl, fun c => aEqB_11 fun _ _ => by
  rw [c.eq]; simp only [Module.End.mul_apply, toLin'ApplyEndEq, mulVec_mulVec]⟩
theorem commuteMatrix_4 (a b : FlipCondition n K) : Commute (matrixInProof_89 a) (endInProof_4 b) :=
  show matrixInProof_89 a * endInProof_4 b = endInProof_4 b * matrixInProof_89 a from aEqB_11 fun _ _ => by simp only [Module.End.mul_apply, matrixEqMul_15, toLin'ApplyEndEq]
theorem commuteMatrix_2 (a b : FlipCondition n K) : Commute (matrixInProof_89 a) (matrixInProof_60 b) :=
  show matrixInProof_89 a * matrixInProof_60 b = matrixInProof_60 b * matrixInProof_89 a from aEqB_11 fun _ _ => by simp only [Module.End.mul_apply, matrixEqMul_15, matrixEqMul_11, mul_assoc]
theorem commuteMatrix (a b : FlipCondition n K) : Commute (endInProof_4 a) (matrixInProof_60 b) :=
  show endInProof_4 a * matrixInProof_60 b = matrixInProof_60 b * endInProof_4 a from aEqB_11 fun _ _ => by simp only [Module.End.mul_apply, matrixEqMul_11, toLin'ApplyEndEq]
theorem lieEqIsNilpotent {g : FlipCondition n K} (hg : Lie.IsUnitCondition L g) : ∃ s N : FlipCondition n K, Lie.IsUnitCondition L s ∧ Module.End.IsSemisimple (toLin' s) ∧
    s ∈ Algebra.adjoin K {g} ∧ IsNilpotent N ∧ g = s * IsNilpotent.exp N ∧ Commute s N ∧
      ∀ x, ad L K (N *ᵥ x) = N * ad L K x - ad L K x * N := by
  obtain ⟨m, m1, s, s1, prodEqMul, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' g)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m1 s1
  have k : ∀ a ∈ (Polynomial.aeval (R := K) (toLinAlgEquiv' g)).range, ∃ b ∈ Algebra.adjoin K {g}, toLinAlgEquiv' b = a := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, Polynomial.aeval_mem_adjoin_singleton K g, (Polynomial.aeval_algHom_apply _ g p).symm⟩
  obtain ⟨m, maxLeMaxRightMap, rfl⟩ := k m m1
  obtain ⟨s, s3Impl, rfl⟩ := k s s1
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq] at e
  obtain ⟨j, hj⟩ := prodEqMul
  rw [← map_pow, EmbeddingLike.map_eq_zero_iff] at hj
  have c0 := Algebra.commute_of_mem_adjoin_self maxLeMaxRightMap
  have c1 := Algebra.commute_of_mem_adjoin_singleton_of_commute s3Impl c0.symm
  have us : IsUnit s := by
    convert IsNilpotent.isUnit_add_left_of_commute (IsNilpotent.neg ⟨j, hj⟩) hg.1 c0.symm.neg_left using 1
    rw [e]; abel
  obtain ⟨s, rfl⟩ := us
  obtain ⟨N, n1, n2Impl, toNNRealSubmodule⟩ := isNilpotentExp j (s⁻¹.1 * m) (by rw [c1.units_inv_right.symm.mul_pow, pow_succ m, hj, zero_mul, mul_zero])
  have e1 : g = s * IsNilpotent.exp N := by rw [n2Impl, mul_add, mul_one, Units.mul_inv_cancel_left, e, add_comm]
  have c2 := toNNRealSubmodule s ((Commute.refl s.1).units_inv_right.mul_right c1.symm)
  obtain ⟨p, q⟩ := evalEqUniv_2 (germInProof (n := n) (K := K)) fromBlocksInProof_2 mulOneEnd
    commuteMatrix_4
    commuteMatrix_2
    commuteMatrix s.inv_mul s.mul_inv c2 n1 s2.minpoly_squarefree
    (toLinAlgEquiv'.injective (by rw [← Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])) (β := matrixInProof_14 L K)
    (LinearMap.ext fun x => by rw [← e1, Module.End.mul_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11]; exact hg.2 x)
  refine ⟨s, N, ⟨s.isUnit, fun x => ?_⟩, s2, s3Impl, n1, e1, c2, fun x => eq_sub_of_add_eq ?_⟩
  · have := LinearMap.congr_fun p x
    rwa [Module.End.mul_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11] at this
  · have := (LinearMap.congr_fun q x).symm
    rwa [LinearMap.add_apply, LinearMap.add_apply, matrixEqMul_15, toLin'ApplyEndEq, matrixEqMul_11] at this

theorem detCastDet_2 : MorGtSubringCondition := fun n L K _ _ u g hg => by
  have e : ∀ (S : Type) [CommRing S], (isKillingDistinct L S).det = ((isKillingDistinct L ℤ).det : ℤ) := fun S _ => (Int.cast_det (isKillingDistinct L ℤ)).symm
  have u : (isKillingDistinct L K).det ≠ 0 := by rw [e] at u ⊢; exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 u)
  obtain ⟨s, N, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := lieEqIsNilpotent hg
  obtain ⟨y, rfl⟩ := valuationBound_6 u a7
  have subIsSymm : s *ᵥ y = y := sub_eq_zero.1 (subringExtEqCastHom u (by rw [subIdentity, sub_eq_zero]; exact a1.1.mul_right_cancel ((a1.2 y).symm.trans ackBound_3)))
  obtain ⟨h, f, r⟩ := lowerTriple u a4Impl a1.2 a2 subIsSymm
  exact ⟨s, y, h, f, a1, a2, a3, a4Impl, ackBound_2, subIsSymm, r⟩

end PureShimura.ChevalleyGroups.Jm

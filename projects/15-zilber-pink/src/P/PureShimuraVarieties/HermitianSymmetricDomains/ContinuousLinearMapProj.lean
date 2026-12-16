import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight
import P.PureShimuraVarieties.HermitianSymmetricDomains.LinearIndependentIff
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType2
import P.PureShimuraVarieties.HermitianSymmetricDomains.ContinuousContinuous

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition
open PureShimura.TorCondition (castInProof)
variable {D : Dt}

theorem addBound_3 : F.LieSubmoduleCondition := connectedComponentInSubsetReplace lieInProof_3 lieInProof_6 continuousContinuous comapIdentityConnectedComponentIn
theorem subIffLeY {V : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {t t' : MatrixMvPolynomialCondition D.n ℤ} (pr : ∀ x ∈ D.X, ‖x‖ ≤ -lamNeZero_2 D (isAdicCompleteIdeal (zeroLocusGt t')) x) (h : D.SubSubmoduleCondition V y)
    (m : zeroLocusGt t ∈ V) (o : ∀ x ∈ V, (zeroLocusGt t' - zeroLocusGt t) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) : ∃ x ∈ D.submoduleSubmodule V y, IntermediateFieldMatrixSubmoduleData D V t x := by
  obtain ⟨⟨N, d⟩, e, -⟩ := addBound_3 D V y h
  obtain ⟨v, pj⟩ := (e N).1 d
  obtain ⟨x, hx, -, p⟩ := hMulEqZero_9.linearIndependentIff D t' V y N v pr h pj
  have k : (N : ℚ) • zeroLocusGt t = zeroLocusGt (v *ᵥ t') := sub_eq_zero.1 (TorCondition.wEqZero h (sub_mem (V.smul_mem _ m) (pj.2 t').1) fun a ha => by
    have a1 := (pj.2 t').2 a ha
    have a2 := o a ha
    rw [sub_dotProduct, sub_eq_zero] at a2
    rwa [sub_dotProduct, smul_dotProduct, a2, ← smul_dotProduct, ← sub_dotProduct] at a1)
  exact ⟨x, hx, m, fun a ha z => p a ha (by rw [← k, mulVec_smul, z, smul_zero])⟩

open Polynomial in
theorem continuousLinearMapProj (t₀ : MatrixMvPolynomialCondition D.n ℤ) : ∃ c : ℕ, ∀ V y (B : ℕ), D.SubSubmoduleCondition V y → SubmoduleSpanCondition V B → ∃ (l : ℤ) (w : MatrixMvPolynomialCondition D.n ℤ), 0 < l ∧ zeroLocusGt w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • zeroLocusGt t₀ - zeroLocusGt w) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  obtain ⟨a, ha⟩ := cardEqLinearMap (D.n + 1)
  obtain ⟨b, hb⟩ := aevalEqRange D.n
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => max (isKillingDistinct D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs
  have K1 : ∀ i j, |isKillingDistinct D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H⟩ := isPullbackSpec (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : CoeffConstantZeroCondition (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (inlIdentity_2 (isKillingDistinct D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (zeroLocusGt t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (isKillingDistinct D.L ℚ *ᵥ x) (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : MatrixMvPolynomialCondition (D.n + 1) ℚ) (r : ℤ) (s : MatrixMvPolynomialCondition D.n ℤ), p ⬝ᵥ zeroLocusGt (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ zeroLocusGt s :=
    fun p r s => Fin.sum_univ_succ _
  have valuationSubringInProof_2 : ∀ {n} (u : MatrixMvPolynomialCondition n ℤ), zeroLocusGt (-u) = -zeroLocusGt u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : MatrixMvPolynomialCondition (D.n + 1) ℚ) (s : MatrixMvPolynomialCondition D.n ℤ), p ⬝ᵥ zeroLocusGt (Fin.cons (t₀ ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ s) (-(isKillingDistinct D.L ℤ *ᵥ s))) =
      (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ zeroLocusGt s := fun p s => by
    have mulLeCast : isKillingDistinct D.L ℚ *ᵥ zeroLocusGt s = zeroLocusGt (isKillingDistinct D.L ℤ *ᵥ s) := (castInProof _ _).symm
    have detBound : ∀ u : MatrixMvPolynomialCondition D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = zeroLocusGt t₀ ⬝ᵥ zeroLocusGt u := fun u => by simp [dotProduct, zeroLocusGt]
    rw [e0, mulLeCast, detBound, valuationSubringInProof_2, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have equivPerm := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ isKillingDistinct D.L ℤ *ᵥ s) (-(isKillingDistinct D.L ℤ *ᵥ s))) '' {a | zeroLocusGt a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(isKillingDistinct D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => valuationLePow (K1 i) q.2
      exact Fin.cases ((valuationLePow K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      adjoinEqTop (W := (inlIdentity_2 (p 0 • zeroLocusGt t₀ - p ∘ Fin.succ)).comap (isKillingDistinct D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, inlInr_2, d⟩, -⟩ := addBound_3 D V y h
  obtain ⟨u, u1, primrecGtUnpair⟩ := d t₀
  obtain ⟨p, p1, p2, p3Impl⟩ : ∃ p : MatrixMvPolynomialCondition (D.n + 1) ℤ, zeroLocusGt p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 inlInr_2.ne' : (N : ℚ) ≠ 0) (adjoinEqTop (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) equivPerm
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (zeroLocusGt u))).2 ⟨u1, primrecGtUnpair⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [valuationSubringInProof_2]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 p3Impl)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) p3Impl))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩

end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition

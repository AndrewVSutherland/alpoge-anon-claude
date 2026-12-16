import Mathlib
import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN
set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open Matrix
open _root_.PureShimura.Lie (colIdentity)

section
variable {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]

theorem addIdentity_576 (x x' : MatrixMvPolynomialCondition n R) : ad L R (x + x') = ad L R x + ad L R x' := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem smulApplySmulEqMulEq_6 (a : R) (x : MatrixMvPolynomialCondition n R) : ad L R (a • x) = a • ad L R x := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem sumIdentity_291 (x : MatrixMvPolynomialCondition n R) (k j : Fin n) : ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem castInProof_72 (i j : Fin n) : (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
    (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
    ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

theorem castInProof_64 (x x' : MatrixMvPolynomialCondition n R) : ad L R x * ad L R x' =
    ∑ i, ∑ j, (x i * x' j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
  unfold ad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

theorem mulIdentity_668 (x x' : MatrixMvPolynomialCondition n R) : ad L R (ad L R x *ᵥ x') = ad L R x * ad L R x' - ad L R x' * ad L R x := by
  have e2 : ad L R x' * ad L R x = ∑ i, ∑ j, (x i * x' j) • ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    rw [castInProof_64, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x' j)]
  have hvImpl : ∀ k, (ad L R x *ᵥ x') k = ∑ i, ∑ j, x i * x' j * (L.c i k j : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, sumIdentity_291, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [castInProof_64, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, castInProof_72, Finset.smul_sum, smul_smul]
  have hd : ∀ v : MatrixMvPolynomialCondition n R, ad L R v = ∑ k, v k • (L.c k).map (Int.cast : ℤ → R) := fun v => rfl
  rw [hd (ad L R x *ᵥ x')]
  simp only [hvImpl, Finset.sum_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem traceIdentity_47 (x x' : MatrixMvPolynomialCondition n R) : x ⬝ᵥ isKillingDistinct L R *ᵥ x' = (ad L R x * ad L R x').trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    simp [Matrix.trace, Matrix.mul_apply]
  rw [castInProof_64]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  simp only [isKillingDistinct, Matrix.of_apply]
  ring

theorem traceIdentityMatrixEq_2 (x x' : MatrixMvPolynomialCondition n R) : x ⬝ᵥ isKillingDistinct L R *ᵥ x' = x' ⬝ᵥ isKillingDistinct L R *ᵥ x := by
  rw [traceIdentity_47, traceIdentity_47, Matrix.trace_mul_comm]

theorem traceIdentityMulIdentityEq (x b c : MatrixMvPolynomialCondition n R) : x ⬝ᵥ isKillingDistinct L R *ᵥ (ad L R b *ᵥ c) = (ad L R x *ᵥ b) ⬝ᵥ isKillingDistinct L R *ᵥ c := by
  rw [traceIdentity_47, traceIdentity_47, mulIdentity_668, mulIdentity_668]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (ad L R x) (ad L R c) (ad L R b)]
end

theorem addIdentity_651 {n : ℕ} (L' : LieLattice n) (v x x' : MatrixMvPolynomialCondition n ℚ) : v ⬝ᵥ isKillingDistinct L' ℚ *ᵥ (x + x') = v ⬝ᵥ isKillingDistinct L' ℚ *ᵥ x + v ⬝ᵥ isKillingDistinct L' ℚ *ᵥ x' := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem addIdentity_778 {n : ℕ} (p q r : ℤ) (b1Impl b2Impl b3Impl : MatrixMvPolynomialCondition n ℤ) :
    zeroLocusGt (p • b1Impl + q • b2Impl + r • b3Impl) = (p : ℚ) • zeroLocusGt b1Impl + (q : ℚ) • zeroLocusGt b2Impl + (r : ℚ) • zeroLocusGt b3Impl := by
  ext i
  simp [zeroLocusGt]

theorem nInProof_3 (D : Dt) (Z E U : CoeffConstantZeroCondition D.n) (N N' N'' : ℕ)
    (oneMemPow : ∀ a ∈ Z, ∀ b ∈ E, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0) (powBoundInProof : ∀ a ∈ Z, ∀ b ∈ U, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0)
    (oneBound : ∀ a ∈ E, ∀ b ∈ U, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0)
    (hZImpl : D.MatrixSubmoduleCondition Z N) (hE : D.MatrixSubmoduleCondition E N') (hU : D.MatrixSubmoduleCondition U N'') : D.MatrixSubmoduleCondition (Z ⊔ E ⊔ U) (N * N' * N'') := by
  obtain ⟨p1, f1⟩ := hZImpl
  obtain ⟨p2, f2⟩ := hE
  obtain ⟨p3Impl, f3Impl⟩ := hU
  have s1 : ∀ a ∈ E, ∀ b ∈ Z, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [traceIdentityMatrixEq_2]; exact oneMemPow b hb a ha
  have s2 : ∀ a ∈ U, ∀ b ∈ Z, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [traceIdentityMatrixEq_2]; exact powBoundInProof b hb a ha
  have s3Impl : ∀ a ∈ U, ∀ b ∈ E, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [traceIdentityMatrixEq_2]; exact oneBound b hb a ha
  refine ⟨Nat.mul_pos (Nat.mul_pos p1 p2) p3Impl, fun a => ?_⟩
  obtain ⟨b1Impl, m1, k1Impl⟩ := f1 a
  obtain ⟨b2Impl, prodEqMul, k2Impl⟩ := f2 a
  obtain ⟨b3Impl, maxLeMaxRightMap, k3⟩ := f3Impl a
  refine ⟨((N' * N'' : ℕ) : ℤ) • b1Impl + ((N * N'' : ℕ) : ℤ) • b2Impl + ((N * N' : ℕ) : ℤ) • b3Impl, ?_, ?_⟩
  · rw [addIdentity_778]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left m1)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right prodEqMul))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right maxLeMaxRightMap))
  · intro x hx
    obtain ⟨y, hy, mulEqOneCommIsNilpotent, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨xz, hxz, rangeMeasure, hxe, rfl⟩ := Submodule.mem_sup.mp hy
    rw [addIdentity_778, addIdentity_651, addIdentity_651]
    have hz : (((N * N' * N'' : ℕ) : ℚ) • zeroLocusGt a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • zeroLocusGt b1Impl + (((N * N'' : ℕ) : ℤ) : ℚ) • zeroLocusGt b2Impl +
        (((N * N' : ℕ) : ℤ) : ℚ) • zeroLocusGt b3Impl)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ xz = 0 := by
      have h1 := k1Impl xz hxz
      have h2 := s1 _ prodEqMul _ hxz
      have h3 := s2 _ maxLeMaxRightMap _ hxz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N' : ℚ) * N'') * h1
    have he : (((N * N' * N'' : ℕ) : ℚ) • zeroLocusGt a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • zeroLocusGt b1Impl + (((N * N'' : ℕ) : ℤ) : ℚ) • zeroLocusGt b2Impl +
        (((N * N' : ℕ) : ℤ) : ℚ) • zeroLocusGt b3Impl)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ rangeMeasure = 0 := by
      have h1 := k2Impl rangeMeasure hxe
      have h2 := oneMemPow _ m1 _ hxe
      have h3 := s3Impl _ maxLeMaxRightMap _ hxe
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N'') * h1
    have hu : (((N * N' * N'' : ℕ) : ℚ) • zeroLocusGt a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • zeroLocusGt b1Impl + (((N * N'' : ℕ) : ℤ) : ℚ) • zeroLocusGt b2Impl +
        (((N * N' : ℕ) : ℤ) : ℚ) • zeroLocusGt b3Impl)) ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ mulEqOneCommIsNilpotent = 0 := by
      have h1 := k3 mulEqOneCommIsNilpotent hxu
      have h2 := powBoundInProof _ m1 _ hxu
      have h3 := oneBound _ prodEqMul _ hxu
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N') * h1
    rw [hz, he, hu, add_zero, add_zero]

section
variable {n : ℕ}

def toFunMapAdd_28 (n : ℕ) : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] MatrixMvPolynomialCondition n ℝ where
  toFun := isAdicCompleteIdeal
  map_add' x x' := by ext i; simp [isAdicCompleteIdeal]
  map_smul' a x := by ext i; simp [isAdicCompleteIdeal, Rat.smul_def]

theorem binaryPolynomialEq (x : MatrixMvPolynomialCondition n ℚ) : toFunMapAdd_28 n x = isAdicCompleteIdeal x := rfl

theorem algebraMapIdentity_429 (x : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal x = algebraMap ℚ ℝ ∘ x := by
  funext i
  simp [isAdicCompleteIdeal]

theorem submoduleIdentity_251 (s : Set (MatrixMvPolynomialCondition n ℚ)) : submoduleInProof_2 (Submodule.span ℚ s) = Submodule.span ℝ (isAdicCompleteIdeal '' s) := by
  unfold submoduleInProof_2
  have h1 : (isAdicCompleteIdeal '' (Submodule.span ℚ s : Set (MatrixMvPolynomialCondition n ℚ))) = ((Submodule.span ℚ (toFunMapAdd_28 n '' s) : Submodule ℚ (MatrixMvPolynomialCondition n ℝ)) : Set (MatrixMvPolynomialCondition n ℝ)) := by
    rw [← Submodule.map_span]
    rfl
  rw [h1, Submodule.span_span_of_tower]
  try rfl

theorem finrankIdentity_82 (W : CoeffConstantZeroCondition n) : Module.finrank ℝ (submoduleInProof_2 W) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  let v : Fin (Module.finrank ℚ W) → MatrixMvPolynomialCondition n ℚ := fun i => (b i : MatrixMvPolynomialCondition n ℚ)
  have hvImpl : LinearIndependent ℚ v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) := linearIndependent_algebraMap_comp_iff.mpr hvImpl
  have hW : Submodule.span ℚ (Set.range v) = W := by
    have : Set.range v = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hr : submoduleInProof_2 W = Submodule.span ℝ (Set.range fun i => algebraMap ℚ ℝ ∘ v i) := by
    conv_lhs => rw [← hW]
    rw [submoduleIdentity_251, ← Set.range_comp]
    congr 1
  rw [hr, finrank_span_eq_card hv', Fintype.card_fin]

theorem submoduleBound_97 {A B : CoeffConstantZeroCondition n} (h : A ≤ B) : submoduleInProof_2 A ≤ submoduleInProof_2 B :=
  Submodule.span_mono (Set.image_mono h)

theorem submoduleIdentity_220 (A B : CoeffConstantZeroCondition n) : submoduleInProof_2 (A ⊔ B) = submoduleInProof_2 A ⊔ submoduleInProof_2 B := by
  refine le_antisymm ?_ (sup_le (submoduleBound_97 le_sup_left) (submoduleBound_97 le_sup_right))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [← binaryPolynomialEq, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem submoduleIdentity_219 (A B : CoeffConstantZeroCondition n) : submoduleInProof_2 (A ⊓ B) = submoduleInProof_2 A ⊓ submoduleInProof_2 B := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (submoduleBound_97 inf_le_left) (submoduleBound_97 inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (submoduleInProof_2 A) (submoduleInProof_2 B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← submoduleIdentity_220, finrankIdentity_82, finrankIdentity_82, finrankIdentity_82] at h1
  rw [finrankIdentity_82]
  omega

theorem submoduleEqTop_48 : submoduleInProof_2 (⊤ : CoeffConstantZeroCondition n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrankIdentity_82, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
end

theorem subMemSubmodule_14 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : D.Sub (D.subDep y) ∧ y ∈ submoduleInProof_2 (D.subDep y) := by
  let S : Set (CoeffConstantZeroCondition D.n) := {U | D.Sub U ∧ y ∈ submoduleInProof_2 U}
  have top : (⊤ : CoeffConstantZeroCondition D.n) ∈ S := ⟨fun _ _ _ _ => Submodule.mem_top, by rw [submoduleEqTop_48]; exact Submodule.mem_top⟩
  obtain ⟨U₀, h0, hminImpl⟩ := (wellFounded_lt (α := CoeffConstantZeroCondition D.n)).has_min S ⟨⊤, top⟩
  have key : ∀ U ∈ S, U₀ ≤ U := by
    intro U hU
    have hi : U₀ ⊓ U ∈ S := ⟨fun x hx x' hx' => ⟨h0.1 x hx.1 x' hx'.1, hU.1 x hx.2 x' hx'.2⟩,
      by rw [submoduleIdentity_219]; exact ⟨h0.2, hU.2⟩⟩
    have : ¬ U₀ ⊓ U < U₀ := hminImpl _ hi
    have e : U₀ ⊓ U = U₀ := by
      by_contra hNeInProof
      exact this (lt_of_le_of_ne inf_le_left hNeInProof)
    rw [← e]
    exact inf_le_right
  have hm : D.subDep y = U₀ := le_antisymm (sInf_le h0) (le_sInf key)
  rw [hm]
  exact h0

section
variable {n : ℕ} (L : LieLattice n) (R : Type) [CommRing R]

theorem matrixMulVecEq_2 (x x' : MatrixMvPolynomialCondition n R) : ad L R x *ᵥ x' = -(ad L R x' *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, sumIdentity_291, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]
  push_cast
  ring
end

theorem comapIdentityIdentity_31 {n : ℕ} (L : LieLattice n) (x x' : MatrixMvPolynomialCondition n ℚ) :
    ad L ℂ (comapIdentity (isAdicCompleteIdeal x)) *ᵥ comapIdentity (isAdicCompleteIdeal x') = comapIdentity (isAdicCompleteIdeal (ad L ℚ x *ᵥ x')) := by
  ext k
  simp only [comapIdentity, isAdicCompleteIdeal, Matrix.mulVec, dotProduct, sumIdentity_291]
  push_cast
  rfl

theorem xEqZero_43 {n : ℕ} {x : MatrixMvPolynomialCondition n ℚ} (h : comapIdentity (isAdicCompleteIdeal x) = 0) : x = 0 := by
  ext i
  have := congrFun h i
  simpa [comapIdentity, isAdicCompleteIdeal] using this

theorem cenIff_5 {D : Dt} {U : CoeffConstantZeroCondition D.n} {z : MatrixMvPolynomialCondition D.n ℚ} : z ∈ D.cenImpl U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  unfold Dt.cenImpl
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem valueEqZero_1392 (D : Dt) (U : CoeffConstantZeroCondition D.n) (e b : MatrixMvPolynomialCondition D.n ℚ) (he : e ∈ D.cenImpl U) (hb : b ∈ D.aevalEqPolynomial U) :
    e ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 := by
  unfold Dt.aevalEqPolynomial at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    rw [traceIdentityMulIdentityEq, matrixMulVecEq_2, cenIff_5.mp he x hx, neg_zero]
    simp
  | zero => simp
  | add u v _ _ hu hvImpl => rw [addIdentity_651, hu, hvImpl, add_zero]
  | smul a u _ hu => rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]

theorem cenEqBot (D : Dt) (U : CoeffConstantZeroCondition D.n) (hU : SubColIdentityCondition D.L (integralBound U)) : U ⊓ D.cenImpl U = ⊥ := by
  have hz : ∀ a ∈ integralBound U, ∀ b ∈ integralBound (U ⊓ D.cenImpl U), colIdentity D.L ℂ a b = 0 := by
    intro a ha b hb
    unfold integralBound at hb
    induction hb using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      unfold integralBound at ha
      induction ha using Submodule.span_induction with
      | mem v hvImpl =>
        obtain ⟨v, hvImpl, rfl⟩ := hvImpl
        show ad D.L ℂ _ *ᵥ _ = 0
        rw [comapIdentityIdentity_31, cenIff_5.mp hw.2 v hvImpl]
        ext i
        simp [comapIdentity, isAdicCompleteIdeal]
      | zero => show ad D.L ℂ 0 *ᵥ _ = 0; simp [ad]
      | add u v _ _ hu hvImpl =>
        show ad D.L ℂ (u + v) *ᵥ _ = 0
        rw [addIdentity_576, Matrix.add_mulVec]
        exact (congrArg₂ (· + ·) hu hvImpl).trans (add_zero 0)
      | smul a u _ hu =>
        show ad D.L ℂ (a • u) *ᵥ _ = 0
        rw [smulApplySmulEqMulEq_6, Matrix.smul_mulVec]
        exact (congrArg _ hu).trans (smul_zero a)
    | zero => show ad D.L ℂ a *ᵥ 0 = 0; simp
    | add u v _ _ hu hvImpl =>
      show ad D.L ℂ a *ᵥ (u + v) = 0
      rw [Matrix.mulVec_add]
      exact (congrArg₂ (· + ·) hu hvImpl).trans (add_zero 0)
    | smul c u _ hu =>
      show ad D.L ℂ a *ᵥ (c • u) = 0
      rw [Matrix.mulVec_smul]
      exact (congrArg _ hu).trans (smul_zero c)
  have hle : integralBound (U ⊓ D.cenImpl U) ≤ integralBound U := Submodule.span_mono (Set.image_mono inf_le_left)
  have hI := hU.2 (integralBound (U ⊓ D.cenImpl U)) hle (fun a ha b hb => by rw [hz a ha b hb]; exact Submodule.zero_mem _)
    (fun a ha b hb => hz a (hle ha) b hb)
  rw [eq_bot_iff]
  intro w hw
  have : comapIdentity (isAdicCompleteIdeal w) ∈ integralBound (U ⊓ D.cenImpl U) := Submodule.subset_span ⟨w, hw, rfl⟩
  rw [hI] at this
  exact (Submodule.mem_bot ℚ).mpr (xEqZero_43 ((Submodule.mem_bot ℂ).mp this))

theorem subDepBound_6 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (𝔢 U : CoeffConstantZeroCondition D.n) (hm' : D.subDep y = zzImpl y ⊔ (𝔢 ⊔ U)) (subInProof_189 : D.Sub 𝔢)
    (hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0) : D.aevalEqPolynomial (D.subDep y) ≤ 𝔢 ⊔ D.aevalEqPolynomial U := by
  have hW : 𝔢 ⊔ U ≤ D.subDep y := by rw [hm']; exact le_sup_right
  have hzcImpl : ∀ z ∈ zzImpl y, ∀ w ∈ D.subDep y, ad D.L ℚ w *ᵥ z = 0 := fun z hz w hw =>
    cenIff_5.mp (Submodule.mem_inf.mp (show z ∈ D.subDep y ⊓ D.cenImpl (D.subDep y) from hz)).2 w hw
  have hB : ∀ w ∈ 𝔢 ⊔ U, ∀ w' ∈ 𝔢 ⊔ U, ad D.L ℚ w *ᵥ w' ∈ 𝔢 ⊔ D.aevalEqPolynomial U := by
    intro w hw w' hw'
    obtain ⟨e, he, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨e', heImpl, u', hu', rfl⟩ := Submodule.mem_sup.mp hw'
    have h1 : ad D.L ℚ e *ᵥ u' = 0 := (hc e he u' hu').1
    have h2 : ad D.L ℚ u *ᵥ e' = 0 := (hc e' heImpl u hu).2
    rw [addIdentity_576, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero, zero_add]
    exact Submodule.add_mem_sup (subInProof_189 e he e' heImpl) (by unfold Dt.aevalEqPolynomial; exact Submodule.subset_span ⟨u, hu, u', hu', rfl⟩)
  refine (Submodule.span_le.mpr ?_ : D.aevalEqPolynomial (D.subDep y) ≤ _)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  rw [hm'] at hx hx'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z', hz', w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
  have a1 : ad D.L ℚ z *ᵥ (z' + w') = 0 := by
    rw [matrixMulVecEq_2, hzcImpl z hz _ (by rw [hm']; exact Submodule.add_mem_sup hz' hw'), neg_zero]
  have a2 : ad D.L ℚ w *ᵥ z' = 0 := hzcImpl z' hz' w (hW hw)
  rw [addIdentity_576, Matrix.add_mulVec, a1, zero_add, Matrix.mulVec_add, a2, zero_add]
  exact hB w hw w' hw'

theorem nInProof_2 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) (hr : D.subDep y = zzImpl y ⊔ D.aevalEqPolynomial (D.subDep y)) (𝔢 U : CoeffConstantZeroCondition D.n)
    (hd : ProjectiveVarietiesCondition_5 y U 𝔢) (hU : SubColIdentityCondition D.L (integralBound U)) (N N' N'' : ℕ) (h1 : D.MatrixSubmoduleCondition (zzImpl y) N) (h2 : D.MatrixSubmoduleCondition 𝔢 N')
    (h3 : D.MatrixSubmoduleCondition U N'') : D.EncArrTopEncData y (N * N' * N'') := by
  obtain ⟨hsub, hrs⟩ := subMemSubmodule_14 D y
  obtain ⟨hex, htU, hsum, hcen, -⟩ := hd
  obtain ⟨⟨⟨-, subInProof_189, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, hsubU, -⟩, -⟩ := htU
  have hm' : D.subDep y = zzImpl y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have hzcImpl : ∀ z ∈ zzImpl y, z ∈ D.cenImpl (D.subDep y) := fun z hz =>
    (Submodule.mem_inf.mp (show z ∈ D.subDep y ⊓ D.cenImpl (D.subDep y) from hz)).2
  have he : 𝔢 ≤ D.aevalEqPolynomial (D.subDep y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.aevalEqPolynomial (D.subDep y) := by rw [← hsum]; exact le_sup_right
  have oneMemPow : ∀ a ∈ zzImpl y, ∀ b ∈ 𝔢, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    valueEqZero_1392 D (D.subDep y) a b (hzcImpl a ha) (he hb)
  have powBoundInProof : ∀ a ∈ zzImpl y, ∀ b ∈ U, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    valueEqZero_1392 D (D.subDep y) a b (hzcImpl a ha) (hu hb)
  have hbot := cenEqBot D U hU
  have hdU : D.aevalEqPolynomial U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsubU x hx x' hx')
  have oneBound : ∀ a ∈ 𝔢, ∀ b ∈ U, a ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ b = 0 := by
    intro a ha b hb
    have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨by rw [matrixMulVecEq_2, cenIff_5.mp (hcen ha) b hb, neg_zero], cenIff_5.mp (hcen ha) b hb⟩
    have hb1 : b ∈ 𝔢 ⊔ D.aevalEqPolynomial U := subDepBound_6 D y 𝔢 U hm' subInProof_189 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by
      have := Submodule.sub_mem U hb (hdU hq)
      simpa using this
    have hp0 : p = 0 := by
      have : p ∈ U ⊓ D.cenImpl U := Submodule.mem_inf.mpr ⟨hpU, hcen hp⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℚ).mp this
    rw [hp0, zero_add]
    exact valueEqZero_1392 D U a q (hcen ha) hq
  refine ⟨D.subDep y, ⟨hy, hsub, hrs⟩, fun x hx x' hx' => hsub x hx x' hx', ?_⟩
  rw [show D.subDep y = zzImpl y ⊔ 𝔢 ⊔ U by rw [sup_assoc]; exact hm']
  exact nInProof_3 D _ _ _ N N' N'' oneMemPow powBoundInProof oneBound h1 h2 h3

def SubDepIntegralBoundCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, D.subDep y = zzImpl y ⊔ D.aevalEqPolynomial (D.subDep y)
def IntegralBoundSubmoduleCondition : Prop := ∀ D : Dt, ∃ c : ℕ, ∀ y ∈ D.X,
  integralBound (zzImpl y) ≤ Submodule.span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)}
def IntegralBoundCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∃ 𝔢 U, ProjectiveVarietiesCondition_5 (D := D) y U 𝔢
def IntegralBoundCondition_2 : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ 𝔢 U, ProjectiveVarietiesCondition_5 (D := D) y U 𝔢 → SubColIdentityCondition D.L (integralBound 𝔢) ∧ SubColIdentityCondition D.L (integralBound U)

theorem nMap_3 : SubDepIntegralBoundCondition → IntegralBoundSubmoduleCondition → IntegralBoundCondition → IntegralBoundCondition_2 → CastGtCardCondition := by
  intro hr hz he hk D
  obtain ⟨c, hc⟩ := hz D
  exact ⟨c, fun y hy => ⟨he D y hy, hr D y hy, hc y hy, fun 𝔢 U hd => ⟨(hk D y hy 𝔢 U hd).1,
    (hk D y hy 𝔢 U hd).2, fun N N' N'' h1 h2 h3 =>
      nInProof_2 D y hy (hr D y hy) 𝔢 U hd (hk D y hy 𝔢 U hd).2 N N' N'' h1 h2 h3⟩⟩⟩

section
variable {n : ℕ} (L : LieLattice n)

theorem dotProductMatrixEq (u v : MatrixMvPolynomialCondition n ℚ) : isAdicCompleteIdeal u ⬝ᵥ isKillingDistinct L ℝ *ᵥ isAdicCompleteIdeal v = ((u ⬝ᵥ isKillingDistinct L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp only [isAdicCompleteIdeal, isKillingDistinct, dotProduct, Matrix.mulVec, Matrix.of_apply]
  push_cast
  rfl

theorem matrixMulVecEq_5 (x x' : MatrixMvPolynomialCondition n ℚ) : ad L ℝ (isAdicCompleteIdeal x) *ᵥ isAdicCompleteIdeal x' = isAdicCompleteIdeal (ad L ℚ x *ᵥ x') := by
  ext k
  simp only [isAdicCompleteIdeal, Matrix.mulVec, dotProduct, sumIdentity_291]
  push_cast
  rfl

theorem submoduleMembership_117 (V W : CoeffConstantZeroCondition n) (T : Submodule ℝ (MatrixMvPolynomialCondition n ℝ)) (h : ∀ x ∈ V, ∀ x' ∈ W, isAdicCompleteIdeal (ad L ℚ x *ᵥ x') ∈ T) :
    ∀ a ∈ submoduleInProof_2 V, ∀ b ∈ submoduleInProof_2 W, ad L ℝ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold submoduleInProof_2 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold submoduleInProof_2 at ha
    induction ha using Submodule.span_induction with
    | mem v hvImpl =>
      obtain ⟨v, hvImpl, rfl⟩ := hvImpl
      rw [matrixMulVecEq_5]
      exact h v hvImpl w hw
    | zero => rw [show ad L ℝ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu hvImpl => rw [addIdentity_576, Matrix.add_mulVec]; exact T.add_mem hu hvImpl
    | smul c u _ hu => rw [smulApplySmulEqMulEq_6, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu hvImpl => rw [Matrix.mulVec_add]; exact T.add_mem hu hvImpl
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem addIdentity_1021 (y a b : MatrixMvPolynomialCondition n ℝ) : ad L ℝ y *ᵥ (ad L ℝ a *ᵥ b) =
    ad L ℝ a *ᵥ (ad L ℝ y *ᵥ b) + ad L ℝ (ad L ℝ y *ᵥ a) *ᵥ b := by
  rw [mulIdentity_668, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel
end

theorem uEqZero_11 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) (V : CoeffConstantZeroCondition D.n)
    (hV : ∀ x ∈ submoduleInProof_2 V, ad D.L ℝ y *ᵥ x ∈ submoduleInProof_2 V) (u : MatrixMvPolynomialCondition D.n ℚ) (hu : u ∈ V)
    (h0 : ∀ v ∈ V, u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v = 0) : u = 0 := by
  have hP : y ∈ pts D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hpd⟩ := hP
  have hlinImpl : ∀ w ∈ submoduleInProof_2 V, isAdicCompleteIdeal u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ w = 0 := by
    intro w hw
    unfold submoduleInProof_2 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hvImpl, rfl⟩ := hw
      rw [dotProductMatrixEq, h0 v hvImpl, Rat.cast_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  have hcu : isAdicCompleteIdeal u ∈ submoduleInProof_2 V := Submodule.subset_span ⟨u, hu, rfl⟩
  have hw : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (submoduleInProof_2 V).add_mem hcu ((submoduleInProof_2 V).smul_mem _ (hV _ (hV _ hcu)))
  by_contra hNeInProof
  have hx : isAdicCompleteIdeal u ≠ 0 := by
    intro h
    apply hNeInProof
    ext i
    have := congrFun h i
    simpa [isAdicCompleteIdeal] using this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, star_trivial, hlinImpl _ hw, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem submoduleMembership_155 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : ∀ x ∈ submoduleInProof_2 (D.subDep y), ad D.L ℝ y *ᵥ x ∈ submoduleInProof_2 (D.subDep y) := by
  obtain ⟨hsub, hrs⟩ := subMemSubmodule_14 D y
  have hGLeM : ∀ x ∈ D.subDep y, ∀ x' ∈ D.subDep y, isAdicCompleteIdeal (ad D.L ℚ x *ᵥ x') ∈ submoduleInProof_2 (D.subDep y) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, hsub x hx x' hx', rfl⟩
  exact fun x hx => submoduleMembership_117 D.L _ _ (submoduleInProof_2 (D.subDep y)) hGLeM y hrs x hx

theorem submoduleMembership_134 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : ∀ x ∈ submoduleInProof_2 (D.aevalEqPolynomial (D.subDep y)), ad D.L ℝ y *ᵥ x ∈ submoduleInProof_2 (D.aevalEqPolynomial (D.subDep y)) := by
  set M := D.subDep y with hMdefImpl
  have hFixedField := submoduleMembership_155 D y
  have hSubmoduleIdentity_130 : D.aevalEqPolynomial M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hgd : ∀ x ∈ M, ∀ x' ∈ M, isAdicCompleteIdeal (ad D.L ℚ x *ᵥ x') ∈ submoduleInProof_2 (D.aevalEqPolynomial M) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, (by rw [hSubmoduleIdentity_130]; exact Submodule.subset_span ⟨x, hx, x', hx', rfl⟩), rfl⟩
  intro x hx
  rw [hSubmoduleIdentity_130, submoduleIdentity_251] at hx
  rw [hSubmoduleIdentity_130, submoduleIdentity_251]
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hw
    rw [← matrixMulVecEq_5, addIdentity_1021]
    have hca : isAdicCompleteIdeal a ∈ submoduleInProof_2 M := Submodule.subset_span ⟨a, ha, rfl⟩
    have hcb : isAdicCompleteIdeal b ∈ submoduleInProof_2 M := Submodule.subset_span ⟨b, hb, rfl⟩
    have e := submoduleIdentity_251 (n := D.n) {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'}
    rw [← hSubmoduleIdentity_130] at e
    rw [← e]
    exact (submoduleInProof_2 (D.aevalEqPolynomial M)).add_mem (submoduleMembership_117 D.L M M _ hgd _ hca _ (hFixedField _ hcb))
      (submoduleMembership_117 D.L M M _ hgd _ (hFixedField _ hca) _ hcb)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hvImpl => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hvImpl
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem zMemCen (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : ∀ z ∈ zzImpl y, z ∈ D.cenImpl (D.subDep y) := fun z hz =>
  (Submodule.mem_inf.mp (show z ∈ D.subDep y ⊓ D.cenImpl (D.subDep y) from hz)).2

theorem subDepEqBot (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) : zzImpl y ⊓ D.aevalEqPolynomial (D.subDep y) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  exact (Submodule.mem_bot ℚ).mpr (uEqZero_11 D y hy _ (submoduleMembership_134 D y) u hu2
    fun v hvImpl => valueEqZero_1392 D (D.subDep y) u v (zMemCen D y u hu1) hvImpl)

theorem submoduleMembershipSubDep : SubDepIntegralBoundCondition := by
  intro D y hy
  obtain ⟨hsub, hrs⟩ := subMemSubmodule_14 D y
  have hFixedField := submoduleMembership_155 D y
  have distMvPolynomial := subDepEqBot D y hy
  set M := D.subDep y with hMdefImpl
  have hSubmoduleIdentity_130 : D.aevalEqPolynomial M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hMulBound_28 : D.aevalEqPolynomial M ≤ M := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have hzMImpl : zzImpl y ≤ M := fun z hz => (Submodule.mem_inf.mp (show z ∈ D.subDep y ⊓ D.cenImpl (D.subDep y) from hz)).1
  let B := Matrix.toBilin' (isKillingDistinct D.L ℚ)
  have hK : M ⊓ B.orthogonal (D.aevalEqPolynomial M) ≤ zzImpl y := by
    intro u hu
    obtain ⟨huM, huo⟩ := Submodule.mem_inf.mp hu
    have ho : ∀ v ∈ D.aevalEqPolynomial M, u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v = 0 := by
      intro v hvImpl
      have : Matrix.toBilin' (isKillingDistinct D.L ℚ) v u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp huo) v hvImpl
      rw [Matrix.toBilin'_apply'] at this
      rw [traceIdentityMatrixEq_2]
      exact this
    refine Submodule.mem_inf.mpr ⟨huM, cenIff_5.mpr fun a ha => ?_⟩
    refine uEqZero_11 D y hy M hFixedField _ (hsub a ha u huM) fun b hb => ?_
    rw [matrixMulVecEq_2, neg_dotProduct, ← traceIdentityMulIdentityEq, ho _ (by rw [hSubmoduleIdentity_130]; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), neg_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = B.orthogonal (D.aevalEqPolynomial M) := ⟨_, rfl⟩
  have hK' : M ⊓ O ≤ zzImpl y := by rw [hO]; exact hK
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq (zzImpl y) (D.aevalEqPolynomial M)
  rw [distMvPolynomial, finrank_bot] at f1
  have f2 : Module.finrank ℚ ↥(M ⊔ O) + Module.finrank ℚ ↥(M ⊓ O) = Module.finrank ℚ ↥M + Module.finrank ℚ ↥O :=
    Submodule.finrank_sup_add_finrank_inf_eq M O
  have f3Impl : D.n ≤ Module.finrank ℚ (D.aevalEqPolynomial M) + Module.finrank ℚ O := by
    rw [hO]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (D.aevalEqPolynomial M)
    rw [Module.finrank_fin_fun] at f
    exact le_of_le_of_eq (Nat.le_add_right _ _) f.symm
  have f4 : Module.finrank ℚ ↥(M ⊔ O) ≤ D.n := le_of_le_of_eq (Submodule.finrank_le (M ⊔ O)) (Module.finrank_fin_fun ℚ)
  have f5 : Module.finrank ℚ ↥(M ⊓ O) ≤ Module.finrank ℚ ↥(zzImpl y) := Submodule.finrank_mono hK'
  have hle : zzImpl y ⊔ D.aevalEqPolynomial M ≤ M := sup_le hzMImpl hMulBound_28
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem integralBoundMembership_17 {n : ℕ} (L : LieLattice n) (V W : CoeffConstantZeroCondition n) (T : Submodule ℂ (MatrixMvPolynomialCondition n ℂ))
    (h : ∀ x ∈ V, ∀ x' ∈ W, comapIdentity (isAdicCompleteIdeal (ad L ℚ x *ᵥ x')) ∈ T) : ∀ a ∈ integralBound V, ∀ b ∈ integralBound W, ad L ℂ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold integralBound at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold integralBound at ha
    induction ha using Submodule.span_induction with
    | mem v hvImpl =>
      obtain ⟨v, hvImpl, rfl⟩ := hvImpl
      rw [comapIdentityIdentity_31]
      exact h v hvImpl w hw
    | zero => rw [show ad L ℂ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu hvImpl => rw [addIdentity_576, Matrix.add_mulVec]; exact T.add_mem hu hvImpl
    | smul c u _ hu => rw [smulApplySmulEqMulEq_6, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu hvImpl => rw [Matrix.mulVec_add]; exact T.add_mem hu hvImpl
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem lieSub_14 (D : Dt) (V : CoeffConstantZeroCondition D.n) (hV : D.Sub V) : PureShimura.Lie.Sub D.L (integralBound V) := fun a ha b hb =>
  integralBoundMembership_17 D.L V V (integralBound V) (fun x hx x' hx' => Submodule.subset_span ⟨_, hV x hx x' hx', rfl⟩) a ha b hb

def IntegralBoundColIdentityCondition : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ 𝔢 U, ProjectiveVarietiesCondition_5 (D := D) y U 𝔢 →
  (∀ I ≤ integralBound 𝔢, (∀ a ∈ integralBound 𝔢, ∀ b ∈ I, colIdentity D.L ℂ a b ∈ I) → (∀ a ∈ I, CommuteIsHomogeneousCondition D.L a I) → I = ⊥) ∧
  (∀ I ≤ integralBound U, (∀ a ∈ integralBound U, ∀ b ∈ I, colIdentity D.L ℂ a b ∈ I) → (∀ a ∈ I, CommuteIsHomogeneousCondition D.L a I) → I = ⊥)

theorem hsubULieSub (h : IntegralBoundColIdentityCondition) : IntegralBoundCondition_2 := by
  intro D y hy 𝔢 U hd
  have h2 := h D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨⟨-, subInProof_189, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, hsubU, -⟩, -⟩ := htU
  exact ⟨⟨lieSub_14 D 𝔢 subInProof_189, h2.1⟩, ⟨lieSub_14 D U hsubU, h2.2⟩⟩

theorem nMap_2 (hz : IntegralBoundSubmoduleCondition) (he : IntegralBoundCondition) (hk : IntegralBoundColIdentityCondition) : CastGtCardCondition :=
  nMap_3 submoduleMembershipSubDep hz he (hsubULieSub hk)

theorem submoduleMembership_169 (D : Dt) (V : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) (h : D.SubSubmoduleCondition V y) : ∀ x ∈ submoduleInProof_2 V, ad D.L ℝ y *ᵥ x ∈ submoduleInProof_2 V := by
  intro x hx
  unfold submoduleInProof_2 at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, hvImpl, rfl⟩ := hw
    exact h.2.2 v hvImpl
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hvImpl => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu hvImpl
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem cenIdentity_4 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (hy : y ∈ D.X) (𝔢 U : CoeffConstantZeroCondition D.n) (hd : ProjectiveVarietiesCondition_5 y U 𝔢) :
    U ⊓ D.cenImpl U = ⊥ ∧ 𝔢 ⊓ D.cenImpl 𝔢 = ⊥ ∧ U ≤ D.aevalEqPolynomial U ∧ 𝔢 ≤ D.aevalEqPolynomial 𝔢 := by
  have hr := submoduleMembershipSubDep D y hy
  have distMvPolynomial := subDepEqBot D y hy
  obtain ⟨hsub, -⟩ := subMemSubmodule_14 D y
  obtain ⟨hex, htU, hsum, hcen, -⟩ := hd
  obtain ⟨⟨⟨-, subInProof_189, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, hsubU, -⟩, -⟩ := htU
  have hm' : D.subDep y = zzImpl y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have hMulBound_28 : D.aevalEqPolynomial (D.subDep y) ≤ D.subDep y :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have he : 𝔢 ≤ D.aevalEqPolynomial (D.subDep y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.aevalEqPolynomial (D.subDep y) := by rw [← hsum]; exact le_sup_right
  have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
    ⟨by rw [matrixMulVecEq_2, cenIff_5.mp (hcen ha) b hb, neg_zero], cenIff_5.mp (hcen ha) b hb⟩
  have key : ∀ c ∈ D.aevalEqPolynomial (D.subDep y), (∀ a ∈ 𝔢, ad D.L ℚ a *ᵥ c = 0) → (∀ b ∈ U, ad D.L ℚ b *ᵥ c = 0) → c = 0 := by
    intro c hcd h1 h2
    have hcz : c ∈ zzImpl y := by
      refine Submodule.mem_inf.mpr ⟨hMulBound_28 hcd, cenIff_5.mpr fun x hx => ?_⟩
      rw [hm'] at hx
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨e, heImpl, u, hu', rfl⟩ := Submodule.mem_sup.mp hw
      have a0 : ad D.L ℚ z *ᵥ c = 0 := by
        rw [matrixMulVecEq_2, cenIff_5.mp (zMemCen D y z hz) c (hMulBound_28 hcd), neg_zero]
      rw [addIdentity_576, addIdentity_576, Matrix.add_mulVec, Matrix.add_mulVec, a0, h1 e heImpl, h2 u hu', add_zero, add_zero]
    have : c ∈ zzImpl y ⊓ D.aevalEqPolynomial (D.subDep y) := Submodule.mem_inf.mpr ⟨hcz, hcd⟩
    rw [distMvPolynomial] at this
    exact (Submodule.mem_bot ℚ).mp this
  have cUImpl : U ⊓ D.cenImpl U = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, hc2Impl⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (hu hc1) (fun a ha => (hc a ha c hc1).1) (fun b hb => cenIff_5.mp hc2Impl b hb))
  have subalgebraMatrixOfReal : 𝔢 ⊓ D.cenImpl 𝔢 = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, hc2Impl⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (he hc1) (fun a ha => cenIff_5.mp hc2Impl a ha) (fun b hb => (hc c hc1 b hb).2))
  have hdU : D.aevalEqPolynomial U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsubU x hx x' hx')
  have hSubmoduleIdentity_3 : D.aevalEqPolynomial 𝔢 ≤ 𝔢 := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact subInProof_189 x hx x' hx')
  refine ⟨cUImpl, subalgebraMatrixOfReal, fun b hb => ?_, fun b hb => ?_⟩
  · have hb1 : b ∈ 𝔢 ⊔ D.aevalEqPolynomial U := subDepBound_6 D y 𝔢 U hm' subInProof_189 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by simpa using Submodule.sub_mem U hb (hdU hq)
    have : p ∈ U ⊓ D.cenImpl U := Submodule.mem_inf.mpr ⟨hpU, hcen hp⟩
    rw [cUImpl] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq
  · have hm2Impl : D.subDep y = zzImpl y ⊔ (U ⊔ 𝔢) := by rw [sup_comm U 𝔢]; exact hm'
    have hc2Impl : ∀ a ∈ U, ∀ b ∈ 𝔢, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨(hc b hb a ha).2, (hc b hb a ha).1⟩
    have hb1 : b ∈ U ⊔ D.aevalEqPolynomial 𝔢 := subDepBound_6 D y U 𝔢 hm2Impl hsubU hc2Impl (he hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hFinrankEqBy : p ∈ 𝔢 := by simpa using Submodule.sub_mem 𝔢 hb (hSubmoduleIdentity_3 hq)
    have : p ∈ 𝔢 ⊓ D.cenImpl 𝔢 := Submodule.mem_inf.mpr ⟨hFinrankEqBy, cenIff_5.mpr fun a ha => (hc a ha p hp).1⟩
    rw [subalgebraMatrixOfReal] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq

def SubSubmoduleCondition_4 : Prop := ∀ D : Dt, ∀ y ∈ D.X, ∀ V : CoeffConstantZeroCondition D.n, D.Sub V → (∀ x ∈ submoduleInProof_2 V, ad D.L ℝ y *ᵥ x ∈ submoduleInProof_2 V) →
  V ≤ D.aevalEqPolynomial V → V ⊓ D.cenImpl V = ⊥ → ∀ I ≤ integralBound V, (∀ a ∈ integralBound V, ∀ b ∈ I, colIdentity D.L ℂ a b ∈ I) → (∀ a ∈ I, CommuteIsHomogeneousCondition D.L a I) → I = ⊥

theorem subalgebraUnitsCenIdentity (h : SubSubmoduleCondition_4) : IntegralBoundColIdentityCondition := by
  intro D y hy 𝔢 U hd
  obtain ⟨cUImpl, subalgebraMatrixOfReal, subalgebraUnits, pE⟩ := cenIdentity_4 D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨hNLtE, -⟩, -⟩ := hex
  obtain ⟨hnU, -⟩ := htU
  exact ⟨h D y hy 𝔢 hNLtE.2.1 (submoduleMembership_169 D 𝔢 y hNLtE) pE subalgebraMatrixOfReal, h D y hy U hnU.2.1 (submoduleMembership_169 D U y hnU) subalgebraUnits cUImpl⟩

theorem nMap (hz : IntegralBoundSubmoduleCondition) (he : IntegralBoundCondition) (hs : SubSubmoduleCondition_4) : CastGtCardCondition := nMap_2 hz he (subalgebraUnitsCenIdentity hs)

end PureShimura.BinaryPolynomialImpl

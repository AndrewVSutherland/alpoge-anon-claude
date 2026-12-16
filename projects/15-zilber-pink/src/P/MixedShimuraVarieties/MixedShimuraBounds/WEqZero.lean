import P.PureShimuraVarieties.RootsAndWeights.ValueEqZero

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimuraBounds.ZeroMulVecLieTheory
open Matrix PureShimura PureShimura.L PureShimura.Lie PureShimura.LT PureShimura.LT.A
open NormedSpace (exp)
variable {m : ℕ} {D : Dt} {L' : LieLattice m} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ} {J' : MatrixMvPolynomialCondition m ℝ}

theorem ptsEqSub {Φ : Matrix (Fin D.n) (Fin m) ℝ} (h : y ∈ D.X) (inj : Function.Injective Φ.mulVec)
    (hr : ∀ x, Φ * ad L' ℝ x = ad D.L ℝ (Φ *ᵥ x) * Φ) (z : ad D.L ℝ (y - Φ *ᵥ J') * Φ = 0) (cn : ∀ x, ad L' ℝ x = 0 → x = 0)
    {V W : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)} (powIdentity_6 : ∀ x, x ∈ V ↔ ∃ u, Φ *ᵥ u = x) (l : V ≤ W) (m : y ∈ W) (b : ∀ x ∈ W, ∀ x' ∈ W, ad D.L ℝ x *ᵥ x' ∈ V) :
    J' ∈ pts L' ∧ (fun x => Φ *ᵥ x + (y - Φ *ᵥ J')) '' hermitianDomain L' J' = {x ∈ D.X | x - y ∈ W} := by
  have p : ∀ u, Φ *ᵥ u + (y - Φ *ᵥ J') ∈ pts D.L → u ∈ pts L' := fun u i => pull {()} (R := fun _ => Φ) i (fun _ => hr)
    (fun _ => by rw [addIdentity_2, Matrix.add_mul, z, add_zero, hr]) (fun x a => inj ((a _ (Finset.mem_singleton_self _)).trans
      (mulVec_zero _).symm)) cn
  have h₀ : y ∈ pts D.L := connectedComponentIn_subset _ _ h
  have h' := p J' (by rwa [add_sub_cancel])
  have eXImpl : D.X = primrecGtUnpair_2 D.L y '' fromBlocksIdentity D.L y := (connectedComponentIn_eq h).trans (isClosedIdentity h₀).1
  refine ⟨h', Set.Subset.antisymm ?_ fun x ⟨a, c⟩ => ?_⟩
  · rintro _ ⟨x, a, rfl⟩
    obtain ⟨b, c, rfl⟩ := (isClosedIdentity h').1.le a
    obtain ⟨Y, -, d, -⟩ := expIdentity_27 h' c
    refine ⟨?_, l ((powIdentity_6 _).2 ⟨primrecGtUnpair_2 L' J' b - J', by rw [mulVec_sub]; beta_reduce; abel⟩)⟩
    have := normedSpaceEqExp (show ad D.L ℝ (Φ *ᵥ Y) *ᵥ (y - Φ *ᵥ J') = (0 : ℝ) • _ by
      rw [mulVecDotProductEq, mulVec_mulVec, z, zero_mulVec, neg_zero, zero_smul])
    rw [Real.exp_zero, one_smul, mulVec_sub, mulVec_mulVec, ← expIdentity_16 (hr Y), ← mulVec_mulVec, ← d] at this
    convert expMembership (Φ *ᵥ Y) h using 1
    exact (add_comm _ _).trans (eq_add_of_sub_eq this).symm
  obtain ⟨ψ, e⟩ := Φ.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have k : ∀ c ∈ fromBlocksIdentity D.L y ∩ V, Φ *ᵥ (ψ (primrecGtUnpair_2 D.L y c - y) + J') + (y - Φ *ᵥ J') = primrecGtUnpair_2 D.L y c := fun c i => by
    obtain ⟨u, t⟩ := (powIdentity_6 _).1 ((subIff_25 h₀ i.1 (fun u s v t => b u (l s) v (l t)) fun u s => b y m u (l s)).2 i.2)
    rw [mulVec_add, ← t, show ψ (Φ *ᵥ u) = u from LinearMap.congr_fun e u, t]
    abel
  obtain ⟨c', d, rfl⟩ := eXImpl.le a
  have i := b y m _ (l (b y m _ ((subIff_25 h₀ d (fun u s v t => l (b u s v t)) fun u s => l (b y m u s)).1 c)))
  replace i : c' ∈ V := by
    have t : matrixInProof_21 D.L y *ᵥ c' = -c' := d.1
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec] at t
    rw [show c' = -(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ c') by linear_combination (norm := module) (2 : ℝ)⁻¹ • t]
    exact neg_mem i
  refine ⟨_, ((convexInProof.inter V.convex).isPreconnected.image (fun c => ψ (primrecGtUnpair_2 D.L y c - y) + J') fun c i =>
    ((ψ.continuous_of_finiteDimensional.continuousAt.comp ((continuousAtInProof_3 i.1).sub continuousAt_const)).add
      continuousAt_const).continuousWithinAt).subset_connectedComponentIn ⟨0, ⟨(matrixEqZero_24 h₀).1, V.zero_mem⟩, ?_⟩
    (Set.image_subset_iff.2 fun c i => p _ ((k c i).symm ▸ connectedComponentIn_subset _ _ (eXImpl.ge ⟨c, i.1, rfl⟩))) ⟨c', ⟨d, i⟩, rfl⟩, k c' ⟨d, i⟩⟩
  simp [← (matrixEqZero_24 h₀).2]
theorem submoduleMembership_44 : ∀ x ∈ submoduleInProof_2 U, ∀ x' ∈ submoduleInProof_2 U, ad D.L ℝ x *ᵥ x' ∈ submoduleInProof_2 (D.aevalEqPolynomial U) :=
  submoduleMembership_3 fun x a x' b => submoduleMembership (Submodule.subset_span ⟨x, a, x', b, rfl⟩)
theorem lieSub_4 (h : D.Sub U) : Lie.Sub D.L (integralBound U) := fun x a w b => (Submodule.span_le (p := (integralBound U).comap ((B D.L).flip w))).2
  (Set.forall_mem_image.2 fun u c => (Submodule.span_le (p := (integralBound U).comap (B D.L (comapIdentity (isAdicCompleteIdeal u))))).2 (Set.forall_mem_image.2 fun v d =>
    show B D.L (comapIdentity (isAdicCompleteIdeal u)) (comapIdentity (isAdicCompleteIdeal v)) ∈ integralBound U by rw [← comapIdentityIdentity_3, matrixIdentityMapNegEq_2]; exact Submodule.subset_span ⟨_, h u c v d, rfl⟩) b) a
variable (h : D.IntegralIdentityLogCondition U y)
include h
theorem evalLeAevalIdentity : D.aevalEqPolynomial U ≤ U := Submodule.span_le.2 fun _ ⟨x, a, x', b, e⟩ => e ▸ h.2.1 x a x' b
theorem submoduleSubsetSpan_7 : D.SubSubmoduleCondition (D.aevalEqPolynomial U) y := ⟨h.1, fun x a x' b => Submodule.subset_span ⟨x, evalLeAevalIdentity h a, x', evalLeAevalIdentity h b, rfl⟩,
  fun _ a => submoduleMembership_44 y h.2.2 _ (submoduleMembership (evalLeAevalIdentity h a))⟩
theorem subMemSubmodule_10 {u} (m : u ∈ submoduleInProof_2 U) : ∃ b ∈ submoduleInProof_2 (D.aevalEqPolynomial U), u - b ∈ submoduleInProof_2 (U ⊓ D.cenImpl U) := by
  obtain ⟨b, i, j⟩ := subEqZero_6 _ (wEqZero_2 (submoduleSubsetSpan_7 h)) u
  have k := sub_mem m (submoduleIff_2.2 (evalLeAevalIdentity h) i)
  exact ⟨b, i, submoduleIdentity_4.ge ⟨k, submoduleIff_4.2 fun x a => wEqZero_2 (submoduleSpanInduction h) _ (lieSub_2 h.2.1 x a _ k) fun x' a' => by
    rw [vecMulTransposeDotProductMulVecEq, j _ (submoduleMembership_44 x a x' a'), neg_zero]⟩⟩
theorem wEqZero_7 {w} (m : w ∈ submoduleInProof_2 (D.aevalEqPolynomial U)) (c : ∀ x ∈ submoduleInProof_2 (D.aevalEqPolynomial U), ad D.L ℝ w *ᵥ x = 0) : w = 0 := by
  have k : ∀ u ∈ submoduleInProof_2 U, ad D.L ℝ u *ᵥ w = 0 := fun u a => by
    obtain ⟨b, i, j⟩ := subMemSubmodule_10 h a
    rw [mulVecDotProductEq, ← sub_add_cancel u b, mulVec_add, c b i, submoduleIff_4.1 (submoduleIdentity_4.le j).2 w (submoduleIff_2.2 (evalLeAevalIdentity h) m), add_zero, neg_zero]
  refine wEqZero_2 (submoduleSubsetSpan_7 h) w m fun x a => (toBilin'_apply' _ _ _).symm.trans
    ((submoduleIff (W := LinearMap.ker (toBilin' (isKillingDistinct D.L ℝ) w))).2 (fun v i => ?_) a)
  induction i using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨x, a, x', -, rfl⟩ := e
    rw [LinearMap.mem_ker, toBilin'_apply', ← matrixIdentityMapNegEq_2, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, k _ (submoduleMembership a), zero_dotProduct]
  | zero => exact (show isAdicCompleteIdeal 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
  | add _ _ _ _ a b => exact addIdentity_26 _ _ ▸ add_mem a b
  | smul t v _ a => exact (show isAdicCompleteIdeal (t • v) = (t : ℝ) • isAdicCompleteIdeal v from funext fun _ => Rat.cast_mul _ _) ▸ Submodule.smul_mem _ _ a
end MixedShimuraBounds.ZeroMulVecLieTheory

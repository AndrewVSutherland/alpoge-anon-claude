import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.LieLattices.BallX

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.L
open Matrix Module
open Complex Filter Topology
variable {D : Dt} {U : CoeffConstantZeroCondition D.n} {x y b : MatrixMvPolynomialCondition D.n ℝ}

variable (D y) in
def toFunLie : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℂ where
  toFun := Lie.xiImpl D.L y
  map_add' a b := funext fun i => by simp [Lie.xiImpl, Lie.colIdentity, comapIdentity, mulVec_add]; ring
  map_smul' t a := funext fun i => by simp [Lie.xiImpl, Lie.colIdentity, comapIdentity, mulVec_smul]; ring
theorem lieIdentity_6 (b : MatrixMvPolynomialCondition D.n ℝ) (i) : (Lie.xiImpl D.L y b i).re = b i := by
  simp [Lie.xiImpl, comapIdentity]
theorem injectiveLie : Function.Injective (Lie.xiImpl D.L y) :=
  fun a b e => funext fun i => by rw [← lieIdentity_6 (y := y) a, e, lieIdentity_6]
theorem comapIdentityIdentity_34 (u v : MatrixMvPolynomialCondition D.n ℝ) : D.ofRealIdentity_2 y *ᵥ (comapIdentity u + I • comapIdentity v) = comapIdentity (ad D.L ℝ y *ᵥ u) + I • comapIdentity (ad D.L ℝ y *ᵥ v) := by
  rw [mulVec_add, mulVec_smul, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal]
theorem lieIdentity_5 (h : y ∈ D.X) (a : b ∈ D.pp y) : D.pm y *ᵥ Lie.xiImpl D.L y b = Lie.xiImpl D.L y b := by
  rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, Lie.xiImpl, Lie.colIdentity, comapIdentityIdentity_34, comapIdentityIdentity_34, mulVecLinApplyMulVecMulVecEq h a,
    mulVec_neg]
  exact funext fun i => Complex.ext (by simp [comapIdentity]; ring) (by simp [comapIdentity]; ring)
theorem subIff_45 (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (ch : N.EqvSymCondition) (h : y ∈ D.X) {O} (hO : O ∈ 𝓝[D.X] y) (a : b ∈ D.pp y) :
    ∃ x ∈ O, x ∈ D.X ∧ ∀ W, Lie.Sub D.L W → (∀ z ∈ W, ad D.L ℝ y *ᵥ z ∈ W) → (x - y ∈ W ↔ b ∈ W) := by
  obtain ⟨k1Impl, -, -, -, -, -, k2Impl⟩ := hc _ D.L y (connectedComponentIn_subset _ _ h)
  have e : D.co y y = (0 : ℝ) • toFunLie D y b := by
    rw [Dt.co, show D.pm y *ᵥ comapIdentity y = 0 by rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec,
      Dt.ofRealIdentity_2, valueEqZero_5, mulVec_zero, smul_zero, sub_zero, smul_zero], mulVec_zero, smul_zero, zero_smul]
  have t : Tendsto (fun t : ℝ => t • toFunLie D y b) (𝓝[≠] 0) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] D.co y y) :=
    tendsto_nhdsWithin_iff.2 ⟨e ▸ ((continuous_id.smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds,
      .of_forall fun t => map_smul (toFunLie D y) t b ▸ lieIdentity_5 h ((D.pp y).smul_mem t a)⟩
  obtain ⟨t, ⟨x, ⟨x1, x2Impl⟩, powBoundInProof_2⟩, t0⟩ := ((t.eventually_mem ((((ch D).1 y h).2 y h).2.2.2 _
    (inter_mem hO self_mem_nhdsWithin))).and self_mem_nhdsWithin).exists
  obtain ⟨c, c1, rfl⟩ := k1Impl.surjOn ((co D y h).1.ge x2Impl)
  obtain rfl := injectiveLie ((((co D y h).2.2 c c1).1.symm.trans powBoundInProof_2).trans (map_smul (toFunLie D y) t b).symm)
  exact ⟨_, x1, x2Impl, fun W w w' => ((k2Impl _ c1).2.2 W w w').trans (W.smul_mem_iff t0)⟩
theorem addNegInProof (h : y ∈ D.X) {w : MatrixMvPolynomialCondition D.n ℝ} (finsuppStrictBound : w ≠ 0) :
    w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos finsuppStrictBound
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
theorem minpolyIdentityBound_2 (h : D.SubSubmoduleCondition U y) (a : x ∈ D.X) : D.minpolyIdentity U x ≤ D.minpolyIdentity U y := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ y).mulVecLin.restrict
    fun z c => ⟨wMembership h.2.2 z c.1, z, rfl⟩) ((injective_iff_map_eq_zero _).2 fun z e => Subtype.ext
      (by_contra fun z0 => ?_)))
  have h1 := addNegInProof h.1 z0
  have h2 := addNegInProof a z0
  rw [show ad D.L ℝ y *ᵥ z.1 = 0 from congrArg Subtype.val e, mulVec_zero, smul_zero, add_zero] at h1
  rw [mulVecLinApplyMulVecMulVecEq a z.2.2, two_smul, add_neg_cancel_left, mulVec_neg, dotProduct_neg] at h2
  linarith
theorem subAddCancelAddMulVec (h : D.SubSubmoduleCondition U y) (a : x ∈ D.submoduleSubmodule U y) : D.SubSubmoduleCondition U x := ⟨a.1, h.2.1, fun z c => by
  rw [← sub_add_cancel x y, addIdentity_2, add_mulVec]
  exact add_mem (lieSub_2 h.2.1 _ a.2 _ (submoduleMembership c)) (h.2.2 z c)⟩
theorem coordSubset (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) {V : CoeffConstantZeroCondition D.n} (h : D.SubSubmoduleCondition U y) (h' : D.SubSubmoduleCondition V y) (l : submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 V) :
    D.submoduleSubmodule U y ⊆ D.submoduleSubmodule V y := by
  intro x a
  obtain ⟨b, b1Impl, b2Impl⟩ := coordImpl hc co h.1 a.1
  exact ⟨a.1, (b2Impl _ (lieSub_2 h'.2.1) (wMembership h'.2.2)).2 (l ⟨(b2Impl _ (lieSub_2 h.2.1) (wMembership h.2.2)).1 a.2, b1Impl⟩)⟩

theorem antisymmPowBound (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (ch : N.EqvSymCondition) : F.LieSubmoduleSubmoduleCondition := by
  refine fun D U y h => ⟨fun x a => ⟨subAddCancelAddMulVec h a, (minpolyIdentityBound_2 h a.1).antisymm (minpolyIdentityBound_2 (subAddCancelAddMulVec h a) h.1)⟩, fun V h' s => ?_,
    fun O 𝒳 oneMemPow powBoundInProof f k s => ?_⟩
  · have l : submoduleInProof_2 U ⊓ D.pp y ≤ submoduleInProof_2 V ⊓ D.pp y := fun b a => by
      obtain ⟨x, -, x1, x2Impl⟩ := subIff_45 hc co ch h.1 univ_mem a.2
      exact ⟨(x2Impl _ (lieSub_2 h'.2.1) (wMembership h'.2.2)).1 (s ⟨x1, (x2Impl _ (lieSub_2 h.2.1) (wMembership h.2.2)).2 a.1⟩).2, a.2⟩
    exact ⟨Nat.div_le_div_right (Submodule.finrank_mono l), fun c => s.antisymm (coordSubset hc co h' h
      ((Submodule.eq_of_le_of_finrank_le l (by rw [finrankEqMinpolyIdentity h, finrankEqMinpolyIdentity h']; omega)).ge.trans inf_le_left))⟩
  classical
  choose! V z k1Impl k2Impl using k
  have n : ∀ S ∈ 𝒳, y ∈ S → D.SubSubmoduleCondition (V S) y ∧ S = D.submoduleSubmodule (V S) y := fun S a c =>
    have m := (k2Impl S a).le c
    ⟨subAddCancelAddMulVec (k1Impl S a) m, (k2Impl S a).trans (Set.ext fun x => and_congr_right' (by
      rw [← sub_add_sub_cancel x y, Submodule.add_mem_iff_left _ m.2]))⟩
  have e : ∀ᶠ x in 𝓝 y, ∀ S ∈ 𝒳, x ∈ S → y ∈ S := (eventually_all_finite f).2 fun S a => by
    by_cases c : y ∈ S
    · exact .of_forall fun _ _ => c
    · exact (((submoduleInProof_2 (V S)).closed_of_finiteDimensional.preimage (continuous_sub_right (z S))).isOpen_compl.eventually_mem
        fun m => c ((k2Impl S a).ge ⟨h.1, m⟩)).mono fun x m m' => (m ((k2Impl S a).le m').2).elim
  obtain ⟨S, a, c⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ (s := (f.toFinset.filter (y ∈ ·)).image
    fun S => (submoduleInProof_2 (V S)).comap (submoduleInProof_2 U ⊓ D.pp y).subtype) (Set.eq_univ_of_forall fun b => by
      obtain ⟨x, ⟨x0, powBoundInProof_2⟩, x1, x2Impl⟩ := subIff_45 hc co ch h.1 (mem_nhdsWithin_of_mem_nhds (inter_mem (oneMemPow.mem_nhds powBoundInProof) e)) b.2.2
      obtain ⟨S, a, c⟩ := s ⟨x0, x1, (x2Impl _ (lieSub_2 h.2.1) (wMembership h.2.2)).2 b.2.1⟩
      obtain ⟨n1, n2Impl⟩ := n S a (powBoundInProof_2 S a c)
      exact Set.mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨f.mem_toFinset.2 a, powBoundInProof_2 S a c⟩),
        (x2Impl _ (lieSub_2 n1.2.1) (wMembership n1.2.2)).1 (n2Impl.le c).2⟩))
  rw [Finset.mem_filter, f.mem_toFinset] at a
  exact ⟨S, a.1, (coordSubset hc co h (n S a.1 a.2).1 (Submodule.comap_subtype_eq_top.1 c)).trans (n S a.1 a.2).2.ge⟩

end PureShimura.L

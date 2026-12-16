import P.SiegelModularVarieties.UniformOptimalBounds.ForallMemImageSubfield
import P.SiegelModularVarieties.UniformOptimalBounds.Hrest
import P.SiegelModularVarieties.UniformOptimalBounds.ClosedCondition
import P.SiegelModularVarieties.UniformOptimalBounds.PowBound

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open SiegelModularVarieties Matrix Complex MvPolynomial hAddIdentity_13
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem fieldIdentity (f : subgroupRingAut) : SequenceOfBlowupsSubmoduleCondition := by
  intro g M 𝒯 𝔉 c b C hl hG hA hb hM hm hc hred monotoneInProof_94 hS hX hC Γ hΓ V hV
  classical
  have hmodImpl := f.coeffX_7 g M 𝒯 hl
  have hspImpl := f.coeffX_12 g M 𝒯 hl hG
  have hno := (f.coeffX_2 _ _ _ _ _ hmodImpl).1
  refine ⟨pderivEqAeval hno ((f.coeffX_13 g M 𝒯 hl Γ hΓ V).1 hV).1, fun δ D e K he hK hCutEqMin => ?_⟩
  have hK' : SubmoduleCondition_4.AlgebraicIndependentGeneralCondition D K.toSubfield := by
    obtain ⟨r, t, K₀, a1, a2, a3, rfl⟩ := hK
    exact ⟨r, t, a1, fun i => K₀.algebraMap_mem ⟨_, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩, K₀, a2, a3, subset_rfl⟩
  have hM0Impl := hl.1
  have hz : 0 < 2 * M ^ 2 := by positivity
  have hζ : mvPolynomialInProof_7 M ^ (2 * M ^ 2) = 1 := by
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hM0Impl.ne'
    rw [mvPolynomialInProof_7, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp
  have hX' : ∀ d, ∀ p ∈ pNeEval g, F.IntermediateFieldFiniteDimensional ⊥ d (spanBound M p) → ∃ N ≤ b * d ^ b, LieMvPolynomialCondition M (lieMvPolynomial M p) N := fun d p hp hd => by
    obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hX d p hp hd
    exact ⟨n, h4, (((f.coeffX_9 g _ 𝒯 hl).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩
  have hcard : Fintype.card (toLexInProof g M) = M ^ (2 * g) := by simp [two_mul]
  obtain ⟨u, u1, primrecGtUnpair, wittVector, u4, hNLeT_2, hSupportEqSumLeCardNsmul⟩ := submoduleTrace.isomRelIdentity hb hM hm
  have hb0Impl : 0 < b := by omega
  have hnum := fun e (he : 0 < e) => submoduleTrace.topEqLam (C := (adjoinLeSubmodule g M).index * C (δ + 1) (2 * (8 * e * b)) * b)
    (c := C (δ + 1) (16 * b * e) + 1) hb0Impl he hK'.aIdentity hz (Nat.succ_pos _) (by
      rw [show 2 * (8 * e * b) = 16 * b * e by ring, mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul ((indexBound f.submoduleMatrix_17 f.coeffX hl).trans u1) primrecGtUnpair) (Nat.le_succ _)) wittVector u4 hNLeT_2
  have hO := fun e (he : 0 < e) => spanBoundIndex (δ := δ + 1) (n := 8 * e * b) f hl hA hred monotoneInProof_94 hS hb0Impl (by positivity) hC
  obtain ⟨d₀, n₀, a1, -, a3, a4Impl, ackBound_2⟩ := hnum e he
  obtain ⟨d₁, -, -, b2Impl, b3Impl, -⟩ := hnum 1 one_pos
  have hcnt := SubmoduleCondition_4.cardBound_38 f hmodImpl hspImpl hz hζ hK' hCutEqMin hb0Impl hX' (hO e he) a3 a1 a4Impl
  rw [hcard] at hcnt
  have hω := submoduleTrace.powBoundInProof_193 he (ackBound_2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (submoduleTrace.powBoundInProof_162 hSupportEqSumLeCardNsmul (Nat.succ_pos _)) _)))
  have hfin : {W | F.Optimal (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) (ArithmeticActionCondition (adjoinLeSubmodule g M)) V W}.Finite := by
    by_contra h
    obtain ⟨s, h1, h2⟩ := Set.Infinite.exists_subset_card_eq h (n₀ * (M ^ (2 * g) + 1) ^ (M ^ (2 * g) + 3) + 1)
    have := hcnt s fun W hW => h1 hW
    omega
  obtain ⟨-, -, hidx, -, hclImpl, hinv, -, -⟩ := f.submoduleMatrix_17 g M 𝒯 hl
  have hq := fun W' => naturalInProof_48.isLeastEqDim (a := fun (γ : submoduleAddSubmonoid g) τ => arithmeticActionImpl γ.1 τ) (W' := W') (f.coeffX_13 g M 𝒯 hl Γ hΓ) f.submoduleMatrix_13 hno
    (fun τ hτ => ⟨arithmeticActionEqLinearMap f.coeffX τ, fun γ _ => ⟨arithmeticActionMembership f.coeffX γ hτ, fun δ _ => arithmeticActionIdentity_12 f.coeffX δ γ hτ⟩⟩)
    (fun W hW => ⟨arithmeticActionIdentity_39 f.coeffX hidx hinv Γ hW, fun γ _ => hclImpl γ W hW⟩)
    (fun S hS γ _ => (f.coeffX_9 g M 𝒯 hl).2.1 S hS γ) (inrBoundIff f.coeffX hl hΓ)
    (f.subIff_5 _ _ _ _ _ _ _ _ _ hmodImpl hspImpl).1 hV
  have hsub : {W | ClosedConditionCondition (formsImpl Γ) Γ V W} ⊆ fixedFieldMemIcc Γ '' {W | F.Optimal (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) (ArithmeticActionCondition (adjoinLeSubmodule g M)) V W} :=
    fun W' hW' => let ⟨W, h1, h2, _⟩ := (hq W' hW').1; ⟨W, h1, h2⟩
  refine ⟨(hfin.image _).subset hsub, le_trans (Nat.cast_le.2 ?_) hω, fun W' hW' => ⟨fun j => ?_, ?_⟩⟩
  · refine ((Set.ncard_le_ncard hsub (hfin.image _)).trans (Set.ncard_image_le hfin)).trans ?_
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact (hcnt _ fun W hW => hfin.mem_toFinset.1 hW).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · obtain ⟨s, hs⟩ : ∃ s : Finset (Set (Pt g)), ∀ W, W ∈ s ↔ F.Optimal (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) (ArithmeticActionCondition (adjoinLeSubmodule g M)) V W ∧
        F.dim (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) W = dim (formsImpl Γ) W' :=
      ⟨hfin.toFinset.filter fun W => F.dim (pNeEval g) (F.isHomogeneousIdentity (spanBound M)) W = dim (formsImpl Γ) W', fun W =>
        Finset.mem_filter.trans (and_congr_left' hfin.mem_toFinset)⟩
    choose! P p1 p2 p3Impl using fun W hW =>
      (SubmoduleCondition_4.mvPolynomialNeCard f hmodImpl hspImpl hz hζ hK' hCutEqMin hb0Impl hX' (hO e he) a3 ((hs W).1 hW).1 ((hs W).1 hW).2).1 j
    choose! k k1Impl k2Impl using fun W hW => (p2 W hW).1
    refine ⟨_, ∏ W ∈ s, P W, hω, Finset.prod_ne_zero_iff.2 p1, ⟨⟨_, ?_, IsHomogeneous.prod s P k k2Impl⟩,
      TorCondition.coeffMemK (K := K.toSubfield) s P fun W hW => (p2 W hW).2⟩, fun τ hτ => ?_⟩
    · rw [hcard] at k1Impl
      exact (Finset.sum_le_card_nsmul _ _ _ k1Impl).trans (Nat.mul_le_mul_right _ (hcnt s fun W hW => ((hs W).1 hW).1))
    · obtain ⟨W, h1, h2, h3⟩ := (hq W' hW').2 τ hτ
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs W).2 ⟨h1, h3⟩) (p3Impl W ((hs W).2 ⟨h1, h3⟩) τ h2)
  · obtain ⟨W, h1, -, h3⟩ := (hq W' hW').1
    obtain ⟨p, -, h4, N, h5, h6Impl⟩ := (SubmoduleCondition_4.mvPolynomialNeCard f hmodImpl hspImpl hz hζ hK' hCutEqMin hb0Impl hX' (hO 1 one_pos) b3Impl h1 rfl).2
    refine ⟨_, h3 _ h4, hrestInProof f hl hΓ (fun τ hτ => (hred τ hτ).imp fun _ => monotoneInProof_94 _) hS h6Impl ?_⟩
    exact_mod_cast (submoduleTrace.powBoundInProof_299 hb0Impl hK'.aIdentity (Nat.succ_pos _) primrecGtUnpair wittVector b2Impl h5).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (submoduleTrace.powBoundInProof_162 hSupportEqSumLeCardNsmul (Nat.succ_pos _))) _)

end SiegelOptimalBounds

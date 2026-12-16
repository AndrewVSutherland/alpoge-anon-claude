import P.MixedShimuraVarieties.MixedSiegelBounds.ValuationEqOne
import P.MixedShimuraVarieties.MixedSiegelBounds.MulMembershipSumEqZero

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.matrixInProof_45
open SiegelModularVarieties Matrix OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3 OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

theorem minpolyIdentityLeFinrank (𝔩 : Lie G) (T : Pt G) : minpolyIdentity 𝔩 T ≤ G ^ 2 := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix, sq])
theorem minpolyIdentityBound {𝔩 𝔨 : Lie G} (h : 𝔩 ≤ 𝔨) (T : Pt G) : minpolyIdentity 𝔩 T ≤ minpolyIdentity 𝔨 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))

theorem locGtLam (l : submoduleFrame) {s : Pt (g₁ + r₁)} {T₀ T : Pt (g + r)} {𝔩 : Lie (g + r)} (hs : s ∈ detEqUniv g₁ r₁) (n0 : SubSubmoduleCondition 𝔩 T₀)
    (w : T ∈ submoduleSubmodule 𝔩 T₀) : sd (boundedDegreeMembership (boundedDegreeMembership s T₀) T) ≤ sd (boundedDegreeMembership s T₀) + minpolyIdentity (𝔩 ⊓ subDep T) T := by
  have h0 := (addIff_5 s T₀).2 ⟨hs, n0.1⟩
  have h := (addIff_5 _ T).2 ⟨h0, w.1⟩
  have n1 := ((l.extInProof_12 _ _ _ _ n0).2.1 T w).1
  obtain ⟨a1, -, a2, a3, -⟩ := (l.extInProof_3 g r).2.2 T w.1
  obtain ⟨b1Impl, -, -, b3Impl, -⟩ := (l.extInProof_3 g r).2.2 T₀ n0.1
  have submoduleMatrix := (a3 𝔩 n0.2.1).1 n1
  have key := subDep_9 l.extInProof_9 h (fun A B => B ∈ subDep T ∧ ∃ A' B₀, A = rootMultiplicityEqD A' B₀ ∧ B₀ ∈ 𝔩.normalizer ∧ B - B₀ ∈ 𝔩)
    ⟨zero_mem _, 0, 0, addEqZero_6.symm, zero_mem _, by simp⟩ (by
      rintro _ B _ B' ⟨x1, A, C, rfl, x2Impl, powBoundInProof_2⟩ ⟨y1Impl, A', C', rfl, y2, hRLeY⟩
      refine ⟨⟨add_mem x1 y1Impl, _, _, addIdentity_98 .., add_mem x2Impl y2, add_sub_add_comm B B' C C' ▸ add_mem powBoundInProof_2 hRLeY⟩,
        LieSubalgebra.lie_mem _ x1 y1Impl, _, _, lieDefMulIdentityEq .., LieSubalgebra.lie_mem _ x2Impl y2, ?_⟩
      have := sub_mem ((𝔩.mem_normalizer_iff _).1 x2Impl _ hRLeY) ((𝔩.mem_normalizer_iff _).1 (submoduleMatrix y1Impl) _ powBoundInProof_2)
      convert this using 1
      simp only [Ring.lie_def]
      noncomm_ring) (by
      rintro c _ B ⟨x1, A, C, rfl, x2Impl, powBoundInProof_2⟩
      exact ⟨LieSubalgebra.smul_mem _ c x1, _, _, matrixSmulApplyEq .., LieSubalgebra.smul_mem _ c x2Impl, smul_sub c B C ▸ 𝔩.smul_mem c powBoundInProof_2⟩)
    fun f => ⟨toCMemIntegralBound.1 a1.2.2 f, _, _, by rw [addIffEq l.extInProof_9 s T₀ h0, surjectiveMapApplyEq _ f.map_zero],
      (b3Impl 𝔩 n0.2.1).1 n0 (toCMemIntegralBound.1 b1Impl.2.2 f), Matrix.map_sub f f.map_sub (grImpl T) (grImpl T₀) ▸ toCMemIntegralBound.1 w.2 f⟩
  obtain ⟨𝔨, k1Impl, k2Impl, k3⟩ := boundBoundZeroMem l _ _ _ _ _ h0 T w.1
  refine k3.le.trans (Nat.add_le_add_left ((((l.extInProof_12 _ _ _ _ k1Impl).2.2.2.1 _ ((l.extInProof_12 _ _ _ _ n1).2.2.2.1 _
    (a2 _ a1).1).1).2.2.2.1.1 fun T' h' => ⟨h'.1, toCMemIntegralBound.2 fun f => ?_⟩).trans (minpolyIdentityBound inf_le_right T)) _)
  have c := k2Impl.le h'
  have d := toCMemIntegralBound.1 (sub_mem c.2.2 ((l.extInProof_3 _ _).2.2 _ h).1.2.2) f
  rw [addIffEq l.extInProof_9 _ T' c.1, addIffEq l.extInProof_9 _ T h, subIdentity_20, sub_self, surjectiveMapApplyEq _ f.map_zero,
    Matrix.map_zero _ f.map_zero] at d
  obtain ⟨_, B, ⟨x1, A, C, rfl, -, powBoundInProof_2⟩, e⟩ := key _ d
  obtain ⟨e1, rfl⟩ := aIdentity_17 e
  obtain ⟨-, rfl⟩ := aIdentity_17 (addEqZero_6.trans e1)
  rw [sub_zero] at powBoundInProof_2
  exact ⟨powBoundInProof_2, x1⟩

theorem lowOneApply (l : submoduleFrame) : LieFinrankCondition := by
  intro g r j 𝔩 τ₀ p n h
  induction j with
  | zero => exact (minpolyIdentityLeFinrank _ _).trans (by simp)
  | succ j ih =>
    rcases j with _ | j
    · exact (minpolyIdentityLeFinrank _ _).trans (by simp)
    have a := (l.extInProof_12 _ _ _ _ n).2.1 _ (h (Fin.last j).castSucc)
    have := locGtLam l (mulMembership_4 j (Fin.init (Fin.init p)) fun _ => (h _).1) a.1 (a.2.1.ge (h (Fin.last (j + 1))))
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    exact this.trans (Nat.add_le_add_right (ih (Fin.init p) fun _ => h _) _)

end OptimalSubvarieties.matrixInProof_45

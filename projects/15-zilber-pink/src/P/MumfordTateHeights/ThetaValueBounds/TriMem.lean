import P.MumfordTateHeights.ThetaValueBounds.Ext
import P.MumfordTateHeights.ThetaFunctions.CardMembershipHcomap

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix Complex NumberField SiegelModularVarieties SiegelModularVarieties.MumfordTateBounds
open ThetaFunctions (subringIdentity detIdentity toSubmoduleInProof addSubmonoidInProof Std subalgebraEnd_2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mulMembership_57 (𝔩 : Lie g) {a b} (ha : a ∈ 𝔩) (hb : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem ha hb
theorem normalizerIffMul (𝔩 : Lie g) (a) : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 := 𝔩.mem_normalizer_iff a

theorem aevalIff_7 (m1 : SubringSubalgebraCondition) (sizeInProof : LieIntegralBoundCondition) (A : matrixSymplecticGroup (g + r) ℚ) : A ∈ LieSubalgebra.lieSpan ℚ _ {A : matrixSymplecticGroup (g + r) ℚ | LowLieCondition A} ↔
    ∃ c a v S, SubringIsHomogeneousOneData a ∧ S.IsSymm ∧ A = analyticAtIdentity c a v S := by
  obtain ⟨𝔭, h, -⟩ := (sizeInProof g r).2.1
  rw [show {A : matrixSymplecticGroup (g + r) ℚ | LowLieCondition A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]
  exact ⟨fun ⟨a, c, h⟩ => ⟨-c, ((m1 g r).2.1 ℚ A _).1 ⟨a, by simpa using h⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩

theorem subalgebraEndIffSubDep (f : Frame) {τ : Pt g} (hτ : τ ∈ pNeEval g) (a : matrixSymplecticGroup g ℚ) : a ∈ subalgebraEnd_2 (-ofRealIdentity τ) ↔ ∀ m ∈ SiegelModularVarieties.subDep τ, m * a = a * m := by
  obtain ⟨am, le⟩ := (f.frameInProof_5 g).2.2.2.2 τ hτ
  obtain ⟨𝔷, z1Impl, z2Impl⟩ := (f.frameInProof_5 g).2.2.2.1 {a}
  simp only [Set.mem_singleton_iff, forall_eq] at z1Impl z2Impl
  simp only [subalgebraEnd_2, Set.mem_setOf, neg_mul, mul_neg, neg_inj, ← z1Impl]
  exact ⟨fun h => le 𝔷 ((z2Impl _).2 h), fun h => (z2Impl _).1 (Submodule.span_mono (Set.image_mono h) am.2.2)⟩

theorem subDepLeAevalIdentity (f : Frame) {τ : Pt g} {𝔩} (h : PlaceSubmoduleCondition 𝔩 τ) (a : matrixSymplecticGroup g ℚ) :
    (∀ m ∈ SiegelModularVarieties.subDep τ, a * m - m * a ∈ SiegelModularVarieties.subDep τ) ↔ ∃ b ∈ 𝔩, a - b ∈ subalgebraEnd_2 (-ofRealIdentity τ) := by
  have hτ := h.1.1.1
  obtain ⟨am, le⟩ := (f.frameInProof_5 g).2.2.2.2 τ hτ
  have en := subalgebraEndIffSubDep f hτ
  refine ⟨fun H => ?_, fun ⟨b, hb, e⟩ m hm => ?_⟩
  · have no := ((f.frameInProof_16 g τ).2.1 _ am).1
    obtain ⟨N, inlInr_2, D⟩ := (f.frameInProof_10 g _ τ no).2.2.1
    obtain ⟨e, z, e0, hz⟩ := ThetaFunctions.aevalIdentity_34 a
    obtain ⟨B, hB, o⟩ := D z
    have hc := (SiegelModularVarieties.subDep τ).smul_mem ((N : ℚ) * e)⁻¹ hB
    replace o : ∀ Y ∈ SiegelModularVarieties.subDep τ, ((a - ((N : ℚ) * e)⁻¹ • derivationInProof B) * Y).trace = 0 := fun Y hY => by
      have := congrArg (((N : ℚ) * e)⁻¹ • ·) (o Y hY)
      rwa [show derivationInProof z = _ from hz.symm, smul_smul, smul_zero, ← trace_smul, ← Matrix.smul_mul, smul_sub,
        inv_smul_smul₀ (by positivity)] at this
    generalize ((N : ℚ) * e)⁻¹ • derivationInProof B = c at hc o
    obtain ⟨b, hb, e⟩ := (T.impLieMem f.hL1Impl f.hL3 f.frameInProof_5 f.frameInProof_10 f.frameInProof_13 f.frameInProof_19 f.frameInProof_16 g τ hτ).2.2.2.1 𝔩 h c hc
    refine ⟨b, hb, (en _).2 fun m hm => ?_⟩
    have e1 := (en (c - b)).1 ((neg_mul _ _).trans ((congrArg _ e).trans (mul_neg _ _).symm)) m hm
    have e2 := wEqZero f.frameInProof_10 no ((a - c) * m - m * (a - c)) (by
      rw [show (a - c) * m - m * (a - c) = a * m - m * a - (c * m - m * c) by noncomm_ring]
      exact sub_mem (H m hm) (mulMembership_57 _ hc hm)) fun y hy => (T.traceIdentity_7 _ _ _).trans (o _ (mulMembership_57 _ hm hy))
    clear * - e1 e2
    linear_combination (norm := noncomm_ring) e1 - e2
  · convert mulMembership_57 _ (h.2.1 hb) hm using 1
    linear_combination (norm := noncomm_ring) -(en _).1 e m hm

theorem triMem (x : Ext) : SubmoduleSubringCondition_4 := by
  obtain ⟨f, -, -, ⟨m1, -, -, -, sizeInProof, -⟩, -⟩ := x
  intro g r τ 𝔩 U L hl triImpl A
  have mem := ((m1 g r).2.2.2 true _ _ _ triImpl).1
  have colIdentity := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  rw [LieSubalgebra.mem_inf, aevalIff_7 m1 sizeInProof, normalizerIffMul]
  refine ⟨fun ⟨H, c, a, v, S, sp, _, e⟩ => ?_, fun ⟨c, a, v, hvImpl, S, hS, e, sp, no, st⟩ =>
    ⟨fun B hB => ?_, c, a, v, S, sp, triImpl.2.1 S hS, e⟩⟩
  · replace H : ∀ c' : ℚ, ∀ m ∈ SiegelModularVarieties.subDep τ, ∀ w ∈ U, a * m - m * a ∈ SiegelModularVarieties.subDep τ ∧ a * w - m * v + c' • v - c • w ∈ U ∧
        bkImpl v w + (2 * c') • S - (2 * c) • 0 ∈ L := fun c' m hm w hw => by
      have := H _ ((mem _).2 ⟨c', by simp, m, hm, w, hw, 0, zero_mem _, rfl⟩)
      rw [e, colIdentity _ _ _ _ _ _ _ _ sp (triImpl.1 m hm)] at this
      obtain ⟨_, -, _, h1, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨h1, h2, h3⟩
    obtain ⟨-, h1, h2⟩ := H 1 0 (zero_mem _) 0 (zero_mem _)
    refine ⟨c, a, v, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [bkImpl] using h2), e, sp,
      (subDepLeAevalIdentity f hl a).1 fun m hm => (H 0 m hm 0 (zero_mem _)).1, fun w hw => ?_⟩
    simpa using add_mem (H 0 0 (zero_mem _) w hw).2.1 (U.smul_mem c hw)
  · obtain ⟨c', -, m, hm, w, hw, S', hS', rfl⟩ := (mem B).1 hB
    rw [e, colIdentity _ _ _ _ _ _ _ _ sp (triImpl.1 m hm)]
    exact (mem _).2 ⟨0, by simp, _, (subDepLeAevalIdentity f hl a).2 no m hm, _, sub_mem (add_mem (sub_mem (st w hw)
      (triImpl.2.2.1 m hm v hvImpl)) (U.smul_mem _ hvImpl)) (U.smul_mem _ hw), _, sub_mem (add_mem (triImpl.2.2.2 v hvImpl w hw)
        (L.smul_mem _ hS)) (L.smul_mem _ hS'), rfl⟩

end OptimalSubvarieties.ThetaValueBounds

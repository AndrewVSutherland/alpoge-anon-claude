import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.IooNeHasDerivAt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K.ContDiffFstContinuousInvFunTheory

open Metric Set Module Filter Topology FderivProdMkDivImTheory

theorem addSubmonoidGt {X Y : Type} {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : addSubmonoidInProof C d f) :
    addSubmonoidInProof D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem smoothInProof_8 {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} (hC : SmoothImpl C) (hD : SmoothImpl D) : SmoothImpl (C.inlMemInr D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem smoothInProof {C : HasDerivAtCondition X} (hC : SmoothImpl C) : SmoothImpl (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem smoothDetLog {C : HasDerivAtCondition X} (hC : SmoothImpl C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    SmoothImpl (C.detLog g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem diffMono {C : HasDerivAtCondition X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : DiffContDiffOnDifferentiableOnData C α ξ K c)
    (hα : α ≤ α') : DiffContDiffOnDifferentiableOnData C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, h6Impl⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => monoInProof_2 (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, h6Impl⟩

def equivPerm (X W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) × (ℂ × ℂ)) ≃L[ℝ] (((X × ℂ) × W) × ℂ) where
  toFun p := (((p.1.1, p.2.1), p.1.2), p.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end ModularRelationBounds.K.ContDiffFstContinuousInvFunTheory

namespace ModularRelationBounds.K

open Metric Set Module Filter Topology FderivProdMkDivImTheory ContDiffFstContinuousInvFunTheory

theorem detLogSmooth (h1 : submoduleMatrix_9) (h2aImpl : NormedAddCommGroupNormedSpace_5) (h2b : NormedAddCommGroupNormedSpace_19) (h2InProof_4 : NormedAddCommGroupNormedSpace_17) (h7 : NormedAddCommGroupNormedSpace_11) : NormedAddCommGroupNormedSpace_8 := by
  classical
  intro X _ _ _ C D K b ξ η r g c hK hb hN hD hr hg hUnivGtGood_2 hFI hc fderivInProof_22 M W _ _ _ hM V _ _ _ F hF Z hZImpl
  set Dg : HasDerivAtCondition (ℂ × ℂ) := ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).detLog g).G⟩ with hCastSuccIdentity
  have hSP := smoothInProof_8 hN.smooth hD
  have hS0 : SmoothImpl ((C.inlMemInr D).ext W) := smoothInProof hSP
  have hS1 : SmoothImpl (((C.inlMemInr D).ext W).ext ℂ) := smoothInProof hS0
  have hK0 : NormedAddCommGroupNormedSpace_4 ((C.inlMemInr D).ext W) b := (h2aImpl _ W (C.inlMemInr D) ⟨univ, ∅⟩ b).2.1 hSP fderivInProof_22
  have hK1 : NormedAddCommGroupNormedSpace_4 (((C.inlMemInr D).ext W).ext ℂ) b := (h2aImpl _ ℂ _ D b).2.1 hS0 hK0
  have hg1 : addSubmonoidInProof (((C.inlMemInr D).ext W).ext ℂ) 2 (fun q => g (q.1.1.2, q.2)) := by
    refine addSubmonoidGt (C := D.ext ℂ) (D := ((C.inlMemInr D).ext W).ext ℂ) (fun q : ((X × ℂ) × W) × ℂ => (q.1.1.2, q.2))
      (fun q hq => ⟨hq.1.1.2, mem_univ _⟩) ?_ hg
    rintro h (⟨f, hf, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hK2 := (h2b _ _ b 2 hS1).2.1 _ hg1 hK1
  have hS2 := smoothDetLog hS1 ((h1 _ _).1 hS1 ℝ 2 _ (hasDerivAtInProof h1 hg1))
  have hNW := (h2InProof_4 X W C 30 ξ (by norm_num) hN).2.1
  obtain ⟨hN', hHNInProof_2⟩ := (h2InProof_4 _ _ (C.ext W) 30 _ (by norm_num) hNW).2.2 Dg η hUnivGtGood_2
  have hK' : NormedAddCommGroupNormedSpace_4 ((C.ext W).inlMemInr Dg) (fun m => b (1 * m + 2 + 3)) := by
    refine (h2aImpl _ _ _ ((C.ext W).inlMemInr Dg) _).1 (equivPerm X W) 1 le_rfl hS2 hN'.smooth.1
      (fun p hp => ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩, hp.2.2.ne'⟩)
      (equivPerm X W).injective.injOn (fun p _ => ⟨(equivPerm X W).differentiableAt, by
        rw [(equivPerm X W).fderiv]; exact (equivPerm X W).bijective⟩) ?_ hK2
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨_, (rfl | ⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩)
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl rfl), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩
  have hF1Impl : AddSubmonoidNormedAddCommGroup (((C.inlMemInr D).ext W).countableLeIntermediateField fun x => r x.1.2) M F := by
    intro l
    refine polynomialLePow (C := (C.inlMemInr (D.countableLeIntermediateField r)).ext W)
      (C' := ((C.inlMemInr D).ext W).countableLeIntermediateField fun x => r x.1.2) (fun x hx => hx) ?_ (hF l)
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨_, (rfl | rfl | hf), rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨_, hf, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  obtain ⟨F', hF', logHeightInProof_9⟩ := (h2b _ _ b M hS0).2.2 _ V F hF1Impl
  have hEquivPermEqBy : AddSubmonoidNormedAddCommGroup ((C.ext W).inlMemInr Dg) (M + 30) (fun p => F' (equivPerm X W p)) := by
    intro l
    refine .mono (by omega) (addSubmonoidGt (C := ((C.inlMemInr D).ext W).ext ℂ) (D := (C.ext W).inlMemInr Dg) (equivPerm X W)
      (fun p hp => ⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩) ?_ (hF' l))
    rintro h (⟨_, (⟨_, (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩), rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl ⟨f, hf, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr ⟨l, rfl⟩), rfl⟩
  set ι : (X × ℂ) × W → (X × W) × (ℂ × ℂ) := fun x => (equivPerm X W).symm (x, r x.1.2) with hι
  have hInjectiveEqIsFractionRing : Function.Injective ι := fun x y h =>
    congrArg Prod.fst ((equivPerm X W).symm.injective h)
  have hfr : finrank ℝ ((X × W) × (ℂ × ℂ)) = finrank ℝ ((X × ℂ) × W) + 2 := by
    simp only [finrank_prod, Complex.finrank_real_complex]; omega
  have hres := h7 _ V ((C.ext W).inlMemInr Dg) (M + 30) K _ _ (fun p => c p.2) (fun p => F' (equivPerm X W p))
    (Z.image ι) (by omega) hK (by rw [hfr, finrank_prod]; omega) (fun _ _ h => hb (by omega)) hK'
    (smoothBij hN' (by omega)) (diffMono (hHNInProof_2 K c hFI) (by omega)) hEquivPermEqBy ?_
  · rw [Finset.card_image_of_injective _ hInjectiveEqIsFractionRing] at hres
    refine hres.trans (Nat.mul_le_mul_left _ (hb ?_))
    have h10Impl : 1 ≤ (M + 30) ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 30 * (M + 30) ^ 10 ≤ (M + 30) ^ 11 := by
      rw [pow_succ' (M + 30) 10]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hxU, hx0, hxb⟩ := hZImpl x hx
  have hxU0 : x ∈ ((C.inlMemInr D).ext W).U := hxU
  have hz : x.1.2 ∈ D.U := hxU.1.2
  have hpU : ι x ∈ ((C.ext W).inlMemInr Dg).U := ⟨⟨hxU.1.1, mem_univ _⟩, hz, (hc _ hz).1⟩
  refine ⟨hpU, Prod.ext ((logHeightInProof_9 x hxU0).symm.trans hx0) (hc _ hz).2.1, ?_⟩
  have natStarIdentityGt := (differentiableAtInProof h1 hN'.smooth hEquivPermEqBy hpU).hasFDerivAt
  have supportEqUpdate : DifferentiableAt ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) :=
    ((hHNInProof_2 K c hFI).diff.differentiableOn one_ne_zero).differentiableAt (hN'.smooth.1.mem_nhds hpU)
  have comapInProof : DifferentiableAt ℝ (fun y : (X × ℂ) × W => r y.1.2) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hz)).comp x (by fun_prop)
  have hHasFDerivAtIdentity_2 : HasFDerivAt ι (((equivPerm X W).symm : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x))) x :=
    (equivPerm X W).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk comapInProof.hasFDerivAt)
  have hAddBound_20 := hS0.1.mem_nhds hxU0
  have e1 := ((natStarIdentityGt.comp x hHasFDerivAtIdentity_2).congr_of_eventuallyEq (f₁ := F)
    (mem_of_superset hAddBound_20 fun y hy => logHeightInProof_9 y hy)).fderiv
  have e2 := ((supportEqUpdate.hasFDerivAt.comp x hHasFDerivAtIdentity_2).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset hAddBound_20 fun y hy => (hc _ hy.1.2).2.1.symm)).unique (hasFDerivAt_const 0 x)
  have disjointCen : HasFDerivAt (fun y : ℂ => (equivPerm X W).symm (x, y)) (((equivPerm X W).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ ((X × ℂ) × W) ℂ)) (r x.1.2) :=
    (equivPerm X W).symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x _)
  have e3Impl : fderiv ℝ (fun y => c (x.1.2, y)) (r x.1.2) = _ :=
    (HasFDerivAt.comp (r x.1.2) (f := fun y : ℂ => (equivPerm X W).symm (x, y)) supportEqUpdate.hasFDerivAt disjointCen).fderiv
  have hinj : Function.Injective
      (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (equivPerm X W p), c p.2)) (ι x)) := by
    rw [(natStarIdentityGt.prodMk supportEqUpdate.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro ζ hζ
    obtain ⟨⟨z, y⟩, rfl⟩ := (equivPerm X W).symm.surjective ζ
    set y' := fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x z with hy'
    have hdec : (equivPerm X W).symm (z, y) = (equivPerm X W).symm (z, y') + (equivPerm X W).symm (0, y - y') := by
      rw [← map_add]; simp
    have k1Impl : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((equivPerm X W).symm (z, y')) = 0 :=
      DFunLike.congr_fun e2 z
    have k2Impl : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((equivPerm X W).symm (z, y)) = 0 :=
      congrArg Prod.snd hζ
    rw [hdec, map_add, k1Impl, zero_add] at k2Impl
    have k3 : y - y' = 0 := (hc _ hz).2.2.1 (by rw [e3Impl, map_zero]; exact k2Impl)
    have k4 : y = y' := sub_eq_zero.1 k3
    have k5 : z = 0 := hxb.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [k4] at this
      exact this)
    rw [k4, hy', k5, map_zero]
    exact map_zero _
  have hV : finrank ℝ ((X × ℂ) × W) = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hxb).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (equivPerm X W p), c p.2)) (ι x)).toLinearMap)
    (by rw [hfr, hV, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

end ModularRelationBounds.K

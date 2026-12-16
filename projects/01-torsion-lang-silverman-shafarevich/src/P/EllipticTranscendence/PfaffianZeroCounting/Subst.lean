import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.EquivPerm
import P.EllipticTranscendence.PfaffianZeroCounting.ExtElemOfIsUnitDet

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K.CompContDiffOnImCLMTheory

open Metric Set Module Filter Topology FderivProdMkDivImTheory ContDiffFstContinuousInvFunTheory OfIsUnitDetFinrankEqOneIffTheory

theorem addSubmonoidIdentity {X Y : Type} {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, addSubmonoidInProof C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {h : Y → ℝ} (hh : addSubmonoidInProof D d h) :
    ∃ f, addSubmonoidInProof C (e * d) f ∧ ∀ y ∈ D.U, h y = f (φ y) := by
  induction hh with
  | const c => exact ⟨_, .const c, fun _ _ => rfl⟩
  | gen hg => rw [mul_one]; exact hG _ hg
  | add _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .add hf hg, fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .mono (by rw [mul_add]) (.mul hf hg), fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mono hle _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, .mono (Nat.mul_le_mul_left _ hle) hf, e1⟩
  | congr he _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, hf, fun y hy => (he y hy).trans (e1 y hy)⟩

theorem mulIdentity_602 {X Y V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, addSubmonoidInProof C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {F : Y → V} (hF : AddSubmonoidNormedAddCommGroup D d F) :
    ∃ F', AddSubmonoidNormedAddCommGroup C (e * d) F' ∧ ∀ y ∈ D.U, F y = F' (φ y) := by
  let B := Module.finBasis ℝ V
  choose f hf he using fun i => addSubmonoidIdentity φ e hG (hF (co B i))
  refine ⟨fun x => ∑ i, f i x • B i, fun l => ?_, fun y hy => ?_⟩
  · refine .congr (fun x _ => ?_) (coeffIdentity_14 Finset.univ fun i => addSubmonoidGtMul (hf i) (l (B i)))
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  · conv_lhs => rw [← B.sum_repr (F y)]
    exact Finset.sum_congr rfl fun i _ => by rw [← he i y hy]; rfl

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
theorem hFMulIdentity {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} (φ : Y → X) (e d n : ℕ) (hC : SmoothImpl C) (hD : IsOpen D.U)
    (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, addSubmonoidInProof C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : NormedAddCommGroupNormedSpace_2 C (e * d) n) : NormedAddCommGroupNormedSpace_2 D d n := by
  classical
  intro V _ _ _ F hF Z hZImpl
  obtain ⟨F', hF', he⟩ := mulIdentity_602 φ e hG hF
  rw [← Finset.card_image_of_injOn (f := φ) fun a ha b hb => hi (hZImpl a ha).1 (hZImpl b hb).1]
  refine h V F' hF' _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h1, h2, h3⟩ := hZImpl y hy
  refine ⟨hm h1, (he y h1).symm.trans h2, ?_⟩
  have e1 := (((differentiableAtInProof submoduleMatrix_46 hC hF' (hm h1)).hasFDerivAt.comp y
    (hφ y h1).1.hasFDerivAt).congr_of_eventuallyEq (f₁ := F) (mem_of_superset (hD.mem_nhds h1) he)).fderiv
  rw [e1] at h3
  exact (Function.Bijective.of_comp_iff (⇑(fderiv ℝ F' (φ y))) (hφ y h1).2).1 h3

theorem addSubmonoidGt_2 {X W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {C : HasDerivAtCondition X} {d : ℕ} {f : X → ℝ}
    (h : addSubmonoidInProof C d f) : addSubmonoidInProof (C.ext W) d (fun p => f p.1) :=
  addSubmonoidGt (C := C) (D := C.ext W) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem mulGt_32 {C : HasDerivAtCondition X} {D : HasDerivAtCondition Y} {b : ℕ → ℕ} (φ : Y → X) (e : ℕ) (he : 1 ≤ e) (hC : SmoothImpl C)
    (hD : IsOpen D.U) (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, addSubmonoidInProof C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : NormedAddCommGroupNormedSpace_4 C b) :
    NormedAddCommGroupNormedSpace_4 D (fun M => b (e * M)) := by
  intro M W _ _ _ hM
  rcases D.U.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · intro V _ _ _ F _ Z hZImpl
    rw [Finset.eq_empty_of_forall_notMem (s := Z) fun x hx => by
      have := (hZImpl x hx).1.1; rw [h0] at this; exact this]
    exact Nat.zero_le _
  have hd : finrank ℝ Y = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ φ y₀).toLinearMap (hφ y₀ hy₀).2).finrank_eq
  refine hFMulIdentity (C := C.ext W) (D := D.ext W) (Prod.map φ id) e M _ (smoothInProof hC)
    (hD.prod isOpen_univ) (fun p hp => ⟨hm hp.1, mem_univ _⟩)
    (fun p hp q hq hpq => Prod.ext (hi hp.1 hq.1 (congrArg Prod.fst hpq)) (Prod.ext_iff.1 hpq).2)
    (fun p hp => ?_) ?_ (h (e * M) W (by nlinarith))
  · have := (hφ p.1 hp.1).1.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
    refine ⟨this.differentiableAt, ?_⟩
    rw [this.fderiv]
    exact (hφ p.1 hp.1).2.prodMap Function.bijective_id
  · rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨f, hf, e1⟩ := hG g hg
      exact ⟨_, addSubmonoidGt_2 hf, fun p hp => e1 _ hp.1⟩
    · exact ⟨_, .mono he (.gen (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩

theorem continuousLinearEquivProdAssoc {C : HasDerivAtCondition X} {b : ℕ → ℕ} (hC : SmoothImpl C) (h : NormedAddCommGroupNormedSpace_4 C b) : NormedAddCommGroupNormedSpace_4 (C.ext Y) b := by
  intro M W _ _ _ hM
  let φ := ContinuousLinearEquiv.prodAssoc ℝ X Y W
  refine hFMulIdentity (C := C.ext (Y × W)) (D := (C.ext Y).ext W) φ 1 M _ (smoothInProof hC)
    (smoothInProof (smoothInProof hC)).1 (fun p hp => ⟨hp.1.1, mem_univ _⟩) φ.injective.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ ?_
  · rintro _ (⟨_, (⟨g, hg, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.fst ℝ Y W), rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.snd ℝ Y W), rfl⟩), fun _ _ => rfl⟩
  · rw [one_mul]
    exact h M (Y × W) (by rw [finrank_prod] at hM ⊢; omega)

theorem continuousLinearMapInl {C : HasDerivAtCondition X} {b : ℕ → ℕ} (hC : SmoothImpl C) (h : NormedAddCommGroupNormedSpace_4 C b) (M : ℕ) (hM : finrank ℝ X ≤ M) :
    NormedAddCommGroupNormedSpace_2 C M (b M) := by
  let φ := ContinuousLinearMap.inl ℝ X (Fin 0 → ℝ)
  have hb : Function.Bijective φ :=
    ⟨fun _ _ h => congrArg Prod.fst h, fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  refine hFMulIdentity (C := C.ext (Fin 0 → ℝ)) (D := C) φ 1 M _ (smoothInProof hC) hC.1
    (fun p hp => ⟨hp, mem_univ _⟩) hb.1.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hb⟩)
    (fun g hg => ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) ?_
  rw [one_mul]
  exact h M _ (by simpa using hM)

omit [FiniteDimensional ℝ X] in
theorem memUnivInl {C D : HasDerivAtCondition X} {b : ℕ → ℕ} (hU : D.U = C.U) (hG : D.G ⊆ C.G) (h : NormedAddCommGroupNormedSpace_4 C b) : NormedAddCommGroupNormedSpace_4 D b := by
  intro M W _ _ _ hM V _ _ _ F hF Z hZImpl
  refine h M W hM V F (fun l => polynomialLePow (C := D.ext W) (C' := C.ext W)
    (fun p hp => ⟨hU ▸ hp.1, hp.2⟩) ?_ (hF l)) Z fun x hx =>
      ⟨⟨hU ▸ (hZImpl x hx).1.1, mem_univ _⟩, (hZImpl x hx).2⟩
  rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact Or.inl ⟨g, hG hg, rfl⟩
  · exact Or.inr ⟨l, rfl⟩

omit [FiniteDimensional ℝ X] in
theorem mulGt_70 {C : HasDerivAtCondition X} {b : ℕ → ℕ} (n : ℕ) (O : Fin n → Set X) (hO : C.U ⊆ ⋃ i, O i)
    (h : ∀ i, NormedAddCommGroupNormedSpace_4 ⟨C.U ∩ O i, C.G⟩ b) : NormedAddCommGroupNormedSpace_4 C (fun M => n * b M) := by
  classical
  intro M W _ _ _ hM V _ _ _ F hF Z hZImpl
  have hsub : Z ⊆ Finset.univ.biUnion fun i => Z.filter fun p => p.1 ∈ O i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hO (hZImpl p hp).1.1)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i : Fin n, b M := Finset.sum_le_sum fun i _ =>
        h i M W hM V F (fun l => polynomialLePow (C := C.ext W) (C' := (⟨C.U ∩ O i, C.G⟩ : HasDerivAtCondition X).ext W)
          (fun p hp => ⟨hp.1.1, hp.2⟩) (fun _ hg => hg) (hF l)) _ fun p hp =>
          ⟨⟨⟨(hZImpl p (Finset.mem_filter.1 hp).1).1.1, (Finset.mem_filter.1 hp).2⟩, mem_univ _⟩,
            (hZImpl p (Finset.mem_filter.1 hp).1).2⟩
    _ = _ := by simp

theorem subst {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : HasDerivAtCondition X}
    (r : X → ℂ) {e : ℕ} {F : X → V} (hF : AddSubmonoidNormedAddCommGroup (C.countableLeIntermediateField r) e F) :
    ∃ F' : X × ℂ → V, AddSubmonoidNormedAddCommGroup (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x) := by
  have := mulIdentity_602 (C := C.ext ℂ) (D := C.countableLeIntermediateField r) (fun x => (x, r x)) 1 (by
    rintro g (rfl | rfl | hg)
    · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) hF
  rwa [one_mul] at this

theorem countableIntermediateField {C : HasDerivAtCondition X} {d n : ℕ} (hC : SmoothImpl C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ∀ x ∈ C.U, DifferentiableAt ℝ r x) (hp : AddSubmonoidNormedAddCommGroup (C.ext ℂ) d p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : NormedAddCommGroupNormedSpace_2 (C.ext ℂ) d n) : NormedAddCommGroupNormedSpace_2 (C.countableLeIntermediateField r) d n := by
  classical
  intro V _ _ _ F hF Z hZImpl
  obtain ⟨F', hF', he⟩ := subst r hF
  rw [← Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ h => congrArg Prod.fst h]
  refine h (V × ℂ) _ (continuousLinearMapInlGt hF' hp) _ fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2, h3⟩ := hZImpl x hx
  have hU : (x, r x) ∈ (C.ext ℂ).U := ⟨h1, mem_univ _⟩
  refine ⟨hU, Prod.ext ((he x h1).symm.trans h2) (hpr x h1).1, ?_⟩
  have natStarIdentityGt := (differentiableAtInProof submoduleMatrix_46 (smoothInProof hC) hF' hU).hasFDerivAt
  have dp := (differentiableAtInProof submoduleMatrix_46 (smoothInProof hC) hp hU).hasFDerivAt
  have hHasFDerivAtIdentity_2 : HasFDerivAt (fun x => (x, r x)) ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ r x)) x :=
    (hasFDerivAt_id x).prodMk (hr x h1).hasFDerivAt
  have hAddBound_20 := hC.1.mem_nhds h1
  have e1 := ((natStarIdentityGt.comp x hHasFDerivAtIdentity_2).congr_of_eventuallyEq (f₁ := F) (mem_of_superset hAddBound_20 he)).fderiv
  have e2 := ((dp.comp x hHasFDerivAtIdentity_2).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset hAddBound_20 fun y hy => (hpr y hy).1.symm)).unique (hasFDerivAt_const 0 x)
  have e3Impl : fderiv ℝ (fun y => p (x, y)) (r x) = _ :=
    (HasFDerivAt.comp (r x) (f := fun y : ℂ => (x, y)) dp (hasFDerivAt_prodMk_right x _)).fderiv
  have hinj : Function.Injective (fderiv ℝ (fun q => (F' q, p q)) (x, r x)) := by
    rw [(natStarIdentityGt.prodMk dp).fderiv, injective_iff_map_eq_zero]
    rintro ⟨z, y⟩ hζ
    have k1Impl : fderiv ℝ p (x, r x) (z, fderiv ℝ r x z) = 0 := DFunLike.congr_fun e2 z
    have k2Impl : fderiv ℝ p (x, r x) (z, y) = 0 := congrArg Prod.snd hζ
    rw [show (z, y) = (z, fderiv ℝ r x z) + (0, y - fderiv ℝ r x z) by simp, map_add, k1Impl,
      zero_add] at k2Impl
    have k4 : y = fderiv ℝ r x z := sub_eq_zero.1 ((hpr x h1).2.1 (by rw [e3Impl, map_zero]; exact k2Impl))
    have k5 : z = 0 := h3.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [k4] at this
      exact this)
    rw [k4, k5, map_zero]; rfl
  have hV : finrank ℝ X = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap h3).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun q => (F' q, p q)) (x, r x)).toLinearMap)
    (by rw [finrank_prod, finrank_prod, hV])).1 hinj⟩

theorem addGt_75 {C : HasDerivAtCondition X} {b : ℕ → ℕ} {e : ℕ} (hC : SmoothImpl C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ContDiffOn ℝ 1 r C.U) (hp : AddSubmonoidNormedAddCommGroup (C.ext ℂ) e p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : NormedAddCommGroupNormedSpace_4 C b) : NormedAddCommGroupNormedSpace_4 (C.countableLeIntermediateField r) (fun M => b (M + e + 2)) := by
  intro M W _ _ _ hM V _ _ _ F hF Z hZImpl
  refine countableIntermediateField (C := C.ext W) (d := M + e + 2) (smoothInProof hC) (fun q => r q.1)
    (fun q => p (q.1.1, q.2)) (fun q hq => ((hr.differentiableOn one_ne_zero).differentiableAt
      (hC.1.mem_nhds hq.1)).comp q differentiableAt_fst) (fun l => .mono (d := e) (by omega) ?_)
    (fun q hq => hpr q.1 hq.1) (continuousLinearEquivProdAssoc hC h _ ℂ (by
      rw [finrank_prod, Complex.finrank_real_complex]; omega)) V F (fun l => .mono (d := M) (by omega) ?_) Z hZImpl
  · refine addSubmonoidGt (C := C.ext ℂ) (D := (C.ext W).ext ℂ) (fun q => (q.1.1, q.2))
      (fun q hq => ⟨hq.1.1, mem_univ _⟩) ?_ (hp l)
    rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  · refine polynomialLePow (C := (C.countableLeIntermediateField r).ext W) (C' := (C.ext W).countableLeIntermediateField fun q => r q.1) (fun _ hq => hq) ?_ (hF l)
    rintro _ (⟨_, (rfl | rfl | hg), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, hg, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))

theorem bijectiveFderiv_2 {f : ℂ → ℂ} {w y : ℂ} (h : HasDerivAt f w y) (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ f y) := by
  have : ⇑(fderiv ℝ f y) = fun z => z * w := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; funext z; simp
  rw [this]
  exact (Equiv.mulRight₀ w hw).bijective

theorem detLogGtAdd {C : HasDerivAtCondition X} {b : ℕ → ℕ} {e : ℕ} (hC : SmoothImpl C) {g : X → ℝ} (hg : addSubmonoidInProof C e g)
    (h : NormedAddCommGroupNormedSpace_4 C b) : NormedAddCommGroupNormedSpace_4 (C.detLog g) (fun M => b (M + e + 3)) := by
  have hL := smoothDetLog hC (contDiffOnInProof_2 hC hg)
  let expSym : HasDerivAtCondition X := ⟨(C.detLog g).U, C.G⟩
  have hS : SmoothImpl expSym := ⟨hL.1, fun f hf => hL.2 f (Or.inr hf)⟩
  have h1 : NormedAddCommGroupNormedSpace_4 expSym (fun M => b (1 * M)) := mulGt_32 (C := C) (D := expSym) id 1 le_rfl hC hL.1
    (fun _ hx => hx.1) (injOn_id _)
    (fun y _ => ⟨differentiableAt_id, by rw [fderiv_id]; exact Function.bijective_id⟩)
    (fun f hf => ⟨f, .gen hf, fun _ _ => rfl⟩) h
  have hg' : addSubmonoidInProof (expSym.ext ℂ) e (fun q => g q.1) :=
    addSubmonoidGt_2 (polynomialLePow (C := C) (C' := expSym) (fun _ hx => hx.1) (fun _ hf => hf) hg)
  have h2 := addGt_75 (e := e + 1) hS (fun x => (((g x)⁻¹ : ℝ) : ℂ)) (fun q => (g q.1 : ℂ) * q.2 - 1)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hL.2 _ (Or.inl rfl)))
    ((addSubmonoidIff _ _).2 ⟨.congr (fun q _ => by simp [sub_eq_add_neg])
        (.add (.mul hg' (.gen (Or.inr ⟨Complex.reCLM, rfl⟩))) (.mono (Nat.zero_le _) (.const (-1)))),
      .congr (fun q _ => by simp) (.mul hg' (.gen (Or.inr ⟨Complex.imCLM, rfl⟩)))⟩)
    (fun x hx => by
      have hx' : (g x : ℂ) ≠ 0 := by exact_mod_cast hx.2
      refine ⟨by simp [hx'], bijectiveFderiv_2 (w := g x) ?_ hx'⟩
      exact (((hasDerivAt_id _).const_mul (g x : ℂ)).sub_const 1).congr_deriv (mul_one _)) h1
  have e1 : (fun M => b (M + e + 3)) = fun M => b (1 * (M + (e + 1) + 2)) := by
    funext M; congr 1; omega
  rw [e1]
  refine memUnivInl (C := expSym.countableLeIntermediateField fun x => (((g x)⁻¹ : ℝ) : ℂ)) rfl ?_ h2
  rintro f (rfl | hf)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hf)

end ModularRelationBounds.K.CompContDiffOnImCLMTheory

namespace ModularRelationBounds.K

open CompContDiffOnImCLMTheory

theorem mulGt_7 : NormedAddCommGroupNormedSpace_5 := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun φ e he hC hD hm hi hφ hG h => mulGt_32 φ e he hC hD hm hi hφ hG h, continuousLinearEquivProdAssoc, continuousLinearMapInl, mulGt_70⟩

theorem addGt_104 : NormedAddCommGroupNormedSpace_19 := fun _ _ _ _ _ _ _ hC =>
  ⟨fun r p hr hp hpr h => addGt_75 hC r p hr hp hpr h, fun _ hg h => detLogGtAdd hC hg h,
    fun r _ _ _ _ _ hF => subst r hF⟩

end ModularRelationBounds.K

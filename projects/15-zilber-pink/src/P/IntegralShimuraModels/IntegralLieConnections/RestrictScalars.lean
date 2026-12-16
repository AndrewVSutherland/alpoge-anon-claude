import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.IntegralLieConnections
open LieAlgebra LieModule LieAlgebra.IsKilling LieSubalgebra Set

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem weightIsNonZero (b : (rootSystem H).Base) (α : b.support) : (α : Weight ℂ H L).IsNonZero := by
  obtain ⟨⟨α, hα⟩, -⟩ := α
  simpa using hα

theorem valueEqZero_1133 (b : (rootSystem H).Base) (e f : b.support → L)
    (univMembership_2 : ∀ α : b.support, e α ∈ rootSpace H α) (fMembership_4 : ∀ α : b.support, f α ∈ rootSpace H (-↑α))
    (i j : b.support) (hij : i ≠ j) : ⁅e i, f j⁆ = 0 := by
  set χ : H → ℂ := ⇑i.val.val - ⇑j.val.val with hχ
  suffices rootSpace H χ = ⊥ by
    have aux : ⁅e i, f j⁆ ∈ rootSpace H χ := by
      rw [hχ, sub_eq_add_neg]
      exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (univMembership_2 i) (fMembership_4 j)
    simpa [this] using aux
  replace hij : χ ≠ 0 := by contrapose hij; rw [hχ, sub_eq_zero] at hij; aesop
  have := b.sub_notMem_range_root i.property j.property
  simp only [rootSystem_root_apply, mem_range, Subtype.exists, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_prop, not_exists, not_and, ne_eq] at this
  contrapose! this
  exact ⟨⟨χ, this⟩, hij, LinearMap.ext fun x ↦ by simp [hχ]⟩

theorem rootSystemEqCartanMatrix (b : (rootSystem H).Base) (e : b.support → L)
    (univMembership_2 : ∀ α : b.support, e α ∈ rootSpace H α) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), e i⁆ = b.cartanMatrix i j • e i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (univMembership_2 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply]
  rfl

theorem rootSystemEqCartanMatrix_2 (b : (rootSystem H).Base) (f : b.support → L)
    (fMembership_4 : ∀ α : b.support, f α ∈ rootSpace H (-↑α)) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), f i⁆ = -b.cartanMatrix i j • f i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [neg_smul, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (fMembership_4 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply, Pi.neg_apply,
    neg_smul]
  rfl

theorem rootSystemEqZero (b : (rootSystem H).Base) (i j : b.support) :
    ⁅(((rootSystem H).coroot i : H) : L), (((rootSystem H).coroot j : H) : L)⁆ = 0 := by
  simp [← LieSubalgebra.coe_bracket, trivial_lie_zero]

theorem linearIndependentGtRootSystem (b : (rootSystem H).Base) :
    LinearIndependent ℂ (fun i : b.support => (((rootSystem H).coroot i : H) : L)) :=
  b.linearIndepOn_coroot.map_injOn H.incl.toLinearMap (by simp)

theorem valueNeZero_376 (α β : Weight ℂ H L) (hα : α.IsNonZero) (hβ : β.IsNonZero)
    (hNeInProof : rootSpace H ((α : H → ℂ) + β) ≠ ⊥) {a x : L} (ha : a ∈ rootSpace H α) (ha0 : a ≠ 0)
    (hx : x ∈ rootSpace H β) (hx0 : x ≠ 0) : ⁅a, x⁆ ≠ 0 := by
  obtain ⟨a', ha', b', hb', hab⟩ := exists_mem_rootSpace_lie_ne_zero hα hNeInProof
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, t • a = a' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span α hα a ha0 ha])
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, s • x = b' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span β hβ x hx0 hx])
  intro h0; apply hab; rw [smul_lie, lie_smul, h0, smul_zero, smul_zero]

abbrev restrictScalarsInProof_3 (L : Type) [LieRing L] [LieAlgebra ℂ L] : RestrictScalars ℚ ℂ L ≃+ L :=
  RestrictScalars.addEquiv ℚ ℂ L

theorem restrictScalarsIdentity_2 (q : ℚ) (x : RestrictScalars ℚ ℂ L) :
    restrictScalarsInProof_3 L (q • x) = (q : ℂ) • restrictScalarsInProof_3 L x := by
  first
  | (rw [RestrictScalars.addEquiv_map_smul]; simp)
  | rfl
  | simp [RestrictScalars.smul_def]

set_option maxHeartbeats 1000000 in
theorem existsLieSubalgebraRestrictScalars (b : (rootSystem H).Base) :
    ∃ V : LieSubalgebra ℚ (RestrictScalars ℚ ℂ L),
      (∀ x : L, (restrictScalarsInProof_3 L).symm x ∈ V → x ∈ H →
        ∃ c : b.support → ℚ, x = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L)) ∧
      (∀ α : H.root, ∃ x : L, (restrictScalarsInProof_3 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) := by
  have nz := weightIsNonZero b
  choose h e f ef_sl2 univMembership_2 fMembership_4 using fun α ↦ exists_isSl2Triple_of_weight_isNonZero (nz α)
  have hSupportEqRootSystem (i : b.support) : h i = (rootSystem H).coroot i :=
    (ef_sl2 i).h_eq_coroot (nz i) (univMembership_2 i) (fMembership_4 i)
  simp_rw [hSupportEqRootSystem] at ef_sl2
  let S : Set (RestrictScalars ℚ ℂ L) :=
    range (fun i => (restrictScalarsInProof_3 L).symm (e i)) ∪ range (fun i => (restrictScalarsInProof_3 L).symm (f i))
  let V := lieSpan ℚ (RestrictScalars ℚ ℂ L) S
  have eVImpl : ∀ i, (restrictScalarsInProof_3 L).symm (e i) ∈ V := fun i => subset_lieSpan (mem_union_left _ ⟨i, rfl⟩)
  have fVImpl : ∀ i, (restrictScalarsInProof_3 L).symm (f i) ∈ V := fun i => subset_lieSpan (mem_union_right _ ⟨i, rfl⟩)
  have hV : ∀ i : b.support, (restrictScalarsInProof_3 L).symm (((rootSystem H).coroot i : H) : L) ∈ V := by
    intro i
    have := V.lie_mem (eVImpl i) (fVImpl i)
    rw [← (ef_sl2 i).lie_e_f]
    exact this
  let hq : b.support → V := fun i => ⟨_, hV i⟩
  let eq' : b.support → V := fun i => ⟨_, eVImpl i⟩
  let algebraMapIdentity_5 : b.support → V := fun i => ⟨_, fVImpl i⟩
  have hspanImpl : lieSpan ℚ V (range eq' ∪ range algebraMapIdentity_5) = ⊤ := by
    have hpre : range eq' ∪ range algebraMapIdentity_5 = ((↑) : V → RestrictScalars ℚ ℂ L) ⁻¹' S := by
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_preimage, S]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact Or.inl ⟨i, Subtype.ext hi⟩
        · exact Or.inr ⟨i, Subtype.ext hi⟩
    rw [hpre]; exact lieSpan_lieSpan_coe_preimage
  have linearIndependentInProof_54 : LinearIndependent ℚ (fun i : b.support => (restrictScalarsInProof_3 L).symm (((rootSystem H).coroot i : H) : L)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have h1 := congrArg (restrictScalarsInProof_3 L) hg
    rw [map_sum, map_zero] at h1
    simp only [restrictScalarsIdentity_2, AddEquiv.apply_symm_apply] at h1
    have := Fintype.linearIndependent_iff.mp (linearIndependentGtRootSystem b) (fun j => (g j : ℂ)) h1 i
    exact_mod_cast this
  have hli : LinearIndependent ℚ hq :=
    LinearIndependent.of_comp V.incl.toLinearMap linearIndependentInProof_54
  have hslImpl : ∀ i, IsSl2Triple (hq i) (eq' i) (algebraMapIdentity_5 i) := fun i =>
    { h_ne_zero := fun h0 => (ef_sl2 i).h_ne_zero (by
        have := congrArg (fun x : V => restrictScalarsInProof_3 L (x : RestrictScalars ℚ ℂ L)) h0
        exact this)
      lie_e_f := Subtype.ext (ef_sl2 i).lie_e_f
      lie_h_e_nsmul := Subtype.ext (ef_sl2 i).lie_h_e_nsmul
      lie_h_f_nsmul := Subtype.ext (ef_sl2 i).lie_h_f_nsmul }
  let TrdegGeneralTypeCondition : LieSubalgebra ℚ V := lieSpan ℚ V (range hq)
  let rulesImpl : LieAlgebra.Basis b.support TrdegGeneralTypeCondition :=
    { A := b.cartanMatrix
      h := hq
      e := eq'
      f := algebraMapIdentity_5
      cartan_eq_lieSpan := rfl
      span_ef := hspanImpl
      linInd := hli
      nondegen := b.cartanMatrix_nondegenerate
      sl2 := hslImpl
      lie_h_h := fun i j => Subtype.ext (rootSystemEqZero b i j)
      lie_h_e := fun i j => Subtype.ext (rootSystemEqCartanMatrix b e univMembership_2 i j)
      lie_h_f := fun i j => Subtype.ext (rootSystemEqCartanMatrix_2 b f fMembership_4 i j)
      lie_e_f_ne := fun i j hij => Subtype.ext (valueEqZero_1133 b e f univMembership_2 fMembership_4 i j hij) }
  refine ⟨V, ?_, ?_⟩
  · intro x hxV hxH
    have mvPolynomialEval_43 : ∀ y : V, y ∈ TrdegGeneralTypeCondition → restrictScalarsInProof_3 L (y : RestrictScalars ℚ ℂ L) ∈ H := by
      intro y hy
      induction hy using lieSpan_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ((rootSystem H).coroot i).2
      | zero => exact H.zero_mem
      | add y z _ _ hy hz => exact H.add_mem hy hz
      | smul q y _ hy =>
        show restrictScalarsInProof_3 L (q • (y : RestrictScalars ℚ ℂ L)) ∈ H
        rw [restrictScalarsIdentity_2]; exact H.smul_mem _ hy
      | lie y z _ _ hy hz => exact H.lie_mem hy hz
    letI := rulesImpl.isLieAbelian_cartan
    have h0 : (⟨_, hxV⟩ : V) ∈ rootSpace TrdegGeneralTypeCondition (0 : TrdegGeneralTypeCondition → ℚ) := by
      rw [mem_genWeightSpace]
      intro y
      refine ⟨1, ?_⟩
      simp only [pow_one, Pi.zero_apply, zero_smul, sub_zero, LieModule.toEnd_apply_apply]
      apply Subtype.ext
      have hy := mvPolynomialEval_43 y.1 y.2
      have : ⁅(⟨_, hy⟩ : H), (⟨x, hxH⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have h5 := congrArg Subtype.val this
      exact h5
    have hc1 : TrdegGeneralTypeCondition.toLieSubmodule = rootSpace TrdegGeneralTypeCondition 0 := rulesImpl.cartan_eq
    have hc2Impl : (TrdegGeneralTypeCondition : Submodule ℚ V) = Submodule.span ℚ (range hq) := rulesImpl.coe_cartan_eq_span
    have h1 : (⟨_, hxV⟩ : V) ∈ TrdegGeneralTypeCondition := by rw [← hc1] at h0; exact h0
    have h2 : (⟨_, hxV⟩ : V) ∈ Submodule.span ℚ (range hq) := by rw [← hc2Impl]; exact h1
    have hSubmoduleBound_3 : ∀ v ∈ Submodule.span ℚ (range hq), ∃ c : b.support → ℚ,
        restrictScalarsInProof_3 L (v : RestrictScalars ℚ ℂ L) = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) := by
      intro v hvImpl
      induction hvImpl using Submodule.span_induction with
      | mem v hvImpl =>
        obtain ⟨i, rfl⟩ := hvImpl
        classical
        refine ⟨Pi.single i 1, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, Rat.cast_one, one_smul]; rfl
        · intro j _ hj; simp [Pi.single_apply, hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | zero => exact ⟨0, by show restrictScalarsInProof_3 L 0 = _; simp⟩
      | add v w _ _ hvImpl hw =>
        obtain ⟨c, hc⟩ := hvImpl
        obtain ⟨d, hd⟩ := hw
        refine ⟨c + d, ?_⟩
        show restrictScalarsInProof_3 L ((v : RestrictScalars ℚ ℂ L) + (w : RestrictScalars ℚ ℂ L)) = _
        rw [map_add, hc, hd, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Rat.cast_add, add_smul]
      | smul q v _ hvImpl =>
        obtain ⟨c, hc⟩ := hvImpl
        refine ⟨q • c, ?_⟩
        show restrictScalarsInProof_3 L (q • (v : RestrictScalars ℚ ℂ L)) = _
        rw [restrictScalarsIdentity_2, hc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_smul]
    obtain ⟨c, hc⟩ := hSubmoduleBound_3 _ h2
    exact ⟨c, hc⟩
  · let pp : H.root → Prop := fun α =>
      (∃ x : L, (restrictScalarsInProof_3 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) ∧
        (∃ x : L, (restrictScalarsInProof_3 L).symm x ∈ V ∧ x ∈ rootSpace H (-(α.1 : H → ℂ)) ∧ x ≠ 0)
    have main : ∀ α : H.root, pp α := by
      intro α
      refine b.induction_add (p := pp) α ?_ ?_ ?_
      · intro i hi
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hx1, hx2, hx3⟩, ⟨y, hy1, hy2, hy3Impl⟩⟩ := hi
        have hneg : (((rootSystem H).reflectionPerm i i).1 : H → ℂ) = -((i.1 : Weight ℂ H L) : H → ℂ) := by
          have h1 : (rootSystem H).root ((rootSystem H).reflectionPerm i i) = -(rootSystem H).root i := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          funext u
          exact congrArg (fun φ : Module.Dual ℂ H => φ u) h1
        rw [hneg, neg_neg]
        exact ⟨⟨y, hy1, hy2, hy3Impl⟩, ⟨x, hx1, hx2, hx3⟩⟩
      · intro i hi
        let i' : b.support := ⟨i, hi⟩
        have a1 : e i' ∈ rootSpace H ((i.1 : Weight ℂ H L) : H → ℂ) := univMembership_2 i'
        have a2 : f i' ∈ rootSpace H (-((i.1 : Weight ℂ H L) : H → ℂ)) := fMembership_4 i'
        exact ⟨⟨e i', eVImpl i', a1, (ef_sl2 i').e_ne_zero⟩, ⟨f i', fVImpl i', a2, (ef_sl2 i').f_ne_zero⟩⟩
      · intro i j k hk hi hj
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hxV, hx, hx0⟩, ⟨y, hyV, hy, hy0⟩⟩ := hi
        let j' : b.support := ⟨j, hj⟩
        have hWeightEqIsNonZeroCoeRoot_2 : (i.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root i
        have hWeightEqIsNonZeroCoeRoot : (j.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root j
        have hk' : (k.1 : H → ℂ) = (j.1 : H → ℂ) + (i.1 : H → ℂ) := by
          funext u
          have := DFunLike.congr_fun hk u
          simp only [LinearMap.add_apply] at this
          show (k.1 : H → ℂ) u = (j.1 : H → ℂ) u + (i.1 : H → ℂ) u
          rw [add_comm]; exact this
        have hNeInProof : rootSpace H ((j.1 : H → ℂ) + (i.1 : H → ℂ)) ≠ ⊥ := by
          rw [← hk']; exact k.1.genWeightSpace_ne_bot
        have hz0Impl := valueNeZero_376 j.1 i.1 hWeightEqIsNonZeroCoeRoot hWeightEqIsNonZeroCoeRoot_2 hNeInProof (univMembership_2 j') (ef_sl2 j').e_ne_zero hx hx0
        have hmem : ⁅e j', x⁆ ∈ rootSpace H (k.1 : H → ℂ) := by
          rw [hk']; exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (univMembership_2 j') hx
        have hsum : ((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ) =
            ((-k.1 : Weight ℂ H L) : H → ℂ) := by
          rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg, hk', neg_add]
        have hne' : rootSpace H (((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ)) ≠ ⊥ := by
          rw [hsum]; exact (-k.1).genWeightSpace_ne_bot
        have hLogEqBy_6 := valueNeZero_376 (-j.1) (-i.1) hWeightEqIsNonZeroCoeRoot.neg hWeightEqIsNonZeroCoeRoot_2.neg hne'
          (by rw [Weight.coe_neg]; exact fMembership_4 j') (ef_sl2 j').f_ne_zero
          (by rw [Weight.coe_neg]; exact hy) hy0
        have hmemImpl : ⁅f j', y⁆ ∈ rootSpace H (-(k.1 : H → ℂ)) := by
          have := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (fMembership_4 j') hy
          rw [hk', neg_add]; exact this
        exact ⟨⟨_, V.lie_mem (eVImpl j') hxV, hmem, hz0Impl⟩, ⟨_, V.lie_mem (fVImpl j') hyV, hmemImpl, hLogEqBy_6⟩⟩
    exact fun α => (main α).1


theorem tEqQ (b : (rootSystem H).Base) (u v : L) (t : ℂ)
    (hu : ∃ c : b.support → ℚ, u = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (hvImpl : ∃ c : b.support → ℚ, v = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (hu0 : u ≠ 0) (htv : v = t • u) : ∃ q : ℚ, t = q := by
  obtain ⟨isUnitComap, hcu⟩ := hu
  obtain ⟨comapIffValuation, hcvImpl⟩ := hvImpl
  have hsum : ∑ i, ((comapIffValuation i : ℂ) - t * isUnitComap i) • (((rootSystem H).coroot i : H) : L) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hcu, ← hcvImpl]
    rw [htv, sub_self]
  have hlinImpl := Fintype.linearIndependent_iff.mp (linearIndependentGtRootSystem b) _ hsum
  obtain ⟨i, hi⟩ : ∃ i, isUnitComap i ≠ 0 := by
    by_contra hNeInProof
    simp only [ne_eq, not_exists, not_not] at hNeInProof
    apply hu0
    rw [hcu]; simp [hNeInProof]
  have hci : (isUnitComap i : ℂ) ≠ 0 := by exact_mod_cast hi
  refine ⟨comapIffValuation i / isUnitComap i, ?_⟩
  rw [Rat.cast_div, eq_div_iff hci]
  linear_combination -(hlinImpl i)

end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]

theorem existsLieSubalgebraRoot (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ e : ↥(LieSubalgebra.root (H := H)) → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : ↥(LieSubalgebra.root (H := H)), (γ.1 : H → ℂ) = α.1 + β.1 →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : ↥(LieSubalgebra.root (H := H)), (β.1 : H → ℂ) = -(α.1 : H → ℂ) →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L) := by
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  obtain ⟨V, hH, hR⟩ := existsLieSubalgebraRestrictScalars b
  choose e heVImpl he heN using hR
  have hnz : ∀ α : H.root, (α.1 : Weight ℂ H L).IsNonZero := fun α => H.isNonZero_coe_root α
  have hAlgebraMapIdentity_28 : ∀ α : H.root, ((coroot α.1 : H) : L) ≠ 0 := by
    intro α h0
    have : coroot α.1 = 0 := Subtype.ext h0
    exact hnz α (coroot_eq_zero_iff.mp this)
  have hElimEqSubsetSpan : ∀ (x y : L) (γ : H → ℂ), x ∈ rootSpace H γ → y ∈ rootSpace H (-γ) → ⁅x, y⁆ ∈ H := by
    intro x y γ hx hy
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
    have h2 : ⁅x, y⁆ ∈ rootSpace H (0 : H → ℂ) := by rw [← add_neg_cancel γ]; exact h1
    rw [rootSpace_zero_eq] at h2
    exact h2
  have hne0 : ∀ α : H.root, rootSpace H (0 : H → ℂ) ≠ ⊥ := by
    intro α h0
    have h1 : ((coroot α.1 : H) : L) ∈ rootSpace H (0 : H → ℂ) := by
      rw [rootSpace_zero_eq]; exact (coroot α.1).2
    rw [h0] at h1
    exact hAlgebraMapIdentity_28 α ((LieSubmodule.mem_bot _).mp h1)
  have hneg : ∀ α : H.root, ∃ δ : H.root, (δ.1 : H → ℂ) = -(α.1 : H → ℂ) := fun α =>
    ⟨⟨-α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnz α).neg⟩⟩, Weight.coe_neg⟩
  refine ⟨e, fun α => ⟨he α, heN α⟩, ?_, ?_⟩
  · intro α β γ hγ
    have hmem : ⁅e α, e β⁆ ∈ rootSpace H (γ.1 : H → ℂ) := by
      rw [hγ]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace (he α) (he β)
    have hspImpl := toSubmodule_rootSpace_eq_span γ.1 (hnz γ) (e γ) (heN γ) (he γ)
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t • e γ = ⁅e α, e β⁆ :=
      Submodule.mem_span_singleton.mp (by rw [← hspImpl]; exact hmem)
    obtain ⟨δ, hδ⟩ := hneg γ
    have hInlIdentity_5 : e δ ∈ rootSpace H (-(γ.1 : H → ℂ)) := by rw [← hδ]; exact he δ
    have hNeInProof : rootSpace H ((γ.1 : H → ℂ) + (δ.1 : H → ℂ)) ≠ ⊥ := by
      rw [hδ, add_neg_cancel]; exact hne0 γ
    have hu0 : ⁅e γ, e δ⁆ ≠ 0 :=
      valueNeZero_376 γ.1 δ.1 (hnz γ) (hnz δ) hNeInProof (he γ) (heN γ) (he δ) (heN δ)
    have huH : ⁅e γ, e δ⁆ ∈ H := hElimEqSubsetSpan _ _ _ (he γ) hInlIdentity_5
    have hvH : ⁅⁅e α, e β⁆, e δ⁆ ∈ H := hElimEqSubsetSpan _ _ _ hmem hInlIdentity_5
    have huV : (restrictScalarsInProof_3 L).symm ⁅e γ, e δ⁆ ∈ V := V.lie_mem (heVImpl γ) (heVImpl δ)
    have submoduleMatrix_217 : (restrictScalarsInProof_3 L).symm ⁅⁅e α, e β⁆, e δ⁆ ∈ V :=
      V.lie_mem (V.lie_mem (heVImpl α) (heVImpl β)) (heVImpl δ)
    obtain ⟨q, hq⟩ := tEqQ b _ _ t (hH _ huV huH) (hH _ submoduleMatrix_217 hvH) hu0 (by rw [← ht, smul_lie])
    exact ⟨q, by rw [← ht, hq]⟩
  · intro α β hβ
    have hMulBound_34 : e β ∈ rootSpace H (-(α.1 : H → ℂ)) := by rw [← hβ]; exact he β
    have hw : ⁅e α, e β⁆ ∈ H := hElimEqSubsetSpan _ _ _ (he α) hMulBound_34
    have hcs : (⟨_, hw⟩ : H) ∈ corootSpace (α.1 : H → ℂ) :=
      (mem_corootSpace _).mpr (Submodule.subset_span ⟨e α, he α, e β, hMulBound_34, rfl⟩)
    have hcs' : (⟨_, hw⟩ : H) ∈ (ℂ ∙ coroot α.1) := by
      rw [← coe_corootSpace_eq_span_singleton]; exact hcs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hcs'
    have ht' : ⁅e α, e β⁆ = t • ((coroot α.1 : H) : L) := by
      have := congrArg Subtype.val ht
      exact this.symm
    have submoduleMatrix_217 : (restrictScalarsInProof_3 L).symm ⁅e α, e β⁆ ∈ V := V.lie_mem (heVImpl α) (heVImpl β)
    have hSupport_3 : ∃ c : b.support → ℚ,
        ((coroot α.1 : H) : L) = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) := by
      obtain ⟨c, hc⟩ : ∃ c : b.support → ℤ, ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) =
          ((coroot α.1 : H) : L) := by
        have h1 := b.coroot_mem_span_int α
        rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h1
        obtain ⟨c, hc⟩ := h1
        refine ⟨c, ?_⟩
        rw [← rootSystem_coroot_apply, ← hc]
        simp [Int.cast_smul_eq_zsmul]
      exact ⟨fun i => (c i : ℚ), by rw [← hc]; simp⟩
    obtain ⟨q, hq⟩ := tEqQ b _ _ t hSupport_3 (hH _ submoduleMatrix_217 hw) (hAlgebraMapIdentity_28 α) ht'
    exact ⟨q, by rw [ht', hq]⟩

end

end PureShimura.IntegralLieConnections

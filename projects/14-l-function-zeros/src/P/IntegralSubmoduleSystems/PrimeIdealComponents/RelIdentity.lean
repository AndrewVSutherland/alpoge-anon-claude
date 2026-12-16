module
public import P.IntegralSubmoduleSystems.ScalarRestriction.SIdentity2
public import P.Framework.GaussianModels.StepRankIntegrals.RangeGtRel
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity2
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : ClosedSubmoduleSystem) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem powDvdMatrix_3 {P N : ℕ} {a b : O} (h : a - b ∈ Ideal.span {(P : O) ^ N}) (k i : κ × D) :
    ((P : ℤ) ^ N) ∣ idealMemAdjoin ω (a • (1 : Matrix κ κ O)) k i - idealMemAdjoin ω (b • (1 : Matrix κ κ O)) k i := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
  refine ⟨ω.repr (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) k.2, ?_⟩
  simp only [idealMemAdjoin, Matrix.smul_apply, smul_eq_mul]
  rw [← Finsupp.sub_apply, ← map_sub, ← sub_mul, ← sub_mul, ← hd]
  have e : d * (P : O) ^ N * (1 : Matrix κ κ O) k.1 i.1 * ω i.2
      = ((P : ℤ) ^ N) • (d * (1 : Matrix κ κ O) k.1 i.1 * ω i.2) := by
    rw [zsmul_eq_mul]; push_cast; ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

theorem submoduleSystemSubLe_6 (a : O) {S S' : T.Sub (κ × D)} (h : S ≤ S') : subInProof_36 T ω a S ≤ subInProof_36 T ω a S' :=
  SubmoduleSystem.Sub.monoIdentity _ h

theorem submoduleSystemSubEq_4 (a : O) (S S' : T.Sub (κ × D)) :
    subInProof_36 T ω a (S ⊔ S') = subInProof_36 T ω a S ⊔ subInProof_36 T ω a S' :=
  SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _

theorem botIdentity_38 (S : T.Sub (κ × D)) : subInProof_36 T ω (0 : O) S = ⊥ := by
  have e : idealMemAdjoin ω ((0 : O) • (1 : Matrix κ κ O)) = 0 := by
    ext p q; simp [idealMemAdjoin]
  simp only [subInProof_36, subInProof_33, e, SubmoduleSystem.Sub.matrixEqBot]

theorem mulIdentity_785 (a b : O) (S : T.Sub (κ × D)) :
    subInProof_36 T ω a (subInProof_36 T ω b S) = subInProof_36 T ω (a * b) S := by
  classical
  have e : idealMemAdjoin ω (a • (1 : Matrix κ κ O)) * idealMemAdjoin ω (b • (1 : Matrix κ κ O)) = idealMemAdjoin ω ((a * b) • (1 : Matrix κ κ O)) := by
    rw [← polynomialIdentity_5, Matrix.smul_mul, Matrix.one_mul, smul_smul]
  simp only [subInProof_36, subInProof_33, SubmoduleSystem.Sub.hIdentity, e]

theorem xBound_14 (a b : O) (hab : a + b = 1) (X : T.Sub (κ × D)) :
    X ≤ subInProof_36 T ω a X ⊔ subInProof_36 T ω b X := by
  classical
  have h1 : idealMemAdjoin ω (a • (1 : Matrix κ κ O)) + idealMemAdjoin ω (b • (1 : Matrix κ κ O)) = 1 := by
    rw [← dimInProof_7, ← add_smul, hab, one_smul, matrixEqOne_12]
  rw [SubmoduleSystem.Sub.xMembership_4]
  intro x hx
  refine SubmoduleSystem.Sub.addIff_3.mpr ⟨_, SubmoduleSystem.Sub.specIffTop.mpr ⟨x, hx, rfl⟩, _, SubmoduleSystem.Sub.specIffTop.mpr ⟨x, hx, rfl⟩, ?_⟩
  letI : Module ℤ T.W := T.mod
  rw [← arithmeticActionIdentity_5, h1, arithmeticActionEqEval]

theorem padicValIntEqN_2 (P : Nat.Primes) (N : ℕ) :
    padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ N) = N := by
  haveI := Fact.mk P.2
  simp [padicValInt, Int.natAbs_pow, padicValNat.prime_pow]

theorem subGt_19 {P : ℕ} {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε) : IdealSpanCondition_2 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · convert (hε N).1 using 1; ring
  · convert neg_mem (hε N).2 using 1; ring

theorem leAntisymmLeInfEq_2 {ι : Type} [Fintype ι] {X Z : T.Sub ι} (Y : T.Sub ι) (h : X ≤ Z) :
    (X ⊔ Y) ⊓ Z = X ⊔ (Y ⊓ Z) := by
  refine le_antisymm ?_ (le_inf (sup_le_sup_left inf_le_left _) (sup_le h inf_le_right))
  rw [SubmoduleSystem.Sub.xMembership_4]
  intro x hx
  obtain ⟨hxy, hz⟩ := SubmoduleSystem.Sub.iffIff.mp hx
  obtain ⟨a, ha, b, hb, rfl⟩ := SubmoduleSystem.Sub.addIff_3.mp hxy
  have hKMemSpan : b ∈ Z.1 := by
    have := sub_mem hz ((SubmoduleSystem.Sub.xMembership_4.mp h) a ha)
    rwa [add_sub_cancel_left] at this
  exact SubmoduleSystem.Sub.addIff_3.mpr ⟨a, ha, b, SubmoduleSystem.Sub.iffIff.mpr ⟨hb, hKMemSpan⟩, rfl⟩

theorem leSupLeftMulIdentityLe {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {η : ℕ → O}
    {v : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hvImpl : SubCondition T ω η v) (a : O) (N : ℕ)
    (h : a * η N ∈ Ideal.span {((P : ℕ) : O) ^ N}) :
    subInProof_36 T ω a (v κ) ≤ T.scale N (T.o.pow (κ × D)) := by
  have h1 : v κ ≤ subInProof_36 T ω (η N) (T.o.pow (κ × D)) ⊔ T.scale N (T.o.pow (κ × D)) := by
    rw [← ((hvImpl κ).2 N)]; exact le_sup_left
  refine (submoduleSystemSubLe_6 T ω a h1).trans ?_
  rw [submoduleSystemSubEq_4, mulIdentity_785]
  refine sup_le ?_ (StrictSupLeSupRightTheory.supEqRightSubmoduleSystemLe (T := T) (N : ℝ) (idealMemAdjoin ω (a • (1 : Matrix κ κ O))))
  have h2 := PadicValIntPureTheory.padicValIntBound (T := T) hT (c := ((P : ℕ) : ℤ) ^ N)
    (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero))
    (t := idealMemAdjoin ω ((a * η N) • (1 : Matrix κ κ O))) (t' := idealMemAdjoin ω ((0 : O) • (1 : Matrix κ κ O)))
    (fun k i => powDvdMatrix_3 ω (by rwa [sub_zero]) k i) (le_refl (T.o.pow (κ × D)))
  rw [padicValIntEqN_2] at h2
  refine h2.trans (sup_le ?_ le_rfl)
  have h3 := botIdentity_38 T ω (T.o.pow (κ × D))
  simp only [subInProof_36, subInProof_33] at h3
  rw [h3]
  exact bot_le

theorem sBound_26 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {η η' : ℕ → O}
    (hsum : ∀ N, η N + η' N = 1) (hprodImpl : ∀ N, η N * η' N ∈ Ideal.span {((P : ℕ) : O) ^ N})
    {v v' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hvImpl : SubCondition T ω η v)
    (hv' : SubCondition T ω η' v') (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSMembership_2 : SubCondition_2 T ω S) :
    (S ⊔ v' κ) ⊓ v κ ≤ S := by
  have hmem : (S ⊔ v' κ) ⊓ v κ ∈ T.C (κ × D) :=
    (T.C _).inf_mem ((T.C _).sup_mem hS (hv' κ).1) (hvImpl κ).1
  refine ClosedSubmoduleSystem.sBound hmem hS fun N => ?_
  refine (xBound_14 T ω (η N) (η' N) (hsum N) _).trans (sup_le ?_ ?_)
  · refine (submoduleSystemSubLe_6 T ω _ inf_le_left).trans ?_
    rw [submoduleSystemSubEq_4]
    exact sup_le_sup (hSMembership_2 _) (leSupLeftMulIdentityLe T ω hT hv' _ N (hprodImpl N))
  · exact ((submoduleSystemSubLe_6 T ω _ inf_le_right).trans
      (leSupLeftMulIdentityLe T ω hT hvImpl _ N (by rw [mul_comm]; exact hprodImpl N))).trans le_sup_right

theorem coeffEqSupport_2 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u')
    (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSMembership_2 : SubCondition_2 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    S = (S ⊓ u κ) ⊔ (S ⊓ u' κ) := by
  have p1 : ∀ N, ε N * (1 - ε N) ∈ Ideal.span {((P : ℕ) : O) ^ N} := fun N => by
    convert neg_mem (hε N).1 using 1; ring
  have hA := sBound_26 T ω hT (η := ε) (η' := fun N => 1 - ε N)
    (fun N => add_sub_cancel _ _) p1 hu hu' S hS hSMembership_2
  have hB := sBound_26 T ω hT (η := fun N => 1 - ε N) (η' := ε)
    (fun N => sub_add_cancel _ _) (fun N => by rw [mul_comm]; exact p1 N) hu' hu S hS hSMembership_2
  have hc : (u κ ⊔ u' κ).1 = (T.o.pow (κ × D)).1 :=
    congrArg Subtype.val (botIdentity_9 T ω hT hε hu hu' (κ := κ)).1
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  rw [SubmoduleSystem.Sub.xMembership_4]
  intro x hx
  have hxo : x ∈ (u κ ⊔ u' κ).1 := by
    rw [hc]; exact hSo hx
  obtain ⟨y, hy, z, hz, rfl⟩ := SubmoduleSystem.Sub.addIff_3.mp hxo
  have hyS : y ∈ S.1 := hA (SubmoduleSystem.Sub.iffIff.mpr
    ⟨SubmoduleSystem.Sub.addIff_3.mpr ⟨y + z, hx, -z, neg_mem hz, by abel⟩, hy⟩)
  have hCoeffMemS : z ∈ S.1 := hB (SubmoduleSystem.Sub.iffIff.mpr
    ⟨SubmoduleSystem.Sub.addIff_3.mpr ⟨y + z, hx, -y, neg_mem hy, by abel⟩, hz⟩)
  exact SubmoduleSystem.Sub.addIff_3.mpr ⟨y, SubmoduleSystem.Sub.iffIff.mpr ⟨hyS, hy⟩, z, SubmoduleSystem.Sub.iffIff.mpr ⟨hCoeffMemS, hz⟩, rfl⟩

theorem supAssocSupEqRightEq {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSMembership_2 : SubCondition_2 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (infLeRightInProof : SubCondition_2 T ω S') (hLe_115 : S' ≤ T.o.pow (κ × D)) :
    (S ⊔ S') ⊓ u κ = (S ⊓ u κ) ⊔ (S' ⊓ u κ) := by
  have hc := botIdentity_9 T ω hT hε hu hu' (κ := κ)
  have e1 := coeffEqSupport_2 T ω hT hε hu hu' S hS hSMembership_2 hSo
  have e2 := coeffEqSupport_2 T ω hT hε hu hu' S' hS' infLeRightInProof hLe_115
  have hX : (S ⊓ u κ) ⊔ (S' ⊓ u κ) ≤ u κ := sup_le inf_le_right inf_le_right
  have hY : ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) ⊓ u κ = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ (sup_le inf_le_right inf_le_right)).trans
      (le_of_eq (by rw [inf_comm, hc.2])))
  have e3Impl : S ⊔ S' = ((S ⊓ u κ) ⊔ (S' ⊓ u κ)) ⊔ ((S ⊓ u' κ) ⊔ (S' ⊓ u' κ)) := by
    conv_lhs => rw [e1, e2]
    exact sup_sup_sup_comm _ _ _ _
  rw [e3Impl, leAntisymmLeInfEq_2 T _ hX, hY, sup_bot_eq]

theorem huSubmoduleSystemEq_2 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u')
    (t : Matrix κ' κ O) (S : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSMembership_2 : SubCondition_2 T ω S) (hSo : S ≤ T.o.pow (κ × D)) :
    subInProof_33 T ω t S ⊓ u κ' = subInProof_33 T ω t (S ⊓ u κ) := by
  have hc := botIdentity_9 T ω hT hε hu hu' (κ := κ')
  have e1 := coeffEqSupport_2 T ω hT hε hu hu' S hS hSMembership_2 hSo
  have hX : subInProof_33 T ω t (S ⊓ u κ) ≤ u κ' :=
    (SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (isPrimeLe T ω hT hε hu t)
  have hY : subInProof_33 T ω t (S ⊓ u' κ) ≤ u' κ' :=
    (SubmoduleSystem.Sub.monoIdentity _ inf_le_right).trans (isPrimeLe T ω hT (subGt_19 hε) hu' t)
  have e2 : subInProof_33 T ω t S = subInProof_33 T ω t (S ⊓ u κ) ⊔ subInProof_33 T ω t (S ⊓ u' κ) := by
    conv_lhs => rw [e1]
    exact SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _
  have e3Impl : subInProof_33 T ω t (S ⊓ u' κ) ⊓ u κ' = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_right _ hY).trans (le_of_eq (by rw [inf_comm, hc.2])))
  rw [e2, leAntisymmLeInfEq_2 T _ hX, e3Impl, sup_bot_eq]

theorem relIdentity_97 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSMembership_2 : SubCondition_2 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (infLeRightInProof : SubCondition_2 T ω S') (hLe_115 : S' ≤ T.o.pow (κ × D)) (hle : S' ≤ S) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hc := (botIdentity_9 T ω hT hε hu hu' (κ := κ)).2
  have disjointCen : ∀ {A B : T.Sub (κ × D)}, A ≤ u κ → B ≤ u' κ → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr ((inf_le_inf hA hB).trans (le_of_eq hc))
  have ecInProof_2 : S' ⊓ u κ ≤ S ⊓ u κ := inf_le_inf_right _ hle
  have ecInProof_3 : S' ⊓ u' κ ≤ S ⊓ u' κ := inf_le_inf_right _ hle
  have hInfCommIdentity : (S ⊓ u' κ) ⊓ (S ⊓ u κ) = ⊥ := by rw [inf_comm]; exact disjointCen inf_le_right inf_le_right
  have hDisjointCenIdentity : (S' ⊓ u κ) ⊓ (S ⊓ u' κ) = ⊥ := disjointCen inf_le_right inf_le_right
  have e1 := coeffEqSupport_2 T ω hT hε hu hu' S hS hSMembership_2 hSo
  have e2 := coeffEqSupport_2 T ω hT hε hu hu' S' hS' infLeRightInProof hLe_115
  have a1 : (S ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u κ) ⊔ ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) := by
    rw [← sup_assoc, sup_eq_left.mpr ecInProof_2]
  have a2 : (S' ⊓ u κ) ⊔ (S ⊓ u' κ) = (S ⊓ u' κ) ⊔ ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
    rw [sup_left_comm, sup_eq_left.mpr ecInProof_3]
  have c1 : T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) = T.rel (S ⊓ u κ) (S' ⊓ u κ) := by
    rw [a1, RelAddEdistTheory.relIdentity]
    refine RelAddEdistTheory.relIdentity_3 _ ?_
    rw [inf_comm, leAntisymmLeInfEq_2 T _ ecInProof_2, hInfCommIdentity, sup_bot_eq, inf_eq_right.mpr ecInProof_2]
  have c2 : T.rel ((S' ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) =
      T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
    rw [a2, RelAddEdistTheory.relIdentity]
    refine RelAddEdistTheory.relIdentity_3 _ ?_
    rw [inf_comm, sup_comm, leAntisymmLeInfEq_2 T _ ecInProof_3, hDisjointCenIdentity, sup_bot_eq, inf_eq_right.mpr ecInProof_3]
  calc T.rel S S' = T.rel ((S ⊓ u κ) ⊔ (S ⊓ u' κ)) ((S' ⊓ u κ) ⊔ (S' ⊓ u' κ)) := by
        rw [← e1, ← e2]
    _ = _ := T.rel_add (sup_le_sup_left ecInProof_3 _) (sup_le_sup_right ecInProof_2 _)
    _ = _ := by rw [c1, c2]

theorem relIdentity_20 {P : Nat.Primes} (hT : T.SubmoduleSystemSubCondition P) {ε : ℕ → O} (hε : IdealSpanCondition_2 P ε)
    {u u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : SubCondition T ω ε u)
    (hu' : SubCondition T ω (fun N => 1 - ε N) u')
    (S S' : T.Sub (κ × D)) (hS : S ∈ T.C (κ × D)) (hSMembership_2 : SubCondition_2 T ω S) (hSo : S ≤ T.o.pow (κ × D))
    (hS' : S' ∈ T.C (κ × D)) (infLeRightInProof : SubCondition_2 T ω S') (hLe_115 : S' ≤ T.o.pow (κ × D)) :
    T.rel S S' = T.rel (S ⊓ u κ) (S' ⊓ u κ) + T.rel (S ⊓ u' κ) (S' ⊓ u' κ) := by
  have hI : S ⊓ S' ∈ T.C (κ × D) := (T.C _).inf_mem hS hS'
  have hIs : SubCondition_2 T ω (S ⊓ S') := fun a =>
    (SubmoduleSystem.Sub.leInfInfLeLeftLe _ S S').trans (inf_le_inf (hSMembership_2 a) (infLeRightInProof a))
  have tendstoGtAtTop : T.rel S S' = T.rel S (S ⊓ S') := RelAddEdistTheory.relIdentity_3 _ (by rw [← inf_assoc, inf_idem])
  have r1 : ∀ v : T.Sub (κ × D), T.rel (S ⊓ v) (S' ⊓ v) = T.rel (S ⊓ v) ((S ⊓ S') ⊓ v) := fun v =>
    RelAddEdistTheory.relIdentity_3 _ (by rw [inf_assoc S S' v, ← inf_assoc (S ⊓ v) S, inf_right_comm S v S, inf_idem])
  rw [tendstoGtAtTop, r1 (u κ), r1 (u' κ)]
  exact relIdentity_97 T ω hT hε hu hu' S (S ⊓ S') hS hSMembership_2 hSo hI hIs (inf_le_left.trans hSo) inf_le_left

end ZeroFreeHalfPlane.Field

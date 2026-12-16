module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointConditionCondition_5
open MvPolynomial

theorem subMemH {A : Type} [AddCommGroup A] {H H₀ : AddSubgroup A} (h₀ : H₀ ≤ H)
    (hfi : (H₀.addSubgroupOf H).FiniteIndex) (hdivImpl : NumberFieldCondition H₀) {N : ℕ} (hN : N ≠ 0)
    (hfin : {x : A | N • x = 0}.Finite) : ∃ U : Set A, U.Finite ∧ ∀ x, N • x ∈ H → ∃ u ∈ U, x - u ∈ H := by
  classical
  haveI : Finite (H ⧸ H₀.addSubgroupOf H) := AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ r ∈ Set.range fun q : H ⧸ H₀.addSubgroupOf H => ((q.out : H) : A), {x | N • x = r}, ?_, ?_⟩
  · refine (Set.finite_range _).biUnion fun r _ => ?_
    by_cases hr : ∃ x₀, N • x₀ = r
    · obtain ⟨x₀, rfl⟩ := hr
      refine (hfin.image (x₀ + ·)).subset fun x hx => ⟨x - x₀, ?_, by abel⟩
      simp only [Set.mem_setOf_eq] at hx ⊢
      rw [smul_sub, hx, sub_self]
    · exact Set.finite_empty.subset fun x hx => hr ⟨x, hx⟩
  · intro x hx
    have hq : -((QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H).out) + ⟨N • x, hx⟩ ∈
        H₀.addSubgroupOf H := (QuotientAddGroup.eq).1 (QuotientAddGroup.out_eq' _)
    rw [AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨h', hh', hN'⟩ := hdivImpl N hN _ hq
    refine ⟨x - h', Set.mem_biUnion
      (Set.mem_range_self (QuotientAddGroup.mk (⟨N • x, hx⟩ : H) : H ⧸ H₀.addSubgroupOf H)) ?_, by simpa using h₀ hh'⟩
    simp only [Set.mem_setOf_eq]
    rw [smul_sub, hN']
    push_cast
    abel

theorem valuationIdentity_21 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (valuationInProof_92 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  have hle : ∀ n : ℤ, O.valuation (n : E) ≤ 1 := fun n => (O.valuation_le_one_iff _).2 (intCast_mem O n)
  refine le_antisymm ((O.valuation_le_one_iff _).2 (natCast_mem O m)) (not_lt.1 fun hlt => ?_)
  have h1 : ((p : ℤ) * Nat.gcdA p m + m * Nat.gcdB p m : ℤ) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, (hp.coprime_iff_not_dvd.2 hm).gcd_eq_one, Nat.cast_one]
  have h2 : ((p : E) * (Nat.gcdA p m : E) + (m : E) * (Nat.gcdB p m : E)) = 1 := by
    have := congrArg (Int.cast : ℤ → E) h1
    push_cast at this
    exact this
  have : O.valuation (1 : E) < 1 := by
    rw [← h2]
    apply Valuation.map_add_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) valuationInProof_92
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  simp at this

theorem powNotMem_4 {A : Type} [AddCommGroup A] (hB : EndPrimeCondition) (H : AddSubgroup A)
    (τ : Module.End ℤ A) (hτ : ∀ b ∈ H, τ b ∈ H) {p : ℕ} (hp : p.Prime) (h2 : ∀ x, p ^ 2 • x ∈ H → τ x - x ∈ H)
    {t : A} {e : ℕ} (he : p ^ e • (τ t - t) ∈ H) (ht : τ t - t ∉ H) :
    ∃ j : ℕ, (τ ^ j) t - t ∉ H ∧ p • ((τ ^ j) t - t) ∈ H := by
  let τ' : Module.End ℤ (A ⧸ H) := (QuotientAddGroup.map H H τ.toAddMonoidHom fun b hb => hτ b hb).toIntLinearMap
  have hmkImpl : ∀ x, τ' (QuotientAddGroup.mk x) = QuotientAddGroup.mk (τ x) := fun x => rfl
  have hpowImpl : ∀ j x, (τ' ^ j) (QuotientAddGroup.mk x) = QuotientAddGroup.mk ((τ ^ j) x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih => intro x; rw [pow_succ, Module.End.mul_apply, hmkImpl, ih, pow_succ, Module.End.mul_apply]
  have hmem : ∀ x y : A, (QuotientAddGroup.mk x : A ⧸ H) = QuotientAddGroup.mk y ↔ x - y ∈ H :=
    fun x y => QuotientAddGroup.eq_iff_sub_mem
  have hzeroImpl : ∀ (n : ℕ) (x : A), n • ((QuotientAddGroup.mk x : A ⧸ H)) = 0 ↔ n • x ∈ H := fun n x => by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  have hfix : ∀ w : A ⧸ H, p ^ 2 • w = 0 → τ' w = w := by
    intro w hw
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    rw [hmkImpl, hmem]
    exact h2 x ((hzeroImpl _ x).1 hw)
  have hNeInProof : τ' (QuotientAddGroup.mk t) ≠ QuotientAddGroup.mk t := by
    rw [hmkImpl]; exact fun h => ht ((hmem _ _).1 h)
  have hordImpl : p ^ e • (τ' (QuotientAddGroup.mk t) - QuotientAddGroup.mk t) = 0 := by
    rw [hmkImpl, ← QuotientAddGroup.mk_sub, hzeroImpl]; exact he
  obtain ⟨j, hj1, hj2⟩ := hB (A ⧸ H) τ' p hp hfix _ e hNeInProof hordImpl
  rw [hpowImpl, ← QuotientAddGroup.mk_sub, hzeroImpl] at hj2
  exact ⟨j, fun h => hj1 (by rw [hpowImpl]; exact (hmem _ _).2 h), hj2⟩

variable (S : UltrafilterTendstoTendstoCharZero)

theorem integralIffEmpty (O : ValuationSubring S.E) (a : S.G.Point S.E) :
    S.Integral O a ↔ ∃ x, a.SrcCompatAevalIffTgtData x ∧ ∃ o, S.ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O := by
  constructor
  · rintro ⟨x, hx, hxO, o, ho, hvImpl⟩
    have hxo : x o ≠ 0 := fun h => by simp [h] at hvImpl
    refine ⟨x, hx, o, ho, hxo, fun l => (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_div₀, hvImpl, div_one]
    exact (O.valuation_le_one_iff _).2 (hxO l)
  · rintro ⟨x, hx, o, ho, hxo, hr⟩
    refine ⟨(x o)⁻¹ • x, hx.smul (inv_ne_zero hxo), fun l => ?_, o, ho, ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]; exact hr l
    · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hxo, map_one]

theorem valuationEqOne_167 {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : RootExplicitBoundsCondition O q τ)
    {a : S.E} (ha : a ∈ O) (hvImpl : O.valuation a = 1) : O.valuation (τ a) = 1 := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at hvImpl
  have hinv : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hvImpl, inv_one])
  have h1 : τ a ∈ O := (hτ.1 a).1 ha
  have h2 : (τ a)⁻¹ ∈ O := by rw [← map_inv₀]; exact (hτ.1 _).1 hinv
  have hNeInProof : τ a ≠ 0 := (map_ne_zero τ).2 ha0
  exact (O.valuation_eq_one_iff ⟨τ a, h1⟩).1
    (isUnit_iff_exists_inv.2 ⟨⟨(τ a)⁻¹, h2⟩, Subtype.ext (mul_inv_cancel₀ hNeInProof)⟩)

theorem integralArithmeticAction {O : ValuationSubring S.E} {q : ℕ} {τ : S.E ≃ₐ[S.k] S.E} (hτ : RootExplicitBoundsCondition O q τ)
    {a : S.G.Point S.E} (h : S.Integral O a) : S.Integral O (S.arithmeticActionImpl τ a) := by
  obtain ⟨x, hx, hxO, o, ho, hvImpl⟩ := h
  exact ⟨fun l => τ (x l), S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, fun l => (hτ.1 _).1 (hxO l), o, ho,
    valuationEqOne_167 S hτ (hxO o) hvImpl⟩

theorem arithmeticActionInProof_14 {O : ValuationSubring S.E} {τ : S.E ≃ₐ[S.k] S.E} (hτ : RootExplicitBoundsCondition O 1 τ)
    {a : S.G.Point S.E} (h : S.Integral O a) : S.ArithmeticActionToGrpCondition O (S.arithmeticActionImpl τ a) a := by
  obtain ⟨x, hx, hxO, o, ho, hvImpl⟩ := h
  exact ⟨fun l => τ (x l), x, S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx, hx,
    ⟨fun l => (hτ.1 _).1 (hxO l), o, ho, valuationEqOne_167 S hτ (hxO o) hvImpl⟩,
    fun l => by simpa using hτ.2 _ (hxO l)⟩

theorem powEqZero_13 {O : ValuationSubring S.E} {p : ℕ} (hp : p.Prime) (valuationInProof_92 : O.valuation (p : S.E) < 1)
    (hL : ∀ (u : S.G.Point S.E) (m : ℕ), S.ArithmeticActionToGrpCondition O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0)
    {H₁ : AddSubgroup (S.G.Point S.E)} (hH₁ : ∀ u, u ∈ H₁ ↔ S.ArithmeticActionToGrpCondition O u 0) {u : S.G.Point S.E} (hu : u ∈ H₁)
    {n : ℕ} (hn : n ≠ 0) (hnuImpl : n • u = 0) : ∃ e : ℕ, p ^ e • u = 0 := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  refine ⟨e, hL _ m ((hH₁ _).1 (H₁.nsmul_mem hu _)) (valuationIdentity_21 O hp valuationInProof_92 hm) ?_⟩
  rw [← mul_nsmul', mul_comm m]
  exact hnuImpl

theorem arithmeticActionIdentity_94 (F : IntermediateField S.k S.E) {γ : S.G.Point S.E}
    (hF : ∀ x b, γ.SrcCompatAevalIffTgtData x → x b = 1 → ∀ l, x l ∈ F) {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ F.fixingSubgroup) :
    S.arithmeticActionImpl τ γ = γ := by
  obtain ⟨o, -, ho⟩ := (LogForms.Point.repInProof γ).interiorInProof
  have hx := (LogForms.Point.repInProof γ).smul (inv_ne_zero ho)
  have hxo : ((γ.1.rep o)⁻¹ • γ.1.rep) o = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ ho]
  have h1 := S.G.pointGtHIdentityGt S.homogeneous (τ : S.E →ₐ[S.k] S.E) hx
  have heq : (fun l => (τ : S.E →ₐ[S.k] S.E) (((γ.1.rep o)⁻¹ • γ.1.rep) l)) = (γ.1.rep o)⁻¹ • γ.1.rep := by
    ext l
    have := (mem_fixingSubgroup_iff _).1 hτ _ (hF _ o hx hxo l)
    rw [AlgEquiv.smul_def] at this
    simpa using this
  rw [heq] at h1
  exact LogForms.Point.SrcCompatAevalIffTgtData.ext h1 hx

theorem arithmeticActionMembership_8 {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (P : S.G.Point K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E)) (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ p ∈ S.supportMatrix P)
    {τ : S.E ≃ₐ[S.k] S.E} (hτ : τ ∈ Γ) {b : S.G.Point S.E} (hb : b ∈ S.addSubgroupPoint P) :
    S.arithmeticActionImpl τ b ∈ S.addSubgroupPoint P := by
  rw [S.supportMatrixIff] at hb ⊢
  intro p hp
  have h1 : S.arithmeticActionImpl τ (S.arithmeticActionImpl τ⁻¹ p) = p := by
    rw [← Module.End.mul_apply, ← S.arithmeticActionIdentity, mul_inv_cancel, S.arithmeticActionEqEval, Module.End.one_apply]
  have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
  rw [← h1, ← map_add]
  exact (hΓ τ hτ _).1 h2

end PointConditionCondition_5

theorem hlengthHpreimageSub : PointConditionCondition_5 := by
  intro eReal_10 hCE hSC hMem_2 hFG hGE isOfFinAddOrderInProof_5 hlength hpreimageSub hSubMemIdeal depInProof_135 shiftInProof_6
  intro S K _ _ _ _ P logHeightInProof_20 hgen Γ₀ hoInProof hdenseImpl F₀ hF₀
  classical
  obtain ⟨hclosed, hHclosed_4⟩ := hSC S K P hgen
  obtain ⟨S₀, hHclosed_2, hHclosed_6, hHclosed, -⟩ := hCE S (S.addSubgroupPoint P) hclosed
  obtain ⟨F₁, hF₁, hFixingSubgroup_4, -⟩ := hMem_2 S K P
  obtain ⟨F₂, T₂, hF₂, hTopIdentity_10⟩ := depInProof_135 S K P hgen
  obtain ⟨T₃, hT₃⟩ := hGE S
  obtain ⟨filterEmb, hsatImpl⟩ := logHeightInProof_20
  obtain ⟨g, hg⟩ := hoInProof
  have hex : ∀ γ : S.G.Point S.E, ∃ o, S.ω.Λ o = ∅ ∧ γ.1.rep o ≠ 0 :=
    fun γ => (LogForms.Point.repInProof γ).interiorInProof
  choose rationalPointAlgebraicNumbersMem subringIdentity_58 using hex
  obtain ⟨p, O, hp, valuationInProof_92, hTO, hAddEqPosOfMulPosRight⟩ := hpreimageSub S.k S.E (T₂ ∪ T₃ ∪ filterEmb.image (algebraMap S.k S.E) ∪
    g.biUnion fun γ => Finset.univ.image fun l => γ.1.rep l / γ.1.rep (rationalPointAlgebraicNumbersMem γ))
  have hT₂ : ∀ t ∈ T₂, t ∈ O := fun t ht =>
    hTO t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
  have hMemUnionLeftIdentity_9 : ∀ t ∈ T₃, t ∈ O := fun t ht =>
    hTO t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
  have hT₄ : ∀ t ∈ filterEmb, algebraMap S.k S.E t ∈ O := fun t ht =>
    hTO _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  have hRepIdentity_3 : ∀ γ ∈ g, ∀ l, γ.1.rep l / γ.1.rep (rationalPointAlgebraicNumbersMem γ) ∈ O := fun γ hγ l =>
    hTO _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨γ, hγ, Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩⟩))
  have hgood : S.MvPolynomialSubtypeCondition O := hT₃ O hMemUnionLeftIdentity_9
  obtain ⟨H, H₁, hH, hH₁, hHgood_2⟩ := isOfFinAddOrderInProof_5 S O hgood
  have hIntegralEqBy_2 : ∀ a : S.G.Point S.E, (∃ n : ℕ, n ≠ 0 ∧ n • a ∈ Γ₀) → S.Integral O a := by
    have hIsIntegralIff : ∀ γ ∈ (g : Set (S.G.Point S.E)), γ ∈ H := fun γ hγ =>
      (hH γ).2 ((PointConditionCondition_5.integralIffEmpty S O γ).2
        ⟨_, LogForms.Point.repInProof γ, rationalPointAlgebraicNumbersMem γ, (subringIdentity_58 γ).1, (subringIdentity_58 γ).2, hRepIdentity_3 γ hγ⟩)
    have hAddSubgroupIdentity_2 : Γ₀ ≤ H := by rw [← hg]; exact (AddSubgroup.closure_le H).2 hIsIntegralIff
    rintro a ⟨n, hn, hna⟩
    obtain ⟨y, hy, o, ho, hyo, hyr⟩ := (PointConditionCondition_5.integralIffEmpty S O _).1 ((hH _).1 (hAddSubgroupIdentity_2 hna))
    exact (PointConditionCondition_5.integralIffEmpty S O a).2 ⟨_, LogForms.Point.repInProof a,
      hsatImpl S.E O hT₄ n a _ y hn (LogForms.Point.repInProof a) hy ⟨o, ho, hyo, hyr⟩⟩
  have isOfFinAddOrderInProof_6 : ∀ u : S.G.Point S.E, IsOfFinAddOrder u → S.Integral O u := fun u hu =>
    hIntegralEqBy_2 u ⟨addOrderOf u, hu.addOrderOf_pos.ne', by rw [addOrderOf_nsmul_eq_zero]; exact Γ₀.zero_mem⟩
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  obtain ⟨U₀, hFixingSubgroup_6, hU₀⟩ := PointConditionCondition_5.subMemH hHclosed_2 hHclosed_6 hHclosed hp2 (eReal_10 S _ hp2)
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₃, arithmeticCondition_168, hHomogeneous_20⟩ := hFG S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.E
    (AddSubgroup.closure ((g : Set (S.G.Point S.E)) ∪ U₀))
    ⟨g ∪ hFixingSubgroup_6.toFinset, by rw [Finset.coe_union, Set.Finite.coe_toFinset]⟩
  haveI := hF₀; haveI := hF₁; haveI := hF₂; haveI := arithmeticCondition_168
  let F : IntermediateField S.k S.E := F₀ ⊔ F₁ ⊔ F₂ ⊔ F₃
  have hFiniteDimensionalIdentity_6 : FiniteDimensional S.k F := inferInstance
  have submoduleMatrixEvalIdentity : F₀ ≤ F := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hSpecMapEqCover_2 : F.fixingSubgroup ≤ F₁.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hSpecMapEqCover : F.fixingSubgroup ≤ F₂.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (le_sup_right.trans le_sup_left)
  have hFixingSubgroupEqIntermediateField_2 : F.fixingSubgroup ≤ F₃.fixingSubgroup := IntermediateField.fixingSubgroup_le le_sup_right
  have hAddSubgroupMembership_3 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ AddSubgroup.closure ((g : Set (S.G.Point S.E)) ∪ U₀),
      S.arithmeticActionImpl τ γ = γ := fun τ hτ γ hγ => PointConditionCondition_5.arithmeticActionIdentity_94 S F₃ (hHomogeneous_20 γ hγ) (hFixingSubgroupEqIntermediateField_2 hτ)
  have hArithmeticActionIdentity_9 : ∀ τ ∈ F.fixingSubgroup, ∀ γ ∈ Γ₀, S.arithmeticActionImpl τ γ = γ := fun τ hτ γ hγ =>
    hAddSubgroupMembership_3 τ hτ γ (by rw [← hg] at hγ; exact AddSubgroup.closure_mono Set.subset_union_left hγ)
  have hArithmeticActionIdentity_5 : ∀ τ ∈ F.fixingSubgroup, ∀ u ∈ U₀, S.arithmeticActionImpl τ u = u := fun τ hτ u hu =>
    hAddSubgroupMembership_3 τ hτ u (AddSubgroup.subset_closure (Set.subset_union_right hu))
  have hloc : ∀ τ ∈ F.fixingSubgroup, ∀ q, q ∈ S.supportMatrix P ↔ S.arithmeticActionImpl τ q ∈ S.supportMatrix P :=
    fun τ hτ => hFixingSubgroup_4 τ (hSpecMapEqCover_2 hτ)
  have hstab : ∀ τ ∈ F.fixingSubgroup, ∀ b ∈ S.addSubgroupPoint P, S.arithmeticActionImpl τ b ∈ S.addSubgroupPoint P :=
    fun τ hτ b hb => PointConditionCondition_5.arithmeticActionMembership_8 S P F.fixingSubgroup hloc hτ hb
  have h2 : ∀ τ ∈ F.fixingSubgroup, ∀ x, p ^ 2 • x ∈ S.addSubgroupPoint P → S.arithmeticActionImpl τ x - x ∈ S.addSubgroupPoint P := by
    intro τ hτ x hx
    obtain ⟨u, hu, hxu⟩ := hU₀ x hx
    have e : S.arithmeticActionImpl τ x - x = S.arithmeticActionImpl τ (x - u) - (x - u) := by rw [map_sub, hArithmeticActionIdentity_5 τ hτ u hu]; abel
    rw [e]
    exact sub_mem (hstab τ hτ _ hxu) hxu
  let U : Finset (S.G.Point S.E) := hFixingSubgroup_6.toFinset.filter (· ∉ S.addSubgroupPoint P)
  let A : Set (S.G.Point S.E) :=
    {t ∈ {q ∈ S.supportMatrix P | ∃ n : ℕ, n ≠ 0 ∧ n • q ∈ Γ₀} | ∀ u ∈ U, t + u ∉ S.supportMatrix P}
  have hA : S.MvPolynomialEvalCondition_8 P A := hHclosed_4 _ U ⟨fun q hq => hq.1, hdenseImpl⟩ fun u hu => (Finset.mem_filter.1 hu).2
  have hAst : ∀ τ ∈ F.fixingSubgroup, ∀ t ∈ A, S.arithmeticActionImpl τ t ∈ A := by
    rintro τ hτ t ⟨⟨htlImpl, n, hn, hnt⟩, htu⟩
    refine ⟨⟨(hloc τ hτ t).1 htlImpl, n, hn, ?_⟩, fun u hu h => htu u hu ?_⟩
    · rw [← map_nsmul, hArithmeticActionIdentity_9 τ hτ _ hnt]; exact hnt
    · rw [hloc τ hτ, map_add, hArithmeticActionIdentity_5 τ hτ u (hFixingSubgroup_6.mem_toFinset.1 (Finset.mem_filter.1 hu).1)]; exact h
  have hFinrankIdentity_5 : ∀ τ ∈ F.fixingSubgroup, ∀ j : ℕ, ∀ t ∈ A, (S.arithmeticActionImpl τ ^ j) t ∈ A := by
    intro τ hτ j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (hAst τ hτ t ht)
  obtain ⟨-, hL⟩ := hlength S O hgood
  have hinImpl : ∀ τ ∈ F.fixingSubgroup, RootExplicitBoundsCondition O 1 τ → ∀ t ∈ A, S.arithmeticActionImpl τ t - t ∈ S.addSubgroupPoint P := by
    intro τ hτ hnposInProof t ht
    have hti := hIntegralEqBy_2 t ht.1.2
    have hd : S.arithmeticActionImpl τ t - t ∈ H₁ :=
      (hHgood_2 _ ((hH _).2 (PointConditionCondition_5.integralArithmeticAction S hnposInProof hti)) t ((hH _).2 hti)).2
        (PointConditionCondition_5.arithmeticActionInProof_14 S hnposInProof hti)
    obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hnd : n • (S.arithmeticActionImpl τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, hArithmeticActionIdentity_9 τ hτ _ hnt, sub_self]
    obtain ⟨e, he⟩ := PointConditionCondition_5.powEqZero_13 S hp valuationInProof_92 hL hH₁ hd hn hnd
    by_contra hns
    obtain ⟨j, hj1, hj2⟩ := PointConditionCondition_5.powNotMem_4 shiftInProof_6 (S.addSubgroupPoint P) (S.arithmeticActionImpl τ)
      (hstab τ hτ) hp (h2 τ hτ) (by rw [he]; exact zero_mem _) hns
    obtain ⟨u, hu, hdu⟩ := hU₀ _ (by rw [pow_two, mul_nsmul']; exact (S.addSubgroupPoint P).nsmul_mem hj2 p)
    have hus : u ∉ S.addSubgroupPoint P := fun h => hj1 (by simpa using add_mem hdu h)
    have hmem := (S.supportMatrixIff P _).1 (neg_mem hdu) _ (hFinrankIdentity_5 τ hτ j t ht).1.1
    apply ht.2 u (Finset.mem_filter.2 ⟨hFixingSubgroup_6.mem_toFinset.2 hu, hus⟩)
    convert hmem using 1
    abel
  obtain ⟨⟨σ, hIntermediateFieldIdentity_2, q, hq, hσ⟩, valuationCondition_94⟩ := hAddEqPosOfMulPosRight F hFiniteDimensionalIdentity_6
  obtain ⟨Φ₀, pointIsOfFinAddOrder, hSubalgebraIdentity_23⟩ := hSubMemIdeal S O hgood isOfFinAddOrderInProof_6 q σ hq hσ
  obtain ⟨c, hc, hc'⟩ := hTopIdentity_10 O hgood hT₂ p hp valuationInProof_92 {τ | τ ∈ F.fixingSubgroup ∧ RootExplicitBoundsCondition O 1 τ}
    (fun τ hτ => ⟨hSpecMapEqCover hτ.1, hτ.2⟩) valuationCondition_94
  refine ⟨F, A, c • Φ₀, submoduleMatrixEvalIdentity, hFiniteDimensionalIdentity_6, hA, fun t ht => ht.1.2, ?_, σ, hIntermediateFieldIdentity_2, fun τ hτ =>
    ⟨hArithmeticActionIdentity_9 τ hτ, fun t ht => ⟨hAst τ hτ t ht, ?_⟩⟩⟩
  · intro j hj
    obtain ⟨a, b, R, hR, hab⟩ := pointIsOfFinAddOrder j hj
    refine ⟨a, (c : Polynomial ℤ) * b, c * R, mul_ne_zero (by exact_mod_cast hc) hR, ?_⟩
    rw [nsmul_eq_mul, map_mul, ← hab, map_natCast]
    ring
  · obtain ⟨n, hn, hnt⟩ := ht.1.2
    have hy : n • (S.arithmeticActionImpl τ t - t) = 0 := by rw [smul_sub, ← map_nsmul, hArithmeticActionIdentity_9 τ hτ _ hnt, sub_self]
    have hytImpl : IsOfFinAddOrder (S.arithmeticActionImpl τ t - t) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, hy⟩
    rw [map_nsmul, LinearMap.smul_apply]
    refine hc' _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, Nat.pos_of_ne_zero hn, by rw [← map_nsmul, hy, map_zero]⟩)
      (hSubalgebraIdentity_23 _ hytImpl) ?_
    rintro τ' ⟨fixingSubgroupInProof_5, fixingSubgroupInProof_2⟩
    let M : AddSubgroup (S.G.Point S.E) :=
      (S.addSubgroupPoint P).comap (S.arithmeticActionImpl τ' - 1 : Module.End ℤ (S.G.Point S.E)).toAddMonoidHom
    have hArithmeticActionIff_2 : ∀ z, z ∈ M ↔ S.arithmeticActionImpl τ' z - z ∈ S.addSubgroupPoint P := fun z => Iff.rfl
    have hMulVecEqZero : ∀ i : ℕ, ((S.arithmeticActionImpl σ) ^ i) (S.arithmeticActionImpl τ t - t) ∈ M := by
      intro i
      rw [hArithmeticActionIff_2, map_sub]
      have ha := hFinrankIdentity_5 σ hIntermediateFieldIdentity_2 i _ (hAst τ hτ t ht)
      have hb := hFinrankIdentity_5 σ hIntermediateFieldIdentity_2 i t ht
      rw [map_sub, show ∀ a b : S.G.Point S.E, S.arithmeticActionImpl τ' a - S.arithmeticActionImpl τ' b - (a - b) = (S.arithmeticActionImpl τ' a - a) - (S.arithmeticActionImpl τ' b - b)
        from fun a b => by abel]
      exact sub_mem (hinImpl τ' fixingSubgroupInProof_5 fixingSubgroupInProof_2 _ ha) (hinImpl τ' fixingSubgroupInProof_5 fixingSubgroupInProof_2 _ hb)
    have hvImpl : Polynomial.aeval (S.arithmeticActionImpl σ) Φ₀ (S.arithmeticActionImpl τ t - t) ∈ M := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (hMulVecEqZero i) _
    exact (hArithmeticActionIff_2 _).1 hvImpl

end Corollaries.LogCotangent

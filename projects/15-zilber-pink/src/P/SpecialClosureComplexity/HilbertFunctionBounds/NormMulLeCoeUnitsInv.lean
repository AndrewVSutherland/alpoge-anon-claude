import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition
import P.SpecialClosureComplexity.Eigenspaces.DetNeAlgebraMap
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.ExistsSubsetImageFiniteAndNonsingTheory
open Matrix PureShimura.E PureShimura.E.IsRegularIsAdicCompleteCondition PureShimura.Z.subringInProof PureShimura.L IsUltrametricDist
open SubgroupZModCondition (isAlgebraicIff MvPolynomialIsHomogeneousCondition_2 Eqv)
open W (aevalIff_2 IsStarProjectionCondition)
variable {l : ℕ} [Fact l.Prime] {D : Dt} {M a b r j : ℕ} {ε : FlipCondition D.n ℚ_[l]} {α β : FlipCondition D.n ℚ} {y : MatrixMvPolynomialCondition D.n ℝ}

omit [Fact l.Prime] in
theorem notBallCountable (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) (h : IsStarProjectionCondition D) : SubfieldExplicitInequalities D := fun x z => by
  obtain ⟨⟨U, c, e, t⟩, -⟩ := sp D
  obtain ⟨t1, t2, -⟩ := t _ (show D.y₀ ∈ D.X from mem_connectedComponentIn D.mem)
  rcases h.2 U fun x y m => by
    obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [mulVecDotProductEq, mulVec_add, show ad D.L ℚ y *ᵥ v = 0 from (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 q y) m, add_zero]
    exact neg_mem (t1.1.2.1 y m u p) with rfl | rfl
  · exact (h.1 ((submoduleIff (W := ⊥)).2 (fun v m => by rw [(Submodule.mem_bot ℚ).1 m]; ext; simp [isAdicCompleteIdeal]) t2)).elim
  · exact (Submodule.disjoint_def.1 c.disjoint) x trivial ((e x).2 z)
theorem mvPolynomialPolynomial : 0 < l := (Fact.out : l.Prime).pos
theorem expLeY : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
theorem powBoundInProof_46 {n : ℕ} {A : FlipCondition n ℚ} (h : A ∈ subringInProof_33 n) : ‖idealEqFinrank ℚ_[l] A‖ ≤ 1 := by
  obtain ⟨A, rfl⟩ := h
  exact (normLeHouse zero_le_one).2 fun i j => by simpa using Padic.norm_int_le_one (A i j)
theorem int {n : ℕ} {A : FlipCondition n ℚ} (h : subalgebraInProof (subringInProof_37 l) A) (c : ‖idealEqFinrank ℚ_[l] A‖ ≤ 1) : A ∈ subringInProof_33 n := by
  have : ∀ i j, ∃ z : ℤ, (z : ℚ) = A i j := fun i j => by
    obtain ⟨k, z, e⟩ := h i j
    obtain ⟨w, rfl⟩ := natDegreeBound (l := l) (z := z) (j := k) (by
      rw [← Rat.cast_intCast, ← e, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) ((normLeHouse zero_le_one).1 c i j))
    exact ⟨w, mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (mvPolynomialPolynomial (l := l)).ne')) (by rw [e]; push_cast; rfl)⟩
  choose z hz using this
  exact ⟨of z, Matrix.ext hz⟩
theorem iffAevalIffNsmulMem {n : ℕ} (A : FlipCondition n ℚ) (k : ℤ) : ‖idealEqFinrank ℚ_[l] ((l : ℚ) ^ k • A)‖ = (l : ℝ) ^ (-k) * ‖idealEqFinrank ℚ_[l] A‖ := by
  rw [matrixSubIdentityEq, norm_smul, Rat.cast_zpow, Rat.cast_natCast, Padic.norm_p_zpow]
theorem isHomogeneousDvdCastRingHom (k : ℤ) : (l : ℚ) ^ k ∈ subringInProof_37 l := by
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  exacts [⟨0, l ^ m, by simp⟩, ⟨m, 1, by simp [(mvPolynomialPolynomial (l := l)).ne']⟩]
theorem subsemiringDep_8 (h : α ∈ subfieldInProof_2 D l M) : D.subsemiringDep D α := h.2.1.elim fun _ d => subsemiringDep_7 d.2.1.isUnit h.1.1 h.1.2
theorem mulIdentity_96 (h : α ∈ subfieldInProof_2 D l M) (h' : β ∈ subfieldInProof_2 D l M) : α * β ∈ subfieldInProof_2 D l M := by
  obtain ⟨γ, m, e⟩ := (detNeAlgebraMap l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective Rat.cast_injective ((map_mul (idealEqFinrank ℚ_[l]) α β).trans e)]
theorem arithmeticActionEqPow (h : α ∈ subfieldInProof_2 D l M) : α⁻¹ ∈ subfieldInProof_2 D l M := by
  obtain ⟨-, α', B, i, p, q, s, e⟩ := (isUnitIff mvPolynomialPolynomial).1 h
  refine (isUnitIff mvPolynomialPolynomial).2 ⟨(subsemiringDep_3 (subsemiringDep_8 h)).2.2, α, -(B * α'), ?_⟩
  rw [inv_eq_right_inv i]
  refine ⟨mul_eq_one_comm.1 i, q, p, fun i j => neg_mem (s.mul q i j), ?_⟩
  rw [← i, e, add_mul, one_mul, smul_mul_assoc, smul_neg, add_neg_cancel_right]
theorem detIff (h : α ∈ subfieldInProof_2 D l M) : MvPolynomialIsHomogeneousCondition_2 (l ^ j) α ↔ ‖idealEqFinrank ℚ_[l] α‖ ≤ (l : ℝ) ^ j ∧ ‖idealEqFinrank ℚ_[l] α⁻¹‖ ≤ (l : ℝ) ^ j := by
  have k : ∀ α ∈ subfieldInProof_2 D l M, (∃ A, isAlgebraicIff A = ((l ^ j : ℕ) : ℚ) • α) ↔ ‖idealEqFinrank ℚ_[l] α‖ ≤ (l : ℝ) ^ j := fun α h => by
    obtain ⟨-, _, _, -, p, -⟩ := (isUnitIff mvPolynomialPolynomial).1 h
    rw [← inv_mul_le_one₀ (pow_pos (zero_lt_one.trans expLeY) j), ← zpow_natCast, ← _root_.zpow_neg, ← iffAevalIffNsmulMem, Nat.cast_pow, ← zpow_natCast]
    exact ⟨powBoundInProof_46, int (p.smul (isHomogeneousDvdCastRingHom _))⟩
  exact ⟨fun ⟨_, _, A, B, p, q⟩ => ⟨(k _ h).1 ⟨A, p⟩, (k _ (arithmeticActionEqPow h)).1 ⟨B, q⟩⟩, fun ⟨p, q⟩ => let ⟨A, p⟩ := (k _ h).2 p
    let ⟨B, q⟩ := (k _ (arithmeticActionEqPow h)).2 q; ⟨pow_pos mvPolynomialPolynomial _, (isUnitDet_4 (subsemiringDep_8 h)).ne_zero, A, B, p, q⟩⟩
theorem normIffSubMembership (c : M.Coprime l) (h : α ∈ subfieldInProof_2 D l M) :
    ‖idealEqFinrank ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ∃ γ ∈ D.subMembership (M * l ^ a), algebraMapIffMul γ = α := by
  have k : ∀ S, α = 1 + (M * l ^ a) • S → (‖idealEqFinrank ℚ_[l] α - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ ↔ ‖idealEqFinrank ℚ_[l] S‖ ≤ 1) := fun S e => by
    rw [e, map_add, map_one, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ, matrixSubIdentityEq, norm_smul, Rat.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul, Padic.norm_p, inv_pow]
    exact mul_le_iff_le_one_right (inv_pos.2 (pow_pos (zero_lt_one.trans expLeY) a))
  refine ⟨fun p => ?_, fun ⟨γ, p, e⟩ => let ⟨S, s, t⟩ := addIdentity_85 (zModEqOne p); (k S (e ▸ t)).2 (powBoundInProof_46 s)⟩
  obtain ⟨-, _, B, -, -, -, s, e⟩ := (isUnitIff mvPolynomialPolynomial).1 h
  replace e : α = 1 + (M * l ^ a) • (l : ℚ) ^ (-a : ℤ) • B := by
    rw [e, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]; simp [(mvPolynomialPolynomial (l := l)).ne']
  exact ratLog (subsemiringDep_8 h) (int (s.smul (isHomogeneousDvdCastRingHom _)) ((k _ e).1 p)) e
theorem normIff_8 {n : ℕ} {c : ℝ} {g : FlipCondition n ℚ_[l]} (h : 0 ≤ c) : MvPolynomialCardCondition_2 c g ↔ ‖g‖ ≤ c := (normLeHouse h).symm
theorem mvPolynomialNeAeval (p : ∀ a, ε * ad D.L ℚ_[l] a = ad D.L ℚ_[l] a * ε) (h : ∀ ω ∈ W.TrdegOverCondition_2 D, α * ω = ω * α) : ε * idealEqFinrank ℚ_[l] α = idealEqFinrank ℚ_[l] α * ε := by
  have u : ∀ (φ : ℚ_[l] →ₗ[ℚ] ℚ) A, (ε * idealEqFinrank ℚ_[l] A).map φ = ε.map φ * A ∧ (idealEqFinrank ℚ_[l] A * ε).map φ = A * ε.map φ := fun φ A =>
    ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (ε _ _), ← Rat.smul_def, mul_comm (φ _)],
      Matrix.ext fun i j => by simp [mul_apply, ← Rat.smul_def]⟩
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrFun (((u φ α).1.trans (h _ fun z => by rw [← (u φ _).1, ← (u φ _).2, algebraMapIdentity_2, p]).symm).trans (u φ α).2.symm) i) j
theorem subfieldIff_3 (p : valuationSubringInProof D ε) : α ∈ subfieldCanonicalHeights D M ε ↔ α ∈ subfieldInProof_2 D l M ∧ ‖(1 - ε) * idealEqFinrank ℚ_[l] α‖ ≤ 1 ∧ ‖(1 - ε) * idealEqFinrank ℚ_[l] α⁻¹‖ ≤ 1 := by
  have e := (normIff_8 zero_le_one).1 p.2
  have k : ∀ g, MvPolynomialCardCondition_2 1 (ε + g) ↔ ‖g‖ ≤ 1 := fun g => (normIff_8 zero_le_one).trans ⟨fun h => neg_add_cancel_left ε g ▸
    (norm_add_le_max _ _).trans (max_le (by rwa [norm_neg]) h), fun h => (norm_add_le_max _ _).trans (max_le e h)⟩
  exact and_congr_right fun _ => and_congr (k _) (k _)
theorem castAddNeNatAdd_2 (p : valuationSubringInProof D ε) : ‖1 - ε‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact (norm_add_le_max _ _).trans (max_le matrixEqN (by rw [norm_neg]; exact (normIff_8 zero_le_one).1 p.2))
theorem subfieldIffNormMulLeMem (p : valuationSubringInProof D ε) {γ : memPts D.n} (h : γ ∈ D.subMembership M) : algebraMapIffMul γ ∈ subfieldCanonicalHeights D M ε := (subfieldIff_3 p).2 ⟨subfieldMembership mvPolynomialPolynomial h,
  (norm_mul_le _ _).trans (mul_le_one₀ (castAddNeNatAdd_2 p) (norm_nonneg _) (powBoundInProof_46 ⟨_, rfl⟩)), (norm_mul_le _ _).trans (mul_le_one₀ (castAddNeNatAdd_2 p)
    (norm_nonneg _) (powBoundInProof_46 ⟨γ⁻¹.1, (inv_eq_right_inv (idealIdentityIdentity γ).1).symm⟩))⟩
variable (D M ε) in
structure SubringLamCondition : Prop where
  isRelPrimeBind : M.Coprime l
  pl : valuationSubringInProof D ε
  lin : ∀ α ∈ subfieldInProof_2 D l M, ∀ ω ∈ W.TrdegOverCondition_2 D, α * ω = ω * α
variable (o : SubringLamCondition D M ε)
include o in
theorem SubringLamCondition.mvPolynomialNeAeval (h : α ∈ subfieldInProof_2 D l M) : (1 - ε) * idealEqFinrank ℚ_[l] α = idealEqFinrank ℚ_[l] α * (1 - ε) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, ExistsSubsetImageFiniteAndNonsingTheory.mvPolynomialNeAeval o.pl.1.2.1 (o.lin α h)]
def subgroupInProof_70 : Subgroup (FlipCondition D.n ℚ)ˣ where
  carrier := {g | g.1 ∈ subfieldCanonicalHeights D M ε}
  one_mem' := Set.mem_of_eq_of_mem (s := subfieldCanonicalHeights D M ε) idealIdentityEqOne.symm (subfieldIffNormMulLeMem o.pl (one_mem _))
  inv_mem' := fun {g} h => by
    obtain ⟨p, q, s⟩ := (subfieldIff_3 o.pl).1 h
    refine (subfieldIff_3 o.pl).2 ?_
    rw [← coe_units_inv g⁻¹, inv_inv, coe_units_inv]
    exact ⟨arithmeticActionEqPow p, s, q⟩
  mul_mem' := fun {g h} u v => by
    obtain ⟨p, q, s⟩ := (subfieldIff_3 o.pl).1 u
    obtain ⟨p', q', s'⟩ := (subfieldIff_3 o.pl).1 v
    have k : ∀ α ∈ subfieldInProof_2 D l M, ∀ β, ‖(1 - ε) * idealEqFinrank ℚ_[l] α‖ ≤ 1 → ‖(1 - ε) * idealEqFinrank ℚ_[l] β‖ ≤ 1 → ‖(1 - ε) * idealEqFinrank ℚ_[l] (α * β)‖ ≤ 1 :=
      fun α m β x y => by
        rw [map_mul, ← (IsIdempotentElem.one_sub o.pl.1.1).eq, mul_assoc, ← mul_assoc _ (idealEqFinrank _ α), o.mvPolynomialNeAeval m, mul_assoc, ← mul_assoc]
        exact (norm_mul_le _ _).trans (mul_le_one₀ x (norm_nonneg _) y)
    exact (subfieldIff_3 o.pl).2 ⟨mulIdentity_96 p p', k _ p _ q q', Matrix.mul_inv_rev g.1 h.1 ▸ k _ (arithmeticActionEqPow p') _ s' s⟩
theorem mk (h : α ∈ subfieldCanonicalHeights D M ε) : ∃ g : subgroupInProof_70 o, g.1.1 = α := ⟨⟨nonsingInvUnit α (isUnitDet_4 (subsemiringDep_8 h.1)), h⟩, rfl⟩
def Q : subgroupInProof_70 o →* FlipCondition D.n ℚ_[l] := ((idealEqFinrank ℚ_[l]).toMonoidHom.comp (Units.coeHom _)).comp (subgroupInProof_70 o).subtype
def addSubgroupInProof (r : ℕ) : Set (subgroupInProof_70 o) := {g | ‖Q o g‖ ≤ (l : ℝ) ^ r ∧ ‖Q o g⁻¹‖ ≤ (l : ℝ) ^ r}
def subgroupInProof_12 (a : ℕ) : Subgroup (subgroupInProof_70 o) := ((D.subMembership (M * l ^ a)).map (Units.map (idealEqTop D.n).toMonoidHom)).comap (subgroupInProof_70 o).subtype
instance : MulAction (subgroupInProof_70 o) (MatrixMvPolynomialCondition D.n ℝ) where
  smul g y := aevalIff_2 g.1.1 y
  one_smul := nIdentity_2
  mul_smul _ _ := mulIdentity_18 _ _
variable {o} {g h : subgroupInProof_70 o}
theorem coeUnitsInvSubgroupEq : Q o g⁻¹ = idealEqFinrank ℚ_[l] g.1.1⁻¹ := congrArg (idealEqFinrank ℚ_[l]) (coe_units_inv g.1)
theorem topEqAlg (g : subgroupInProof_70 o) : D.subsemiringDep D g.1.1 := subsemiringDep_8 g.2.1
theorem coefficientNormIffAddSubgroup : g ∈ addSubgroupInProof o r ↔ MvPolynomialIsHomogeneousCondition_2 (l ^ r) g.1.1 := by rw [detIff g.2.1, ← coeUnitsInvSubgroupEq]; rfl
theorem subgroupIffSubMembership : g ∈ subgroupInProof_12 o a ↔ ∃ γ ∈ D.subMembership (M * l ^ a), algebraMapIffMul γ = g.1.1 :=
  exists_congr fun _ => and_congr_right fun _ => Units.ext_iff
theorem subgroupIffNorm : g ∈ subgroupInProof_12 o a ↔ ‖Q o g - 1‖ ≤ ((l : ℝ) ^ a)⁻¹ := subgroupIffSubMembership.trans (normIffSubMembership o.isRelPrimeBind g.2.1).symm
theorem existsSubgroup_4 {γ : memPts D.n} (h : γ ∈ D.subMembership (M * l ^ a)) : ∃ g ∈ subgroupInProof_12 o a, g.1.1 = algebraMapIffMul γ :=
  let ⟨g, e⟩ := mk o (subfieldIffNormMulLeMem o.pl (subMembershipLePow (dvd_mul_right _ _) h)); ⟨g, subgroupIffSubMembership.2 ⟨γ, h, e.symm⟩, e⟩
theorem gMemAddSubgroup (h : g ∈ subgroupInProof_12 o a) : g ∈ addSubgroupInProof o 0 :=
  have k : ∀ g ∈ subgroupInProof_12 o a, ‖Q o g‖ ≤ (l : ℝ) ^ 0 := fun _ h => let ⟨γ, _, e⟩ := subgroupIffSubMembership.1 h; (powBoundInProof_46 ⟨γ.1, e⟩).trans_eq (pow_zero _).symm
  ⟨k _ h, k _ (inv_mem h)⟩
theorem addSubgroupMembership_8 (p : g ∈ addSubgroupInProof o r) : g⁻¹ ∈ addSubgroupInProof o r := ⟨p.2, by rw [inv_inv]; exact p.1⟩
theorem mulMemAddSubgroup_3 (p : g ∈ addSubgroupInProof o r) (q : h ∈ addSubgroupInProof o j) : g * h ∈ addSubgroupInProof o (r + j) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, pow_add]; exact (norm_mul_le _ _).trans (mul_le_mul p.1 q.1 (norm_nonneg _) (by positivity))
  · rw [_root_.mul_inv_rev, map_mul, add_comm, pow_add]
    exact (norm_mul_le _ _).trans (mul_le_mul q.2 p.2 (norm_nonneg _) (by positivity))
theorem addSubgroupGt (g : subgroupInProof_70 o) : ∃ r, g ∈ addSubgroupInProof o r := g.2.1.2.1.imp fun _ => coefficientNormIffAddSubgroup.2
theorem mulMemSubgroup_3 (e : a + 2 * r ≤ b) (p : g ∈ addSubgroupInProof o r) (q : h ∈ subgroupInProof_12 o b) : g * h * g⁻¹ ∈ subgroupInProof_12 o a := by
  have := zero_lt_one.trans (expLeY (l := l))
  rw [subgroupIffNorm, show Q o (g * h * g⁻¹) - 1 = Q o g * (Q o h - 1) * Q o g⁻¹ by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine (norm_mul₃_le.trans (mul_le_mul (mul_le_mul p.1 ((subgroupIffNorm.1 q).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ expLeY.le e)))
    (norm_nonneg _) (by positivity)) p.2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add, two_mul, pow_add]; field_simp
theorem addSubgroupMembership_16 (r a : ℕ) : ∃ s : Finset (subgroupInProof_70 o), ∀ g ∈ addSubgroupInProof o r, ∃ t ∈ s, g * t⁻¹ ∈ subgroupInProof_12 o a := by
  have := zero_lt_one.trans (expLeY (l := l))
  obtain ⟨t, t1, t2, t3Impl⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 ((l : ℝ) ^ r)).totallyBounded.subset
    (show Q o '' addSubgroupInProof o r ⊆ _ by rintro _ ⟨g, p, rfl⟩; exact mem_closedBall_zero_iff.2 p.1)) ((l : ℝ) ^ (a + r))⁻¹ (by positivity)
  obtain ⟨s, s1, s2, rfl⟩ := (Set.exists_subset_image_finite_and (p := (· = t))).1 ⟨t, t1, t2, rfl⟩
  refine ⟨s2.toFinset, fun g p => ?_⟩
  obtain ⟨_, ⟨u, v, rfl⟩, w⟩ := Set.mem_iUnion₂.1 (t3Impl ⟨g, p, rfl⟩)
  refine ⟨u, s2.mem_toFinset.2 v, ?_⟩
  rw [subgroupIffNorm, show Q o (g * u⁻¹) - 1 = (Q o g - Q o u) * Q o u⁻¹ by rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]]
  refine ((norm_mul_le _ _).trans (mul_le_mul (mem_ball_iff_norm.1 w).le (s1 v).2 (norm_nonneg _) (by positivity))).trans_eq ?_
  rw [pow_add]; field_simp
theorem lamInProof_50 {P : FlipCondition D.n ℚ → Prop} : lamInProof_5 (l := l) {α ∈ subfieldCanonicalHeights D M ε | P α} ↔ ∃ r, ∀ g : subgroupInProof_70 o, P g.1.1 → g ∈ addSubgroupInProof o r :=
  exists_congr fun _ => ⟨fun h g p => coefficientNormIffAddSubgroup.2 (h _ ⟨g.2, p⟩), fun h _ m => by
    obtain ⟨g, rfl⟩ := mk o m.1; exact coefficientNormIffAddSubgroup.1 (h g m.2)⟩
theorem generalPosition_6 (g : subgroupInProof_70 o) (h : GeneralPositionImpl D M ε y) : GeneralPositionImpl D M ε (g • y) := by
  obtain ⟨s, e⟩ := addSubgroupGt g
  have k : ∀ {P P' : FlipCondition D.n ℚ → Prop}, lamInProof_5 (l := l) {α ∈ subfieldCanonicalHeights D M ε | P α} → (∀ u : subgroupInProof_70 o, P' u.1.1 → P (g⁻¹ * u * g).1.1) →
      lamInProof_5 (l := l) {α ∈ subfieldCanonicalHeights D M ε | P' α} := fun b c => let ⟨r, b⟩ := (lamInProof_50 (o := o)).1 b
    (lamInProof_50 (o := o)).2 ⟨_, fun u p => by simpa [mul_assoc] using mulMemAddSubgroup_3 (mulMemAddSubgroup_3 e (b _ (c u p))) (addSubgroupMembership_8 e)⟩
  have mm : ∀ (u v : subgroupInProof_70 o) (U : CoeffConstantZeroCondition D.n), U.map (u * v).1.1.mulVecLin = (U.map v.1.1.mulVecLin).map u.1.1.mulVecLin := fun u v U => by
    rw [← Submodule.map_comp, ← mulVecLin_mul]; rfl
  have m1 : ∀ U : CoeffConstantZeroCondition D.n, U.map (1 : subgroupInProof_70 o).1.1.mulVecLin = U := fun U => by
    rw [show (1 : subgroupInProof_70 o).1.1 = 1 from rfl, mulVecLin_one, Submodule.map_id]
  refine ⟨subsemiringDepMemOfEqOfMemMem (topEqAlg g) h.1, k h.2.1 fun u (p : u • g • y = g • y) => show (g⁻¹ * u * g) • y = y by simp [mul_smul, p],
    fun U t u v => k (h.2.2 (U.map g⁻¹.1.1.mulVecLin) ?_ (fun z => u ?_) fun z => v ?_) fun w p => ?_⟩
  · exact inv_smul_smul g y ▸ (injMatrix D D _ U _ (topEqAlg g⁻¹) t.1).2.2.2.2 t
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, Submodule.map_bot]
  · rw [← m1 U, ← mul_inv_cancel g, mm, z, eq_top_iff]
    exact ((m1 ⊤).symm.trans (mul_inv_cancel g ▸ mm g g⁻¹ ⊤)).trans_le (Submodule.map_mono le_top)
  · rw [← mm, mul_inv_cancel_right, mm, p]
theorem rangeIdentity_2 (h : NumberFieldSubringCondition D M ε) : ∃ c, ∀ H : Subgroup (subgroupInProof_70 o), (∃ r, ∀ g ∈ H, g ∈ addSubgroupInProof o r) → ∃ β, ∀ g ∈ H, β * g * β⁻¹ ∈ addSubgroupInProof o c := by
  obtain ⟨c, h⟩ := h
  obtain ⟨k, e⟩ := pow_unbounded_of_one_lt c (expLeY (l := l))
  refine ⟨k, fun H ⟨r, p⟩ => ?_⟩
  obtain ⟨β, m, q⟩ := h (H.map (Q o).toHomUnits) ⟨_, by rintro _ ⟨g, m, rfl⟩; exact (normIff_8 (by positivity)).2 (p g m).1⟩ (by
    rintro _ ⟨g, m, rfl⟩
    refine ⟨⟨Units.isUnit _, mapMatrixInProof_3 (Rat.castHom ℚ_[l]) (topEqAlg g).2.2.1⟩, fun ω w => ?_, (normIff_8 zero_le_one).2 ((subfieldIff_3 o.pl).1 g.2).2.1⟩
    exact (map_mul (idealEqFinrank ℚ_[l]) _ _).symm.trans ((congrArg _ (o.lin _ g.2.1 ω w)).trans (map_mul (idealEqFinrank ℚ_[l]) _ _)))
  obtain ⟨β, rfl⟩ := mk o m
  have k : ∀ g ∈ H, ‖Q o (β * g * β⁻¹)‖ ≤ (l : ℝ) ^ k := fun g m => (normLeHouse (by positivity)).2 fun i j => by
    rw [map_mul, map_mul, coeUnitsInvSubgroupEq]; exact (q _ ⟨g, m, rfl⟩ i j).trans e.le
  exact ⟨β, fun g m => ⟨k g m, by simpa [mul_assoc] using k _ (inv_mem m)⟩⟩
end PureShimura.SpecialClosureComplexity.ExistsSubsetImageFiniteAndNonsingTheory

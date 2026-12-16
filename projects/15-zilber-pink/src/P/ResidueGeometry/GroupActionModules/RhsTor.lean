module

public import P.ResidueGeometry.GroupActionModules.SubringConditionFinsupp
import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.UnitsValIffRightTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem submoduleInProof_133 {k : ℕ →₀ ℤ} {a : ℕ} {u : VectorModPow p m} (hu : ∀ l, k l ≠ k a → u l = 0) :
    SubringSubmoduleSubfieldCondition (submoduleInProof_42 a u) k k :=
  PrimePowerModules.submoduleInProof_133 (valueEqZero_110.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact Finsupp.erase_same
    · rw [Finsupp.erase_ne h]
      exact hu l hl)

omit [Fact p.Prime] in
theorem aevalIdentity_59 (v : VectorModPow p m) : ModulesCondition (aevalIdentity_2 v) := .inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem aevalIdentityIdentity_3 (g : stableGLModPow p m) (v : VectorModPow p m) : valuationStrictBound g (aevalIdentity_2 v) = aevalIdentity_2 (g.1 v) := PrimePowerModules.aevalIdentityIdentity_3 g v

omit [Fact p.Prime] in
theorem finsuppSingle_20 {a : ℕ} {v : VectorModPow p m} (hvImpl : v a = 0) : ConstantHAbcStatementCondition (Finsupp.single a 1) (aevalIdentity_2 v) :=
  leAntisymmLeISupOfLe (c := 0) <| (Submodule.span_singleton_le_iff_mem _ _).2 <| valueEqZero_110.2 fun l hl => by
    rcases eq_or_ne l a with rfl | h
    · exact hvImpl
    · simp [Finsupp.single_apply, h.symm] at hl

theorem rhsInProof_3 {L : Type*} [CompleteRankLattice L] {q : ℕ} {x y : ℕ → ι → L2Filtration L} (P : ι → Prop)
    (h : AtTopCondition q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : AtTopCondition q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : AtTopCondition q x y :=
  AtTopCondition.finiteRangeBddAbove P fun j => by
    by_cases hj : j
    · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, cast i.2.symm hj⟩
    · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hp => hj (cast i.2 hp)⟩

theorem mulGt_68 {L : Type*} [CompleteRankLattice L] {q : ℕ} {x x' : ℕ → ι → L2Filtration L}
    {T S U : ℕ → ι → subgroupInProof_17 L} {E : subgroupInProof_17 L}
    (A : AtTopCondition q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : AtTopCondition q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i)
    (hU : ∀ D i, Commute E (U D i)) :
    AtTopCondition q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i :=
  (AtTopCondition.of_eqImpl fun D i => by simp only [mul_smul, hS]).trans <|
    (A.symm.smul fun D i => (T D i)⁻¹ * E).trans <|
    (AtTopCondition.of_eqImpl fun D i => by rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]).trans <|
    (B.smul fun D i => (T D i)⁻¹).trans <|
    AtTopCondition.of_eqImpl fun D i => by rw [mul_smul, inv_smul_smul]

theorem aevalIdentityGt_6 {a : ℕ} {v : ι → VectorModPow p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    AtTopOfForallCondition (X.nlImpl a) p fun _ i => X.ζ (aevalIdentity_2 (v i)) := by
  have := fin.to_subtype
  refine AtTopOfForallCondition.finiteRangeBddAbove (fun i => (⟨v i, i, rfl⟩ : Set.range v)) fun j => ?_
  obtain ⟨_, i₀, rfl⟩ := j
  have e : ∀ i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}, v i.1 = v i₀ :=
    fun i => congrArg Subtype.val i.2
  simp only [e]
  exact (X.subringConditionFinsupp (h i₀)).evalEqZero_3 _

theorem torIdentity {N : MatrixZModCondition Ω} {y : Ω.F} (h : N.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    subgroupSub (N.tor p D t) • y = y :=
  subgroupSubEqX fun c => MatrixZModCondition.stabInProof (h c) _

theorem commutePowBound {g : stableGLModPow p m} {k : ℕ →₀ ℤ} (h : SubringSubmoduleSubfieldCondition g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    Commute (X.a g) (subgroupSub ((X.powBoundInProof_16 k).tor p D t)) := by
  show _ * _ = _ * _
  rw [X.torEqSubfield, X.subfieldEqPowBound h]

theorem polynomialIdentity_2 {a : ℕ} (ha : a ≠ 0) (t : ι → (PrimeFieldClosure p)ˣ) {s : ℕ → ι → (mvPolynomialMatrix Ω)ˣ} {v : ι → VectorModPow p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.nlImpl 0).CommuteIsHomogeneousCondition (s D i).1) (mulBoundInProof : ∀ D i, (X.nlImpl a).CommuteIsHomogeneousCondition (s D i).1)
    (toNNRealInProof : ∀ D i, Commute (X.a (submoduleInProof_42 0 (basisVec a))) (subgroupSub (s D i))) :
    AtTopCondition p (fun D i => (subgroupSub ((X.nlImpl 0).tor p D (t i))⁻¹ * X.a (submoduleInProof_42 0 (basisVec a)) *
            subgroupSub ((X.nlImpl 0).tor p D (t i))) • subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i)))
      fun D i => subgroupSub ((X.nlImpl a).tor p D (t i) * s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec a + v i))) := by
  have powLeAck : ∀ f : VectorModPow p m → VectorModPow p m, (Set.range fun i => f (v i)).Finite := fun f =>
    (fin.image f).subset (Set.range_subset_iff.2 fun i => ⟨v i, ⟨i, rfl⟩, rfl⟩)
  have e0 : ∀ i, (basisVec 0 + v i : VectorModPow p m) 0 = 1 := fun i => by simp [v0]
  have singleIdentity : ∀ i, (basisVec 0 + v i : VectorModPow p m) a = 0 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have e0Impl : ∀ i, (basisVec 0 + (basisVec a + v i) : VectorModPow p m) 0 = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, v0]
  have ea' : ∀ i, (basisVec 0 + (basisVec a + v i) : VectorModPow p m) a = 1 := fun i => by
    simp [Finsupp.single_apply, ha, ha.symm, va]
  have isNonarchimedeanFactorial : ∀ D i, (X.nlImpl a).DifferentiableOnIccCondition (subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i))) := fun D i =>
    (mulBoundInProof D i).comapBound (X.powBoundInProof_24 (aevalIdentity_59 _) (finsuppSingle_20 (singleIdentity i)))
  have x0 : AtTopOfForallCondition (X.nlImpl 0) p fun D i => subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i)) :=
    (aevalIdentityGt_6 X (powLeAck (basisVec 0 + ·)) e0).mvPolynomialIdentity s0
  have y0Impl : AtTopOfForallCondition (X.nlImpl 0) p fun D i => subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec a + v i))) :=
    (aevalIdentityGt_6 X (powLeAck fun w => basisVec 0 + (basisVec a + w)) e0Impl).mvPolynomialIdentity s0
  have maxMatrix : AtTopOfForallCondition (X.nlImpl a) p fun D i => subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec a + v i))) :=
    (aevalIdentityGt_6 X (powLeAck fun w => basisVec 0 + (basisVec a + w)) ea').mvPolynomialIdentity mulBoundInProof
  have A := SubfieldActSubgroupZModModulesData.powBoundGt (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) x0
    (AtTopOfForallCondition.zeroDivStab isNonarchimedeanFactorial) t
  have B := SubfieldActSubgroupZModModulesData.powBoundGt (k := Finsupp.single 0 1) (k' := Finsupp.single a 1) y0Impl maxMatrix t
  simp only [map_mul] at A B
  have hE : ∀ D i, X.a (submoduleInProof_42 0 (basisVec a)) • subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i)) =
      subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec a + v i))) := fun D i => by
    rw [← mul_smul, (toNNRealInProof D i).eq, mul_smul, X.zModSubfieldEq _ (aevalIdentity_59 _), aevalIdentityIdentity_3, submoduleEqErase, e0 i,
      one_smul, Finsupp.erase_single_ne ha.symm, add_assoc, add_comm (v i)]
  have hU : ∀ D i, Commute (X.a (submoduleInProof_42 0 (basisVec a)))
      (subgroupSub ((X.powBoundInProof_16 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D (t i))) :=
    fun D i => commutePowBound X (submoduleInProof_133 fun l hl => by
      rcases eq_or_ne l a with rfl | h
      · exact (hl (by simp [Finsupp.single_apply, ha, ha.symm])).elim
      · simp [Finsupp.single_apply, h.symm]) D (t i)
  refine (AtTopCondition.of_eqImpl fun D i => by rw [map_inv]).trans <|
    (mulGt_68 (T := fun D i => subgroupSub ((X.nlImpl 0).tor p D (t i)))
      (S := fun D i => subgroupSub ((X.nlImpl a).tor p D (t i))) A B
      (fun D i => torIdentity (isNonarchimedeanFactorial D i) D (t i)) hE hU).trans <|
    AtTopCondition.of_eqImpl fun D i => by rw [map_mul, mul_smul]

section Right
open Classical in
def mulEqIsOfFinOrder (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : (mvPolynomialMatrix Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.nlImpl l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def inlIdentity (m : ℕ) (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (i : ι) : VectorModPow p m :=
  (𝔞.map fun l => if l.2 i = 0 then 0 else basisVec l.1).sum
def rhs (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : Ω.F :=
  subgroupSub (mulEqIsOfFinOrder X 𝔞 D i) • X.ζ (aevalIdentity_2 (basisVec 0 + inlIdentity m 𝔞 i))

variable {𝔞 hHaSingleIdentity : List (ℕ × (ι → PrimeFieldClosure p))} {l : ℕ × (ι → PrimeFieldClosure p)} {i : ι}
theorem torUnitsEq (h : l.2 i = 0) (D : ℕ) : mulEqIsOfFinOrder X (l :: 𝔞) D i = mulEqIsOfFinOrder X 𝔞 D i := by
  simp [mulEqIsOfFinOrder, h]
theorem torIdentity_9 (h : l.2 i ≠ 0) (D : ℕ) :
    mulEqIsOfFinOrder X (l :: 𝔞) D i = (X.nlImpl l.1).tor p D (Units.mk0 _ h) * mulEqIsOfFinOrder X 𝔞 D i := by
  simp [mulEqIsOfFinOrder, h]
theorem inlIdentityIdentity_8 (h : l.2 i = 0) : inlIdentity m (l :: 𝔞) i = inlIdentity m 𝔞 i := by
  simp [inlIdentity, h]
theorem inlIdentityEqSubmoduleSubfield (h : l.2 i ≠ 0) : inlIdentity m (l :: 𝔞) i = basisVec l.1 + inlIdentity m 𝔞 i := by
  simp [inlIdentity, h]

theorem rangeInlIdentity (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) : (Set.range (inlIdentity m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (Set.range_subset_iff.2 fun i => by simp [inlIdentity])
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (basisVec l.1 + ·))).subset (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : l.2 i = 0
    · exact .inl ⟨i, (inlIdentityIdentity_8 h).symm⟩
    · exact .inr ⟨_, ⟨i, rfl⟩, (inlIdentityEqSubmoduleSubfield h).symm⟩

theorem inlIdentityEqZMod {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : inlIdentity m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => simp [inlIdentity]
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rw [inlIdentityIdentity_8 hl, ih]
    · rw [inlIdentityEqSubmoduleSubfield hl, Finsupp.add_apply, ih, add_zero]
      simp [Finsupp.single_apply, h l (by simp)]

theorem prodInductionMemMap {P : (mvPolynomialMatrix Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u'))
    {D : ℕ} (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.nlImpl l.1).tor p D t)) (i : ι) : P (mulEqIsOfFinOrder X 𝔞 D i) := by
  unfold mulEqIsOfFinOrder
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem commuteOneRight (a D : ℕ) (i : ι) : (X.nlImpl a).CommuteIsHomogeneousCondition (mulEqIsOfFinOrder X 𝔞 D i).1 :=
  prodInductionMemMap X (P := fun u => (X.nlImpl a).CommuteIsHomogeneousCondition u.1) (fun _ => Commute.one_right _)
    (fun _ _ h h' => h.mul h') (fun l _ t => X.powBoundInProof_116 _ _ _) i

theorem commuteSubmodule {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (submoduleInProof_42 0 (basisVec a))) (subgroupSub (mulEqIsOfFinOrder X 𝔞 D i)) :=
  prodInductionMemMap X (P := fun u => Commute (X.a (submoduleInProof_42 0 (basisVec a))) (subgroupSub u))
    (by rw [map_one]; exact Commute.one_right _)
    (fun _ _ h h' => by rw [map_mul]; exact h.mul_right h')
    (fun l hl t => commutePowBound X (k := Finsupp.single l.1 1) (submoduleInProof_133 fun l' hl' => by
      rcases eq_or_ne l' a with rfl | h
      · exact (hl' (by simp [Finsupp.single_apply, h0 l hl, ha l hl])).elim
      · simp [Finsupp.single_apply, h.symm]) D t) i

theorem rhsInProof_2 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : AtTopOfForallCondition (X.nlImpl 0) p (rhs X 𝔞) :=
  (aevalIdentityGt_6 X (v := fun i => basisVec 0 + inlIdentity m 𝔞 i)
    (((rangeInlIdentity 𝔞).image (basisVec 0 + ·)).subset
      (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [inlIdentityEqZMod h0]).mvPolynomialIdentity fun D i => commuteOneRight X 0 D i

theorem rhsIdentity (h : 𝔞.Perm hHaSingleIdentity) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X hHaSingleIdentity D i := by
  have hvImpl : inlIdentity m 𝔞 i = inlIdentity m hHaSingleIdentity i := by
    unfold inlIdentity
    exact (h.map _).sum_eq
  have ht : mulEqIsOfFinOrder X 𝔞 D i = mulEqIsOfFinOrder X hHaSingleIdentity D i := by
    unfold mulEqIsOfFinOrder
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs <;> first | exact .one_left _ | exact .one_right _ |
      exact Commute.units_val_iff.1 (X.powBoundInProof_116 _ _ _ _)
  unfold rhs
  rw [hvImpl, ht]

theorem gamGt (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    AtTopCondition p (fun D i => X.gam 0 (basisVec l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h0Impl : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine rhsInProof_3 (fun i => l.2 i = 0) (AtTopCondition.of_eqImpl fun D i => ?_) ?_
  · rw [i.2, X.gamEqOne, one_smul, rhs, rhs, torUnitsEq X i.2, inlIdentityIdentity_8 i.2]
  · have S := polynomialIdentity_2 X (h0 l (by simp)) (fun i : {i // ¬ l.2 i = 0} => Units.mk0 _ i.2)
      (s := fun D i => mulEqIsOfFinOrder X 𝔞 D i.1) (v := fun i => inlIdentity m 𝔞 i.1)
      ((rangeInlIdentity 𝔞).subset (Set.range_subset_iff.2 fun i => ⟨i.1, rfl⟩))
      (fun i => inlIdentityEqZMod h0Impl i.1) (fun i => inlIdentityEqZMod ha i.1) (fun D i => commuteOneRight X 0 D i.1)
      (fun D i => commuteOneRight X l.1 D i.1) (fun D i => commuteSubmodule X h0Impl ha D i.1)
    refine (AtTopCondition.of_eqImpl fun D i => ?_).trans (S.trans (AtTopCondition.of_eqImpl fun D i => ?_))
    · rw [SubfieldActSubgroupZModModulesData.gam, dite_eq_right i.2]
      rfl
    · rw [rhs, torIdentity_9 X i.2, inlIdentityEqSubmoduleSubfield i.2]
end Right

end ArithmeticProofFramework.PrimePowerModules.UnitsValIffRightTheory

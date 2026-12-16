module

public import P.ResidueGeometry.GroupActionModules.RhsHl
public import P.ResidueGeometry.GroupActionModules.DomLCongrSingleK

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry

section CommuteIsHomogeneousCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def EraseNeCondition (N : MatrixZModCondition M) (e : subgroupInProof_17 (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.subInProof_3 (N.instMulIdentityCard f)) = (e.1 S).subInProof_3 (N.instMulIdentityCard f)

namespace EraseNeCondition
variable {N : MatrixZModCondition M} {e e' : subgroupInProof_17 (M.Sub Unit)}
theorem ackMembership : EraseNeCondition N 1 :=
  fun _ _ => rfl
theorem mul (h : EraseNeCondition N e) (h' : EraseNeCondition N e') : EraseNeCondition N (e * e') :=
  fun f S => (congrArg e.1 (h' f S)).trans (h f _)
theorem inlMemInr {l : List (subgroupInProof_17 (M.Sub Unit))} (h : ∀ e ∈ l, EraseNeCondition N e) : EraseNeCondition N l.prod :=
  List.prod_induction _ (fun _ _ => mul) ackMembership h
theorem mvPolynomialIdentity {u : (mvPolynomialMatrix M)ˣ} (h : N.CommuteIsHomogeneousCondition u.1) : EraseNeCondition N (subgroupSub u) :=
  fun f S => by
    change (S.subInProof_3 _).subInProof_3 u.1 = (S.subInProof_3 u.1).subInProof_3 _
    rw [← SubmoduleSystem.Sub.mulIdentity_15, ← SubmoduleSystem.Sub.mulIdentity_15, (h f).eq]
theorem matrixInProof_95 (h : EraseNeCondition N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : LocSubmoduleCondition_2 (N.instMulIdentityCard f) x y c) :
    LocSubmoduleCondition_2 (N.instMulIdentityCard f) (e • x) (e • y) c :=
  fun a => by
    rw [subgroupInProof_17.stepBoundInProof, subgroupInProof_17.stepBoundInProof, ← h]
    exact e.1.monotone (s a)
theorem torIdentity_2 (h : EraseNeCondition N e) (p D : ℕ) (t : Kˣ) :
    e * subgroupSub (N.tor p D t) = subgroupSub (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end EraseNeCondition

theorem AtTopOfForallCondition.monoMatrixGt {N : MatrixZModCondition M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : AtTopOfForallCondition N p y)
    {e : ℕ → ι → subgroupInProof_17 (M.Sub Unit)}
    (he : ∀ D i, EraseNeCondition N (e D i)) : AtTopOfForallCondition N p fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i f hf hp => (he D i).matrixInProof_95 (hD i f hf hp)
end CommuteIsHomogeneousCondition

section ValuationFilterCondition
variable {p m : ℕ}
theorem submoduleInProof_473 {k : ℕ →₀ ℤ} {a : ℕ} {u : VectorModPow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    SubringSubmoduleSubfieldCondition (submoduleInProof_42 a u) k k :=
  submoduleInProof_133 (valueEqZero_110.2 fun l hl => by
    by_cases e : l = a
    · rw [e, Finsupp.erase_same]
    · rw [Finsupp.erase_ne e]
      exact not_not.1 fun hu => hl (h l e hu))
theorem submoduleIdentity_129 {a : ℕ} (ha : a ≠ 0) {w : VectorModPow p m} (hw : w 0 = 0) (u : VectorModPow p m) :
    submoduleInProof_42 a w * submoduleInProof_42 0 u = submoduleInProof_42 0 (u + u a • w.erase a) * submoduleInProof_42 a w :=
  Subtype.ext (LinearEquiv.ext fun v => Finsupp.ext fun l => by
    change ((submoduleInProof_42 a w).1 ((submoduleInProof_42 0 u).1 v)) l = ((submoduleInProof_42 0 _).1 ((submoduleInProof_42 a w).1 v)) l
    simp only [submoduleEqErase, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring)
theorem aevalIdentity_59 (v : VectorModPow p m) : ModulesCondition (aevalIdentity_2 v) :=
  .inl (Submodule.fg_span_singleton _)
theorem aevalIdentitySubmoduleSubfield_2 (k : ℕ →₀ ℤ) (a : ℕ) : ConstantHAbcStatementCondition k (aevalIdentity_2 (basisVec a : VectorModPow p m)) :=
  leAntisymmLeISupOfLe ((Submodule.span_singleton_le_iff_mem _ _).2
    (valueEqZero_110.2 fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e])))
end ValuationFilterCondition

variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

namespace SubfieldActSubgroupZModModulesData
theorem actApp_4 {g : stableGLModPow p m} {N : MatrixZModCondition Ω} (h : X.subfieldInProof_8 g N = N) : EraseNeCondition N (X.a g) :=
  fun f S => by
    change (X.act.hom g).app Unit (S.subInProof_3 _) = ((X.act.hom g).app Unit S).subInProof_3 _
    rw [appIdentity_20, N.measurableIdCellIdentityEq (X.act.coneStep g), show N.map (X.act.coneStep g) = N from h]
theorem powBoundGam {k : ℕ →₀ ℤ} {a : ℕ} {u : VectorModPow p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a)
    (D : ℕ) (t : PrimeFieldClosure p) :
    EraseNeCondition (X.powBoundInProof_16 k) (X.gam a u D t) := by
  unfold gam
  split
  · exact EraseNeCondition.ackMembership
  · exact ((EraseNeCondition.mvPolynomialIdentity (X.powBoundInProof_116 k _ _).fderivIdentity).mul (X.actApp_4 (X.subfieldEqPowBound (submoduleInProof_473 h)))).mul
      (EraseNeCondition.mvPolynomialIdentity (X.powBoundInProof_116 k _ _))
theorem powBoundInProof_290 {k : ℕ →₀ ℤ} {𝔴 : submoduleSubfieldSubfield_2 p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0)
    (D : ℕ) (i : ι) :
    EraseNeCondition (X.powBoundInProof_16 k) (X.subInProof_11 𝔴 D i) := by
  unfold subInProof_11 subInProof_6 submoduleSubfieldSubfield_2.at
  refine EraseNeCondition.inlMemInr fun e he => ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.powBoundGam (h x hx) D _
theorem powBoundEqAevalIdentity (k : ℕ →₀ ℤ) (a D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    subgroupSub ((X.powBoundInProof_16 k).tor p D t) • X.ζ (aevalIdentity_2 (basisVec a)) = X.ζ (aevalIdentity_2 (basisVec a)) :=
  subgroupSubEqX fun c => MatrixZModCondition.stabInProof (X.powBoundInProof_24 (aevalIdentity_59 _) (aevalIdentitySubmoduleSubfield_2 k a) c) _

theorem gamIdentity_22 (x : VectorModPow p m × (ι → PrimeFieldClosure p)) (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    X.subInProof_11 (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i) * X.subInProof_11 𝔴 D i := by simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at]
theorem valuationBoundEqSupport (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) : X.valuationBound_13 𝔴 D i = X.subInProof_11 𝔴 D i • X.ζ (aevalIdentity_2 (basisVec 0)) := rfl
theorem valuationBoundEqGam (x : VectorModPow p m × (ι → PrimeFieldClosure p)) (𝔴 : submoduleSubfieldSubfield_2 p m ι) (D : ℕ) (i : ι) :
    X.valuationBound_13 (x :: 𝔴) D i = X.gam 0 x.1 D (x.2 i) • X.valuationBound_13 𝔴 D i :=
  (by rw [valuationBoundEqSupport, valuationBoundEqSupport, gamIdentity_22, mul_smul])
theorem torEqSubfield_2 (𝔴 : submoduleSubfieldSubfield_2 p m ι) (r : ι → (PrimeFieldClosure p)ˣ) (D : ℕ) (i : ι) :
    subgroupSub ((X.nlImpl 0).tor p D (r i))⁻¹ * X.subInProof_11 𝔴 D i * subgroupSub ((X.nlImpl 0).tor p D (r i)) =
      X.subInProof_11 (𝔴.map fun x => (x.1, (fun i => (r i : PrimeFieldClosure p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [subInProof_11, subInProof_6, submoduleSubfieldSubfield_2.at]
  | cons x 𝔴 ih =>
    simp only [List.map_cons, gamIdentity_22, Pi.mul_apply]
    rw [← ih, ← torEqGam]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
theorem submoduleEqGam {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : VectorModPow p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.a (submoduleInProof_42 a (basisVec b)) * X.gam 0 u D t = X.gam 0 (u + u a • basisVec b) D t * X.a (submoduleInProof_42 a (basisVec b)) := by
  have hS : EraseNeCondition (X.nlImpl 0) (X.a (submoduleInProof_42 a (basisVec b))) := X.actApp_4 (X.subfieldEqPowBound (submoduleInProof_473 fun l _ hl => by
    have hlb : l = b := not_not.1 fun e => hl (Finsupp.single_eq_of_ne e)
    rw [hlb, Finsupp.single_eq_of_ne hb, Finsupp.single_eq_of_ne ha]))
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [gamEqOne, gamEqOne, mul_one, one_mul]
  have h1 := hS.torIdentity_2 p D t⁻¹
  rw [map_inv] at h1
  have hsh : X.a (submoduleInProof_42 a (basisVec b)) * X.a (submoduleInProof_42 0 u) =
      X.a (submoduleInProof_42 0 (u + u a • basisVec b)) * X.a (submoduleInProof_42 a (basisVec b)) := by
    rw [← map_mul, ← map_mul, submoduleIdentity_129 ha (Finsupp.single_eq_of_ne hb.symm) u,
      Finsupp.erase_single_ne hab]
  rw [gam, gam, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
    ← mul_assoc, ← mul_assoc, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (X.a (submoduleInProof_42 a (basisVec b))) (X.a (submoduleInProof_42 0 u)), hsh]
  simp only [mul_assoc, hS.torIdentity_2 p D t]
open Classical in
theorem submoduleEqValuationBound {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) (𝔴 : submoduleSubfieldSubfield_2 p m ι)
    (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (submoduleInProof_42 a (basisVec b))) • X.valuationBound_13 𝔴 D i =
      X.valuationBound_13 (𝔴.flatMap fun x => [x, (x.1 a • basisVec b,
        (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, valuationBoundEqAevalIdentity]
    split_ifs
    · exact one_smul _ _
    · rw [X.zModSubfieldEq _ (aevalIdentity_59 _), aevalIdentityIdentity_3, submoduleIdentity_25 _ ha.symm]
  | cons x 𝔴 ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, valuationBoundEqGam, ← ih, Pi.mul_apply]
    by_cases hs : s i = 0
    · simp only [hs, if_true, zero_mul, gamEqOne, one_smul]
    · simp only [hs, if_false, one_mul]
      conv_lhs => rw [smul_smul, X.submoduleEqGam ha hb hab, X.gamIdentity_7, mul_smul, mul_smul]
end SubfieldActSubgroupZModModulesData

end ArithmeticProofFramework.PrimePowerModules

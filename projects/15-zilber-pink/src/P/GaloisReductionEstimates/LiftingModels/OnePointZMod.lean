module
public import P.GaloisReductionEstimates.LiftingModels.FinsuppSingleEqSubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (FinsuppSingleCondition_2)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}
namespace IsDenseAtTopTheory
theorem powBoundInProof_21 : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem zModIdentity_26 (n : ℕ) (hn : n < p) : digitAt p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow j.succ_ne_zero p)
  simp [digitAt, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem zModEqC (c : ZMod p) : digitAt p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [zModIdentity_26 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
theorem zModEqFinsupp (l : ℕ) : reduceModP (basisVec l : VectorModPow p j) = Finsupp.single l 1 := by
  simpa [reduceModP, basisVec] using
    congrArg (Finsupp.single l) (zModIdentity_26 (p := p) (j := j) 1 (Fact.out : p.Prime).one_lt)
theorem zModIdentity_4 (a b : VectorModPow p j) : reduceModP (a + b) = reduceModP a + reduceModP b :=
  Finsupp.ext fun l => by simp [reduceModP, zModIdentity_5]
theorem zModIdentity_11 (c : ZMod (p ^ (j + 1))) (a : VectorModPow p j) : reduceModP (c • a) = digitAt p 0 c • reduceModP a :=
  Finsupp.ext fun l => by simp [reduceModP, zModIdentity_6]
theorem zModEqD (d : FpSpace p) : ∃ a : VectorModPow p j, reduceModP a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp),
    Finsupp.ext fun l => by
      rw [reduceModP, Finsupp.mapRange_apply, Finsupp.mapRange_apply]; exact zModEqC _⟩
theorem filterIdentity_2 (g : stableGLModPow p j) : ∃ c : eventuallyFixingGL p, ∀ a, c.1 (reduceModP a) = reduceModP (g.1 a) := by
  obtain ⟨b, -, hb, -⟩ := subgroupIdentity (p := p) (n := j)
  exact ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
theorem finrankLeTotalDegree (l : ℕ) : column (1 : stableGLModPow p j) l = basisVec l := rfl
theorem zModNeZero (g : stableGLModPow p j) (i : ℕ) : reduceModP (column g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := filterIdentity_2 g
  rw [column, ← hc, zModEqFinsupp]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero)
theorem linearIndependentZMod_2 {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : FpSpace p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := Finsupp.ext_iff.1 hst i
  have h2 := Finsupp.ext_iff.1 hst i'
  simp [h, Ne.symm h] at h1 h2
  exact ⟨h1, h2⟩
theorem finrankIdentityIdentity_4 {i : ℕ} {a : VectorModPow p j} (ha : ¬ IsSupportedBelow p i (reduceModP a)) :
    ∃ g : stableGLModPow p j, column g i = a ∧ ∀ l < i, column g l = basisVec l := by
  let v : Fin (i + 1) → VectorModPow p j := Fin.snoc (fun k : Fin i => basisVec k) a
  have hvImpl : (fun k => reduceModP (v k)) =
      Fin.snoc (fun k : Fin i => (Finsupp.single (k : ℕ) 1 : FpSpace p)) (reduceModP a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k => by simp [v, zModEqFinsupp]) k
  have indep : LinearIndependent (ZMod p) fun k => reduceModP (v k) := by
    rw [hvImpl, linearIndependent_finSnoc]
    refine ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i => (k : ℕ))
      Fin.val_injective,
      fun mem => ha (Finset.coe_subset.1 ((Finsupp.mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Finsupp.single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := derivationIdentity v indep Fin.valEmbedding
  refine ⟨g, ?_, fun l hl => ?_⟩
  · simpa [v] using hg (Fin.last i)
  · have := hg (Fin.castSucc ⟨l, hl⟩)
    simp only [v, Fin.snoc_castSucc] at this
    exact this
theorem iffInfty {d : FpSpace p} : IsSupportedBelow p 0 d ↔ d = 0 := by
  simp [IsSupportedBelow, Finset.subset_empty]
theorem dNeZero_2 {i : ℕ} {d : FpSpace p} (h : ¬ IsSupportedBelow p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [IsSupportedBelow])
theorem finrankIdentityEqA {a : VectorModPow p j} (ha : reduceModP a ≠ 0) : ∃ g : stableGLModPow p j, column g 0 = a := by
  obtain ⟨g, hg, -⟩ := finrankIdentityIdentity_4 (i := 0) (a := a) (by rwa [iffInfty])
  exact ⟨g, hg⟩
theorem supportSubsetRange_2 {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  eventually_atTop.2 ⟨a.support.sup id + 1, fun _ hn _ hx =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le hn)⟩
theorem submoduleBound_37 {d : FpSpace p} {n : ℕ} (h : d.support ⊆ Finset.range n) :
    Submodule.span (ZMod p) {d} ≤ coordSubspace p n :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 h))
theorem submoduleBound_6 (d : FpSpace p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ coordSubspace p n :=
  (supportSubsetRange_2 d).mono fun _ h => submoduleBound_37 h
theorem finsuppLapply_2 (i : ℕ) : IsNonzeroFinitelySupported p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩⟩
  · have := LinearMap.congr_fun h (Finsupp.single i 1)
    simp at this
  · simp [e, Finsupp.single_apply]
    omega
theorem isHomogeneousIffClosure {d : FpSpace p} (hd : d ≠ 0) : ∃ φ : FpDual p, IsNonzeroFinitelySupported p φ ∧ φ d ≠ 0 := by
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
  exact ⟨Finsupp.lapply l, finsuppLapply_2 l, by simpa using hl⟩
theorem AtTopSubgroupZModCondition.finsuppEqZero_2 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  eventually_forall_ge_atTop.2 hφ.2
private theorem valueEqZero_190 {φ : FpDual p} {i : ℕ} (hφ : FinsuppSingleCondition_2 p i φ) {d : FpSpace p}
    (hd : d.support ⊆ Finset.range i) : φ d = 0 := by
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finsupp.smul_single_one, map_smul, hφ k (Finset.mem_range.1 (hd hk)), _root_.smul_zero]
theorem toLinearMapIdentity_2 {g : stableGLModPow p j} {i : ℕ} (hg : stableGL.ActsBelow g i) {c : eventuallyFixingGL p}
    (hc : ∀ a, c.1 (reduceModP a) = reduceModP (g.1 a))
    {φ : FpDual p} (hφ : FinsuppSingleCondition_2 p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := Finsupp.lhom_ext fun l b => by
    show φ (c.1 (Finsupp.single l b)) = φ (Finsupp.single l b)
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (Finsupp.single l 1) = reduceModP (g.1 (basisVec l)) by rw [← hc, zModEqFinsupp]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl]
      exact valueEqZero_190 hφ (Finsupp.support_mapRange.trans (hg.2 l hl))
    · rw [show (basisVec l : VectorModPow p j) = Finsupp.single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (zModEqFinsupp l)
  exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
def onePointZMod_27 (j : ℕ) : OnePoint (ZMod p) → VectorModPow p j
  | OnePoint.infty => basisVec 1
  | (s : ZMod p) => basisVec 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • basisVec 1
def onePointZMod_28 (j : ℕ) : OnePoint (ZMod p) → VectorModPow p j
  | OnePoint.infty => basisVec 0
  | (_ : ZMod p) => basisVec 1
omit [Fact p.Prime] in
theorem inftyEq (v : OnePoint (ZMod p)) : evenForm (onePointZMod_27 j v) = onePointZMod (evenForm (basisVec 0)) (evenForm (basisVec 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show linearForm _ evenEmbedding (basisVec 0 + _ • basisVec 1) = _
    rw [formEqSym, mulEqMvPolynomial]
    rfl
omit [Fact p.Prime] in
theorem submoduleZModIdentity_8 (v : OnePoint (ZMod p)) :
    evenForm (onePointZMod_28 j v) = onePointZMod_2 (evenForm (basisVec 0)) (evenForm (basisVec 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl
theorem zModEqFinsupp_3 (v : OnePoint (ZMod p)) :
    reduceModP (onePointZMod_27 j v) = onePointZMod_9 p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact zModEqFinsupp 1
  | coe s =>
    show reduceModP (basisVec 0 + _ • basisVec 1) = Finsupp.single 0 1 + s • Finsupp.single 1 1
    rw [zModIdentity_4, zModIdentity_11, zModEqFinsupp, zModEqFinsupp, zModEqC]
omit [Fact p.Prime] in
theorem supportSubsetRange_3 (v : OnePoint (ZMod p)) :
    (onePointZMod_27 j v).support ⊆ Finset.range 2 ∧ (onePointZMod_28 j v).support ⊆ Finset.range 2 := by
  have h : ∀ a : VectorModPow p j, (∀ x, 2 ≤ x → a x = 0) → a.support ⊆ Finset.range 2 :=
    fun a h x hx => Finset.mem_range.2 (by_contra fun hx2 =>
      (Finsupp.mem_support_iff.1 hx) (h x (by omega)))
  have n0 : ∀ x, 2 ≤ x → (0 : ℕ) ≠ x ∧ (1 : ℕ) ≠ x := fun x hx => ⟨by omega, by omega⟩
  induction v using OnePoint.rec <;>
    exact ⟨h _ fun x hx => by simp [onePointZMod_27, n0 x hx], h _ fun x hx => by simp [onePointZMod_28, n0 x hx]⟩
theorem finrankIdentityIdentity_8 (v : OnePoint (ZMod p)) :
    ∃ g : stableGLModPow p j, column g 0 = onePointZMod_27 j v ∧ column g 1 = onePointZMod_28 j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (column g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (column (1 : stableGLModPow p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k => reduceModP (![onePointZMod_27 j v, onePointZMod_28 j v] k) := by
    rw [show (fun k => reduceModP (![onePointZMod_27 j v, onePointZMod_28 j v] k)) = ![reduceModP (onePointZMod_27 j v), reduceModP (onePointZMod_28 j v)]
      from funext fun k => by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [onePointZMod_27, onePointZMod_28, zModEqFinsupp] using linearIndependentZMod_2 (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, zModEqFinsupp_3 (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [onePointZMod_9, onePointZMod_28, zModEqFinsupp] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := derivationIdentity _ indep Fin.valEmbedding
  have g0Impl : column g 0 = onePointZMod_27 j v := hg 0
  have g1 : column g 1 = onePointZMod_28 j v := hg 1
  refine ⟨g, g0Impl, g1, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    g0Impl, g1, finrankLeTotalDegree]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {basisVec 0 + _ • basisVec 1, basisVec 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩
end IsDenseAtTopTheory
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry

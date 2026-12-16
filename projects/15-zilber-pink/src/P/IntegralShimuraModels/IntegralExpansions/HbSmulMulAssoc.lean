import Mathlib

set_option autoImplicit false

namespace PureShimura.distLeAdd.T
open MvPolynomial

variable {k σ : Type*} [Field k] (V : ValuationSubring k)
def Ci (a : MvPolynomial σ k) : Prop := ∀ d, a.coeff d ∈ V
def SubgroupCondition (a : MvPolynomial σ k) : Prop := Ci V a ∧ ∃ d, V.valuation (a.coeff d) = 1
variable {V}

theorem subtypeIff {a : MvPolynomial σ k} : Ci V a ↔ a ∈ (map V.subtype : MvPolynomial σ V →+* _).range := by
  refine ⟨fun h => ?_, by rintro ⟨b, rfl⟩ d; rw [coeff_map]; exact (b.coeff d).2⟩
  rw [a.as_sum]
  exact sum_mem fun d _ => ⟨monomial d ⟨_, h d⟩, map_monomial ..⟩

theorem subgroupConditionIffIsLocalRing {b : MvPolynomial σ V} : SubgroupCondition V (map V.subtype b) ↔ map (IsLocalRing.residue V) b ≠ 0 := by
  rw [SubgroupCondition, and_iff_right (subtypeIff.mpr ⟨b, rfl⟩), ne_zero_iff]
  refine exists_congr fun d => ?_
  rw [coeff_map, coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit, V.valuation_eq_one_iff]; rfl

theorem SubgroupCondition.mul {a b : MvPolynomial σ k} (ha : SubgroupCondition V a) (hb : SubgroupCondition V b) : SubgroupCondition V (a * b) := by
  obtain ⟨a, rfl⟩ := subtypeIff.mp ha.1
  obtain ⟨b, rfl⟩ := subtypeIff.mp hb.1
  rw [← map_mul, subgroupConditionIffIsLocalRing, map_mul]
  exact mul_ne_zero (subgroupConditionIffIsLocalRing.mp ha) (subgroupConditionIffIsLocalRing.mp hb)

theorem SubgroupCondition.evalIffFilter {a : MvPolynomial σ k} (ha : SubgroupCondition V a) : a ≠ 0 := by
  rintro rfl; simpa using ha.2

theorem subgroupConditionMonomial (d : σ →₀ ℕ) : SubgroupCondition V (monomial d (1 : k)) := by
  rw [← map_one V.subtype, ← map_monomial, subgroupConditionIffIsLocalRing]; simp

theorem Ci.smul {a : MvPolynomial σ k} (ha : Ci V a) {c : k} (hc : c ∈ V) : Ci V (c • a) :=
  fun d => mul_mem hc (ha d)

theorem mvPolynomialEqSubtype (V : ValuationSubring k) {a : MvPolynomial σ k} (h : a ≠ 0) : ∃ c : k, c ≠ 0 ∧ SubgroupCondition V (c • a) := by
  obtain ⟨d, hd, m⟩ := a.support.exists_max_image (fun d => V.valuation (a.coeff d)) (support_nonempty.mpr h)
  have n := mem_support_iff.mp hd
  refine ⟨_, inv_ne_zero n, fun e => (V.valuation_le_one_iff _).mp ?_, d, by simp [n]⟩
  rw [coeff_smul, smul_eq_mul, map_mul, map_inv₀]
  refine inv_mul_le_one_of_le₀ ?_ zero_le'
  by_cases he : e ∈ a.support
  · exact m e he
  · simp [notMem_support_iff.mp he]

theorem Ci.aInProof {a b : MvPolynomial σ k} (hb : SubgroupCondition V b) (h : Ci V (a * b)) : Ci V a := by
  by_cases a0 : a = 0
  · intro d; simp [a0]
  obtain ⟨c, c0, hc⟩ := mvPolynomialEqSubtype V a0
  obtain ⟨d, hd⟩ := (hc.mul hb).2
  rw [smul_mul_assoc, coeff_smul, smul_eq_mul, map_mul] at hd
  rw [← inv_smul_smul₀ c0 a]
  refine hc.1.smul ((V.valuation_le_one_iff _).mp ?_)
  rw [map_inv₀, ← eq_inv_of_mul_eq_one_right hd]
  exact (V.valuation_le_one_iff _).mpr (h d)

variable (V σ) (F : Type*) [Field F] [Algebra (MvPolynomial σ k) F] [IsFractionRing (MvPolynomial σ k) F] [Algebra k F]
  [IsScalarTower k (MvPolynomial σ k) F]
local notation "ι" => algebraMap (MvPolynomial σ k) F

omit [IsFractionRing (MvPolynomial σ k) F] in
variable {σ F} in
theorem mapSmulToAlgHomEq (c : k) (a : MvPolynomial σ k) : ι (c • a) = c • ι a :=
  map_smul (IsScalarTower.toAlgHom k (MvPolynomial σ k) F) c a

theorem cNeSubgroupCondition {f : F} (h : f ≠ 0) : ∃ (c : k) (a b : MvPolynomial σ k), c ≠ 0 ∧ SubgroupCondition V a ∧ SubgroupCondition V b ∧ (c • f) * ι b = ι a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) f
  obtain ⟨c, c0, hc⟩ := mvPolynomialEqSubtype V (a := a) fun e => h (by simp [e])
  obtain ⟨c', hValueNonneg_32, hc'⟩ := mvPolynomialEqSubtype V (nonZeroDivisors.ne_zero hb)
  refine ⟨c / c', _, _, div_ne_zero c0 hValueNonneg_32, hc, hc', ?_⟩
  rw [mapSmulToAlgHomEq, mapSmulToAlgHomEq, smul_mul_smul_comm, div_mul_cancel₀ _ hValueNonneg_32, div_mul_cancel₀ _ (div_ne_zero_iff.mp h).2]

def algebraicIndependentIdentity : ValuationSubring F where
  carrier := {f | ∃ a b : MvPolynomial σ k, Ci V a ∧ SubgroupCondition V b ∧ f * ι b = ι a}
  mul_mem' := fun ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨a * a', b * b',
    subtypeIff.mpr (mul_mem (subtypeIff.mp ha) (subtypeIff.mp ha')), hb.mul hb', by rw [map_mul, map_mul, ← e, ← e']; ring⟩
  add_mem' := fun ⟨a, b, ha, hb, e⟩ ⟨a', b', ha', hb', e'⟩ => ⟨a * b' + a' * b, b * b', subtypeIff.mpr (add_mem
    (mul_mem (subtypeIff.mp ha) (subtypeIff.mp hb'.1)) (mul_mem (subtypeIff.mp ha') (subtypeIff.mp hb.1))), hb.mul hb', by
      rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
  one_mem' := ⟨1, 1, (subgroupConditionMonomial 0).1, subgroupConditionMonomial 0, one_mul _⟩
  zero_mem' := ⟨0, 1, fun _ => zero_mem _, subgroupConditionMonomial 0, by simp⟩
  neg_mem' := fun ⟨a, b, ha, hb, e⟩ => ⟨-a, b, subtypeIff.mpr (neg_mem (subtypeIff.mp ha)), hb, by rw [map_neg, ← e, neg_mul]⟩
  mem_or_inv_mem' f := by
    by_cases h : f = 0
    · exact .inl ⟨0, 1, fun _ => zero_mem _, subgroupConditionMonomial 0, by simp [h]⟩
    obtain ⟨c, a, b, c0, ha, hb, e⟩ := cNeSubgroupCondition σ V F h
    refine (V.mem_or_inv_mem c).symm.imp (fun m => ⟨_, b, ha.1.smul m, hb, ?_⟩) fun m => ⟨_, a, hb.1.smul m, ha, ?_⟩
    · rw [mapSmulToAlgHomEq, ← e, smul_mul_assoc, inv_smul_smul₀ c0]
    · rw [mapSmulToAlgHomEq, ← e, smul_mul_assoc, mul_smul_comm, inv_mul_cancel_left₀ h]
variable {V σ F}

theorem iffIsFractionRingInjective {a : MvPolynomial σ k} : ι a ∈ algebraicIndependentIdentity σ V F ↔ Ci V a :=
  ⟨fun ⟨_, _, ha, hb, e⟩ => .aInProof hb (IsFractionRing.injective _ F ((map_mul ..).trans e) ▸ ha),
    fun h => ⟨a, 1, h, subgroupConditionMonomial 0, by simp⟩⟩

theorem divMulCancelMem {a b : MvPolynomial σ k} (ha : Ci V a) (hb : SubgroupCondition V b) : ι a / ι b ∈ algebraicIndependentIdentity σ V F :=
  ⟨a, b, ha, hb, div_mul_cancel₀ _ (by simpa using hb.evalIffFilter)⟩

theorem cDistinct_8 (f : F) : ∃ c : k, c ≠ 0 ∧ c • f ∈ algebraicIndependentIdentity σ V F := by
  by_cases h : f = 0
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  obtain ⟨c, a, b, c0, ha, hb, e⟩ := cNeSubgroupCondition σ V F h
  exact ⟨c, c0, a, b, ha.1, hb, e⟩

theorem valuationBound_70 (W : Submodule k F) (fg : W.FG) (f : F →ₗ[k] k) :
    ∃ c, ∀ y ∈ W, y ∈ algebraicIndependentIdentity σ V F → V.valuation (f y) ≤ V.valuation c := by
  classical
  obtain ⟨s, rfl⟩ := fg
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (MvPolynomial σ k)) s
  obtain ⟨c, c0, hc⟩ := mvPolynomialEqSubtype V (nonZeroDivisors.ne_zero q.2)
  choose! a ha using hq
  have key : ∀ y ∈ Submodule.span k (s : Set F), ∃ r ∈ restrictSupport k (s.biUnion fun y => (a y).support : Set (σ →₀ ℕ)),
      ι r = y * ι (c • q.1) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => exact ⟨c • a y, Submodule.smul_mem _ _ fun d hd => Finset.mem_biUnion.mpr ⟨y, hy, hd⟩, by
        rw [mapSmulToAlgHomEq, mapSmulToAlgHomEq, ha y hy, mul_smul_comm, mul_comm, Algebra.smul_def q.1]⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨r, m, e⟩ := hy
      obtain ⟨r', m', e'⟩ := hz
      exact ⟨r + r', add_mem m m', by rw [map_add, e, e', add_mul]⟩
    | smul t y _ hy =>
      obtain ⟨r, m, e⟩ := hy
      exact ⟨t • r, Submodule.smul_mem _ _ m, by rw [mapSmulToAlgHomEq t, e, smul_mul_assoc]⟩
  obtain ⟨d, -, hd⟩ := (insert 0 (s.biUnion fun y => (a y).support)).exists_max_image
    (fun d => V.valuation (f (ι (monomial d 1) / ι (c • q.1)))) (Finset.insert_nonempty ..)
  refine ⟨f (ι (monomial d 1) / ι (c • q.1)), fun y hy m => ?_⟩
  obtain ⟨r, hr, e⟩ := key y hy
  have ci : Ci V r := iffIsFractionRingInjective.mp (e ▸ mul_mem m (iffIsFractionRingInjective.mpr hc.1))
  rw [eq_div_of_mul_eq (by simpa using hc.evalIffFilter) e.symm, r.as_sum, map_sum, Finset.sum_div, map_sum]
  refine V.valuation.map_sum_le fun x hx => ?_
  rw [← mul_one (r.coeff x), ← smul_eq_mul, ← smul_monomial, mapSmulToAlgHomEq (r.coeff x), smul_div_assoc, map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (ci x))).trans (hd x (Finset.mem_insert_of_mem (hr hx)))

end PureShimura.distLeAdd.T

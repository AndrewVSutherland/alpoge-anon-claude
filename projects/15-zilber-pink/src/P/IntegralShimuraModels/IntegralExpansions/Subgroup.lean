import P.IntegralShimuraModels.IntegralExpansions.Subring
import P.IntegralShimuraModels.IntegralExpansions.ComapIffValuation

set_option autoImplicit false

namespace PureShimura.distLeAdd.T
open MvPolynomial

theorem rankEqOne {k : Type*} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] (V : ValuationSubring k) {c : k}
    (hc : V.valuation c < 1) (ε : k) (ε0 : ε ≠ 0) : ∃ m : ℕ, V.valuation (c ^ m) < V.valuation ε := by
  by_cases c0 : c = 0
  · exact ⟨1, by simpa [c0] using V.valuation.pos_iff.mpr ε0⟩
  set K := IntermediateField.adjoin ℚ ({c, ε} : Set k)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField K := {}
  set U := V.comap (algebraMap K k)
  let c' : U := ⟨⟨c, IntermediateField.subset_adjoin _ _ (.inl rfl)⟩, (V.valuation_le_one_iff c).mp hc.le⟩
  have h : U.valuation c' < 1 := (comapIffValuation_12 V _ _).mpr hc
  have := isDiscreteValuationRingNeTop U fun e => (U.mem_nonunits_iff_or.mp h).elim (fun z => c0 (congrArg Subtype.val z)) (· (e.ge trivial))
  rcases le_or_gt 1 (V.valuation ε) with l | l
  · exact ⟨1, by rw [pow_one]; exact hc.trans_le l⟩
  let ε' : U := ⟨⟨ε, IntermediateField.subset_adjoin _ _ (.inr rfl)⟩, (V.valuation_le_one_iff ε).mp l.le⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible U
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := ε') (fun z => ε0 (congrArg (·.1.1) z)) hπ
  obtain ⟨b, hb⟩ := hj.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.mp
    (hπ.maximalIdeal_eq.le ((U.valuation_lt_one_iff c').mpr h))) j)
  refine ⟨j + 1, ?_⟩
  rw [pow_succ, show c ^ j = ε * b.1.1 from congrArg (·.1.1) hb, map_mul, map_mul, mul_assoc]
  exact mul_lt_of_lt_one_right (V.valuation.pos_iff.mpr ε0)
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr b.2)).trans_lt hc)

theorem isIntegralEqAlgebraMap {G Ω : Type*} [CommRing G] [Field Ω] [Algebra G Ω] {y : Ω} (hy : IsIntegral G y) (p : G)
    (h : ∀ U : ValuationSubring Ω, (∀ a, algebraMap G Ω a ∈ U) → U.valuation (algebraMap G Ω p) < 1 → U.valuation y < 1) :
    ∃ (N : ℕ) (g : Ω), IsIntegral G g ∧ y ^ (N + 1) = algebraMap G Ω p * g := by
  have : (⟨y, hy⟩ : integralClosure G Ω) ∈ (Ideal.span {algebraMap G _ p}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro (P : Ideal _) ⟨l, hP⟩
    obtain ⟨U, m, loc⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (M := P.primeCompl)
      (S := Localization.AtPrime P) (g := (integralClosure G Ω).val.toRingHom)
      fun s => Ne.isUnit fun e => s.2 ((Subtype.ext e : s.1 = 0) ▸ P.zero_mem))
    have k : ∀ a : integralClosure G Ω, a.1 ∈ U ∧ (U.valuation a.1 < 1 ↔ a ∈ P) := fun a => by
      have m' := m (algebraMap _ _ a)
      have := (U.valuation_lt_one_iff ⟨_, m'⟩).symm.trans ((isUnit_map_iff (RingHom.codRestrict _ U.toSubring m) _).not.trans
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P a))
      simp only [IsLocalization.lift_eq] at this m'
      exact ⟨m', this⟩
    exact (k _).2.mp (h U (fun a => (k (algebraMap G _ a)).1) ((k (algebraMap G _ p)).2.mpr (l (Ideal.mem_span_singleton_self _))))
  obtain ⟨N, hN⟩ := this
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hN
  exact ⟨N, g * y, g.2.mul hy, by rw [pow_succ, ← mul_assoc]; exact congrArg (·.1 * y) hg⟩

theorem isIntegralToSubring_2 {k σ F Ω : Type*} [Field k] {V : ValuationSubring k} [Field F] [Algebra (MvPolynomial σ k) F]
    [IsFractionRing (MvPolynomial σ k) F] [Algebra k F] [IsScalarTower k (MvPolynomial σ k) F] [Finite σ] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {i i' : σ} (ne : i ≠ i') {π : k} (hAlgebraMapNeZero_2 : π ≠ 0) (hVMembership_5 : π ∈ V)
    (arch : ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (π ^ m) < V.valuation ε) {e e' : Ω} (he : IsIntegral (subringInProof_26 V F i) e)
    (heImpl : IsIntegral (subringInProof_26 V F i') e') (h : IsIntegral (algebraicIndependentIdentity σ V F).toSubring (π⁻¹ • (e ^ 2 - e)))
    (h' : IsIntegral (algebraicIndependentIdentity σ V F).toSubring (π⁻¹ • (e - e'))) :
    IsIntegral (algebraicIndependentIdentity σ V F).toSubring (π⁻¹ • e) ∨ IsIntegral (algebraicIndependentIdentity σ V F).toSubring (π⁻¹ • (e - 1)) := by
  have := algebraRat.charZero k
  have : CharZero F := (algebraMap k F).charZero_iff (algebraMap k F).injective |>.mp inferInstance
  set L := IntermediateField.adjoin F ({e, e'} : Set Ω)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl); exacts [he.tower_top, heImpl.tower_top])
  have totalDegreeIffEval : ∀ (S : Subring F) (y : L), IsIntegral S y ↔ IsIntegral S y.1 := fun S y =>
    (isIntegral_algHom_iff (L.val.restrictScalars S) Subtype.val_injective).symm
  exact (isIntegralToSubring (L := L) (e := ⟨e, IntermediateField.subset_adjoin _ _ (.inl rfl)⟩)
    (e' := ⟨e', IntermediateField.subset_adjoin _ _ (.inr rfl)⟩) ne hAlgebraMapNeZero_2 hVMembership_5 arch ((totalDegreeIffEval _ _).mpr he) ((totalDegreeIffEval _ _).mpr heImpl)
    ((totalDegreeIffEval _ _).mpr h) ((totalDegreeIffEval _ _).mpr h')).imp (totalDegreeIffEval _ _).mp (totalDegreeIffEval _ _).mp

variable {k σ Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (V : ValuationSubring k) (x : σ → Ω)
def subgroupInProof_8 (w : ValuationSubring Ω) : Prop := (∀ c, V.valuation c < 1 → w.valuation (algebraMap k Ω c) < 1) ∧
  ∀ q, SubgroupCondition V q → w.valuation (aeval x q) = 1
variable {V x}

theorem subgroupInProof_8.ofRealEqOne {w : ValuationSubring Ω} (h : subgroupInProof_8 V x w) {q : MvPolynomial σ k} (hq : Ci V q) : aeval x q ∈ w := by
  classical
  rw [q.as_sum, map_sum]
  refine sum_mem fun d _ => (w.valuation_le_one_iff _).mp ?_
  rcases ((V.valuation_le_one_iff _).mpr (hq d)).eq_or_lt with l | l
  · refine (h.2 _ ⟨?_, d, by rwa [coeff_monomial, if_pos rfl]⟩).le
    rw [← mul_one (q.coeff d), ← smul_eq_mul, ← smul_monomial]; exact (subgroupConditionMonomial d).1.smul (hq d)
  · rw [← mul_one (q.coeff d), ← C_mul_monomial, map_mul, map_mul, h.2 _ (subgroupConditionMonomial d), aeval_C, mul_one]; exact (h.1 _ l).le

theorem valuationLtOne_56 [IsAlgClosed k] [CharZero k] [Finite σ] (hx : AlgebraicIndependent k x) {p : k} (p0 : p ≠ 0) (hp : V.valuation p < 1)
    (rk : ∀ c, V.valuation c < 1 → ∀ ε, ε ≠ 0 → ∃ m : ℕ, V.valuation (c ^ m) < V.valuation ε) (e : σ → Ω)
    (he : ∀ i, IsIntegral (Subring.closure (algebraMap k Ω '' V ∪ Set.range (x · / x i))) (e i)) (i : σ)
    (h : ∀ w, subgroupInProof_8 V x w → w.valuation (e i ^ 2 - e i) < 1 ∧ ∀ j, w.valuation (e i - e j) < 1) {w w' : ValuationSubring Ω}
    (hw : subgroupInProof_8 V x w) (hw' : subgroupInProof_8 V x w') (l : w.valuation (e i) < 1) : w'.valuation (e i) < 1 := by
  have tr : ∀ {R : Type _} [CommRing R] [Algebra R Ω] {S : Subring Ω} {y : Ω}, IsIntegral S y → S ≤ (algebraMap R Ω).range →
      IsIntegral R y := fun hy l => isIntegralAdjoin_2 fun U hU => fMemO hy U fun a => (l a.2).elim fun b hb => hb.subst (hU b)
  by_cases s : ∀ j, j = i
  · obtain ⟨c, hc⟩ : e i ∈ (algebraMap k Ω).range := by
      refine minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible
        (isIntegralAdjoin_2 fun U hU => fMemO (he i) U fun a => (Subring.closure_le (t := U.toSubring)).mpr ?_ a.2)))
      rintro _ (⟨c, -, rfl⟩ | ⟨j, rfl⟩)
      · exact hU c
      · simp [s j, hx.ne_zero i]
    rw [← hc] at l ⊢
    refine hw'.1 c (V.mem_nonunits_iff_or.mpr ((w.mem_nonunits_iff_or.mp l).imp (by simp) fun n m => n ?_))
    simpa [Algebra.smul_def] using hw.ofRealEqOne ((subgroupConditionMonomial 0).1.smul m)
  obtain ⟨j, ne⟩ := not_forall.mp s
  set F := FractionRing (MvPolynomial σ k)
  let _ : Algebra F Ω := (IsFractionRing.liftAlgHom (K := F) hx).toRingHom.toAlgebra
  have : IsScalarTower k F Ω := .of_algebraMap_eq fun c => ((IsFractionRing.liftAlgHom (K := F) hx).commutes c).symm
  have ex : ∀ q, algebraMap F Ω (algebraMap _ F q) = aeval x q := fun q => IsFractionRing.lift_algebraMap hx q
  set G := (algebraicIndependentIdentity σ V F).toSubring
  have cG : ∀ c ∈ V, algebraMap k F c ∈ G := fun c hc => by
    rw [Algebra.algebraMap_eq_smul_one, ← map_one (algebraMap (MvPolynomial σ k) F), ← mapSmulToAlgHomEq]
    exact iffIsFractionRingInjective.mpr ((subgroupConditionMonomial 0).1.smul hc)
  have heImpl : ∀ i, IsIntegral (subringInProof_26 V F i) (e i) := fun i => tr (he i) (Subring.closure_le.mpr (by
    rintro _ (⟨c, hc, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨⟨_, subringIffMvPolynomial.mpr ⟨0, c • 1, (subgroupConditionMonomial 0).1.smul hc, (totalDegree_smul_le ..).trans totalDegree_one.le, rfl⟩⟩,
        (map_div₀ (algebraMap F Ω) _ _).trans (by simp [ex, Algebra.smul_def])⟩
    · exact ⟨⟨_, subringIffMvPolynomial.mpr ⟨1, X j, (subgroupConditionMonomial _).1, (totalDegree_X j).le, rfl⟩⟩,
        (map_div₀ (algebraMap F Ω) _ _).trans (by simp [ex])⟩))
  have hDLeG : ∀ i, IsIntegral G (e i) := fun i => isIntegralInProof_6 (inf_le_left.trans inf_le_left) (heImpl i)
  have up : ∀ U : ValuationSubring Ω, (∀ a : G, algebraMap G Ω a ∈ U) →
      U.valuation (algebraMap F Ω (algebraMap k F p)) < 1 → subgroupInProof_8 V x U := fun U hU l => by
    refine ⟨fun c hc => ?_, fun q hq => le_antisymm ((U.valuation_le_one_iff _).mpr (ex q ▸ hU ⟨_, iffIsFractionRingInjective.mpr hq.1⟩)) ?_⟩
    · obtain ⟨m, hm⟩ := rk c hc p p0
      have : U.valuation (algebraMap F Ω (algebraMap k F (c ^ m / p))) ≤ 1 := (U.valuation_le_one_iff _).mpr
        (hU ⟨_, cG (c ^ m / p) ((V.valuation_le_one_iff _).mp (by rw [map_div₀]; exact div_le_one_of_le₀ hm.le zero_le'))⟩)
      replace := (mul_le_of_le_one_left' this).trans_lt l
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← map_mul U.valuation, ← map_mul (algebraMap k Ω),
        div_mul_cancel₀ _ p0, map_pow, map_pow] at this
      exact not_le.mp fun k => this.not_ge (one_le_pow₀ k)
    · have : U.valuation (algebraMap F Ω (algebraMap _ F (1 : MvPolynomial σ k) / algebraMap _ F q)) ≤ 1 :=
        (U.valuation_le_one_iff _).mpr (hU ⟨_, divMulCancelMem (subgroupConditionMonomial 0).1 hq⟩)
      rw [map_div₀ (algebraMap F Ω), ex, ex, map_div₀ U.valuation] at this
      simpa using (div_le_one₀ (U.valuation.pos_iff.mpr ((map_ne_zero_iff _ hx).mpr hq.evalIffFilter))).mp this
  obtain ⟨N, g, gi, hg⟩ := isIntegralEqAlgebraMap (((hDLeG i).pow 2).sub (hDLeG i)) ⟨_, cG p ((V.valuation_le_one_iff _).mp hp.le)⟩
    fun U a b => (h U (up U a b)).1
  obtain ⟨N', g', subfieldCondition_6, hg'⟩ := isIntegralEqAlgebraMap ((hDLeG i).sub (hDLeG j)) ⟨_, cG p ((V.valuation_le_one_iff _).mp hp.le)⟩
    fun U a b => (h U (up U a b)).2 j
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq p (Nat.succ_pos (N + N'))
  have hAlgebraMapNeZero_2 : π ≠ 0 := fun z => p0 (by simp [← hπ, z])
  have isUnitInProof_122 : V.valuation π < 1 := not_le.mp fun k => hp.not_ge (by rw [← hπ, map_pow]; exact one_le_pow₀ k)
  have rtImpl : ∀ {y g : Ω} {a b : ℕ}, a + b = N + N' → IsIntegral G y → IsIntegral G g →
      y ^ (a + 1) = algebraMap F Ω (algebraMap k F p) * g → IsIntegral G (π⁻¹ • y) := fun {y g a b} differentiableOnIdentity hy hg e => by
    refine .of_pow (Nat.succ_pos (N + N')) ?_
    rw [smul_pow, inv_pow, hπ, ← differentiableOnIdentity, ← Nat.succ_add, pow_add, e, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      smul_mul_assoc, inv_smul_smul₀ p0]
    exact hg.mul (hy.pow b)
  have fin : ∀ {U y}, subgroupInProof_8 V x U → IsIntegral G (π⁻¹ • y) → U.valuation y < 1 := fun {U y} hU hy => by
    have := (U.valuation_le_one_iff _).mpr (fMemO hy U fun ⟨f, a, b, ha, hb, e⟩ => (U.valuation_le_one_iff _).mp (by
      have := (U.valuation_le_one_iff _).mpr (hU.ofRealEqOne ha)
      rwa [← ex, ← e, map_mul, map_mul, ex, hU.2 b hb, mul_one] at this))
    rw [← smul_inv_smul₀ hAlgebraMapNeZero_2 y, Algebra.smul_def π, map_mul]
    exact (mul_le_of_le_one_right' this).trans_lt (hU.1 π isUnitInProof_122)
  refine (isIntegralToSubring_2 (Ne.symm ne) hAlgebraMapNeZero_2 ((V.valuation_le_one_iff _).mp isUnitInProof_122.le) (rk π isUnitInProof_122) (heImpl i) (heImpl j)
    (rtImpl rfl (((hDLeG i).pow 2).sub (hDLeG i)) gi hg) (rtImpl (add_comm ..) ((hDLeG i).sub (hDLeG j)) subfieldCondition_6 hg')).elim (fin hw') fun k => ?_
  simpa using w.valuation.map_sub_lt l (fin hw k)

end PureShimura.distLeAdd.T

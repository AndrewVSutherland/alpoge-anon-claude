import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

namespace Arithmetic.FunctionFieldValuations.IsMaxToLocalSubringMemOfIsMaxOfIsTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U U' : ValuationSubring L}
  {f φ x : L}

theorem finrankEqWithTop {ι : Type} (S : Submonoid L) (T : Finset ι) (O : ι → Subring L) (y : ι → L)
    (hS : ∀ i ∈ T, ∀ s ∈ S, s ∈ O i) (h : ∀ i ∈ T, ∃ s ∈ S, s * y i ∈ O i) : ∃ s ∈ S, ∀ i ∈ T, s * y i ∈ O i := by
  classical
  choose! t mvPowerSeries_4 ht using h
  refine ⟨∏ i ∈ T, t i, S.prod_mem mvPowerSeries_4, fun i hi => ?_⟩
  rw [← Finset.prod_erase_mul T t hi, mul_assoc]
  exact mul_mem (hS i hi _ (S.prod_mem fun j hj => mvPowerSeries_4 j (Finset.mem_of_mem_erase hj))) (ht i hi)

theorem existsIsIntegral_7 (S : Submonoid L) {C D : Subring L} (hS : ∀ s ∈ S, s ∈ C) (h : ∀ d ∈ D, ∃ s ∈ S, s * d ∈ C)
    (hx : IsIntegral D x) : ∃ s ∈ S, IsIntegral C (s * x) := by
  obtain ⟨p, pm, pxImpl⟩ := hx
  set q := p.map (algebraMap D L) with hq
  have idealSpan_2 : q.Monic := pm.map _
  obtain ⟨s, modularFormEta, hs⟩ := finrankEqWithTop S (Finset.range q.natDegree) (fun _ => C) q.coeff (fun _ _ => hS)
    fun i _ => h _ (by rw [hq, coeff_map]; exact (p.coeff i).2)
  have hc : (↑(q.scaleRoots s).coeffs : Set L) ⊆ C := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.1 hc
    rw [coeff_scaleRoots]
    rcases (le_natDegree_of_mem_supp n (support_scaleRoots_le q s hn)).lt_or_eq with l | e
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.sub_ne_zero_of_lt l)
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact mul_mem (pow_mem (hS s modularFormEta) _) (hs n (Finset.mem_range.2 l))
    · rw [e, idealSpan_2.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]; exact C.one_mem
  refine ⟨s, modularFormEta, (q.scaleRoots s).toSubring C hc, (monic_toSubring _ _ _).2 ((monic_scaleRoots_iff s).2 idealSpan_2), ?_⟩
  rw [← eval_map, show algebraMap C L = C.subtype from rfl, map_toSubring, scaleRoots_eval_mul, hq, eval_map, pxImpl,
    mul_zero]

theorem isIntegralInProof_17 {C D : Subring L} (h : D ≤ C) (hx : IsIntegral D x) : IsIntegral C x :=
  hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id L) rfl

theorem genLeSubring {R : Subring K} : gen R {φ} ≤ subringInProof_23 R φ := fun y h =>
  subringIffIsIntegral.2 (isIntegral_algebraMap (x := (⟨y, h⟩ : gen R {φ})))

theorem subringMembership_8 {R : Subring K} : φ ∈ subringInProof_23 R φ := genLeSubring (genMembership rfl)

theorem algebraMapMemSubring_2 {R : Subring K} {a : K} (h : a ∈ R) : algebraMap K L a ∈ subringInProof_23 R φ :=
  genLeSubring (algebraMapMemGen h)

theorem xMemSubring_6 {R : Subring K} (h : IsIntegral (subringInProof_23 R φ) x) : x ∈ subringInProof_23 R φ :=
  subringIffIsIntegral.2 (isIntegral_trans (A := integralClosure (gen R {φ}) L) x h)

theorem xMemU_5 (h : IsIntegral U.toSubring x) : x ∈ U :=
  LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring h

theorem subringLeToSubring (hU : HermiteCondition W U) (h : φ ∈ U) : subringInProof_23 W.toSubring φ ≤ U.toSubring := fun _ hy =>
  xMemU_5 (isIntegralInProof_17 (genBound.2 ⟨fun a ha => (hU a).2 ha, Set.singleton_subset_iff.2 h⟩) (subringIffIsIntegral.1 hy))

variable (W φ U) in
def den : Submonoid L where
  carrier := {s | s ∈ subringInProof_23 W.toSubring φ ∧ U.valuation s = 1}
  one_mem' := ⟨one_mem _, map_one _⟩
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2, mul_one]⟩

def mvPolynomialEqEval (S : Submonoid L) (C : Subring L) (h : ∀ s ∈ S, s ∈ C) : Subring L where
  carrier := {x | ∃ s ∈ S, s * x ∈ C}
  one_mem' := ⟨1, one_mem _, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by rw [mul_mul_mul_comm]; exact mul_mem b d⟩
  add_mem' := fun {x y} ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
    rw [show s * t * (x + y) = t * (s * x) + s * (t * y) by ring]
    exact add_mem (mul_mem (h t c) b) (mul_mem (h s a) d)⟩
  neg_mem' := fun ⟨s, a, b⟩ => ⟨s, a, by rw [mul_neg]; exact neg_mem b⟩

theorem valuationEqOne (h0 : x ≠ 0) (h : x ∈ U) (h' : x⁻¹ ∈ U) : U.valuation x = 1 := by
  rw [← U.valuation_le_one_iff] at h h'
  rw [map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using h0)] at h'
  exact le_antisymm h h'

theorem swap (h : φ ∈ U) (h' : φ⁻¹ ∈ U) (hx : x ∈ subringInProof_23 W.toSubring φ⁻¹) :
    ∃ s ∈ den W U φ, s * x ∈ subringInProof_23 W.toSubring φ := by
  rcases eq_or_ne φ 0 with rfl | h0
  · exact ⟨1, one_mem _, by simpa using hx⟩
  have : gen W.toSubring {φ⁻¹} ≤ mvPolynomialEqEval (den W U φ) _ fun _ a => a.1 :=
    genBound.2 ⟨fun a ha => ⟨1, one_mem _, by simpa using algebraMapMemSubring_2 ha⟩, Set.singleton_subset_iff.2
      ⟨φ, ⟨subringMembership_8, valuationEqOne h0 h h'⟩, by simp [h0]⟩⟩
  exact (existsIsIntegral_7 (den W U φ) (fun _ a => a.1) (fun d hd => this hd) (subringIffIsIntegral.1 hx)).imp
    fun s a => ⟨a.1, xMemSubring_6 a.2⟩

theorem submoduleEqZ_2 : detLog W f⁻¹ U = detLog W f U := by rw [detLog, detLog, inv_inv, Set.pair_comm]

theorem detLogIffSubring (h : φ ∈ U) : x ∈ detLog W φ U ↔ ∃ s ∈ den W U φ, s * x ∈ subringInProof_23 W.toSubring φ := by
  refine ⟨fun hx => (Subring.closure_le (t := mvPolynomialEqEval (den W U φ) _ fun _ a => a.1)).2 ?_ hx,
    fun ⟨s, a, b⟩ => Subring.subset_closure ⟨φ, .inl rfl, h, s, a.1, a.2, b⟩⟩
  rintro y ⟨ψ, rfl | rfl, h', s, a, b, c⟩
  · exact ⟨s, ⟨a, b⟩, c⟩
  obtain ⟨t, mvPowerSeries_4, ht⟩ := swap h h' a
  obtain ⟨r, dualInProof_5, hr⟩ := swap h h' c
  refine ⟨r * (t * s), mul_mem dualInProof_5 ⟨ht, by rw [map_mul, mvPowerSeries_4.2, b, mul_one]⟩, ?_⟩
  rw [show r * (t * s) * y = t * (r * (s * y)) by ring]
  exact mul_mem mvPowerSeries_4.1 hr

theorem subringLeDetLog_2 (h : φ ∈ U) : subringInProof_23 W.toSubring φ ≤ detLog W φ U := fun _ hx =>
  (detLogIffSubring h).2 ⟨1, one_mem _, by simpa using hx⟩

variable (W f U) in
theorem comapEqValuation : ∃ φ ∈ U, φ ∈ ({f, f⁻¹} : Set L) ∧ ∀ T, detLog W f T = detLog W φ T :=
  (U.mem_or_inv_mem f).elim (fun h => ⟨f, h, .inl rfl, fun _ => rfl⟩) fun h =>
    ⟨f⁻¹, h, .inr rfl, fun _ => submoduleEqZ_2.symm⟩

theorem algebraMapMemLoc {a : K} (h : a ∈ W) : algebraMap K L a ∈ detLog W f U := by
  obtain ⟨φ, hφ, -, e⟩ := comapEqValuation W U f
  exact e U ▸ subringLeDetLog_2 hφ (algebraMapMemSubring_2 h)

theorem logHeightLeFinrank_4 (hU : HermiteCondition W U) : detLog W f U ≤ U.toSubring := fun x hx => by
  obtain ⟨φ, hφ, -, e⟩ := comapEqValuation W U f
  obtain ⟨s, a, b⟩ := (detLogIffSubring hφ).1 (e U ▸ hx)
  have := (U.valuation_le_one_iff _).2 (subringLeToSubring hU hφ b)
  rwa [map_mul, a.2, one_mul, U.valuation_le_one_iff] at this

theorem detLogMembership (hx : x ∈ detLog W f U) (h : U.valuation x = 1) : x⁻¹ ∈ detLog W f U := by
  obtain ⟨φ, hφ, -, e⟩ := comapEqValuation W U f
  obtain ⟨s, a, b⟩ := (detLogIffSubring hφ).1 (e U ▸ hx)
  have x0 : x ≠ 0 := fun z => by simp [z] at h
  exact e U ▸ (detLogIffSubring hφ).2 ⟨s * x, ⟨b, by rw [map_mul, a.2, h, mul_one]⟩, by simpa [x0] using a.1⟩

theorem xMemDetLog (hx : IsIntegral (detLog W f U) x) : x ∈ detLog W f U := by
  obtain ⟨φ, hφ, -, e⟩ := comapEqValuation W U f
  rw [e U] at hx ⊢
  exact (detLogIffSubring hφ).2 ((existsIsIntegral_7 (den W U φ) (fun _ a => a.1) (fun d hd => (detLogIffSubring hφ).1 hd) hx).imp
    fun s a => ⟨a.1, xMemSubring_6 a.2⟩)

theorem valuationLtOne_103 (hU : HermiteCondition W U) (h : ∀ y ∈ detLog W f U, y ∈ U') (hx : x ∈ detLog W f U) (h' : U'.valuation x < 1) :
    U.valuation x < 1 := lt_of_le_of_ne ((U.valuation_le_one_iff _).2 (logHeightLeFinrank_4 hU hx)) fun e =>
  h'.ne (valuationEqOne (fun z => by simp [z] at e) (h _ hx) (h _ (detLogMembership hx e)))

theorem valuationStrictBound_7 (hU : HermiteCondition W U) (hU' : HermiteCondition W U') : detLog W f U = detLog W f U' ↔
    ∀ x ∈ detLog W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1) := by
  refine ⟨fun e x hx => ⟨logHeightLeFinrank_4 hU' (e.le hx), valuationLtOne_103 hU' (fun y hy => logHeightLeFinrank_4 hU (e.ge hy)) (e.le hx)⟩,
    fun h => ?_⟩
  obtain ⟨φ, hφ, -, e⟩ := comapEqValuation W U f
  rw [e] at h
  have hφ' := (h φ (subringLeDetLog_2 hφ subringMembership_8)).1
  have : den W U φ = den W U' φ := Submonoid.ext fun s => and_congr_right fun hs => by
    rw [← ((U.valuation_le_one_iff _).2 (subringLeToSubring hU hφ hs)).not_lt_iff_eq,
      ← ((U'.valuation_le_one_iff _).2 (subringLeToSubring hU' hφ' hs)).not_lt_iff_eq]
    exact not_congr ⟨(h s (subringLeDetLog_2 hφ hs)).2, valuationLtOne_103 hU (fun y hy => (h y hy).1) (subringLeDetLog_2 hφ hs)⟩
  ext y
  rw [e, e, detLogIffSubring hφ, detLogIffSubring hφ', this]

theorem detLogBound (hU : HermiteCondition W U) (h : φ ∈ detLog W f U) : detLog W φ U ≤ detLog W f U := fun y hy => by
  have : subringInProof_23 W.toSubring φ ≤ detLog W f U := fun z hz => xMemDetLog (isIntegralInProof_17
    (genBound.2 ⟨fun _ => algebraMapMemLoc, Set.singleton_subset_iff.2 h⟩) (subringIffIsIntegral.1 hz))
  obtain ⟨s, a, b⟩ := (detLogIffSubring (logHeightLeFinrank_4 hU h)).1 hy
  have s0 : s ≠ 0 := fun z => by simpa [z] using a.2
  simpa [s0] using mul_mem (detLogMembership (this a.1) a.2) (this b)

theorem genEqAeval (hU : HermiteCondition W U) (hx : x ∈ U) (h : ¬ MatrixAlgCondition K U x) :
    ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1 := by
  obtain ⟨a, ha⟩ := not_forall.1 fun c => h ⟨hx, c⟩
  refine ⟨a, (hU a).1 ?_, not_le.1 ha⟩
  simpa using U.sub_mem hx ((U.valuation_le_one_iff _).1 (not_le.1 ha).le)

theorem existsFinsuppSingle {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F] {t : F}
    (h : Transcendental k t) : ∃ P : valuationSubringInProof k F, ¬ P.1 t ≤ 1 := by
  obtain ⟨P, hP⟩ := existsHeightOneSpectrumAsIdeal (k := k) (t := t⁻¹) (fun c => h (by simpa using c.inv)) 0
  have t0 : t ≠ 0 := fun e => h (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (by simpa [zero_lt_iff] using t0)] at hP
  exact ⟨P, hP.not_ge⟩

end Arithmetic.FunctionFieldValuations.IsMaxToLocalSubringMemOfIsMaxOfIsTheory

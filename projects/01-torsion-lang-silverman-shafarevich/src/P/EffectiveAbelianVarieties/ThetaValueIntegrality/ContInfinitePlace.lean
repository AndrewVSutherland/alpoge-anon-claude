import P.EffectiveAbelianVarieties.ThetaValueIntegrality.IntegralAt
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.AbcAndLogarithmicRadicalBound
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.OriginPoints

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g k q n r s : ℕ} {F F' : V (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {σ : Γ} {a a' : ZmultiplesCarrier (Fin g)}

private theorem monoDvdMulLeftEq (hq : Even q) (h' : ActionCondition X.Ω X.lattice q F')
    (c : ActionCondition_2 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (h : MatrixAlgCondition (X.action σ) n a a') :
    σ.1 (F (existsEncArr a)) = F' (existsEncArr a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.relativeInequalityAtGtInl σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.aEqAdd (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.zIdentity_9 hl (h.lMembership n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.oneNeZeroOneSmulEq h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (existsEncArr a'), algebraicIndependentEqZero, addIdentity_32, symIdentity_9, mulIdentity_53,
    ← mulIdentity_57, hz, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) (q * z) (by push_cast; ring), SpanBoundArithmeticActionCondition.oneIdentity, one_mul]

private theorem fEqZero_18 (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (existsEncArr a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ => ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • zmultiplesCarrier (fun i => ⌊r ^ j / k * x.1 i⌋, fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [aIdentity_9 (by positivity)]; exact X.exponent _ (submoduleMembership_12 _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by simpa [existsEncArr, zmultiplesCarrier] using key _

end

variable {K : snocLast} [NumberField K] {e : AlgebraicNumbers →+* ℂ} {X : SubgroupRingAutMatrixActionData g k (GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : AlgebraicNumbers →+* PadicAlgCl p}

private theorem latticeLeSubmodule (s₀ : s ≠ 0) (hs : Even s) (cont : X.AlgebraicNumbersActionCondition e) {κ : ℂ} (infinitePlaceInProof : κ ≠ 0)
    (hκ : ∀ a, κ * intermediateFieldInProof X.Ω (existsEncArr a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e) : ∃ (n : ℕ) (Φ : Fin n → V (Fin g) → ℂ),
      (∀ i, ActionCondition X.Ω X.lattice (s ^ 2) (Φ i) ∧ (∀ σ, ActionCondition_2 σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (existsEncArr a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e) ∧
      submoduleInProof_79 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, heightConjectureIffRoot⟩ := X.actionIdentity s₀ hs
  obtain ⟨ε, hε⟩ := ThetaConstants.K.algebraicNumbersIdentity_2 e
  let G (b : {b : toLexInProof (Fin g) (s * k) // VectorCondition X.lattice s (natDegreeEqEval b)}) : submoduleInProof_79 X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.latticeInProof hs b.2⟩
  have span : submoduleInProof_79 X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) := fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.powEqSum s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : VectorCondition X.lattice s (natDegreeEqEval b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ infinitePlaceInProof).1 (Submodule.subset_span ⟨⟨b, d⟩, rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ abc_and_logarithmicRadicalBound ι := ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← mulEqPow_3, SpanBoundArithmeticActionCondition.mulOneMulRightCancelEq (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), SpanBoundArithmeticActionCondition.oneIdentity]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (existsEncArr a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_, root (subIsSymm (natDegreeEqEval b.1) (s • a)), rfl⟩) (hκ (s • a + natDegreeEqEval b.1)) using 1
    rw [hε, mul_left_comm, addIdentity_32, ← Complex.ofReal_ratCast, ← symIdentity_9, actionEq]
    simp [G, isOfFinOrderEqValuationIdentity, algebraicIndependentEqZero]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧ (G b).1 (existsEncArr a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero infinitePlaceInProof (valueNeZero_52 X.pNeEval s₀ _) (X.fEqZero_2 s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set AlgebraicNumbers)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ := existsRangeRingAut (e.comp (algebraMap L AlgebraicNumbers)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := submoduleIdentity_19 (Γ := GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by rw [map_mul]; rfl) heightConjectureIffRoot (G b) fun σ h => by
    have mulEqIsOfFinOrder := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.dNeLattice s₀ hs mulEqIsOfFinOrder
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.fIdentity_6 (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, infinitePlaceInProof] using (hd _ b.2).smul κ))
    have v := X.oneNeZeroOneSmulEq (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (mulEqIsOfFinOrder _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc, mul_nsmul,
        aIdentity_9 (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : submoduleInProof_79 X.Ω X.lattice (s ^ 2)) (h : ∀ a, IsAlgebraic ℚ (Ψ.1 (existsEncArr a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (existsEncArr a) ∈ (abc_and_logarithmicRadicalBound ι).toSubring.map e := by
    choose z hz using fun a => xIdentity_10 e (h a)
    have : z ∈ Submodule.span AlgebraicNumbers (Set.range y) := by
      refine vMemSubmodule e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ existsEncArr Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.pStrictBound (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a => ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ abc_and_logarithmicRadicalBound ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (abcAndLogarithmicRadicalBoundIffIs.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.padicAlgClIdentity, inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.pStrictBound) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m => scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).isAlgebraicAdjoin_4.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.nNeAddSubgroup a'
    obtain ⟨u, u₁, lamSubmodule⟩ := X.latticeMembership (t j) (n := 2 * n) (by positivity) a'
    rw [← X.oneNeZeroOneSmulEq (ρ _ (G x.1)).2 (conj _ _) n₀ (lamSubmodule n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘ (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ submoduleInProof_79 X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [heightConjectureIffRoot, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem contInfinitePlace : NumberFieldAlgebraicNumbersCondition_11 := by
  rintro K _ e g k X w E r s π hr s₀ hs vanishingIdealEqIdeal existsMvPolynomialTotalDegree cont ⟨κ, infinitePlaceInProof, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : DualCondition K) : ∃ σ : GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (ComplexTori.T.existsHeightOneSpectrumAsIdeal e γ.1).elim fun σ h => ⟨⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : ActionCondition X.Ω X.lattice d F) (c : ∀ σ, ActionCondition_2 σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (existsEncArr a) = e z) (γ : DualCondition K) (f : SubalgebraMatrixCondition E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ monoDvdMulLeftEq hd h (c σ) (r₀ j) ha (existsMvPolynomialTotalDegree σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul, aIdentity_9 (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := latticeLeSubmodule s₀ hs cont infinitePlaceInProof hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := abcAndLogarithmicRadicalBound E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.relativeInequalityAtGtInl σ (r₀ j) a
      exact ⟨⟨a', j, h.lMembership (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂, monoDvdMulLeftEq ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ submoduleInProof_79 X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (existsEncArr t) := by simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩, fun σ l =>
      Finset.sum_induction _ (fun F => ActionCondition_2 σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (fEqZero_18 (X := X) hr (sub_mem (sum_mem fun l _ => Submodule.smul_mem _ _ (form l))
            (show _ ∈ submoduleInProof_79 _ _ _ from (hΦ i).1)).1.continuousInProof fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := AlgebraicNumberSetting.PadicAlgClNormedFieldTheory.intermediateFieldInProof_22 K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ localRingImpl w ↔ ‖E.e a‖ ≤ 1 := AllData.FullCondition.valuationLeMul_2 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show localRingImpl w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := localRingImpl w) vanishingIdealEqIdeal]
    refine fun q => q.exists_right_inv.elim fun b hb => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : AlgebraicNumbers) * _ = 1 from congrArg (fun x : localRingImpl w => ((x : K) : AlgebraicNumbers)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), abcAndLogarithmicRadicalBoundIffIs.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : AlgebraicNumbers) = (π : K) * (b : K) from congrArg (fun x : localRingImpl w => ((x : K) : AlgebraicNumbers)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end ExplicitAbelianVarieties

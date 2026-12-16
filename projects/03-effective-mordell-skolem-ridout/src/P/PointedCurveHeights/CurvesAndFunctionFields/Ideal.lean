import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

section
variable {M : ModelInProof} {Γ : ModelValuationSubringFieldAdjoinData M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}

theorem valuationIff_76 (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f < 1 := by
  rw [← Γ.V.valuation_lt_one_iff, ← RingHom.mem_ker,
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective Γ.ρ Γ.gEqInl)]

theorem baseEqZero_2 (a : M.O) (ha : a ∈ IsLocalRing.maximalIdeal M.O) :
    Γ.ρ ⟨_, Γ.base a⟩ = 0 := by
  rw [Γ.const, (IsLocalRing.residue_eq_zero_iff a).2 ha, map_zero]

theorem valuationLtOne_186 {L : Type} [Field L] (W : ValuationSubring L) {x y : L}
    (hx : W.valuation x < 1) (hy : y ∈ W) : W.valuation (x * y) < 1 := by
  have hxW : x ∈ W := (W.valuation_le_one_iff x).1 hx.le
  have h1 := (W.valuation_lt_one_iff ⟨x, hxW⟩).2 hx
  have h2 := Ideal.mul_mem_right (⟨y, hy⟩ : W) _ h1
  exact (W.valuation_lt_one_iff _).1 h2

theorem aDistinct_10 (hG : FilterCondition) (hA : ValuationSubringAbsoluteValueData Γ Q A) (f : M.K) (hf : f ∈ A)
    (h0 : Γ.V.valuation f < 1) :
    ∃ a ∈ IsLocalRing.maximalIdeal M.O, a ≠ 0 ∧ ∃ g ∈ A, f = a • g := by
  by_cases rEqZero : f = 0
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
    exact ⟨π, (IsLocalRing.mem_maximalIdeal _).2 hπ.not_isUnit, hπ.ne_zero, 0, A.zero_mem,
      by simp [rEqZero]⟩
  obtain ⟨b, hb⟩ := (hG M Γ).2.2.1 f
  have hbV : algebraMap M.F M.K b ∈ Γ.V := by
    rw [← Γ.V.valuation_le_one_iff, ← hb]; exact h0.le
  obtain ⟨a, rfl⟩ := ((hG M Γ).2.2.2.1 b).1 hbV
  rw [← IsScalarTower.algebraMap_apply M.O M.F M.K a] at hb
  have hv0Impl : Γ.V.valuation f ≠ 0 := (Valuation.ne_zero_iff _).2 rEqZero
  have ha0 : algebraMap M.O M.K a ≠ 0 := by
    intro h; rw [h, map_zero] at hb; exact hv0Impl hb
  have hva : Γ.V.valuation (algebraMap M.O M.K a) < 1 := hb ▸ h0
  refine ⟨a, ?_, fun h => ha0 (by simp [h]), f / algebraMap M.O M.K a, ?_, ?_⟩
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, rfl⟩
    have h3 := valuationLtOne_186 Γ.V hva (Γ.base ↑u⁻¹)
    rw [← map_mul, Units.mul_inv, map_one, map_one] at h3
    exact lt_irrefl _ h3
  · apply hA.existsHyperfilterGerm _ _ a (fun h => ha0 (by simp [h]))
    · rw [Algebra.smul_def, mul_div_cancel₀ _ ha0]; exact hf
    · rw [← Γ.V.valuation_le_one_iff, map_div₀, ← hb, div_self hv0Impl]
  · rw [Algebra.smul_def, mul_div_cancel₀ _ ha0]

def toFunMapOne_14 (hA : ValuationSubringAbsoluteValueData Γ Q A) : A →+* Γ.L :=
  Γ.ρ.comp
    { toFun := fun x => ⟨x.1, hA.le x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem qMembership_6 (hA : ValuationSubringAbsoluteValueData Γ Q A) (x : A) : toFunMapOne_14 hA x ∈ Q := by
  have : toFunMapOne_14 hA x ∈ (Q : Set Γ.L) := hA.image ▸ ⟨⟨x.1, hA.le x.2⟩, x.2, rfl⟩
  exact this

theorem qIdentity_39 (hA : ValuationSubringAbsoluteValueData Γ Q A) (q : Γ.L) (hq : q ∈ Q) :
    ∃ x : A, toFunMapOne_14 hA x = q := by
  have : q ∈ Γ.ρ '' {f | f.1 ∈ A} := hA.image.symm ▸ hq
  obtain ⟨f, hf, rfl⟩ := this
  exact ⟨⟨f.1, hf⟩, rfl⟩

theorem isUnitInProof_105 (hA : ValuationSubringAbsoluteValueData Γ Q A) (x : A) (hx : Q.valuation (toFunMapOne_14 hA x) = 1) :
    IsUnit x := by
  have hx0 : (x : M.K) ≠ 0 := by
    intro h
    have h1 : (⟨x.1, hA.le x.2⟩ : Γ.V) = 0 := Subtype.ext h
    have h2 : toFunMapOne_14 hA x = 0 := by
      change Γ.ρ ⟨x.1, hA.le x.2⟩ = 0
      rw [h1, map_zero]
    rw [h2, map_zero] at hx; exact zero_ne_one hx
  have hi := hA.unit ⟨x.1, hA.le x.2⟩ x.2 hx
  exact ⟨⟨x, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩, rfl⟩

theorem ringHomLeIdeal_7 (hA : ValuationSubringAbsoluteValueData Γ Q A) :
    RingHom.ker (toFunMapOne_14 hA) ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  apply isUnitInProof_105 hA
  rw [RingHom.mem_ker] at hx
  rw [map_add, map_mul, hx, zero_mul, zero_add, map_one, map_one]

variable (A) in
def idealInProof_43 (ψ : M.K) : Ideal A where
  carrier := {x | ∃ c : M.O, c ≠ 0 ∧ c • ((x : M.K) * ψ) ∈ A}
  add_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : (c * d) • (((x + y : A) : M.K) * ψ) =
        d • (c • ((x : M.K) * ψ)) + c • (d • ((y : M.K) * ψ)) := by
      simp only [Algebra.smul_def, map_mul, Subalgebra.coe_add]; ring
    rw [this]; exact A.add_mem (A.smul_mem hx d) (A.smul_mem hy c)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro r x ⟨c, hc, hx⟩
    refine ⟨c, hc, ?_⟩
    have : c • (((r • x : A) : M.K) * ψ) = (r : M.K) * (c • ((x : M.K) * ψ)) := by
      simp only [smul_eq_mul, Subalgebra.coe_mul, Algebra.smul_def]; ring
    rw [this]; exact A.mul_mem r.2 hx

theorem idealMembership_24 {ψ : M.K} (a : M.O) (g : M.K) (hg : g ∈ A) (c : M.O) (hc : c ≠ 0)
    (ha : a ≠ 0) (h : c • ((a • g) * ψ) ∈ A) : (⟨g, hg⟩ : A) ∈ idealInProof_43 A ψ := by
  refine ⟨c * a, mul_ne_zero hc ha, ?_⟩
  have : (c * a) • (g * ψ) = c • ((a • g) * ψ) := by
    simp only [Algebra.smul_def, map_mul]; ring
  change (c * a) • (g * ψ) ∈ A
  rw [this]; exact h

theorem idealIdentity_105 (hG : FilterCondition) (hA : ValuationSubringAbsoluteValueData Γ Q A) (ψ : M.K) :
    ∃ t : A, idealInProof_43 A ψ = Ideal.span {t} := by
  have := hA.noetherian
  let φ : A →+* Q := (toFunMapOne_14 hA).codRestrict Q (fun x => qMembership_6 hA x)
  have hφ : Function.Surjective φ := fun q => by
    obtain ⟨x, hx⟩ := qIdentity_39 hA q.1 q.2
    exact ⟨x, Subtype.ext hx⟩
  have hfg : (Ideal.map φ (idealInProof_43 A ψ)).FG :=
    Ideal.FG.map (IsNoetherian.noetherian (idealInProof_43 A ψ)) φ
  have := IsBezout.isPrincipal_of_FG _ hfg
  obtain ⟨t, ht, cardLeOfAddLeRight⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).1
    (Submodule.IsPrincipal.generator_mem (Ideal.map φ (idealInProof_43 A ψ)))
  refine ⟨t, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 ht)⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
    (ringHomLeIdeal_7 hA) ?_
  intro f hf
  have loopInProof : φ f ∈ Ideal.map φ (idealInProof_43 A ψ) := Ideal.mem_map_of_mem φ hf
  rw [← Ideal.span_singleton_generator (Ideal.map φ (idealInProof_43 A ψ)),
    Ideal.mem_span_singleton', ← cardLeOfAddLeRight] at loopInProof
  obtain ⟨r, hr⟩ := loopInProof
  obtain ⟨b, rfl⟩ := hφ r
  have h0 : toFunMapOne_14 hA (f - b * t) = 0 := by
    have : φ (f - b * t) = 0 := by rw [map_sub, map_mul, hr, sub_self]
    exact congrArg Subtype.val this
  have hmem : f - b * t ∈ idealInProof_43 A ψ := sub_mem hf (Ideal.mul_mem_left _ b ht)
  obtain ⟨a, ham, ha0, g, hg, hfg'⟩ := aDistinct_10 hG hA ((f - b * t : A) : M.K)
    (f - b * t).2 ((valuationIff_76 _).1 h0)
  obtain ⟨c, hc, hcmImpl⟩ := hmem
  have hgIImpl : (⟨g, hg⟩ : A) ∈ idealInProof_43 A ψ :=
    idealMembership_24 a g hg c hc ha0 (by rw [← hfg']; exact hcmImpl)
  have he : f = b * t + algebraMap M.O A a * ⟨g, hg⟩ := by
    apply Subtype.ext
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Algebra.smul_def] at hfg'
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
    linear_combination hfg'
  have haK : algebraMap M.O A a ∈ RingHom.ker (toFunMapOne_14 hA) := by
    rw [RingHom.mem_ker]
    exact baseEqZero_2 a ham
  rw [he]
  refine Submodule.add_mem_sup (Ideal.mul_mem_left _ b (Ideal.mem_span_singleton_self t)) ?_
  simpa only [smul_eq_mul] using Submodule.smul_mem_smul haK hgIImpl

theorem fMembership_50 {k K : Type} [Field k] [Field K] [Algebra k K] {t f : K}
    (h : IsIntegral (Algebra.adjoin k {t}) f) : f ∈ existsCharZeroIsAlgClosed_2 k t :=
  (Subalgebra.mem_restrictScalars k).2 ((mem_integralClosure_iff _ _).2 h)

end

theorem isAlgebraicZeroTranscendental : FilterConditionGenerateCondition := by
  intro hS hP _hC hG M Γ Q A ψ hA hψ
  have finsuppSingle_54 : ψ ≠ 0 := fun h => hψ (h ▸ isAlgebraic_zero)
  have injectiveInProof_268 : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.1 h)
  have hSt := hS M.F M.K M.function.1
  obtain ⟨t0, ht0Impl⟩ := idealIdentity_105 hG hA ψ
  refine ⟨⟨t0, t0.2, fun a ha => ?_⟩, fun t ht => ?_⟩
  · have hiff : (⟨a, ha⟩ : A) ∈ idealInProof_43 A ψ ↔ (⟨a, ha⟩ : A) ∈ Ideal.span {t0} := by
      rw [ht0Impl]
    rw [Ideal.mem_span_singleton'] at hiff
    constructor
    · intro h
      obtain ⟨a', ha'⟩ := hiff.1 h
      have h' := congrArg Subtype.val ha'
      simp only [Subalgebra.coe_mul] at h'
      exact ⟨a'.1, a'.2, by rw [← h']; exact mul_comm _ _⟩
    · rintro ⟨a', ha', rfl⟩
      exact hiff.2 ⟨⟨a', ha'⟩, Subtype.ext (mul_comm a' (t0 : M.K))⟩
  have hI : ∀ x ∈ A, (∃ c : M.O, c ≠ 0 ∧ c • (x * ψ) ∈ A) ↔ ∃ a' ∈ A, x = t * a' := ht.2
  have addBoundGt : ∃ c : M.O, c ≠ 0 ∧ c • (t * ψ) ∈ A := (hI t ht.1).2 ⟨1, A.one_mem, (mul_one t).symm⟩
  have hSubtypeDistinct_3 : t ≠ 0 := by
    obtain ⟨c, hc, hCNotMemAdjoin, -⟩ := hA.chartImpl
    have := (M.atlas.chartImpl c hc).1
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := c.1) ψ
    have hy0 : algebraMap c.1 M.K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    have hAlgebraMapIdentity_54 : algebraMap c.1 M.K y * ψ = algebraMap c.1 M.K x := by
      rw [← hxy, mul_div_cancel₀ _ hy0]
    obtain ⟨a', -, ha'⟩ := (hI _ (hCNotMemAdjoin y.2)).1 ⟨1, one_ne_zero, by
      rw [one_smul]; change algebraMap c.1 M.K y * ψ ∈ A; rw [hAlgebraMapIdentity_54]; exact hCNotMemAdjoin x.2⟩
    rintro rfl
    rw [zero_mul] at ha'
    exact hy0 ha'
  have hMaximalIdealEqIdeal : Γ.ρ ⟨t, hA.le ht.1⟩ ≠ 0 := by
    intro h0
    obtain ⟨a, ham, ha0, g, hg, hfg⟩ :=
      aDistinct_10 hG hA t ht.1 ((valuationIff_76 _).1 h0)
    obtain ⟨c, hc, hcmImpl⟩ := addBoundGt
    rw [hfg] at hcmImpl
    obtain ⟨a', hHPHA, hg'⟩ := (hI g hg).1 (idealMembership_24 a g hg c hc ha0 hcmImpl)
    have h1 : algebraMap M.O M.K a * a' = 1 := by
      have h2 : t * (algebraMap M.O M.K a * a' - 1) = 0 := by
        rw [Algebra.smul_def, hg'] at hfg
        linear_combination -hfg
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd h hSubtypeDistinct_3
      · linear_combination h
    have hva : Γ.V.valuation (algebraMap M.O M.K a) < 1 :=
      (valuationIff_76 ⟨_, Γ.base a⟩).1 (baseEqZero_2 a ham)
    have h3 := valuationLtOne_186 Γ.V hva (hA.le hHPHA)
    rw [h1, map_one] at h3
    exact lt_irrefl _ h3
  refine ⟨?_, ?_, ?_⟩
  · exact le_antisymm ((Γ.V.valuation_le_one_iff t).2 (hA.le ht.1))
      (not_lt.1 fun h => hMaximalIdealEqIdeal ((valuationIff_76 ⟨t, hA.le ht.1⟩).2 h))
  · intro m f hfVImpl hfp
    have lenInProof_12 : ∀ P : ValuationSubring M.K, Over M.F P → (A : Set M.K) ⊆ P →
        ∀ g ∈ submoduleInProof_58 M.F ψ m, t ^ m * g ∈ P := by
      intro P overInProof_24 setInProof_2 g hg
      have htP : t ∈ P := setInProof_2 ht.1
      induction hg using Submodule.span_induction with
      | mem g hg =>
        by_cases hAlgebraMapEqPolynomial : ψ ∈ P
        · exact mul_mem (pow_mem htP m) (((hSt ψ hψ).2.1 P overInProof_24).2 hAlgebraMapEqPolynomial
            (fMembership_50 hg.1))
        · have hMemOrInvMemIdentity_4 : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left hAlgebraMapEqPolynomial
          have hgPImpl : g / ψ ^ m ∈ P := ((hSt ψ⁻¹ injectiveInProof_268).2.1 P overInProof_24).2 hMemOrInvMemIdentity_4
            (fMembership_50 hg.2)
          obtain ⟨c, hc, hcmImpl⟩ := addBoundGt
          have hcF : algebraMap M.O M.F c ≠ 0 := by
            rw [← map_zero (algebraMap M.O M.F)]; exact (IsFractionRing.injective M.O M.F).ne hc
          have hMulEqAlgebraMap_2 : t * ψ = algebraMap M.F M.K (algebraMap M.O M.F c)⁻¹ * (c • (t * ψ)) := by
            rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
              ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul]
          have hMulEqBy_268 : t * ψ ∈ P := by
            rw [hMulEqAlgebraMap_2]; exact mul_mem (overInProof_24 _) (setInProof_2 hcmImpl)
          have he : t ^ m * g = (t * ψ) ^ m * (g / ψ ^ m) := by
            field_simp
            ring
          rw [he]
          exact mul_mem (pow_mem hMulEqBy_268 m) hgPImpl
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx =>
        have : t ^ m * (c • x) = algebraMap M.F M.K c * (t ^ m * x) := by
          rw [Algebra.smul_def]; ring
        rw [this]; exact mul_mem (overInProof_24 c) hx
    obtain ⟨c, hc, hCNotMemAdjoin⟩ := hA.normal (t ^ m * f) (fun P overInProof_24 setInProof_2 => lenInProof_12 P overInProof_24 setInProof_2 f hfp)
    exact hA.existsHyperfilterGerm _ (mul_mem (pow_mem (hA.le ht.1) m) hfVImpl) c hc hCNotMemAdjoin
  · intro W hProjectiveVarietiesBound hWt hWO
    refine ⟨hProjectiveVarietiesBound, fun f hf hWfImpl => ?_⟩
    apply hA.unit ⟨f, hA.le hf⟩ hf
    by_contra hNeInProof
    have hxQ : Γ.ρ ⟨f, hA.le hf⟩ ∈ Q := qMembership_6 hA ⟨f, hf⟩
    have hyQ : Γ.ρ ⟨t, hA.le ht.1⟩ ∈ Q := qMembership_6 hA ⟨t, ht.1⟩
    have hlt : Q.valuation (Γ.ρ ⟨f, hA.le hf⟩) < 1 :=
      lt_of_le_of_ne ((Q.valuation_le_one_iff _).2 hxQ) hNeInProof
    obtain ⟨k, b, hb, hk⟩ : ∃ k : ℕ, ∃ b, ∃ hb : b ∈ A,
        Γ.ρ ⟨f, hA.le hf⟩ ^ k = Γ.ρ ⟨t, hA.le ht.1⟩ * Γ.ρ ⟨b, hA.le hb⟩ := by
      by_cases rEqZero : Γ.ρ ⟨f, hA.le hf⟩ = 0
      · refine ⟨1, 0, A.zero_mem, ?_⟩
        rw [pow_one, rEqZero, show (⟨0, hA.le A.zero_mem⟩ : Γ.V) = 0 from rfl, map_zero, mul_zero]
      have hQ : Q ≠ ⊤ := by
        intro htop
        have hinv : (Γ.ρ ⟨f, hA.le hf⟩)⁻¹ ∈ Q := by subst htop; exact ValuationSubring.mem_top _
        have h3 := valuationLtOne_186 Q hlt hinv
        rw [mul_inv_cancel₀ rEqZero, map_one] at h3
        exact lt_irrefl _ h3
      have : IsDiscreteValuationRing Q :=
        (((hP M.AlgebraicClosureMvPolynomialCarrier Γ.L (hG M Γ).2.1).2.2.2 Q hA.base).1 hQ).1
      set x : Q := ⟨_, hxQ⟩ with hx
      set y : Q := ⟨_, hyQ⟩ with hy
      have hx0 : x ≠ 0 := fun h => rEqZero (congrArg Subtype.val h)
      have hy0 : y ≠ 0 := fun h => hMaximalIdealEqIdeal (congrArg Subtype.val h)
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible Q
      obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 hϖ
      obtain ⟨j, hj⟩ := IsDiscreteValuationRing.associated_pow_irreducible hy0 hϖ
      have hn0Impl : n ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hn
        have hu := associated_one_iff_isUnit.1 hn
        exact hNeInProof ((Q.valuation_eq_one_iff x).1 hu)
      have hdvd : y ∣ x ^ j := by
        refine hj.dvd.trans ((pow_dvd_pow ϖ (Nat.le_mul_of_pos_left j
          (Nat.pos_of_ne_zero hn0Impl))).trans ?_)
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd hn.symm.dvd j
      obtain ⟨z, hz⟩ := hdvd
      obtain ⟨b, hbz⟩ := qIdentity_39 hA z.1 z.2
      refine ⟨j, b.1, b.2, ?_⟩
      have h2 : ((x ^ j : Q) : Γ.L) = (y : Γ.L) * (z : Γ.L) := by rw [hz]; rfl
      rw [SubmonoidClass.coe_pow, ← hbz] at h2
      exact h2
    have he : f ^ k - t * b ∈ A := A.sub_mem (A.pow_mem hf k) (A.mul_mem ht.1 hb)
    have hErrEqMulLeMulOfNonnegRight : Γ.ρ ⟨f ^ k - t * b, hA.le he⟩ = 0 := by
      have : (⟨f ^ k - t * b, hA.le he⟩ : Γ.V) =
          (⟨f, hA.le hf⟩ : Γ.V) ^ k - ⟨t, hA.le ht.1⟩ * ⟨b, hA.le hb⟩ := by
        apply Subtype.ext; simp
      rw [this, map_sub, map_mul, map_pow, hk, sub_self]
    obtain ⟨a, ham, -, g, hg, hagImpl⟩ :=
      aDistinct_10 hG hA _ he ((valuationIff_76 _).1 hErrEqMulLeMulOfNonnegRight)
    have hfkImpl : f ^ k = t * b + algebraMap M.O M.K a * g := by
      rw [← Algebra.smul_def, ← hagImpl]; ring
    have h1 : W.valuation (f ^ k) < 1 := by
      rw [hfkImpl]
      exact Valuation.map_add_lt _ (valuationLtOne_186 W hWt (hProjectiveVarietiesBound hb))
        (valuationLtOne_186 W (hWO a ham) (hProjectiveVarietiesBound hg))
    rw [map_pow, hWfImpl, one_pow] at h1
    exact lt_irrefl _ h1

end Arithmetic.SmoothCurve

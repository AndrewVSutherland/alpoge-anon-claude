import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.MvPolynomialLenData

open Module FunctionFieldCurves
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem updateIdentity_3 (e e' : Fin ρ → Ω) : up F (e + e') = up F e + up F e' := by
  ext <;> simp [up]

theorem algebraMapIdentity_30 (c : Ω) (e : Fin ρ → Ω) : up F (c • e) = algebraMap Ω F c • up F e := by
  ext <;> simp [up, Algebra.smul_def]

theorem onePointIdentity_2 : up F (0 : Fin ρ → Ω) = 0 := by
  ext <;> simp [up]

def prodsImpl (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) : Finset F := (d ×ˢ d).image fun p => p.1.g.2 * p.2.s

def logBound_33 (E : Ext Ω F ρ r) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) : Finset (F × F) :=
  (d ×ˢ d).image fun p => p.1.s • matrixIdentity_10 E.a E.X.D p.2.φ

theorem logBoundEqI (E : Ext Ω F ρ r) (d : Finset (ExplicitConstantsFormCarrier Ω F ρ)) :
    (logBound_33 E d : Set (F × F)) = {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixIdentity_10 E.a E.X.D i''.φ} := by
  ext ω
  simp only [logBound_33, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

omit [Field Ω] [Algebra Ω F] in
theorem prodsEqInjectiveIdentity (V : ValuationSubring F) {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hd : d.Nonempty) :
    (prodsImpl d).sup V.valuation = mvPolynomialPolynomial_3 d V * injectiveIdentity d V := by
  obtain ⟨i, hi, hi'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  obtain ⟨j, hj, hj'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  have e1 : mvPolynomialPolynomial_3 d V = V.valuation i.g.2 := hi'
  have e2 : injectiveIdentity d V = V.valuation j.s := hj'
  rw [prodsImpl, Finset.sup_image, e1, e2]
  refine le_antisymm (Finset.sup_le fun p hp => ?_) ?_
  · rw [Finset.mem_product] at hp
    simp only [Function.comp_apply, map_mul]
    exact mul_le_mul' (hi' ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hp.1)
      (hj' ▸ Finset.le_sup (f := fun i => V.valuation i.s) hp.2)
  · rw [← map_mul]
    exact Finset.le_sup (f := V.valuation ∘ fun p : ExplicitConstantsFormCarrier Ω F ρ × ExplicitConstantsFormCarrier Ω F ρ => p.1.g.2 * p.2.s) (b := (i, j))
      (Finset.mem_product.2 ⟨hi, hj⟩)

theorem coeffIdentityMembership {V : ValuationSubring F} {U : Submodule V (submoduleAddSubmonoid F ρ)} {u : F} (hu : u ≠ 0)
    (hU : ∀ j, u • up F (Pi.single j (1 : Ω)) ∈ U) (v : Fin ρ → F) (hvImpl : ∀ j, v j / u ∈ V) :
    ((v, 0) : submoduleAddSubmonoid F ρ) ∈ U := by
  have e : ((v, 0) : submoduleAddSubmonoid F ρ) = ∑ j, (v j / u) • (u • up F (Pi.single j (1 : Ω))) := by
    refine Prod.ext (funext fun l => ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp [up, Pi.single_apply]
      field_simp
    · rw [Prod.snd_sum]
      simp [up]
  rw [e]
  exact U.sum_mem fun j _ => submoduleMembership_6 (hvImpl j) (hU j)

theorem subalgebraCondition {b₀ : Valuation Ω ℝ≥0} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (mvPolynomialSubring d : Set (Fin ρ → Ω)) = ⊤)
    {U : Submodule V (submoduleAddSubmonoid F ρ)} (u : F) (hU : ∀ e ∈ tailGt b₀ d, u • up F e ∈ U) (e : Fin ρ → Ω) :
    u • up F e ∈ U := by
  obtain ⟨⟨i₀, hi₀, hc₀⟩, hspImpl⟩ := hadm
  obtain ⟨m, hm, hmax⟩ :=
    (d.filter fun i => i.c ≠ 0).exists_max_image (fun i => b₀ i.c) ⟨i₀, by simp [hi₀, hc₀]⟩
  rw [Finset.mem_filter] at hm
  have hm0 : b₀ m.c ≠ 0 := (Valuation.ne_zero_iff b₀).2 hm.2
  have hb : ∀ v ∈ mvPolynomialSubring d, m.c⁻¹ • v ∈ tailGt b₀ d := by
    intro v hvImpl i hi
    by_cases hci : i.c = 0
    · simp [hci]
    · have hle : b₀ (i.c * m.c⁻¹) ≤ 1 := by
        rw [← div_eq_mul_inv, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hm0)]
        exact hmax i (by simp [hi, hci])
      rw [smul_smul]
      exact Submodule.smul_mem _ (⟨_, hle⟩ : b₀.integer) (Submodule.subset_span hvImpl)
  have he : e ∈ Submodule.span Ω (mvPolynomialSubring d : Set (Fin ρ → Ω)) := hspImpl ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem v hvImpl =>
    have e1 : u • up F v = algebraMap Ω F m.c • (u • up F (m.c⁻¹ • v)) := by
      rw [algebraMapIdentity_30, smul_comm u, smul_smul, ← map_mul, mul_inv_cancel₀ hm.2, map_one, one_smul]
    rw [e1]
    exact submoduleMembership_6 (hV _) (hU _ (hb v hvImpl))
  | zero => rw [onePointIdentity_2, smul_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [updateIdentity_3, smul_add]; exact U.add_mem hx hy
  | smul c x _ hx => rw [algebraMapIdentity_30, smul_comm]; exact submoduleMembership_6 (hV c) hx


theorem wMembership_16 (aevalEqZero : BothOffVData L t) (hs : NodalReduction.UnivFilterCondition) {W : Type} [AddCommGroup W] [Module F W]
    (G : Finset W) (w : W) (h : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w ∈ weierstrassPIdentity G V) :
    CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ V : ValuationSubring F, ValuationConditionConjCondition b.1 V → w ∈ weierstrassPIdentity G V := by
  obtain ⟨A, hA⟩ := hs Ω F W G w h
  refine hNNInProof (oneNeZeroMem aevalEqZero A) fun b hb V hV => ?_
  simpa using hA V 1 V.one_mem fun a ha => by simpa using hV a (hb a ha).1

theorem singleMembership_7 {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (mvPolynomialSubring d : Set (Fin ρ → Ω)) = ⊤) (hf : AtTopMeasureCondition t E b₀ d V)
    {i : ExplicitConstantsFormCarrier Ω F ρ} (hi : i ∈ d) (j : Fin ρ) : i.s • up F (Pi.single j (1 : Ω)) ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := by
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, hspanImpl⟩, -⟩ := hf
  have hmem : u • up F (Pi.single j (1 : Ω)) ∈ Submodule.span V (valuationLtIsAlgebraic d : Set (submoduleAddSubmonoid F ρ)) := by
    rw [hspanImpl]
    exact subalgebraCondition hV hadm u (fun e he => Submodule.subset_span (.inl ⟨e, he, rfl⟩)) _
  have hc : i.s / u ∈ V := (comapIffValuation_5 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi)
  have e : i.s • up F (Pi.single j (1 : Ω)) = (i.s / u) • (u • up F (Pi.single j (1 : Ω))) := by
    rw [smul_smul, div_mul_cancel₀ _ hu]
  rw [e]
  exact submoduleMembership_6 hc hmem

theorem mulMemProds {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) (hd : d.Nonempty) (hf : AtTopMeasureCondition t E b₀ d V)
    (hc : mvPolynomialPolynomial_3 d V ^ 3 * mapDomainEqDegree t E V = injectiveIdentity d V ^ 3 * E.l.sup V.valuation) {k k' : ExplicitConstantsFormCarrier Ω F ρ} (hk : k ∈ d)
    (hk' : k' ∈ d) (j : Fin ρ) : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ weierstrassPIdentity (prodsImpl d) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, ⟨p, -, -, w, hspanImpl⟩, toIntegerInProof⟩ := hf
  have htwImpl : mapDomainEqDegree t E V ≠ 0 := by
    simp only [mapDomainEqDegree]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hx0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hShapeEqMulPow : V.valuation σ = V.valuation x * mvPolynomialPolynomial_3 d V := by
    refine LatticeChernInequality.aEqB_12 (n := 3) (by norm_num) (mul_right_cancel₀ htwImpl ?_)
    rw [toIntegerInProof, mul_pow, mul_assoc, hc, map_mul, mul_pow, hvu, mul_assoc]
  have key : ∀ h ∈ Submodule.span V ((fun e => u • up F e) '' tailGt b₀ d ∪ {(u / x) • up F p, (w, σ)}),
      V.valuation h.2 ≤ V.valuation σ ∧ ∀ j, V.valuation (h.1 j - h.2 / σ * w j) ≤ V.valuation (u / x) := by
    have tendstoAtTop_26 : u / x ≠ 0 := div_ne_zero hu hx
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      rcases hh with ⟨e, -, rfl⟩ | hh
      · refine ⟨by simp [up], fun j => (comapIffValuation_5 V tendstoAtTop_26).2 ?_⟩
        have : ((u • up F e).1 j - (u • up F e).2 / σ * w j) / (u / x) = x * algebraMap Ω F (e j) := by
          simp [up]
          field_simp
        rw [this]
        exact V.mul_mem _ _ hxV (hV _)
      · rcases hh with rfl | rfl
        · refine ⟨by simp [up], fun j => (comapIffValuation_5 V tendstoAtTop_26).2 ?_⟩
          have : (((u / x) • up F p).1 j - ((u / x) • up F p).2 / σ * w j) / (u / x) = algebraMap Ω F (p j) := by
            simp [up]
            field_simp
          rw [this]
          exact hV _
        · exact ⟨le_rfl, fun j => by simp [div_self hσ]⟩
    | zero => simp
    | add h h' _ _ ih ih' =>
      refine ⟨(V.valuation.map_add _ _).trans (max_le ih.1 ih'.1), fun j => ?_⟩
      have e : (h + h').1 j - (h + h').2 / σ * w j = (h.1 j - h.2 / σ * w j) + (h'.1 j - h'.2 / σ * w j) := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      rw [e]
      exact (V.valuation.map_add _ _).trans (max_le (ih.2 j) (ih'.2 j))
    | smul c h _ ih =>
      have hc1 : V.valuation (c : F) ≤ 1 := V.valuation_le_one c
      refine ⟨?_, fun j => ?_⟩
      · change V.valuation ((c : F) * h.2) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_of_le hc1 ih.1
      · have e : (c • h).1 j - (c • h).2 / σ * w j = (c : F) * (h.1 j - h.2 / σ * w j) := by
          change (c : F) * h.1 j - (c : F) * h.2 / σ * w j = _
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_of_le hc1 (ih.2 j)
  have injRingHom : ∀ k ∈ d, k.g ∈ Submodule.span V ((fun e => u • up F e) '' tailGt b₀ d ∪ {(u / x) • up F p, (w, σ)}) :=
    fun k hk => hspanImpl ▸ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))
  obtain ⟨h1, h2⟩ := key _ (injRingHom k hk)
  obtain ⟨h1Impl, h2'⟩ := key _ (injRingHom k' hk')
  refine (valuationIff_18 V (prodsImpl d) _).2 ?_
  have e : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j =
      k'.g.2 * (k.g.1 j - k.g.2 / σ * w j) - k.g.2 * (k'.g.1 j - k'.g.2 / σ * w j) := by
    ring
  have hb : V.valuation σ * V.valuation (u / x) = mvPolynomialPolynomial_3 d V * injectiveIdentity d V := by
    rw [hShapeEqMulPow, map_div₀, hvu, mul_assoc, mul_comm (V.valuation x), mul_assoc, div_mul_cancel₀ _ hx0]
  rw [prodsEqInjectiveIdentity V hd, e, ← hb]
  refine (V.valuation.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact mul_le_mul' h1Impl (h2 j)
  · exact mul_le_mul' h1 (h2' j)

theorem existsMemEqSupValuation {b : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} {V : ValuationSubring F}
    (hV : ValuationConditionConjCondition b V) (hd : d.Nonempty) (hball : tailGt b d = {v | ∀ j, b (v j) ≤ 1}) (hsuImpl : injectiveIdentity d V ≠ 0)
    (hsg : mvPolynomialPolynomial_3 d V ≠ 0) (hc : mvPolynomialPolynomial_3 d V ^ 3 * mapDomainEqDegree t E V = injectiveIdentity d V ^ 3 * E.l.sup V.valuation)
    (ha : ∀ i ∈ d, ∀ j, i.s • up F (Pi.single j (1 : Ω)) ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V)
    (hm : ∀ k ∈ d, ∀ k' ∈ d, ∀ j, k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ weierstrassPIdentity (prodsImpl d) V) : AtTopMeasureCondition t E b d V := by
  obtain ⟨m, hmdImpl, hmuImpl⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  obtain ⟨m', hFinrankEqBy_4, hmgImpl⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  have hvu : injectiveIdentity d V = V.valuation m.s := hmuImpl
  have hValuationIdentity_4 : mvPolynomialPolynomial_3 d V = V.valuation m'.g.2 := hmgImpl
  have hu : m.s ≠ 0 := fun h => hsuImpl (by rw [hvu, h, map_zero])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by rw [hValuationIdentity_4, h, map_zero])
  obtain ⟨i₀, hi₀⟩ := hd
  have hsingle : ∀ j, Pi.single j (1 : Ω) ∈ tailGt b d := by
    intro j
    rw [hball]
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨m.s, 1, m'.g.2, hu, one_ne_zero, hσ, hvu.symm, V.one_mem,
    ⟨(0 : Fin ρ → Ω), by rw [hball]; simp,
      ⟨(0 : Ω), i₀.e, Finset.mem_image_of_mem _ hi₀, (zero_smul Ω i₀.e).symm⟩, m'.g.1, ?_⟩, ?_⟩
  · set R := Submodule.span V
      ((fun e => m.s • up F e) '' tailGt b d ∪ {(m.s / 1) • up F (0 : Fin ρ → Ω), (m'.g.1, m'.g.2)})
    have hU : Submodule.span V (valuationLtIsAlgebraic d : Set (submoduleAddSubmonoid F ρ)) = weierstrassPIdentity (valuationLtIsAlgebraic d) V := rfl
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_le.2 fun g hg => ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      have hR1 : ∀ j, m.s • up F (Pi.single j (1 : Ω)) ∈ R :=
        fun j => Submodule.subset_span (.inl ⟨_, hsingle j, rfl⟩)
      have hR2Impl : ((m'.g.1, m'.g.2) : submoduleAddSubmonoid F ρ) ∈ R := Submodule.subset_span (.inr (by simp))
      have hk2Impl : k.g.2 / m'.g.2 ∈ V := (comapIffValuation_5 V hσ).1 (hValuationIdentity_4 ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hk)
      have e : k.g = (k.g.2 / m'.g.2) • ((m'.g.1, m'.g.2) : submoduleAddSubmonoid F ρ) +
          ((fun j => k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j, 0) : submoduleAddSubmonoid F ρ) := by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp
        · simp [div_mul_cancel₀ _ hσ]
      rw [e]
      refine R.add_mem (submoduleMembership_6 hk2Impl hR2Impl) (coeffIdentityMembership hu hR1 _ fun j => ?_)
      have hminImpl := (valuationIff_18 V (prodsImpl d) _).1 (hm k hk m' hFinrankEqBy_4 j)
      rw [prodsEqInjectiveIdentity V ⟨i₀, hi₀⟩, hvu, hValuationIdentity_4, ← map_mul] at hminImpl
      have e2 : (k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j) / m.s =
          (m'.g.2 * k.g.1 j - k.g.2 * m'.g.1 j) / (m'.g.2 * m.s) := by
        field_simp
      rw [e2]
      exact (comapIffValuation_5 V (mul_ne_zero hσ hu)).1 hminImpl
    · rw [hU]
      rcases hg with ⟨e, he, rfl⟩ | hg
      · have e1 : m.s • up F e = ((fun j => m.s * algebraMap Ω F (e j), 0) : submoduleAddSubmonoid F ρ) := by
          ext <;> simp [up]
        show m.s • up F e ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V
        rw [e1]
        refine coeffIdentityMembership hu (ha m hmdImpl) _ fun j => ?_
        rw [mul_div_cancel_left₀ _ hu]
        rw [hball] at he
        exact hV _ (he j)
      · rcases hg with rfl | rfl
        · rw [onePointIdentity_2, smul_zero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hFinrankEqBy_4))
  · rw [one_mul, ← hvu, ← hValuationIdentity_4]
    exact hc

end Arithmetic.Parshin.CanonicalClassInequality.MvPolynomialLenData

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves MvPolynomialLenData
open scoped NNReal Classical Matrix

theorem meanAdm : ArithmeticCondition_43 := by
  intro k prodEqZero _ logHeightInProof_8 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n d hF
  have aevalEqZero : BothOffVData L t := k.meanInProof hB
  have hd : d.Nonempty := let ⟨i, hi, _⟩ := hF.adm.base.1; ⟨i, hi⟩
  have hMemInsertOfMemIdentity := logHeightInProof_8 L Ω F t hB hg ρ r E η ξ hE n d hF.adm
  obtain ⟨b₁, hb₁⟩ := existsMeanFinite k hB hMemInsertOfMemIdentity
  have full : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ b : Valuation Ω ℝ≥0, ValuationConditionConjCondition b V :=
    fun V hV _ a _ => hV a
  have hA : ∀ p ∈ d ×ˢ (Finset.univ : Finset (Fin ρ)), CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ V : ValuationSubring F,
      ValuationConditionConjCondition b.1 V → p.1.s • up F (Pi.single p.2 (1 : Ω)) ∈ weierstrassPIdentity (valuationLtIsAlgebraic d) V := fun p hp =>
    wMembership_16 aevalEqZero prodEqZero.cardBound _ _ fun V hV =>
      singleMembership_7 hV hF.adm.base (hF.valuationBound_2 V (full V hV _)) (Finset.mem_product.1 hp).1 p.2
  have hM : ∀ p ∈ d ×ˢ d ×ˢ (Finset.univ : Finset (Fin ρ)), CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t =>
      ∀ V : ValuationSubring F, ValuationConditionConjCondition b.1 V → p.2.1.g.2 * p.1.g.1 p.2.2 - p.1.g.2 * p.2.1.g.1 p.2.2 ∈
        weierstrassPIdentity (prodsImpl d) V := fun p hp =>
    wMembership_16 aevalEqZero prodEqZero.cardBound _ _ fun V hV => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h2, -⟩ := Finset.mem_product.1 h2
      exact mulMemProds hV hd (hF.valuationBound_2 V (full V hV _)) (hb₁.2.2.2.2 V (full V hV _)).2.2 h1 h2 p.2.2
  have hL : ∀ i ∈ d, CharZeroIsHomogeneousCondition fun b : FieldPointAbsoluteValueStrictData L t => ∀ V : ValuationSubring F, ValuationConditionConjCondition b.1 V →
      matrixZMod E.κ i.g ∈ weierstrassPIdentity (logBound_33 E d) V := fun i hi =>
    wMembership_16 aevalEqZero prodEqZero.cardBound _ _ fun V hV => by
      change _ ∈ Submodule.span V _
      rw [logBoundEqI]
      exact hF.log V (full V hV _) i hi
  refine hNNInProof (aevalEqZero.both _ _ hMemInsertOfMemIdentity (aevalEqZero.both _ _ (inductionOnEmptyMem_2 aevalEqZero _ hA)
    (aevalEqZero.both _ _ (inductionOnEmptyMem_2 aevalEqZero _ hM) (inductionOnEmptyMem_2 aevalEqZero _ hL)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl⟩
  refine ⟨hF.adm, fun V hV => ?_, fun V hV i hi => ?_, ⟨0, fun v hvImpl => by simpa using hκ v hvImpl⟩⟩
  · obtain ⟨hsuImpl, hsg, hc⟩ := hs V hV
    exact existsMemEqSupValuation hV hd hball hsuImpl hsg hc
      (fun i hi j => ha (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩) V hV)
      (fun k hk k' hk' j =>
        hm (k, k', j) (Finset.mem_product.2 ⟨hk, Finset.mem_product.2 ⟨hk', Finset.mem_univ _⟩⟩) V hV)
  · have := hl i hi V hV
    change _ ∈ Submodule.span V _ at this
    rwa [logBoundEqI] at this

end Arithmetic.Parshin.CanonicalClassInequality


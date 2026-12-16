import P.PureShimuraBounds.CongruenceSpans.AevalDistinct

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IntegralExpansions.P
open PureShimura.GradedRingModels Polynomial Module
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

variable {T : subgroupInProof} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p j N : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {χ : κ' →+* κ}
theorem oMembership_62 (R : mvPowerSeries r) {L : Type} [Field L] (f : κ →+* L) {O : Subfield L} (c : ∀ a, a.1 ∈ T.coeffEqSupport V ⊤ → f (r a) ∈ O)
    (z : ∀ i, f (r (onePointSubfield m V i)) ∈ O) (y : κ) : f y ∈ O := by
  have k := linearIndependentGtSubmodule (O := O.toSubring) f 1 c fun i => mul_mem (z i) (one_mem _)
  simp only [eval₂_at_one, addBoundIdentity_2] at k
  obtain ⟨a, b, rfl⟩ := R.2 y
  exact map_div₀ f _ _ ▸ div_mem (k a) (k b)
theorem evalEqAlgebraMap_11 (g : subalgebraInProof_8 r r' χ N) {Λ : κ →+* RatFunc κ} (k : ∀ j y, mvPowerSeries_7 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j) {e : ℕ} {t : κ}
    (h : mvPowerSeries_7 r e t) (a : m'.A V ⊤) : Λ ((addBound_74 r' a).eval₂ χ t) = algebraMap _ _ (((addBound_74 r' a).map χ).comp (monomial (1 + e) t)) :=
  powBoundEqLocusEq (f := Λ.comp ((eval₂RingHom χ t).comp (addBound_74 r'))) (g := ((algebraMap _ _).comp ((compRingHom (monomial (1 + e) t)).comp
    (mapRingHom χ))).comp (addBound_74 r')) (fun a c => by
      obtain ⟨b, b1Impl, b2Impl⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [addBoundEqMonomial (valueEqZero_43 c), b2Impl] using (k _ _).1 (zeroAddAddAddAddComm (valueEqZero_43 b1Impl)))
    (fun i => by simpa [monomialIdentity_31, mul_assoc] using (k _ _).1 (addAddAddCommMapMul (g.1 i) h)) a
theorem lamCastOne (R : mvPowerSeries r) (R' : mvPowerSeries r') (g : subalgebraInProof_8 r r' χ N) {y : κ'} (h : mvPowerSeries_7 r j (χ y)) : mvPowerSeries_7 r' j y := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e := evalEqAlgebraMap_11 g k (mapIntCastEqOrNe 1)
  simp only [Int.cast_one, eval₂_at_one, addBoundIdentity_2, add_zero, monomial_one_one_eq_X, comp_X] at e
  obtain ⟨a, a', z, q⟩ := mvPolynomialEqEval R' y
  exact mulLeftCancelAddBound R' z q (map_injective χ χ.injective (IsFractionRing.injective _ (RatFunc κ) (by
    rw [Polynomial.map_mul, map_mul, ← e, ← e, ← q, map_mul, map_mul, (k _ _).1 h, map_monomial, RatFunc.algebraMap_monomial])))
theorem existsBall (R : mvPowerSeries r) (R' : mvPowerSeries r') (g : subalgebraInProof_8 r r' χ N) {e : ℕ} {t : κ} (h : mvPowerSeries_7 r e t) (t0 : t ≠ 0) :
    ∃ χ' : κ' →+* κ, ∀ j y, mvPowerSeries_7 r' j y → χ' y = χ y * t ^ j := by
  obtain ⟨Λ, -, k⟩ := lam R
  obtain ⟨χ', q⟩ := detIdentity_2 R' ((eval₂RingHom χ t).comp (addBound_74 r')) fun a => Iff.trans ⟨fun z => by
    obtain z | ⟨-, z⟩ := comp_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective _ (RatFunc κ))).1
      ((evalEqAlgebraMap_11 g k h a).symm.trans ((congrArg Λ z).trans (map_zero _))))
    · rw [← addBoundIdentity_2, (Polynomial.map_eq_zero χ).1 z, eval_zero]
    · simpa [natDegree_monomial_eq _ t0] using congrArg natDegree z,
    fun z => by simp [addBoundIdentity_3 R' (z.trans (map_zero r').symm)]⟩ (R'.1 a)
  refine ⟨χ', fun j y ⟨d, a, b, a1, a2, a3, a4Impl⟩ => mul_right_cancel₀ ((_root_.map_ne_zero χ').2 a3) ?_⟩
  rw [← map_mul, a4Impl, q, q]
  simp [addBoundEqMonomial a1, addBoundEqMonomial a2, ← a4Impl]
  ring
theorem existsIdealSpan_2 (G' : TwoFamGenSymData m' V p) (R : mvPowerSeries r) (R' : mvPowerSeries r') (a : ∀ j, mvPowerSeries_7 r 1 (χ (r' (onePointSubfield m' V j)))) (c : ∀ b, mvPowerSeries_7 r 0 b → b ∈ χ.fieldRange) :
    TotalDegreeTopCondition χ.fieldRange ⊤ 1 := fieldRangeIffSurjective.2 (oMembership_62 R (.id κ) (O := χ.fieldRange) (fun _ k => c _ (zeroAddAddAddAddComm (valueEqZero_43 k))) fun i =>
  (iffMapNeZeroIffMulIdentity R' G').elim fun l z => by
    have := mul_mem (c _ (eqOrNeDivZero (zeroAddAddAddAddComm (a := onePointSubfield m V i) (m.z1Impl i)) (a l))) (χ.mem_fieldRange_self (r' (onePointSubfield m' V l)))
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero χ).2 z)] at this)

theorem const (G : TwoFamGenSymData m V p) (R : mvPowerSeries r) {η : κ} (d : mvPowerSeries_7 r 0 η) (h : ∀ i, r.IsIntegralElem (η * r (onePointSubfield m V i))) (O : ValuationSubring κ)
    (o : ∀ a, a.1 ∈ T.coeffEqSupport V ⊤ → r a ∈ O) : η⁻¹ ∈ O := by
  obtain ⟨Λ, e, k⟩ := lam R
  let k₀ : Subfield κ := { ((T.coeffEqSupport V ⊤).comap (m.A V ⊤).subtype).map r with
    inv_mem' := by
      rintro _ ⟨⟨_, q⟩, ⟨c, c1, rfl⟩, rfl⟩
      by_cases z : V.valuation c.1 < 1
      · exact ⟨0, (T.coeffEqSupport V ⊤).zero_mem, by rw [(R.1 _).2 (AlgebraicNumbersMatrixIntermediate.aMemAevalIdentity z ⟨_, q⟩ rfl), inv_zero]; exact map_zero r⟩
      obtain ⟨c0, -, c2⟩ := valuationIffCoeff.1 ((le1Impl c1.1).eq_of_not_lt z)
      exact ⟨⟨_, m.supportedMembership (c := c⁻¹) c2⟩, ⟨c⁻¹, ⟨c2, trivial⟩, rfl⟩, eq_inv_of_mul_eq_one_left ((map_mul r _ _).symm.trans
        ((congrArg r (Subtype.ext ((map_mul _ _ _).symm.trans (by
          rw [inv_mul_cancel₀ (show c ≠ 0 from fun z => c0 (congrArg _ z))]; exact map_one _)))).trans (map_one r)))⟩ }
  refine distLeAdd.T.fMemO (IsIntegral.inv (R := k₀) (distLeAdd.T.isIntegralAdjoin_2 fun O o => ?_)) O (by rintro ⟨_, a, b, rfl⟩; exact o a b)
  obtain ⟨l, analyticAtInProof, -, l2Impl⟩ := valuationBound O (fun i => r (onePointSubfield m V i)) (iffMapNeZeroIffMulIdentity R G) (map_one _)
  have := (h l).map Λ
  rw [(k _ _).1 (addAddAddCommMapMul d (zeroAddAddAddAddComm (a := onePointSubfield m V l) (m.z1Impl l))), ← RatFunc.algebraMap_monomial,
    show Λ.comp r = (algebraMap _ _).comp (addBound_74 r) from RingHom.ext e] at this
  simpa [mul_assoc, analyticAtInProof] using (bMemO _).1 ((this.of_map (IsFractionRing.injective _ _)).map (eval₂RingHom (.id κ) (1 / r (onePointSubfield m V l)))) O
    (linearIndependentGtSubmodule (O := O.toSubring) (.id κ) _ (fun a b => o ⟨_, a, b, rfl⟩) l2Impl)

theorem toNatInProof [Fact p.Prime] [CharP κ p] {n : ℕ} {E : Subfield κ} (d : TotalDegreeTopCondition E ⊤ (p ^ n)) {u : κ}
    (l : E ≤ (IntermediateField.adjoin (frobenius κ p).fieldRange {u}).toSubfield) {v : (Fin (n + 1) → Fin p) → κ}
    (li : LinearIndependent (frobenius κ p).fieldRange v) (y : κ) : y ^ p ∈ E := by
  have p0 := (Fact.out : p.Prime).pos
  obtain ⟨-, b, hb⟩ := d
  have s : ⊤ ≤ Submodule.span E (Set.range b) := fun y _ => hb y trivial
  have : Module.Finite E κ := ⟨top_le_iff.1 s ▸ Submodule.fg_span (Set.finite_range b)⟩
  have c1 := finrank_le_of_span_eq_top (top_le_iff.1 s)
  have c2 := Subfield.relfinrank_mul_finrank_top l
  have c3Impl := finrank_pos (R := E) (M := κ)
  have finsuppAntidiagIffDegree := monic_X_pow_sub_C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange) p0.ne'
  have toPArithmeticAction : aeval u (X ^ p - C (⟨_, u, rfl⟩ : (frobenius κ p).fieldRange)) = 0 := by rw [map_sub, aeval_X_pow, aeval_C]; exact sub_self _
  have := IntermediateField.adjoin.finiteDimensional ⟨_, finsuppAntidiagIffDegree, toPArithmeticAction⟩
  have ofNatCond := natDegree_le_natDegree (minpoly.min _ u finsuppAntidiagIffDegree toPArithmeticAction)
  rw [← IntermediateField.adjoin.finrank ⟨_, finsuppAntidiagIffDegree, toPArithmeticAction⟩, natDegree_X_pow_sub_C] at ofNatCond
  generalize IntermediateField.adjoin (frobenius κ p).fieldRange {u} = E' at *
  change _ * finrank E' κ = _ at c2
  have : Module.Finite E' κ := Module.finite_of_finrank_pos (Nat.pos_of_mul_pos_left (c2 ▸ c3Impl))
  have := Module.Finite.trans (R := (frobenius κ p).fieldRange) E' κ
  have ofNatCond_2 := li.fintype_card_le_finrank
  rw [← finrank_mul_finrank _ E', Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ'] at ofNatCond_2
  rw [Fintype.card_fin, ← c2] at c1
  have dvdRflAlg := Nat.le_of_mul_le_mul_left (ofNatCond_2.trans (Nat.mul_le_mul_right _ ofNatCond)) p0
  exact Subfield.relfinrank_eq_one_iff.1 ((Nat.le_of_mul_le_mul_right ((c1.trans dvdRflAlg).trans_eq (one_mul _).symm) finrank_pos).antisymm
    (Nat.pos_of_mul_pos_right (c2 ▸ c3Impl))) (E'.algebraMap_mem ⟨_, y, rfl⟩)

theorem pNeNatDegree (fractionRingAlgebraMap : ProConditionValuationSubring) (pb : PrimeCharPCondition_38) (bi : SpanAdjoinCondition) : PolynomialDifferentiableCondition := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' can cp hMonicCharpolyIdentity φ g H
  have := charPIsLocalRing_2 G R
  have := Fact.mk G.1
  have singleMembership : ∀ {a b : κ}, a ^ p = b ^ p → a = b := fun e => frobenius_inj κ p e
  obtain ⟨⟨i, i0⟩, l, analyticAtInProof⟩ := iffMapNeZeroIffMulIdentity R G, iffMapNeZeroIffMulIdentity R' G'
  have u0 := (_root_.map_ne_zero φ).2 analyticAtInProof
  have cs : ∀ a : m'.A V ⊤, a.1 ∈ T.coeffEqSupport V ⊤ → ∃ b : m.A V ⊤, b.1 ∈ T.coeffEqSupport V ⊤ ∧ r b ^ p = φ (r' a) := fun a c => by
    obtain ⟨b, b1Impl, b2Impl⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
    exact (topEqPow G.1 b1Impl).imp fun b' q => ⟨q.1, by rw [← map_pow, ← q.2, b2Impl]⟩
  have dt : mvPowerSeries_7 r (p - 1) (r (onePointSubfield m V i) ^ p / φ (r' (onePointSubfield m' V l))) := eqOrNeDivZero (by
    simpa [Nat.add_sub_cancel' G.1.pos] using recPowSucc (zeroAddAddAddAddComm (r := r) (a := onePointSubfield m V i) (m.z1Impl i)) p) (g.1 l)
  obtain ⟨χ₀, e₀⟩ := existsBall R R' g dt (div_ne_zero (pow_ne_zero p i0) u0)
  have z₀ := fun j => e₀ 1 _ (zeroAddAddAddAddComm (a := onePointSubfield m' V j) (m'.z1Impl j))
  choose f hf using oMembership_62 R' χ₀ (O := (frobenius κ p).fieldRange) (fun a c => (cs a c).elim fun b q => ⟨r b, by
    rw [e₀ 0 _ (zeroAddAddAddAddComm (valueEqZero_43 c)), pow_zero, mul_one]; exact q.2⟩) fun j => (H j l).elim fun y q => ⟨y * r (onePointSubfield m V i), by
      rw [z₀, pow_one, frobenius_def, mul_pow, ← q, map_div₀]; ring⟩
  have fj := frobenius_inj κ p
  let χ : κ' →+* κ := ⟨⟨⟨f, fj (by simp only [hf, map_one])⟩, fun a b => fj (by simp only [hf, map_mul])⟩,
    fj (by simp only [hf, map_zero]), fun a b => fj (by simp only [hf, map_add])⟩
  replace hf : ∀ y, χ y ^ p = χ₀ y := hf
  clear_value χ
  have h0 : ∀ y, mvPowerSeries_7 r' 0 y → χ y ^ p = φ y := fun y d => by rw [hf, e₀ 0 y d, pow_zero, mul_one]
  have h1 : ∀ j, mvPowerSeries_7 r 1 (χ (r' (onePointSubfield m' V j))) := fun j => by
    obtain ⟨Λ, -, k⟩ := lam R
    have := charP_of_injective_ringHom Λ.injective p
    refine (k _ _).2 (frobenius_inj _ p ?_)
    rw [frobenius_def, frobenius_def, ← map_pow Λ, mul_pow, ← map_pow RatFunc.C, hf, z₀, pow_one, pow_one, (k _ _).1 (addAddAddCommMapMul (g.1 j) dt),
      Nat.add_sub_cancel' G.1.pos]
  obtain ⟨c, hc, I, n⟩ := aIdentity_15 G R
  obtain ⟨D, d⟩ := fractionRingAlgebraMap T m m V p κ κ r r G G R R can c hc I _ rfl n
  have h2 : ∀ b, mvPowerSeries_7 r 0 b → ∃ y, mvPowerSeries_7 r' 0 y ∧ χ y = b := fun b k => by
    obtain ⟨y, q⟩ := toNatInProof g.2.1 (u := φ (r' (onePointSubfield m' V l))) (by
      rintro _ ⟨y, rfl⟩
      have isHomogeneousIdentity : ∀ y, y ^ p ∈ (IntermediateField.adjoin (frobenius κ p).fieldRange {φ (r' (onePointSubfield m' V l))}).toSubfield := fun y =>
        IntermediateField.algebraMap_mem _ (⟨_, y, rfl⟩ : (frobenius κ p).fieldRange)
      refine oMembership_62 R' φ (fun a c => (cs a c).elim fun b q => q.2 ▸ isHomogeneousIdentity _) (fun j => ?_) y
      obtain ⟨y, q⟩ := H j l
      rw [map_div₀, div_eq_iff u0] at q
      exact q ▸ mul_mem (isHomogeneousIdentity y) (IntermediateField.mem_adjoin_simple_self _ _))
      (pb κ p _ _ D d.dual).1 b
    have := lamCastOne R R' g (q ▸ zero_mul p ▸ recPowSucc k p)
    exact ⟨y, this, singleMembership ((h0 y this).trans q)⟩
  have h3 : ∀ χ : κ' →+* κ, (∀ y, mvPowerSeries_7 r' 0 y → χ y ^ p = φ y) → χ '' (r' '' {a | a.1 ∈ T.coeffEqSupport V ⊤}) = r '' {a | a.1 ∈ T.coeffEqSupport V ⊤} :=
    fun χ h0 => Set.Subset.antisymm (by
      rintro _ ⟨_, ⟨a, c, rfl⟩, rfl⟩
      exact (cs a c).imp fun b q => ⟨q.1, singleMembership (q.2.trans (h0 _ (zeroAddAddAddAddComm (valueEqZero_43 c))).symm)⟩) (by
      rintro _ ⟨b, c, rfl⟩
      obtain ⟨_, ⟨a, c', rfl⟩, q⟩ := g.2.2.ge ⟨b ^ p, pow_mem (show b.1 ∈ T.coeffEqSupport V ⊤ from c) p, rfl⟩
      exact ⟨_, ⟨a, c', rfl⟩, singleMembership ((h0 _ (zeroAddAddAddAddComm (valueEqZero_43 c'))).trans (q.trans (map_pow _ _ _)))⟩)
  have g1 : subalgebraInProof_8 r r' χ 1 := ⟨h1, existsIdealSpan_2 G' R R' h1 fun b k => (h2 b k).imp fun _ => And.right, h3 χ h0⟩
  obtain ⟨θ, valueNeZero_6, hEMembership_2, hStarIdentity⟩ := bi T m m' V p κ κ' r r' G G' R R' can cp hMonicCharpolyIdentity χ g1
  obtain ⟨χ', e'⟩ := existsBall R R' g1 hEMembership_2 valueNeZero_6
  have e0 : ∀ y, mvPowerSeries_7 r' 0 y → χ' y = χ y := fun y d => by rw [e' 0 y d, pow_zero, mul_one]
  have e1 : ∀ j, χ' (r' (onePointSubfield m' V j)) = θ * χ (r' (onePointSubfield m' V j)) := fun j => by
    rw [e' 1 _ (zeroAddAddAddAddComm (a := onePointSubfield m' V j) (m'.z1Impl j)), pow_one, mul_comm]
  have mvPolynomialInProof : ∀ y, mvPowerSeries_7 r' 0 y → χ' y ^ p = φ y := fun y d => e0 y d ▸ h0 y d
  have k1Impl : ∀ j, mvPowerSeries_7 r 1 (χ' (r' (onePointSubfield m' V j))) := fun j => e1 j ▸ addAddAddCommMapMul hEMembership_2 (h1 j)
  have g2 : subalgebraInProof_8 r r' χ' 1 := ⟨k1Impl, existsIdealSpan_2 G' R R' k1Impl fun b k => (h2 b k).imp fun y q => (e0 y q.1).trans q.2, h3 χ' mvPolynomialInProof⟩
  simp only [← e1] at hStarIdentity
  let ψ := (RingEquiv.ofBijective χ' ⟨χ'.injective, fieldRangeIffSurjective.1 g2.2.1⟩).symm
  have lieLeNorm : ∀ y, χ' (ψ.toRingHom y) = y := ψ.symm_apply_apply
  obtain ⟨η, hValuePos_3, hOneBound_26, hNormEqBy⟩ := bi T m' m V p κ' κ r' r G' G R' R can hMonicCharpolyIdentity cp ψ.toRingHom ⟨fun i => lamCastOne R R' g2 ((lieLeNorm _).symm ▸
    zeroAddAddAddAddComm (m.z1Impl i)), fieldRangeIffSurjective.2 ψ.surjective, by
      rw [← g2.2.2, Set.image_image]; exact (Set.image_congr fun y _ => ψ.apply_symm_apply y).trans (Set.image_id _)⟩
  replace hNormEqBy : ∀ i, (χ'.comp r').IsIntegralElem (χ' η * r (onePointSubfield m V i)) := fun i => by simpa only [map_mul, lieLeNorm] using (hNormEqBy i).map χ'
  refine ⟨χ', g2, mvPolynomialInProof, hStarIdentity, fun i => (bMemO _).2 fun O o => ?_⟩
  rw [← inv_mul_cancel_left₀ ((_root_.map_ne_zero χ').2 hValuePos_3) (r _)]
  refine mul_mem (const G R (lamMatrix_2 R g2 hOneBound_26) (fun i => (bMemO _).2 fun O o => (bMemO _).1 (hNormEqBy i) O fun a => ?_) O fun a c => ?_)
    ((bMemO _).1 (hNormEqBy i) O o)
  · have := linearIndependentGtSubmodule (O := O.toSubring) χ' 1 (fun a c => (g2.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩).elim
      fun b q => q.2 ▸ o b) (fun j => mul_mem ((bMemO _).1 (hStarIdentity j) O o) (one_mem _)) a
    rwa [eval₂_at_one, addBoundIdentity_2] at this
  · obtain ⟨_, ⟨b, -, rfl⟩, q⟩ := g2.2.2.ge ⟨a, c, rfl⟩
    exact q ▸ o b

end PureShimura.IntegralExpansions.P

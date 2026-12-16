module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
public import P.EffectiveFaltingsCosets.FiniteRankCosets.LawHaveI
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialIffAddSubgroupOf
public import P.EffectiveFaltingsCosets.FiniteRankCosets.NcardLeFactorial
public import P.EffectiveFaltingsCosets.FiniteRankCosets.Integral

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace GPointConditionCondition_5
open Polynomial Arithmetic.V.EffectiveForm CorollariesLogCotangentCondition_4 PolynomialConditionCondition

theorem mvPolynomialLeTotalDegree_6 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hprodImpl : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans
        (Finset.sum_mul _ _ _).symm.le)
  have := MvPolynomial.le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  exact hprodImpl.trans (Nat.mul_le_mul_right D this)

theorem lawLeG {S : UltrafilterTendstoTendstoCharZero} {g : ℕ} {θ : S.k} (h : S.GenCardCondition g θ) (j : Fin S.G.n)
    (l : Fin (S.r + 1)) : (S.G.law j l).totalDegree ≤ g := by
  obtain ⟨_, -, hPowEqMatrix⟩ := h
  obtain ⟨q, hq, algebraMapInProof_162⟩ := hPowEqMatrix j l
  rw [← algebraMapInProof_162]
  refine (mvPolynomialLeTotalDegree_6 (D := 1) _ (fun o => ?_) q).trans (by simpa using hq.1)
  cases o with
  | none => simp
  | some i => simp

theorem addLeG_3 {S : UltrafilterTendstoTendstoCharZero} {g : ℕ} {θ : S.k} (h : S.GenCardCondition g θ) : S.r + 1 ≤ g := by
  obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := h
  exact hr

theorem powBoundInProof_413 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') {g : ℕ} (hg : 2 ≤ g) : G (5 * (g + 2) ^ 2) ≤ G' g := by
  have h1 : 5 * (g + 2) ^ 2 ≤ G g := by
    have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hx : 5 ≤ (g + 2) ^ 2 := by nlinarith
    have h5 : 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 4 :=
      calc 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (g + 2) ^ 4 := by ring
    exact h5.trans (h4.trans (hJImpl.1.2 g))
  have h2 : G (5 * (g + 2) ^ 2) ≤ G^[2] g := hJImpl.1.1 h1
  have h3 : G^[2] g ≤ G^[G^[99] g] g := hJImpl.1.powLeSize (by have := hJImpl.1.addLeMax 99 g; omega) le_rfl
  exact h2.trans (h3.trans (hJImpl.2 g))

end GPointConditionCondition_5

open Polynomial Arithmetic.V.EffectiveForm CorollariesLogCotangentCondition_4 PolynomialConditionCondition GPointConditionCondition_5 in
theorem hsizeLaw : GPointConditionCondition_5 := by
  intro hdegImpl _ hCE isOfFinAddOrderInProof_5 G G' hJImpl absoluteValueInProof_13 S g θ hab O hO q σ hq hEvalIdeal hσ
  obtain ⟨hsize, hΛ, K₀, _, _, _, _, Z, -, -, -, -, hZImpl⟩ := hab
  obtain ⟨H, H₁, hH, hH₁, hHH⟩ := isOfFinAddOrderInProof_5 S O hO
  obtain ⟨law, c, wittVectorLaw, hc⟩ := mvPolynomialIffAddSubgroupOf_2 S O hO H H₁ hH hHH
  have := isAlgClosedIsLocalRing_2 O
  have hValuationLeOneIffIdentity : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have hValuationIdentity_46 : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have haO : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hValuationLeOneIffIdentity a haO)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a haO
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have finsuppSingle_53 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have aevalDerivative_7 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d aevalDerivative_7) h2
    rwa [sub_add_cancel] at this
  have hred : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← reduceIdentity_3 O ha, reduceIffValuation O (hValuationLeOneIffIdentity a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have coeToRingHomInProof_2 : ∀ y, S.FamIsAlgebraicCondition O y → S.FamIsAlgebraicCondition O fun l => σ (y l) := fun y hy =>
    ⟨fun l => hValuationLeOneIffIdentity _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, hValuationIdentity_46 _ hy.2.choose_spec.2⟩
  have quotientAddGroup : ∀ p ∈ H, S.arithmeticActionImpl σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, coeToRingHomInProof_2 y hyp⟩
  have hArithmeticActionIdentity_6 : ∀ p ∈ H₁, S.arithmeticActionImpl σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, coeToRingHomInProof_2 x hxp,
      fun l => ?_⟩
    · have := S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · change O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact finsuppSingle_53 _ (hxy l)
  let addMonoidEndInProof_10 : H →+ H := ((S.arithmeticActionImpl σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => quotientAddGroup p p.2
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap addMonoidEndInProof_10 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact hArithmeticActionIdentity_6 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ addMonoidEndInProof_10 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x hvImpl
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 hvImpl
    refine (hc _ _).2 ⟨addMonoidEndInProof_10 p, rfl, fun l => σ (y l), S.G.pointGtHIdentityGt S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      coeToRingHomInProof_2 y hyp, ?_⟩
    funext l
    exact (hred (y l) (hyp.1 l)).symm
  have hint : ∀ p, p ∈ H := fun p => (hH p).2 (integralInProof_20 S hΛ O p)
  have hAddSubgroupOf := addSubgroupPoint_2 S hCE hZImpl
  let φ : S.G.Point S.E →+ H ⧸ H₁.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id _).codRestrict H hint)
  have hφ : ∀ p, φ (S.arithmeticActionImpl σ p) = π (φ p) := fun _ => rfl
  let W : AddSubgroup (H ⧸ H₁.addSubgroupOf H) := (AddCommGroup.torsion (S.G.Point S.E)).map φ
  have hWmem : ∀ v, v ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ φ u = v := fun v => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have hAddSubgroupEqBy_2 : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w := by
    intro m hm w hw
    obtain ⟨u, hu, rfl⟩ := (hWmem w).1 hw
    obtain ⟨t, -, hmt⟩ := hAddSubgroupOf m hm u (AddSubgroup.mem_top u)
    have httImpl : IsOfFinAddOrder t := by
      obtain ⟨N, hN, hNu⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * m, Nat.mul_pos hN (Nat.pos_of_ne_zero hm), ?_⟩
      rw [mul_nsmul', hmt, hNu]
    exact ⟨φ t, (hWmem _).2 ⟨t, httImpl, rfl⟩, by rw [← map_nsmul, hmt]⟩
  have hAlgebraMapEqAeval_5 : ∀ w ∈ W, π w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (hWmem w).1 hw
    obtain ⟨N, hN, hNu⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (hWmem _).2 ⟨S.arithmeticActionImpl σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, hφ u⟩
    rw [← map_nsmul, hNu, map_zero]
  let s : Module.End ℤ W :=
    ((π.toAddMonoidHom.comp W.subtype).codRestrict W fun w => hAlgebraMapEqAeval_5 w w.2).toIntLinearMap
  have hAddSubgroupIdentity_9 : NumberFieldCondition (⊤ : AddSubgroup W) := fun m hm w _ => by
    obtain ⟨w', hw', h⟩ := hAddSubgroupEqBy_2 m hm w w.2
    exact ⟨⟨w', hw'⟩, AddSubgroup.mem_top _, Subtype.ext h⟩
  have hIsOfFinAddOrderIdentity : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨u, hu, hw⟩ := (hWmem w).1 w.2
    obtain ⟨N, hN, hNu⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hw, ← map_nsmul, hNu, map_zero, AddSubgroup.coe_zero]
  obtain ⟨C, hC⟩ := ncardLeFactorial c hdegImpl W hAddSubgroupEqBy_2
  have hg : 2 ≤ g := hq.trans hEvalIdeal
  have hL : factorialInProof_35 law ≤ g :=
    Finset.sup_le fun p _ => (wittVectorLaw p.1 p.2).trans (lawLeG hsize _ _)
  have hr := addLeG_3 hsize
  have hgg : g ≤ 5 * (g + 2) ^ 2 := by nlinarith
  have hexpImpl : 4 * (factorialInProof_35 law + 2) * (S.r + 1) ≤ 5 * (g + 2) ^ 2 := by
    have h1 : 4 * (factorialInProof_35 law + 2) * (S.r + 1) ≤ 4 * (g + 2) * g :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    exact h1.trans (by nlinarith)
  obtain ⟨Φ, hΦ, hΦs, hContinuousWithinAtGt⟩ := absoluteValueInProof_13 (5 * (g + 2) ^ 2) (IsLocalRing.ResidueField O) S.r S.G.n law _ c q π hq
    (by nlinarith) (fun j l => (wittVectorLaw j l).trans ((lawLeG hsize j l).trans hgg)) hπ W s W.subtype
    (fun _ => rfl) hAddSubgroupIdentity_9 hIsOfFinAddOrderIdentity (fun m hm => (hC m hm).1)
    ⟨C, fun m hm => (hC m hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hexpImpl))⟩
  have hb := powBoundInProof_413 hJImpl hg
  refine ⟨Φ, hΦ, ⟨hΦs.1.trans hb, fun i => (hΦs.2 i).trans hb⟩, fun u hu => ?_⟩
  have h0 := hContinuousWithinAtGt ⟨φ u, (hWmem _).2 ⟨u, hu, rfl⟩⟩
  have hmapImpl := mvPolynomialIdentity_18 φ (S.arithmeticActionImpl σ) π hφ Φ u
  change aeval π Φ (φ u) = 0 at h0
  rw [← hmapImpl] at h0
  change ((⟨_, hint _⟩ : H) : H ⧸ H₁.addSubgroupOf H) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  exact (hH₁ _).1 h0

end Corollaries.LogCotangent

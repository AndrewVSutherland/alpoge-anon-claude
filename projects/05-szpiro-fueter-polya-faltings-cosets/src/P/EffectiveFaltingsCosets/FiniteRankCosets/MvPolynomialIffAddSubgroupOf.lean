module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.MvPolynomialHomogeneousCondition
public import P.EffectiveFaltingsCosets.FiniteRankCosets.PolynomialConditionConditionReduce

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace GPointConditionCondition_5
open MvPolynomial PolynomialConditionCondition

variable {S : UltrafilterTendstoTendstoCharZero} {O : ValuationSubring S.E}

private def mvPolynomialInProof_554 (hO : S.MvPolynomialSubtypeCondition O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) O :=
  ∑ α ∈ (S.G.law j l).support, monomial α ⟨algebraMap S.k S.E ((S.G.law j l).coeff α), hO.1 j l α⟩

private theorem subtypeEqAlgebraMap (hO : S.MvPolynomialSubtypeCondition O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    map O.subtype (mvPolynomialInProof_554 hO j l) = map (algebraMap S.k S.E) (S.G.law j l) := by
  rw [mvPolynomialInProof_554, map_sum]
  conv_rhs => rw [(S.G.law j l).as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial, map_monomial]
  rfl

private theorem isLocalRingLeLaw (hO : S.MvPolynomialSubtypeCondition O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    (map (IsLocalRing.residue O) (mvPolynomialInProof_554 hO j l)).totalDegree ≤ (S.G.law j l).totalDegree := by
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hα)

private theorem aevalEqReduce (hO : S.MvPolynomialSubtypeCondition O) (j : Fin S.G.n) (l : Fin (S.r + 1))
    (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → S.E) (hx : ∀ i, x i ∈ O) :
    aeval x (S.G.law j l) ∈ O ∧
      eval (fun i => reduce O (x i)) (map (IsLocalRing.residue O) (mvPolynomialInProof_554 hO j l)) =
        reduce O (aeval x (S.G.law j l)) := by
  set x' : Fin (S.r + 1) ⊕ Fin (S.r + 1) → O := fun i => ⟨x i, hx i⟩
  have hvalImpl : aeval x (S.G.law j l) = (eval x' (mvPolynomialInProof_554 hO j l) : S.E) := by
    have h := eval₂_comp_left O.subtype (RingHom.id O) x' (mvPolynomialInProof_554 hO j l)
    rw [RingHom.comp_id] at h
    rw [aeval_def, eval₂_eq_eval_map, ← subtypeEqAlgebraMap hO, eval_map]
    exact h.symm
  have hred : (fun i => reduce O (x i)) = IsLocalRing.residue O ∘ x' := funext fun i => reduceEqIsLocalRing O (hx i)
  refine ⟨hvalImpl ▸ (eval x' (mvPolynomialInProof_554 hO j l)).2, ?_⟩
  rw [hvalImpl, reduceEqResidue, hred, eval_map]
  have h := eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) x' (mvPolynomialInProof_554 hO j l)
  rw [RingHom.comp_id] at h
  exact h.symm

private theorem valuationIffReduce {a : S.E} (ha : a ∈ O) :
    O.valuation a = 1 ↔ reduce O a ≠ 0 := by
  rw [Ne, reduceIffValuation_2 O ha, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((O.valuation_le_one_iff a).2 ha) h⟩

private theorem valuationEqOne_120 {e : Fin (S.r + 1) → S.E} (he : S.FamIsAlgebraicCondition O e) (t : S.E)
    (ht : ∀ l, t * e l ∈ O) (l : Fin (S.r + 1)) (hl : O.valuation (t * e l) = 1) : O.valuation t = 1 := by
  obtain ⟨he, o, -, ho⟩ := he
  have h1 : O.valuation t ≤ 1 := by
    have h := (O.valuation_le_one_iff _).2 (ht o)
    rwa [map_mul, ho, mul_one] at h
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have h2 : O.valuation (t * e l) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (he l))) h
  exact h2.ne hl

private theorem valuationLeOneIffMulMem {e : Fin (S.r + 1) → S.E} (he : S.FamIsAlgebraicCondition O e) {t : S.E}
    (ht : O.valuation t = 1) : S.FamIsAlgebraicCondition O (t • e) := by
  obtain ⟨he, o, ho, hMulEqZero_10⟩ := he
  have hOMembership_3 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
  refine ⟨fun l => mul_mem hOMembership_3 (he l), o, ho, ?_⟩
  change O.valuation (t * e o) = 1
  rw [map_mul, ht, hMulEqZero_10, one_mul]

private theorem constInProof_3 {p : S.G.Point S.E} {x : Fin (S.r + 1) → S.E} (hx : p.SrcCompatAevalIffTgtData x) {t : S.E} (ht : t ≠ 0) :
    p.SrcCompatAevalIffTgtData (t • x) := by
  obtain ⟨h0, hp⟩ := hx
  refine ⟨smul_ne_zero ht h0, ?_⟩
  rw [← hp, Projectivization.mk_eq_mk_iff']
  exact ⟨t, rfl⟩

private theorem uDistinct_2 {p : S.G.Point S.E} {x y : Fin (S.r + 1) → S.E} (hx : p.SrcCompatAevalIffTgtData x) (hy : p.SrcCompatAevalIffTgtData y) :
    ∃ t : S.E, t ≠ 0 ∧ t • x = y := by
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' S.E y x hy0 hx0).1 (hy.trans hx.symm)
  refine ⟨t, fun h => hy0 ?_, ht⟩
  rw [← ht, h, zero_smul]

private theorem reduceIdentity_5 {t : S.E} (ht : t ∈ O) {x : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) :
    (fun l => reduce O ((t • x) l)) = reduce O t • fun l => reduce O (x l) :=
  funext fun l => reduceIdentity O ht (hx l)

private theorem elimEqReduce (x y : Fin (S.r + 1) → S.E) :
    Sum.elim (fun l => reduce O (x l)) (fun l => reduce O (y l)) = fun i => reduce O (Sum.elim x y i) := by
  funext i
  cases i <;> rfl

theorem mvPolynomialIffAddSubgroupOf_2 (S : UltrafilterTendstoTendstoCharZero) (O : ValuationSubring S.E) (hO : S.MvPolynomialSubtypeCondition O)
    (H H₁ : AddSubgroup (S.G.Point S.E)) (hH : ∀ p, p ∈ H ↔ S.Integral O p)
    (hHH : ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.ArithmeticActionToGrpCondition O p q) :
    ∃ (law : Fin S.G.n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) (IsLocalRing.ResidueField O))
      (c : LawMvPolynomialExistsPointFixingData law (H ⧸ H₁.addSubgroupOf H)), (∀ j l, (law j l).totalDegree ≤ (S.G.law j l).totalDegree) ∧
        ∀ v x, c.Has v x ↔
        ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.Point S.E).SrcCompatAevalIffTgtData y ∧ S.FamIsAlgebraicCondition O y ∧
          x = fun l => reduce O (y l) := by
  have hElimEqBy_4 : ∀ {a b : Fin (S.r + 1) → S.E}, (∀ l, a l ∈ O) → (∀ l, b l ∈ O) → ∀ i, Sum.elim a b i ∈ O := by
    rintro a b ha hb (i | i)
    exacts [ha i, hb i]
  refine ⟨fun j l => map (IsLocalRing.residue O) (mvPolynomialInProof_554 hO j l),
    { Has := fun v x => ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.Point S.E).SrcCompatAevalIffTgtData y ∧
        S.FamIsAlgebraicCondition O y ∧ x = fun l => reduce O (y l)
      existsPoint := ?_, ne_zero := ?_, etaleCoordinatesIff := ?_, ext := ?_, complete := ?_, sound := ?_ },
    fun j l => isLocalRingLeLaw hO j l, fun v x => Iff.rfl⟩
  · intro v
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy, hyp⟩ := (hH p).1 p.2
    exact ⟨_, p, rfl, y, hy, hyp, rfl⟩
  · rintro v x ⟨p, -, y, -, ⟨hyO, o, -, ho⟩, rfl⟩ h
    exact (valuationIffReduce (hyO o)).1 ho (congrFun h o)
  · rintro v x y ⟨p, rfl, a, hpa, ha, rfl⟩
    constructor
    · rintro ⟨q, hq, b, hqb, hb, rfl⟩
      have hpq : S.ArithmeticActionToGrpCondition O p q := by
        rw [← hHH p p.2 q q.2]
        have h := QuotientAddGroup.eq_iff_sub_mem.1 hq.symm
        simpa [AddSubgroup.mem_addSubgroupOf] using h
      obtain ⟨x', y', hEvalEqInvInv, hHxHxy, hx', hxy'⟩ := hpq
      have hByIdentity_24 : ∀ l, y' l ∈ O := fun l => by
        have h1 : x' l - y' l ∈ O := (O.valuation_le_one_iff _).1 (hxy' l).le
        simpa using O.sub_mem (hx'.1 l) h1
      have hred : ∀ l, reduce O (x' l) = reduce O (y' l) := fun l =>
        (reduceIffValuation O (hx'.1 l) (hByIdentity_24 l)).2 (hxy' l)
      obtain ⟨t, -, rfl⟩ := uDistinct_2 hpa hEvalEqInvInv
      obtain ⟨s, -, rfl⟩ := uDistinct_2 hqb hHxHxy
      obtain ⟨o, -, ho⟩ := hx'.2
      have ht : O.valuation t = 1 := valuationEqOne_120 ha t hx'.1 o ho
      have hs : O.valuation s = 1 := valuationEqOne_120 hb s hByIdentity_24 o
        ((valuationIffReduce (hByIdentity_24 o)).2
          (hred o ▸ (valuationIffReduce (hx'.1 o)).1 ho))
      have hOMembership_3 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
      have hSMemO : s ∈ O := (O.valuation_le_one_iff s).1 hs.le
      have ht' := (valuationIffReduce hOMembership_3).1 ht
      have hs' := (valuationIffReduce hSMemO).1 hs
      refine ⟨(reduce O s)⁻¹ * reduce O t, mul_ne_zero (inv_ne_zero hs') ht', funext fun l => ?_⟩
      have h := hred l
      change reduce O (t * a l) = reduce O (s * b l) at h
      rw [reduceIdentity O hOMembership_3 (ha.1 l), reduceIdentity O hSMemO (hb.1 l)] at h
      change reduce O (b l) = (reduce O s)⁻¹ * reduce O t * reduce O (a l)
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨u, hu, rfl⟩ := valuationEqReduce O hc
      have hUMemO : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
      have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
      exact ⟨p, rfl, u • a, constInProof_3 hpa hu0, valuationLeOneIffMulMem ha hu, (reduceIdentity_5 hUMemO ha.1).symm⟩
  · rintro v w x ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, hab⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub,
      hHH p p.2 q q.2]
    exact ⟨a, b, hpa, hqb, ha, fun l => (reduceIffValuation O (ha.1 l) (hb.1 l)).1 (congrFun hab l)⟩
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩
    obtain ⟨j, hj, o, -, ho⟩ := hO.2.2 p q a b hpa hqb ha hb
    refine ⟨j, o, ?_⟩
    rw [elimEqReduce, (aevalEqReduce hO j o _ (hElimEqBy_4 ha.1 hb.1)).2]
    exact (valuationIffReduce (hj o)).1 ho
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩ j l hjl
    have hmem : ∀ l, aeval (Sum.elim a b) (S.G.law j l) ∈ O := fun l =>
      (aevalEqReduce hO j l _ (hElimEqBy_4 ha.1 hb.1)).1
    have hred : ∀ l, eval (Sum.elim (fun l => reduce O (a l)) fun l => reduce O (b l))
        (map (IsLocalRing.residue O) (mvPolynomialInProof_554 hO j l)) = reduce O (aeval (Sum.elim a b) (S.G.law j l)) :=
      fun l => by rw [elimEqReduce, (aevalEqReduce hO j l _ (hElimEqBy_4 ha.1 hb.1)).2]
    change eval _ (map (IsLocalRing.residue O) (mvPolynomialInProof_554 hO j l)) ≠ 0 at hjl
    rw [hred l] at hjl
    have hvImpl := (valuationIffReduce (hmem l)).2 hjl
    have hz0Impl : aeval (Sum.elim a b) (S.G.law j l) ≠ 0 := fun h => by
      rw [h, map_zero] at hvImpl
      exact zero_ne_one hvImpl
    have hpq : ((p : S.G.Point S.E) - q).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim a b) (S.G.law j l) :=
      S.G.sound S.E p.1 q.1 a b hpa hqb j l hz0Impl
    obtain ⟨e, hpe, he⟩ := (hH _).1 (sub_mem p.2 q.2)
    obtain ⟨t, -, htzImpl⟩ := uDistinct_2 hpe hpq
    have hz : ∀ l, t * e l = aeval (Sum.elim a b) (S.G.law j l) := fun l => congrFun htzImpl l
    have ht : O.valuation t = 1 := valuationEqOne_120 he t (fun l => (hz l) ▸ hmem l) l ((hz l) ▸ hvImpl)
    refine ⟨p - q, QuotientAddGroup.mk_sub _ _ _, _, by rw [AddSubgroup.coe_sub]; exact hpq,
      htzImpl ▸ valuationLeOneIffMulMem he ht, funext fun l => hred l⟩

end GPointConditionCondition_5
end Corollaries.LogCotangent

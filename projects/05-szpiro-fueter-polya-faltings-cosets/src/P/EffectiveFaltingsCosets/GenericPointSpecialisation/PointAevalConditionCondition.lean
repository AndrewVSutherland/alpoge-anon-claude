module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.PointConst
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.TrdegBound
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.MvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AddSubgroupPointCondition
open MvPolynomial LogForms
variable (S : UltrafilterTendstoTendstoCharZero)

def PointAevalConditionCondition (A : Set (S.G.Point S.E)) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (W : S.G.Point L),
    S.MvPolynomialIsHomogeneousCondition_8 A W → ∀ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), W.SrcCompatAevalIffTgtData y → S.ω.AevalCondition b y →
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ≤ d

theorem aevalConditionLeTrdeg (A : Set (S.G.Point S.E)) (hA : (0 : S.G.Point S.E) ∈ A) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L) (_ : IsScalarTower S.k S.E L)
      (W : S.G.Point L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), S.ω.AevalCondition b y ∧ W.SrcCompatAevalIffTgtData y ∧ S.MvPolynomialIsHomogeneousCondition_8 A W ∧
      (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ∧ PointAevalConditionCondition S A d := by
  classical
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (W : S.G.Point L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L),
      S.ω.AevalCondition b y ∧ W.SrcCompatAevalIffTgtData y ∧ S.MvPolynomialIsHomogeneousCondition_8 A W ∧ (n : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))
  have hP0 : P 0 := by
    obtain ⟨b, y, hy, hW⟩ := Point.existsPointSmul S.homogeneous (0 : S.G.Point S.E)
    exact ⟨S.E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW,
      fun q e hq h => h 0 hA, by simp⟩
  have hPle : ∀ n, P n → n ≤ S.r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, -, hn⟩
    exact_mod_cast hn.trans (CharZeroMvPolynomialCondition_12.trdegLeCardinal S.E y)
  have hNatDegreeLeN : P (Nat.findGreatest P (S.r + 1)) := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, hAMembership, hd⟩ := hNatDegreeLeN
  refine ⟨Nat.findGreatest P (S.r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy,
    hW, hAMembership, hd, ?_⟩
  intro L' _ _ _ _ W' dominatesInProof_6 b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((CharZeroMvPolynomialCondition_12.trdegLeCardinal S.E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest P (S.r + 1) < m := by exact_mod_cast hlt
  have hP1 : P (Nat.findGreatest P (S.r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', dominatesInProof_6, by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hPle _ hP1) hP1

theorem pMemA {A : Set (S.G.Point S.E)} (hA : ∀ p : S.G.Point S.E, S.MvPolynomialIsHomogeneousCondition_8 A p → p ∈ A) {K : Type}
    [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.Point K} (hP : S.MvPolynomialIsHomogeneousCondition_8 A P)
    {p : S.G.Point S.E} (hp : p ∈ S.supportMatrix P) : p ∈ A :=
  hA p fun q e hq h0 => hp q e hq (hP q e hq h0)

theorem specialisesConst_2 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (p : S.G.Point S.E) : p.Specialises S.E (S.const L p) :=
  Point.specialisesInProof (AlgHom.id S.E S.E) Function.injective_id (Algebra.ofId S.E L) p.1.rep
    (Point.repInProof p) (S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof p))

theorem addMemSupportMatrix (H : AddSubgroup (S.G.Point S.E))
    (hH : ∀ p : S.G.Point S.E, S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) p → p ∈ H) {d : ℕ}
    (hd : PointAevalConditionCondition S (H : Set (S.G.Point S.E)) d) {K K' : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K']
    {Z : S.G.Point K} (hZImpl : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.SrcCompatAevalIffTgtData y) (hb : S.ω.AevalCondition b y) (cardinalInProof_2 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))) {η : S.G.Point K'}
    (hη : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) η) {z w c : S.G.Point S.E} (hz : z ∈ S.supportMatrix Z)
    (hw : w ∈ S.supportMatrix η) (hc : c ∈ S.supportMatrix η) : z + w - c ∈ S.supportMatrix Z := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hwH : w ∈ H := pMemA S hH hη hw
  have hmapImpl : ∀ t : S.G.Point S.E, S.const S.E t = t := fun t => S.G.toAlgHomEqT S.homogeneous t
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E K K'
  have hZ' : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (Z + S.const K w) := pointConst S H hZImpl hwH
  have hX := pointHomogeneous_3 S H i i' hi hZ' hη
  have hXZ : (S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
      S.G.map S.homogeneous (i'.restrictScalars S.k) η).Specialises S.E Z := by
    have h1 : (Z + S.const K w).Specialises S.E (Z + S.const K w) := fun _ _ _ h => h
    have h2 : η.Specialises S.E (S.const K w) := Point.Specialises.trans hw (specialisesConst_2 S w)
    have := S.G.restrictScalarsSpecialises S.homogeneous i i' hi h1 h2
    rwa [add_sub_cancel_right] at this
  set X := S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
    S.G.map S.homogeneous (i'.restrictScalars S.k) η with hAlgebraMapEqEval
  have hNeInProof : X.1.rep b ≠ 0 := hXZ.lamNeZero (Point.repInProof X) hy (by rw [hb.2.1]; exact one_ne_zero)
  have hRepEqPoint : X.SrcCompatAevalIffTgtData ((X.1.rep b)⁻¹ • X.1.rep) := (Point.repInProof X).smul (inv_ne_zero hNeInProof)
  have hValueNeZero_22 : ((X.1.rep b)⁻¹ • X.1.rep) b = 1 := by simp [inv_mul_cancel₀ hNeInProof]
  have hRepIdentity : S.ω.AevalCondition b ((X.1.rep b)⁻¹ • X.1.rep) :=
    ⟨hb.1, hValueNeZero_22, fun j => hRepEqPoint.aevalIffEval S.homogeneous j⟩
  have setoidInProof_19 : Z.Specialises S.E X :=
    hXZ.specialisesInProof_2 hRepEqPoint hy hValueNeZero_22 hb.2.1 ((hd K₂ X hX b _ hRepEqPoint hRepIdentity).trans cardinalInProof_2)
  have h3 : (Z + S.const K w).Specialises S.E (z + w) := by
    have := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.constSpecialises S hz w
    rwa [hmapImpl] at this
  have h4 := S.G.restrictScalarsSpecialises S.homogeneous i i' hi h3 hc
  exact setoidInProof_19.trans h4

end Corollaries.LogCotangent.AddSubgroupPointCondition

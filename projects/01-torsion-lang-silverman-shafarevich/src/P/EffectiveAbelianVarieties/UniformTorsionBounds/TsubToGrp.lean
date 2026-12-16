import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComplexToGrp
import P.EffectiveAbelianVarieties.UniformTorsionBounds.ComapSubmodule

set_option autoImplicit false
noncomputable section
namespace TorsionPoints
open AbelianSetting Module Matrix CategoryTheory MonObj
open SiegelModularVarieties.MumfordTateBounds (snocLast)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure TopGoodCutEqnData : Prop where
  weierstrassPIdentity : SubmoduleCondition_11
  num : PrimrecPrimrecRelCondition_2
  logLeFinrank : BinaryPolynomialTopCondition
  bas : NumberFieldMulVecCondition
  detIdentity_2 : ContainsSpecialLinearNcardCondition
  vEqZero : MatrixIsHomogeneousCondition
  mNePolynomial : MvPolynomialTotalDegreeCondition_3
  inlEqMvPolynomial : ValuationSubringIdealCondition_5
  torsionPoints_18 : ElimInrFrameCondition_6
  up : LieFinrankCondition
  torsionPoints_22 : ElimInrFrameCondition_4
  dimEqDim : ElimInrFrameCondition_8
  res : MvPolynomialExpCondition
  mapsToIdentity : AnalyticOnNhdMapsToCondition
  tendstoGtHyperfilter : AlgebraicMatrixCondition_2
  torsionPoints_24 : AlgebraicMatrixCondition
  torsionPoints_17 : ElimInrFrameCondition_2
  tsub : ElimInrFrameCondition_7
  torsionPoints_25 : ElimInrFrameCondition_5
  torsionPoints_21 : ElimInrFrameCondition_3

theorem injectiveSurjective_2 {K : Ground} {A : AbelianVariety K} {g} (Φ : frameInProof A g) (u) : InjectiveRangeCondition_2 (Φ.up u) := fun n =>
  ⟨u.injective.comp (Φ.mulEqIsOfFinOrder n).1, fun P => by
    obtain ⟨Q, rfl⟩ := u.surjective P
    rw [← map_pow, u.map_eq_one_iff, ← (Φ.mulEqIsOfFinOrder n).2]
    exact exists_congr fun _ => u.injective.eq_iff⟩

namespace TopGoodCutEqnData
variable (o : TopGoodCutEqnData) {g d R : ℕ} (s : Sc (32 * (g + 1) ^ 2) R)
include o s

omit o in
theorem le : 4 * g ≤ R := (s.2 g (by nlinarith)).2.2

theorem submoduleGtAct {K : Ground} [NumberField K] (A B : AbelianVariety K) (e : Algebraic →+* ℂ) (l : finrank ℚ K ≤ d)
    (a : A.dimension ≤ g) (b : B.dimension ≤ g) {Φ : frameInProof A A.dimension} {Φ' : frameInProof B B.dimension} (p : Real e Φ)
    (p' : Real e Φ') : ∃ (k : snocLast) (r : subgroupRingAut k →* DualCondition K) (c : _), MeasureSubgroupEquivCondition e r ∧ StarRingEndContainsSpecialLinear c ∧ HeightOneSpectrumAsIdealCondition Φ.L Φ'.L r c (finrankEqSubmodule 61 R d) := by
  have q := le s
  obtain ⟨k₁, f₁, d₁, m₁, h₁⟩ := o.dimEqDim K A A e _ Φ R p s.1 (by omega)
  obtain ⟨k₂, f₂, d₂, -, h₂⟩ := o.dimEqDim K B B e _ Φ' R p' s.1 (by omega)
  obtain ⟨k, l₁, l₂, f, derivationMvPolynomial, c, hc⟩ := o.detIdentity_2 k₁ k₂ f₁ f₂
  obtain ⟨r, hr⟩ := o.res K e k fun x => l₁ (m₁ x)
  obtain ⟨χ, hχ⟩ := o.mNePolynomial K
  refine ⟨k, r, c, hr, hc, (o.weierstrassPIdentity _ _ _ Φ.L Φ'.L g R k r c χ (by simp; omega) (by simp; omega) s f hc
    ⟨hχ A e _ Φ p, o.inlEqMvPolynomial K A A e _ _ Φ Φ p p, h₁ k l₁ r hr⟩ ⟨hχ B e _ Φ' p', o.inlEqMvPolynomial K B B e _ _ Φ' Φ' p' p', h₂ k l₂ r hr⟩
    (o.inlEqMvPolynomial K A B e _ _ Φ Φ' p p') (o.inlEqMvPolynomial K B A e _ _ Φ' Φ p' p)).mono
    (o.num.1 60 2 61 R _ _ s.1 (by omega) (by omega) (derivationMvPolynomial.trans (le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul
      (d₁.trans (Nat.mul_le_mul_left _ l)) (d₂.trans (Nat.mul_le_mul_left _ l))) 2)
      ((o.num.2.1 0 R d s.1).2.2 0 (Nat.zero_le _)).2.2)))⟩

theorem sqrtBound (h : finrankEqSubmodule 99 R d ≤ bound g d) : finrankEqSubmodule 61 R d ≤ bound g d ∧ finrankEqSubmodule 1 R (finrankEqSubmodule 61 R d) ≤ bound g d :=
  ⟨(o.num.1 61 0 99 R _ _ s.1 (by omega) (by omega) (o.num.2.1 0 R _ s.1).1).trans h,
    (o.num.1 1 61 99 R _ _ s.1 (by omega) (by omega) le_rfl).trans h⟩
end TopGoodCutEqnData

theorem integrableOnGtRel {α : Type} {S T : Set α} {a b : ℕ} (h : T.encard ≤ a) (l : a ≤ b) (s : S ⊆ T) :
    ∃ F : Finset α, F.card ≤ b ∧ ∀ x, x ∈ F ↔ x ∈ S := by
  have f := (Set.finite_of_encard_le_coe h).subset s
  refine ⟨f.toFinset, le_trans (ENat.natCast_le_natCast.1 ?_) l, fun _ => f.mem_toFinset⟩
  rw [← f.encard_eq_coe_toFinset_card]
  exact (Set.encard_le_encard s).trans h

theorem eqZeroOrPosZeroLe (o : TopGoodCutEqnData) : UniformEndRings := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sqrtBound s (h d d₀)
  have q := TopGoodCutEqnData.le s
  obtain ⟨S, c, m⟩ := integrableOnGtRel (S := {O | Order (finrankEqSubmodule 61 R d) O ∧ IsSaturatedImpl O.toAddSubgroup})
    (o.logLeFinrank (Fin g ⊕ Fin g) R (finrankEqSubmodule 61 R d) s.1 (by simp; omega)).1 z.2 fun _ b => ⟨b.1.1, b.2⟩
  refine ⟨S, c, fun O b => ((m O).1 b).1.mono z.1, ?_⟩
  rintro K _ A l rfl
  obtain ⟨e, -⟩ := (o.mapsToIdentity K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.vEqZero K A A e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨k, r, c, -, -, P⟩ := o.submoduleGtAct s A A e l le_rfl le_rfl p p
  obtain ⟨v, O, a₁, a₂, a₃⟩ := P.ord ⊥
  obtain ⟨v', O', b₁, b₂, b₃⟩ := P.ord ⊤
  exact ⟨⟨O, (m O).2 ⟨a₁, a₂⟩, o.tendstoGtHyperfilter _ _ _ _ _ _ v O (injectiveSurjective_2 Φ u) (o.torsionPoints_22 K A A e _ _ Φ Φ u u p p hu hu) a₃⟩,
    O', (m O').2 ⟨b₁, b₂⟩, o.tendstoGtHyperfilter _ _ _ A.toGrp _ _ v' O' Φ.mulEqIsOfFinOrder (o.torsionPoints_18 K A A e _ _ Φ Φ p p) b₃⟩

theorem eqZeroOrPosZeroLe_2 (o : TopGoodCutEqnData) : UniformPeriodData := fun g d => by
  rcases d.eq_zero_or_pos with rfl | d₀
  · exact ⟨∅, Nat.zero_le _, by simp, fun K _ A l => absurd l finrank_pos.not_ge⟩
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sqrtBound s (h d d₀)
  have q := TopGoodCutEqnData.le s
  obtain ⟨S, c, m⟩ := integrableOnGtRel (o.logLeFinrank (Fin g ⊕ Fin g) R (finrankEqSubmodule 61 R d) s.1 (by simp; omega)).2 z.2 subset_rfl
  refine ⟨S, c, fun x b => Datum.mono z.1 ((m x).1 b), ?_⟩
  rintro K _ A l rfl σ
  obtain ⟨⟨e, rfl⟩, a, b⟩ := o.mapsToIdentity K A A σ
  refine ⟨a, fun Λ hΛ => ?_⟩
  obtain ⟨Φ, p⟩ := o.vEqZero K A A e
  obtain ⟨k, r, c, -, -, P⟩ := o.submoduleGtAct s A A e l le_rfl le_rfl p p
  obtain ⟨v, j, E, a₁, a₂, a₃⟩ := P.torsionPoints
  obtain ⟨Q, hQ⟩ := b e _ Φ Λ p hΛ
  exact ⟨_, j, E, o.bas _ _ Λ Q _ j v hQ a₁, a₂, (m _).2 a₃⟩

theorem goodFactorialBound (o : TopGoodCutEqnData) : UniformGaloisIsogenyBounds := fun g d K _ A B l a b => by
  obtain ⟨R, s, h⟩ := o.num.2.2 g
  have z := o.sqrtBound s (h d (finrank_pos.trans_le l))
  have q := TopGoodCutEqnData.le s
  obtain ⟨e, -⟩ := (o.mapsToIdentity K A A (Classical.arbitrary _)).1
  obtain ⟨Φ, p⟩ := o.vEqZero K A A e
  obtain ⟨Φ', p'⟩ := o.vEqZero K B B e
  obtain ⟨u, hu⟩ := o.up K A A
  obtain ⟨u', hu'⟩ := o.up K B B
  obtain ⟨k, r, c, hr, hc, P⟩ := o.submoduleGtAct s A B e l a b p p'
  have w : finrankEqSubmodule 61 R d ^ card (ExplicitAbelianVarieties.ComplexCarrier A.dimension) ≤ bound g d :=
    ((o.num.2.1 0 R _ s.1).2.2 _ (by simp; omega)).2.1.trans z.2
  have P' := P.mono z.1
  have D := o.torsionPoints_18 K A B e _ _ Φ Φ' p p'
  have D₀ := o.torsionPoints_18 K A A e _ _ Φ Φ p p
  have T := o.torsionPoints_25 K A A e _ Φ k r c _ _ hr hc w P.tor
  exact ⟨⟨o.torsionPoints_24 _ _ _ _ A.toGrp B.toGrp _ _ _ _ _ Φ.mulEqIsOfFinOrder Φ'.mulEqIsOfFinOrder D w (P.iso ⊤),
    o.torsionPoints_24 _ _ _ _ _ _ _ _ _ _ _ (injectiveSurjective_2 Φ u) (injectiveSurjective_2 Φ' u') (o.torsionPoints_22 K A B e _ _ Φ Φ' u u' p p' hu hu') w (P.iso ⊥)⟩,
    (o.torsionPoints_17 K A B _ _ Φ Φ' _).1 D P'.canonicalHeights_22, o.tsub K A A _ Φ _ D₀ P'.sub P'.adjoinMembership_2, (o.torsionPoints_17 K A B _ _ Φ Φ' _).2 D₀ P'.evalDistinct,
    T, o.torsionPoints_21 K A A Φ _ T⟩

end TorsionPoints

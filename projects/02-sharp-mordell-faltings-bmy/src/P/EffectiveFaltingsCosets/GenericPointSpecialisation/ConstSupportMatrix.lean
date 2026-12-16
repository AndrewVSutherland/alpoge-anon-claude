module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial LogForms Pointwise

namespace PointGeneratesCondition_3
variable (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

theorem mvPolynomialEqZero_5 {E : Type} [Field E] [Infinite E] {n : ℕ}
    (h : MvPolynomial (Fin n) E) (z : Fin n → E) (hz : ∀ t : E, t ≠ 0 → aeval (t • z) h = 0) (d : ℕ) :
    aeval z (homogeneousComponent d h) = 0 := by
  classical
  let c : ℕ → E := fun i => aeval z (homogeneousComponent i h)
  let f : Polynomial E := ∑ i ∈ Finset.range (h.totalDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := {t : E | t ≠ 0}) ?_ ?_
    · intro t ht
      simp only [Set.mem_setOf_eq, Polynomial.IsRoot, f, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hz t ht]
      conv_rhs => rw [← sum_homogeneousComponent h]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous i h), mul_comm]
    · exact Set.infinite_of_finite_compl ((Set.finite_singleton (0 : E)).subset fun t ht => by simpa using ht)
  by_cases hd : d ≤ h.totalDegree
  · have := congrArg (fun g => Polynomial.coeff g d) hf
    simpa [f, c, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Nat.lt_succ_of_le hd] using this
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem aevalIff_19 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.Point M}
    {x y : Fin (S.r + 1) → M} (hx : P.SrcCompatAevalIffTgtData x) (hy : P.SrcCompatAevalIffTgtData y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.existsAlgebraMapRange hy
  rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem constEqC_2 (c : S.G.Point S.E) : S.const S.E c = c := by
  have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (Point.repInProof c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact Point.SrcCompatAevalIffTgtData.ext this (Point.repInProof c)

theorem constInProof_12 {A : Set (S.G.Point S.E)} {δ : S.G.Point K} (h : S.MvPolynomialIsHomogeneousCondition_8 A δ) (b : S.G.Point S.E) :
    S.MvPolynomialIsHomogeneousCondition_8 ((· + b) '' A) (δ + S.const K b) := by
  intro q e hq hvan
  have hAevalIdentity_25 : ∀ p ∈ A, aeval (p + b).1.rep q = 0 := fun p hp => hvan _ ⟨p, hp, rfl⟩
  set y := (-b).1.rep
  have hIsIntegralIdentity : (S.const K (-b)).SrcCompatAevalIffTgtData fun l => algebraMap S.E K (y l) := by
    have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (Point.repInProof (-b))
    simpa [UltrafilterTendstoTendstoCharZero.const] using this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete K δ _ _ _ (Point.repInProof δ) hIsIntegralIdentity
  let g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l =>
    aeval (Sum.elim X fun m => C (y m)) (S.G.law j l)
  have hg : ∀ {M : Type} [CommRing M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (z : Fin (S.r + 1) → M) (l), aeval z (g l) = aeval (Sum.elim z fun m => algebraMap S.E M (y m)) (S.G.law j l) := by
    intro M _ _ _ _ z l
    have := CharZeroMvPolynomialCondition.aevalIdentity_21
      ((aeval z : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] M).restrictScalars S.k)
      (Sum.elim X fun m => C (y m)) (S.G.law j l)
    refine this.symm.trans (congrArg (fun w => aeval w (S.G.law j l)) (funext fun s => ?_))
    cases s <;> simp
  have hAevalIdentity_121 : ∀ p ∈ A, ∀ t : S.E, t ≠ 0 → aeval (t • p.1.rep) (bind₁ g q) = 0 := by
    intro p hp t ht
    rw [aeval_bind₁]
    simp only [hg, Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hw : ∃ l, aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) ≠ 0
    · obtain ⟨l, hl⟩ := hw
      have hs := S.G.sound S.E p (-b) _ _ ((Point.repInProof p).smul ht) (Point.repInProof (-b)) j l hl
      have hs' : (p + b).SrcCompatAevalIffTgtData fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l) := by
        rw [← sub_neg_eq_add]
        exact hs
      exact (aevalIff_19 S (Point.repInProof _) hs' hq).1 (hAevalIdentity_25 p hp)
    · push_neg at hw
      rw [show (fun l => aeval (Sum.elim (t • p.1.rep) y) (S.G.law j l)) = 0 from funext hw]
      have h0 := CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq (0 : S.E) (p + b).1.rep
      rwa [zero_smul, hAevalIdentity_25 p hp, mul_zero] at h0
  have hδ : aeval δ.1.rep (bind₁ g q) = 0 := by
    rw [← sum_homogeneousComponent (bind₁ g q), map_sum]
    exact Finset.sum_eq_zero fun d _ => h _ d (homogeneousComponent_isHomogeneous d _) fun p hp =>
      mvPolynomialEqZero_5 _ _ (hAevalIdentity_121 p hp) d
  rw [aeval_bind₁] at hδ
  simp only [hg] at hδ
  have hs := S.G.sound K δ _ _ _ (Point.repInProof δ) hIsIntegralIdentity j l₀ hjl
  have hs' : (δ + S.const K b).SrcCompatAevalIffTgtData fun l =>
      aeval (Sum.elim δ.1.rep fun m => algebraMap S.E K (y m)) (S.G.law j l) := by
    rw [← sub_neg_eq_add, ← map_neg]
    exact hs
  exact (aevalIff_19 S hs' (Point.repInProof _) hq).1 hδ

theorem uMembership_17 {P : S.G.Point K} {u : S.G.Point S.E}
    (h : P.Specialises S.E (P + S.const K u)) : u ∈ S.addSubgroupPoint P := by
  rw [UltrafilterTendstoTendstoCharZero.supportMatrixIff]
  intro x hx
  have h2 := UltrafilterTendstoTendstoCharZero.OfSubEqualizerTheory.constSpecialises S hx u
  rw [constEqC_2] at h2
  exact fun q e hq h0 => h2 q e hq (h q e hq h0)

end PointGeneratesCondition_3

theorem constSupportMatrix : PointGeneratesCondition_3 := by
  intro S K _ _ _ _ P _
  refine ⟨fun p hp => ?_, fun A U hA hU => ⟨fun p hp => hA.1 hp.1, ?_⟩⟩
  · rw [UltrafilterTendstoTendstoCharZero.supportMatrixIff]
    intro x hx
    have h1 := PointGeneratesCondition_3.constInProof_12 S hp x
    rw [PointGeneratesCondition_3.constEqC_2] at h1
    have h2 : S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix P) (p + x) := fun q e hq hvan => h1 q e hq (by
      rintro s ⟨b, hb, rfl⟩
      exact hvan _ (by show b + x ∈ S.supportMatrix P; rw [add_comm]; exact (S.supportMatrixIff P b).1 hb x hx))
    rw [UltrafilterTendstoTendstoCharZero.supportMatrixIffSpecialises] at h2
    rw [add_comm]
    exact h2
  · classical
    have key : ∀ u ∈ U, ∃ (g : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), g.IsHomogeneous e ∧
        (∀ p ∈ S.supportMatrix P, p + u ∈ S.supportMatrix P → aeval p.1.rep g = 0) ∧ aeval P.1.rep g ≠ 0 := by
      intro u hu
      by_contra hNeInProof
      push_neg at hNeInProof
      apply hU u hu
      apply PointGeneratesCondition_3.uMembership_17 S
      have hZImpl : S.MvPolynomialIsHomogeneousCondition_8 {p | p ∈ S.supportMatrix P ∧ p + u ∈ S.supportMatrix P} P := fun q e hq hvan =>
        hNeInProof q e hq fun p hp hpu => hvan p ⟨hp, hpu⟩
      have h1 := PointGeneratesCondition_3.constInProof_12 S hZImpl u
      rw [← UltrafilterTendstoTendstoCharZero.supportMatrixIffSpecialises]
      exact fun q e hq hvan => h1 q e hq (by rintro s ⟨p, hp, rfl⟩; exact hvan _ hp.2)
    choose! g e hg hValueEqZero_21 hgPImpl using key
    intro f d hf hvan
    have hprodImpl := hA.2 (f * ∏ u ∈ U, g u) (d + ∑ u ∈ U, e u)
      (hf.mul (IsHomogeneous.prod _ _ _ fun u hu => hg u hu)) (by
        intro p hp
        rw [map_mul, map_prod]
        by_cases hCoeffMemComap : ∀ u ∈ U, p + u ∉ S.supportMatrix P
        · rw [hvan p ⟨hp, hCoeffMemComap⟩, zero_mul]
        · push_neg at hCoeffMemComap
          obtain ⟨u, hu, hpu⟩ := hCoeffMemComap
          rw [Finset.prod_eq_zero hu (hValueEqZero_21 u hu p (hA.1 hp) hpu), mul_zero])
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hprodImpl
    rcases hprodImpl with h | ⟨u, hu, h⟩
    · exact h
    · exact absurd h (hgPImpl u hu)

end Corollaries.LogCotangent

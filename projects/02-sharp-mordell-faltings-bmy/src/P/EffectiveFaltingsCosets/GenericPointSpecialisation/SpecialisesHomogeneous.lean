module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.ConstSupportMatrix
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.BindElim
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PointGeneratesCondition
open MvPolynomial TensorProduct LogForms

private def mvPolynomialInProof_918 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F) (G : MvPolynomial σ A) :
    MvPolynomial σ F :=
  ∑ α ∈ G.support, monomial α (f (G.coeff α))

private theorem aevalEqSupport_14 {σ F A T : Type} [Field F] [Field A] [Algebra F A] [CommRing T] [Algebra F T]
    (f : A →ₗ[F] F) (G : MvPolynomial σ A) (y : σ → T) :
    aeval y (mvPolynomialInProof_918 f G) = ∑ α ∈ G.support, algebraMap F T (f (G.coeff α)) * α.prod fun l k => y l ^ k := by
  simp [mvPolynomialInProof_918, map_sum, aeval_monomial]

private theorem aevalIdentity_842 {σ F A : Type} [Field F] [Field A] [Algebra F A] (f : A →ₗ[F] F)
    (G : MvPolynomial σ A) (c : σ → F) :
    aeval c (mvPolynomialInProof_918 f G) = f (aeval (fun l => algebraMap F A (c l)) G) := by
  rw [aevalEqSupport_14]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hprodImpl : (α.prod fun l k => algebraMap F A (c l) ^ k) = algebraMap F A (α.prod fun l k => c l ^ k) := by
    simp [Finsupp.prod, map_prod, map_pow]
  rw [hprodImpl, mul_comm (G.coeff α), ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]

private theorem aevalEqZero_86 {σ F A B C : Type} [Field F] [Field A] [Field B] [Field C] [Algebra F A]
    [Algebra F B] [Algebra F C] (i : A →ₐ[F] C) (j : B →ₐ[F] C) (G : MvPolynomial σ A) (y : σ → B)
    (h : ∀ β, aeval y (mvPolynomialInProof_918 ((Module.Basis.ofVectorSpace F A).coord β) G) = 0) :
    aeval (fun l => j (y l)) (map (i : A →+* C) G) = 0 := by
  classical
  set b := Module.Basis.ofVectorSpace F A
  set T : A ⊗[F] B := ∑ α ∈ G.support, G.coeff α ⊗ₜ (α.prod fun l k => y l ^ k) with hT
  have h0 : TensorProduct.equivFinsuppOfBasisLeft b T = 0 := by
    ext β
    have := h β
    rw [aevalEqSupport_14] at this
    simpa [hT, map_sum, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Algebra.smul_def] using this
  have hT0Impl : T = 0 := (TensorProduct.equivFinsuppOfBasisLeft b).injective (by rw [h0, map_zero])
  have hprodImpl := congrArg (Algebra.TensorProduct.productMap i j) hT0Impl
  rw [map_zero] at hprodImpl
  rw [← hprodImpl]
  conv_lhs => rw [G.as_sum]
  simp [hT, map_sum, aeval_monomial, Algebra.TensorProduct.productMap_apply_tmul, Finsupp.prod, map_prod, map_pow]
  exact eval₂_eq _ _ _

variable (S : UltrafilterTendstoTendstoCharZero) {K L M : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]

private def pull (q : MvPolynomial (Fin (S.r + 1)) S.E) (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    MvPolynomial (Fin (S.r + 1)) K :=
  aeval (fun l => aeval (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)) q

private theorem pullEqAeval {A : Type} [CommRing A] [Algebra S.k A] [Algebra S.E A] [IsScalarTower S.k S.E A]
    (Ψ : MvPolynomial (Fin (S.r + 1)) K →ₐ[S.E] A) (q : MvPolynomial (Fin (S.r + 1)) S.E)
    (ξ : Fin (S.r + 1) → K) (j₀ : Fin S.G.n) :
    Ψ (pull S q ξ j₀) =
      aeval (fun l => aeval (Sum.elim (fun m => Ψ (C (ξ m))) fun m => Ψ (X m)) (S.G.law j₀ l)) q := by
  rw [pull, ← CharZeroMvPolynomialCondition.aevalIdentity_21]
  refine congrArg (fun w => aeval w q) (funext fun l => ?_)
  have := CharZeroMvPolynomialCondition.aevalIdentity_21 (Ψ.restrictScalars S.k) (Sum.elim (fun m => C (ξ m)) X) (S.G.law j₀ l)
  rw [AlgHom.restrictScalars_apply] at this
  rw [← this]
  refine congrArg (fun w => aeval w (S.G.law j₀ l)) (funext fun s => ?_)
  cases s <;> rfl

private theorem specialisesConst {P : S.G.Point K} {b : S.G.Point S.E} (hb : b ∈ S.addSubgroupPoint P) :
    P.Specialises S.E (P + S.const K b) := by
  have h0 : S.MvPolynomialIsHomogeneousCondition_8 (S.supportMatrix P) P := (S.supportMatrixIffSpecialises P P).2 fun q e hq h => h
  have h1 := PointGeneratesCondition_3.constInProof_12 S h0 b
  refine (S.supportMatrixIffSpecialises P _).1 fun q e hq hvan => h1 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hvan _ ((S.supportMatrixIff P b).1 hb p hp)

theorem specialisesHomogeneous (P : S.G.Point K) (δ : S.G.Point L)
    (hδ : S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P) δ) (i : K →ₐ[S.E] M) (j : L →ₐ[S.E] M) :
    P.Specialises S.E (S.G.map S.homogeneous (i.restrictScalars S.k) P +
      S.G.map S.homogeneous (j.restrictScalars S.k) δ) := by
  classical
  have hLe_2 : S.MvPolynomialIsHomogeneousCondition_8 (S.addSubgroupPoint P) (-δ) := by
    intro q e hq hvan
    have h := CorollariesLogCotangentCondition_18.pointHomogeneous_2 S hδ (-1) q e hq (by
      rintro _ ⟨p, hp, rfl⟩
      exact hvan _ (zsmul_mem hp _))
    simpa using h
  set ξ := P.1.rep
  set y := (-δ).1.rep
  have hHomogeneousIdentity : (S.G.map S.homogeneous (i.restrictScalars S.k) P).SrcCompatAevalIffTgtData fun l => i (ξ l) :=
    S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof P)
  have hMemRangeIdentity : (S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).SrcCompatAevalIffTgtData fun l => j (y l) :=
    S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof (-δ))
  obtain ⟨j₀, l₀, hjl⟩ := S.G.complete M _ _ _ _ hHomogeneousIdentity hMemRangeIdentity
  have hcoord : (S.G.map S.homogeneous (i.restrictScalars S.k) P -
      S.G.map S.homogeneous (j.restrictScalars S.k) (-δ)).SrcCompatAevalIffTgtData fun l =>
        aeval (Sum.elim (fun l => i (ξ l)) fun l => j (y l)) (S.G.law j₀ l) :=
    S.G.sound M _ _ _ _ hHomogeneousIdentity hMemRangeIdentity j₀ l₀ hjl
  rw [map_neg, sub_neg_eq_add] at hcoord
  intro q e hq hqPImpl
  refine (PointGeneratesCondition_3.aevalIff_19 S (Point.repInProof _) hcoord hq).2 ?_
  set G := pull S q ξ j₀
  have hHomogeneous_9 : ∀ p ∈ S.addSubgroupPoint P, ∀ t : S.E, t ≠ 0 →
      aeval (fun l => algebraMap S.E K ((t • p.1.rep) l)) G = 0 := by
    intro p hp t ht
    have hw : (S.const K p).SrcCompatAevalIffTgtData fun l => algebraMap S.E K ((t • p.1.rep) l) := by
      have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) ((Point.repInProof p).smul ht)
      simp only [IsScalarTower.toAlgHom_apply] at this
      exact this
    have hvalImpl := pullEqAeval S ((aeval fun l => algebraMap S.E K ((t • p.1.rep) l) :
      MvPolynomial (Fin (S.r + 1)) K →ₐ[K] K).restrictScalars S.E) q ξ j₀
    simp only [AlgHom.restrictScalars_apply, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at hvalImpl
    rw [hvalImpl]
    by_cases hz : ∃ l, aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l) ≠ 0
    · obtain ⟨l, hl⟩ := hz
      have hs := S.G.sound K P (S.const K p) _ _ (Point.repInProof P) hw j₀ l hl
      have hspImpl : P.Specialises S.E (P - S.const K p) := by
        have := specialisesConst S (neg_mem hp)
        rwa [map_neg, ← sub_eq_add_neg] at this
      exact (PointGeneratesCondition_3.aevalIff_19 S (Point.repInProof _) hs hq).1 (hspImpl q e hq hqPImpl)
    · push_neg at hz
      rw [show (fun l => aeval (Sum.elim ξ fun l => algebraMap S.E K ((t • p.1.rep) l)) (S.G.law j₀ l)) = 0 from
        funext hz]
      have h0 := CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq (0 : K) ξ
      rwa [zero_smul, hqPImpl, mul_zero] at h0
  have hcomp : ∀ β, aeval y (mvPolynomialInProof_918 ((Module.Basis.ofVectorSpace S.E K).coord β) G) = 0 := by
    intro β
    rw [← sum_homogeneousComponent (mvPolynomialInProof_918 _ G), map_sum]
    refine Finset.sum_eq_zero fun d _ => hLe_2 _ d (homogeneousComponent_isHomogeneous d _) fun p hp => ?_
    refine PointGeneratesCondition_3.mvPolynomialEqZero_5 _ _ (fun t ht => ?_) d
    rw [aevalIdentity_842, hHomogeneous_9 p hp t ht, map_zero]
  have hfin := aevalEqZero_86 i j G y hcomp
  have hvalImpl := pullEqAeval S (((aeval fun l => j (y l)) : MvPolynomial (Fin (S.r + 1)) M →ₐ[M] M).restrictScalars S.E
    |>.comp (mapAlgHom i)) q ξ j₀
  simp only [AlgHom.comp_apply, mapAlgHom_apply, AlgHom.restrictScalars_apply, map_C, map_X, aeval_C, aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.coe_coe] at hvalImpl
  rw [← hvalImpl]
  exact hfin

end Corollaries.LogCotangent.PointGeneratesCondition

module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_14
open MvPolynomial LogForms

private theorem aevalEqAlgebraMap_2 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem evalIdentity_138 (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.Point K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (homogeneousInProof_2 : P.SrcCompatAevalIffTgtData ξ) (applyNonneg_2 : ξ o = 1) {s : S.G.Point S.E}
    (τ : K →ₐ[S.E] K) (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s)
    {a b : MvPolynomial (Fin (S.r + 1)) S.E} (hab : τ (aeval ξ a / aeval ξ b) = aeval ξ a / aeval ξ b)
    {p : S.G.Point S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.SrcCompatAevalIffTgtData x)
    (hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → eval x q = 0) (hy : (p + s).SrcCompatAevalIffTgtData y)
    (hyo : y o = 1) (hbx : eval x b ≠ 0) (hby : eval y b ≠ 0) :
    eval x a / eval x b = eval y a / eval y b := by
  classical
  have hKaehlerDifferentialIdentity_4 : aeval ξ b ≠ 0 := fun h => hbx (hrel b h)
  have hxo : x o = 1 := by
    have h := hrel (X o - 1) (by simp [applyNonneg_2])
    simpa [sub_eq_zero] using h
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) ξ x fun q hq => hrel q hq
  obtain ⟨J, hJImpl, hc⟩ := S.realEqCell A.val Subtype.val_injective φ
  let subsetAdjoinMemRangeSelf_2 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have logInProof_170 : (fun l => φ (subsetAdjoinMemRangeSelf_2 l)) = x := funext hφ
  have hPp : (P, p) ∈ J := (hJImpl P p).2 ⟨subsetAdjoinMemRangeSelf_2, homogeneousInProof_2, by rw [logInProof_170]; exact hp⟩
  have hconst : S.const S.E s = s :=
    (S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof s)).ext (by simpa using Point.repInProof s)
  have hs : (P + S.const K s, p + s) ∈ J := by
    have h := J.add_mem hPp (hc s)
    rwa [Prod.mk_add_mk, hconst] at h
  obtain ⟨z, hz1Impl, hz2⟩ := (hJImpl _ _).1 hs
  have hConstEqBy : (P + S.const K s).SrcCompatAevalIffTgtData fun l => τ (ξ l) := by
    rw [← hτ]; exact S.G.pointGtHIdentityGt S.homogeneous (τ.restrictScalars S.k) homogeneousInProof_2
  obtain ⟨u, hu, hzu⟩ := hConstEqBy.existsAlgebraMapRange hz1Impl
  obtain ⟨v, hvImpl, hzvImpl⟩ := hy.existsAlgebraMapRange hz2
  have valuationInProof_89 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval (fun l => τ (ξ l)) q = τ (aeval ξ q) :=
    fun q => (comp_aeval_apply ξ τ q).symm
  have hInjectiveEqRingHom : aeval (fun l => τ (ξ l)) b ≠ 0 := by
    rw [valuationInProof_89]; exact (map_ne_zero τ).2 hKaehlerDifferentialIdentity_4
  have hK : aeval ξ a * aeval (fun l => τ (ξ l)) b = aeval (fun l => τ (ξ l)) a * aeval ξ b := by
    rw [map_div₀, ← valuationInProof_89, ← valuationInProof_89, div_eq_div_iff hInjectiveEqRingHom hKaehlerDifferentialIdentity_4] at hab
    rw [hab]
  obtain ⟨a', hHaAevalIdentity, ha'⟩ := aevalIdentity_35 a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', hHbHstep, hb'⟩ := aevalIdentity_35 b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  have hMapOneIdentity : τ (ξ o) = 1 := by rw [applyNonneg_2, map_one]
  have hA : aeval subsetAdjoinMemRangeSelf_2 a' * aeval z b' - aeval z a' * aeval subsetAdjoinMemRangeSelf_2 b' = 0 := by
    apply Subtype.val_injective
    have e1 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
        ((aeval w q : A) : K) = aeval (fun l => A.val (w l)) q := fun w q => comp_aeval_apply w A.val q
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero, e1]
    have hAMembership_2 : (fun l => A.val (subsetAdjoinMemRangeSelf_2 l)) = ξ := rfl
    rw [hAMembership_2, hzu, aevalEqAlgebraMap_2 hHbHstep, aevalEqAlgebraMap_2 hHaAevalIdentity,
      ha' K ξ applyNonneg_2, hb' K ξ applyNonneg_2, ha' K _ hMapOneIdentity, hb' K _ hMapOneIdentity]
    linear_combination u ^ max a.totalDegree b.totalDegree * hK
  have hE := congrArg φ hA
  have e2 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      φ (aeval w q) = aeval (fun l => φ (w l)) q := fun w q => comp_aeval_apply w φ q
  rw [map_sub, map_mul, map_mul, map_zero, e2, e2, e2, e2, logInProof_170, hzvImpl, aevalEqAlgebraMap_2 hHbHstep,
    aevalEqAlgebraMap_2 hHaAevalIdentity, ha' S.E x hxo, hb' S.E x hxo, ha' S.E y hyo, hb' S.E y hyo] at hE
  have hNMembership : v ^ max a.totalDegree b.totalDegree ≠ 0 := pow_ne_zero _ hvImpl
  rw [div_eq_div_iff hbx hby]
  apply mul_left_cancel₀ hNMembership
  change v ^ _ * (aeval x a * aeval y b) = v ^ _ * (aeval y a * aeval x b)
  linear_combination hE

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_14

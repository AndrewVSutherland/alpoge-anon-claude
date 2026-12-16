import P.EffectiveAbelianVarieties.AnalyticCones.NumberFieldPrimeCondition
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ArithmeticAction

namespace AlgebraicNumberSetting.MulLeProductMapTheory

open CategoryTheory AlgebraicGeometry MonObj Filter PadicAlgClNormedFieldTheory Algebra.TensorProduct
open scoped TensorProduct
variable {M : snocLast} [NumberField M] {A : OverSpecGrpGaloisData M} (C : EtaleCoordinates A.X.hom) {C₀ : EtaleCoordinates A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = aevalIdentity_2 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] AlgebraicNumbers} (h1 : InlCondition C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M AlgebraicNumbers (ε a))
include hε h2

theorem equivFinIdentity : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, AtTopPrimeCondition_2 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', InlCondition C P w → InlCondition C P' w' → PrimeAlgebraicNumbersPadicAlgClMul C.x e r w w' → ∃ u, InlCondition C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := aevalIdentity_200 C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((productMapBound C.x C.gen f).depGt (AtTopPrimeCondition_2.all fun l => productMapBound C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl k3 => ?_⟩
  have h5 := (h.1 r tendstoGtAtTop _ _ _ _ (k3.reflImpl tendstoGtAtTop) k3.symm).2.1
  obtain ⟨u, h6Impl, h7⟩ := h4 P P' w w' k1Impl k2Impl fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, h6Impl, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r tendstoGtAtTop _ _ _ _ (k3.reflImpl tendstoGtAtTop) k3.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem inlCondition_27 : AtTopPrimeCondition_2 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', InlCondition C P w → InlCondition C P' w' →
    PrimeAlgebraicNumbersPadicAlgClMul C.x e r w w' → ∃ u, InlCondition C₀ (P / P') u ∧ PrimeAlgebraicNumbersPadicAlgClMul C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := equivFinIdentity C hε h2
  refine (h3.depGt ((AtTopPrimeCondition_2.all fun l => productMapBound C.x C.gen (H l)).depGt
    (AtTopPrimeCondition_2.all fun l => algebraMapGt_16 (ε (C₀.x l))))).mono fun p _ e h r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl k3 => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl k3
  obtain ⟨u', h6Impl, h7⟩ := h.1 r tendstoGtAtTop r1 P P w w k1Impl k1Impl (k3.reflImpl tendstoGtAtTop)
  obtain rfl := h1.isomorphicImpl (div_self' P ▸ h6Impl)
  have h8Impl : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have k4 := (h.2.1 l r tendstoGtAtTop _ _ _ _ (k3.reflImpl tendstoGtAtTop) k3.symm).2.1
    have k5 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [normIdentity_7 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, k5,
      _root_.mul_one] at k4
  have h9Impl : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using add_memInProof ((h8Impl l).trans r1.le) (h9Impl l), h9Impl, h8Impl⟩

omit C in
theorem normLeMul_10 : AtTopPrimeCondition_2 fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, InlCondition C₀ P w →
    InlCondition C₀ P' w' → InlCondition C₀ (P / P') u → PrimeAlgebraicNumbersPadicAlgClMul C₀.x e r w o → PrimeAlgebraicNumbersPadicAlgClMul C₀.x e r w' o →
    PrimeAlgebraicNumbersPadicAlgClMul C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := equivFinIdentity C₀ hε h2
  refine (h3.depGt (AtTopPrimeCondition_2.all fun l => productMapBound C₀.x C₀.gen (H l))).mono
    fun p _ e h r tendstoGtAtTop r1 P P' w w' u k1Impl k2Impl k3 k4 k5 k6 l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r tendstoGtAtTop r1 P P' w w' k1Impl k2Impl (k4.trans k5.symm)
  obtain ⟨_, b1Impl, b2Impl⟩ := h.1 r tendstoGtAtTop r1 P 1 w o k1Impl h1 k4
  obtain ⟨_, c1, c2⟩ := h.1 r tendstoGtAtTop r1 P' 1 w' o k2Impl h1 k5
  obtain ⟨_, d1, d2⟩ := h.1 r tendstoGtAtTop r1 P' P' w' w' k2Impl k2Impl (k5.reflImpl tendstoGtAtTop)
  obtain rfl := k3.isomorphicImpl a1
  obtain rfl := k1Impl.isomorphicImpl (div_one P ▸ b1Impl)
  obtain rfl := k2Impl.isomorphicImpl (div_one P' ▸ c1)
  obtain rfl := h1.isomorphicImpl (div_self' P' ▸ d1)
  have s1 := (h.2 l r tendstoGtAtTop _ _ _ _ k4 k5).2.2
  have s2 := (h.2 l r tendstoGtAtTop _ _ _ _ k5 k5).2.2
  convert coordLeWithZero (add_memInProof (coordLeWithZero (coordLeWithZero s1 s2) (mul_le' (k6.sub l) (a2 l).1))
    (mul_le' (k4.sub l) (b2Impl l).1)) (mul_le' (k5.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (b2Impl l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem qEqOne_2 : AtTopPrimeCondition_2 fun p _ e => ∀ Q u, InlCondition C₀ Q u → ∀ r < 1, PrimeAlgebraicNumbersPadicAlgClMul C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((inlCondition_27 C₀ hε h1 h2).depGt (normLeMul_10 hε h1 h2)).mono
    fun p hp e h Q u k1Impl r₀ r1 k2Impl N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have tendstoGtAtTop : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (k2Impl.sub l).trans_lt r1
  have k3 : PrimeAlgebraicNumbersPadicAlgClMul C₀.x e r u o := ⟨k2Impl.left, k2Impl.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, InlCondition C₀ (Q⁻¹ ^ n) v ∧ PrimeAlgebraicNumbersPadicAlgClMul C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, k3.symm.reflImpl tendstoGtAtTop, fun l => by simpa using mul_nonneg tendstoGtAtTop tendstoGtAtTop⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', b1Impl, b2Impl⟩ := h.1 r tendstoGtAtTop r2 _ _ _ _ a1 k1Impl (a2.trans k3.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], b2Impl, fun l => ?_⟩
      convert add_memInProof (h.2 r tendstoGtAtTop r2 _ _ _ _ _ a1 k1Impl b1Impl a2 k3 b2Impl l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.isomorphicImpl a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (padicAlgClIff.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg tendstoGtAtTop tendstoGtAtTop)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact k1Impl.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ k3.sub l)))

omit C hε h1 h2 in
theorem existsSubmonoidIsLocalization : NumberFieldPrimeCondition_15 := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := mvPolynomialNeEqn A.X.hom
  obtain ⟨j₀, ε, hε⟩ := aevalIdentityIdentity_93 C hC
  obtain ⟨o, h1, h2⟩ := repEqOne hε
  obtain ⟨m, hm⟩ := ((algebraMapGt_24 C hC).depGt ((AtTopPrimeCondition_2.all fun j => inlCondition_27 (C j) hε h1 h2).depGt
    (qEqOne_2 hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨k1Impl, k2Impl, k3⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := k1Impl P
  obtain ⟨w', b1Impl, b2Impl⟩ := a1.arithmeticActionImpl ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [b2Impl] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := k2Impl j _ (norm_nonneg _) c2 _ _ _ _ b1Impl a1
    ⟨fun l => by simpa using add_memInProof (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (MkLeftMkHomTheory.transcendentalIff ⟨ψ, hψ⟩).2 (div_eq_one.1 (k3 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end AlgebraicNumberSetting.MulLeProductMapTheory

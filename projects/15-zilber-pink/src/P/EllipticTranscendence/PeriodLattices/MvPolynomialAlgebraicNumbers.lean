import Mathlib
import P.EllipticTranscendence.PeriodLattices.EvalEvalCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthHDefTheory

open Polynomial

noncomputable section

variable {r : ℕ}

theorem mvPolynomialDistinct_9 (t : Fin r → ℂ) (S : Finset (intermediateFieldInProof_8 t)) :
    ∃ hq : MvPolynomial (Fin r) ℚ, MvPolynomial.aeval t hq ≠ 0 ∧
      ∀ c ∈ S, ∃ p : MvPolynomial (Fin r) ℚ,
        (c : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
  have key : ∀ c : intermediateFieldInProof_8 t, ∃ natDegreeEqEval : MvPolynomial (Fin r) ℚ × MvPolynomial (Fin r) ℚ,
      MvPolynomial.aeval t natDegreeEqEval.2 ≠ 0 ∧
        (c : ℂ) * MvPolynomial.aeval t natDegreeEqEval.2 = MvPolynomial.aeval t natDegreeEqEval.1 := by
    intro c
    have hc := c.2
    change (c : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range t) at hc
    rw [IntermediateField.mem_adjoin_iff_div] at hc
    obtain ⟨u, hu, v, hvImpl, huv⟩ := hc
    rw [Algebra.adjoin_range_eq_range_aeval] at hu hvImpl
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hu
    obtain ⟨q, rfl⟩ := (AlgHom.mem_range _).1 hvImpl
    by_cases hq0Impl : MvPolynomial.aeval t q = 0
    · exact ⟨(0, 1), by simp, by simp [huv, hq0Impl]⟩
    · exact ⟨(p, q), hq0Impl, by rw [huv]; exact div_mul_cancel₀ _ hq0Impl⟩
  choose natDegreeEqEval hpq using key
  refine ⟨∏ c ∈ S, (natDegreeEqEval c).2, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun c _ => (hpq c).1
  · intro c hc
    obtain ⟨e, he⟩ : (natDegreeEqEval c).2 ∣ ∏ c ∈ S, (natDegreeEqEval c).2 := Finset.dvd_prod_of_mem _ hc
    refine ⟨(natDegreeEqEval c).1 * e, ?_⟩
    rw [he, map_mul, map_mul, ← mul_assoc, (hpq c).2]

theorem mvPolynomialIdentity_10 (t : Fin r → ℂ) (hq : MvPolynomial (Fin r) ℚ)
    (h0 : MvPolynomial.aeval t hq ≠ 0) : ∃ a : Fin r → ℚ, MvPolynomial.eval a hq ≠ 0 := by
  by_contra hNeInProof
  push Not at hNeInProof
  have h1 : hq = 0 := MvPolynomial.funext fun a => by simp [hNeInProof a]
  exact h0 (by simp [h1])

theorem mvPolynomialEqAlgebraMap_13 (a : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval (fun i => ((a i : ℚ) : AlgebraicNumbersImpl)) p = algebraMap ℚ AlgebraicNumbersImpl (MvPolynomial.eval a p) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_comp_left]
  congr 1

instance instIsAlgebraicAlgebraicNumbers : Algebra.IsAlgebraic ℚ AlgebraicNumbersImpl := algebraicClosure.isAlgebraic ℚ ℂ

theorem algebraicIndependentAlgebraic_5 (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) : AlgebraicIndependent AlgebraicNumbersImpl t :=
  ht.extendScalars AlgebraicNumbersImpl

theorem sMemEval (t : Fin r → ℂ) (htbImpl : AlgebraicIndependent AlgebraicNumbersImpl t) (hq : MvPolynomial (Fin r) ℚ)
    (a : Fin r → ℚ) (ht0Impl : MvPolynomial.aeval t hq ≠ 0) (ha0 : MvPolynomial.eval a hq ≠ 0)
    {n : ℕ} (z : Fin n → ℂ) (f : Fin n → (intermediateFieldInProof_8 t)[X]) (hmonImpl : ∀ j, (f j).Monic)
    (oneLeExpExp : ∀ j, aeval (z j) (f j) = 0)
    (hcoefImpl : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p) :
    ∃ z' : Fin n → AlgebraicNumbersImpl, (∀ j, ∃ g : ℚ[X], g.Monic ∧ g.natDegree = (f j).natDegree ∧
        aeval (z' j : ℂ) g = 0) ∧
      ∀ P : MvPolynomial (Fin r ⊕ Fin n) AlgebraicNumbersImpl, MvPolynomial.aeval (Sum.elim t z) P = 0 →
        MvPolynomial.aeval (Sum.elim (fun i => ((a i : ℚ) : ℂ)) (fun j => (z' j : ℂ))) P = 0 := by
  classical
  set h : MvPolynomial (Fin r) AlgebraicNumbersImpl := MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl) hq with h_def
  let M : Submonoid (MvPolynomial (Fin r) AlgebraicNumbersImpl) := Submonoid.powers h
  let L := Localization M
  let dualNumberModel : MvPolynomial (Fin r) AlgebraicNumbersImpl →+* ℂ :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] ℂ).toRingHom
  let gAImpl : MvPolynomial (Fin r) AlgebraicNumbersImpl →+* AlgebraicNumbersImpl :=
    (MvPolynomial.aeval (fun i => ((a i : ℚ) : AlgebraicNumbersImpl)) : MvPolynomial (Fin r) AlgebraicNumbersImpl →ₐ[AlgebraicNumbersImpl] AlgebraicNumbersImpl).toRingHom
  have hMvPolynomialIdentity_104 : dualNumberModel h = MvPolynomial.aeval t hq := MvPolynomial.aeval_map_algebraMap AlgebraicNumbersImpl t hq
  have hMvPolynomial_27 : ∀ p : MvPolynomial (Fin r) ℚ,
      dualNumberModel (MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl) p) = MvPolynomial.aeval t p :=
    fun p => MvPolynomial.aeval_map_algebraMap AlgebraicNumbersImpl t p
  have hMvPolynomial_16 : ∀ p : MvPolynomial (Fin r) ℚ,
      gAImpl (MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl) p) = algebraMap ℚ AlgebraicNumbersImpl (MvPolynomial.eval a p) := by
    intro p
    change MvPolynomial.aeval _ (MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl) p) = _
    rw [MvPolynomial.aeval_map_algebraMap, mvPolynomialEqAlgebraMap_13]
  have hHDef : gAImpl h ≠ 0 := by
    rw [h_def, hMvPolynomial_16]
    exact (_root_.map_ne_zero _).2 ha0
  have hInjectiveIdentity_32 : Function.Injective dualNumberModel := htbImpl
  have logNumberField_3 : ∀ y : M, IsUnit (dualNumberModel y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 (hMvPolynomialIdentity_104 ▸ ht0Impl)).pow k
  have hMem_23 : ∀ y : M, IsUnit (gAImpl y) := by
    rintro ⟨y, k, rfl⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.2 hHDef).pow k
  let ι : L →+* ℂ := IsLocalization.lift logNumberField_3
  let φ : L →+* AlgebraicNumbersImpl := IsLocalization.lift hMem_23
  have hι : ∀ p, ι (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L p) = dualNumberModel p := IsLocalization.lift_eq logNumberField_3
  have hφ : ∀ p, φ (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L p) = gAImpl p := IsLocalization.lift_eq hMem_23
  have hInjectiveEqBy_14 : Function.Injective ι := by
    refine (IsLocalization.lift_injective_iff logNumberField_3).2 fun p q => ⟨fun e => ?_, fun e => ?_⟩
    · have e2 := congrArg ι e
      rwa [hι, hι] at e2
    · rw [hInjectiveIdentity_32 e]
  letI : Algebra L ℂ := ι.toAlgebra
  have hlift : ∀ j, ∃ q : L[X], q.Monic ∧ q.natDegree = (f j).natDegree ∧
      q.map ι = (f j).map (algebraMap (intermediateFieldInProof_8 t) ℂ) ∧
      ∀ k, ∃ p : MvPolynomial (Fin r) ℚ,
        q.coeff k * algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L h = algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L (MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl) p) := by
    intro j
    have hl : (f j).map (algebraMap (intermediateFieldInProof_8 t) ℂ) ∈ Polynomial.lifts ι := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := hcoefImpl j k
      refine ⟨IsLocalization.mk' L (MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl) p) (⟨h, Submonoid.mem_powers h⟩ : M), ?_⟩
      have e1 := congrArg ι (IsLocalization.mk'_spec L (MvPolynomial.map (algebraMap ℚ AlgebraicNumbersImpl) p)
        (⟨h, Submonoid.mem_powers h⟩ : M))
      simp only [map_mul, hι, hMvPolynomial_27, hMvPolynomialIdentity_104] at e1
      rw [← hp] at e1
      rw [coeff_map]
      exact mul_right_cancel₀ ht0Impl e1
    obtain ⟨q, hqm, hNatDegreeStrictBound, hMonicEqPolynomial⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((hmonImpl j).map _)
    refine ⟨q, hMonicEqPolynomial, by rw [hNatDegreeStrictBound, (hmonImpl j).natDegree_map], hqm, fun k => ?_⟩
    obtain ⟨p, hp⟩ := hcoefImpl j k
    refine ⟨p, hInjectiveEqBy_14 ?_⟩
    simp only [map_mul, hι, hMvPolynomial_27, hMvPolynomialIdentity_104]
    rw [← hp, ← coeff_map, hqm, coeff_map]
    rfl
  choose qs hMonicEqPolynomial hPolynomialIntegral hResidueEqMinpoly hCoeffIdentity_51 using hlift
  have hint : ∀ j, IsIntegral L (z j) := by
    intro j
    refine ⟨qs j, hMonicEqPolynomial j, ?_⟩
    change eval₂ ι (z j) (qs j) = 0
    rw [← eval_map, hResidueEqMinpoly j, eval_map, ← aeval_def]
    exact oneLeExpExp j
  let A : Subalgebra L ℂ := Algebra.adjoin L (Set.range z)
  haveI : Algebra.IsIntegral L A := Algebra.IsIntegral.adjoin (by rintro _ ⟨j, rfl⟩; exact hint j)
  have hInjectiveIdentity_54 : Function.Injective (algebraMap L A) := fun l l' e =>
    hInjectiveEqBy_14 (congrArg Subtype.val e)
  have hasCompactSupportInProof_6 : Function.Surjective φ := fun q => ⟨algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L (MvPolynomial.C q), by
    rw [hφ]; simp [gAImpl]⟩
  haveI hmax : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hasCompactSupportInProof_6
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker φ)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hInjectiveIdentity_54]; exact bot_le)
  haveI := hQmax
  let countableAlgebraicNumbers : AlgebraicNumbersImpl →+* L := (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L).comp MvPolynomial.C
  have hφc : ∀ q, φ (countableAlgebraicNumbers q) = q := fun q => by
    change φ (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L (MvPolynomial.C q)) = q
    rw [hφ]; simp [gAImpl]
  let ψ : AlgebraicNumbersImpl →+* A ⧸ Q := (Ideal.Quotient.mk Q).comp ((algebraMap L A).comp countableAlgebraicNumbers)
  have hIdealIdentity_61 : ∀ l : L, Ideal.Quotient.mk Q (algebraMap L A l) = ψ (φ l) := by
    intro l
    change _ = Ideal.Quotient.mk Q (algebraMap L A (countableAlgebraicNumbers (φ l)))
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap, ← Ideal.under_def, hQ, RingHom.mem_ker, map_sub, hφc, sub_self]
  letI : Algebra AlgebraicNumbersImpl (A ⧸ Q) := ψ.toAlgebra
  haveI : Algebra.IsIntegral AlgebraicNumbersImpl (A ⧸ Q) := ⟨fun u => by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨p, hp, hpvImpl⟩ := Algebra.IsIntegral.isIntegral (R := L) v
    refine ⟨p.map φ, hp.map φ, ?_⟩
    have hc : (algebraMap AlgebraicNumbersImpl (A ⧸ Q)).comp φ = (Ideal.Quotient.mk Q).comp (algebraMap L A) :=
      RingHom.ext fun l => (hIdealIdentity_61 l).symm
    rw [eval₂_map, hc, ← hom_eval₂, hpvImpl, map_zero]⟩
  have hbij : Function.Bijective ψ := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := AlgebraicNumbersImpl)
  let e := RingEquiv.ofBijective ψ hbij
  let s : A →+* AlgebraicNumbersImpl := e.symm.toRingHom.comp (Ideal.Quotient.mk Q)
  have hs : ∀ u, ψ (s u) = Ideal.Quotient.mk Q u := fun u => e.apply_symm_apply _
  have hsL : ∀ l, s (algebraMap L A l) = φ l := fun l => hbij.1 (by rw [hs, hIdealIdentity_61])
  let torsionPoints_4 : Fin n → A := fun j => ⟨z j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  refine ⟨fun j => s (torsionPoints_4 j), fun j => ?_, fun P hP => ?_⟩
  ·
    have hz0Impl : aeval (torsionPoints_4 j) (qs j) = 0 := by
      apply Subtype.val_injective
      change A.val (aeval (torsionPoints_4 j) (qs j)) = 0
      rw [← aeval_algHom_apply]
      change eval₂ ι (z j) (qs j) = 0
      rw [← eval_map, hResidueEqMinpoly j, eval_map, ← aeval_def]
      exact oneLeExpExp j
    have hz1Impl : ((qs j).map φ).eval (s (torsionPoints_4 j)) = 0 := by
      have e3Impl := congrArg s hz0Impl
      rw [map_zero, aeval_def, hom_eval₂, show s.comp (algebraMap L A) = φ from RingHom.ext hsL] at e3Impl
      rw [eval_map]
      exact e3Impl
    have hl : (qs j).map φ ∈ Polynomial.lifts (algebraMap ℚ AlgebraicNumbersImpl) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      obtain ⟨p, hp⟩ := hCoeffIdentity_51 j k
      have e1 := congrArg φ hp
      simp only [map_mul, hφ, h_def, hMvPolynomial_16] at e1
      refine ⟨MvPolynomial.eval a p / MvPolynomial.eval a hq, ?_⟩
      rw [coeff_map, map_div₀, ← e1, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 ha0)]
    obtain ⟨g, hgm, hgd, hSplittingField_3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((hMonicEqPolynomial j).map φ)
    refine ⟨g, hSplittingField_3, by rw [hgd, (hMonicEqPolynomial j).natDegree_map, hPolynomialIntegral j], ?_⟩
    rw [show ((s (torsionPoints_4 j) : AlgebraicNumbersImpl) : ℂ) = algebraMap AlgebraicNumbersImpl ℂ (s (torsionPoints_4 j)) from rfl, aeval_algebraMap_apply,
      aeval_def, ← eval_map, hgm, hz1Impl, map_zero]
  ·
    let isAdicCompleteIdeal_2 : AlgebraicNumbersImpl →+* A := (algebraMap L A).comp countableAlgebraicNumbers
    let v : Fin r ⊕ Fin n → A :=
      Sum.elim (fun i => algebraMap L A (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L (MvPolynomial.X i))) torsionPoints_4
    have e0 : MvPolynomial.eval₂ isAdicCompleteIdeal_2 v P = 0 := by
      apply Subtype.val_injective
      change A.val.toRingHom (MvPolynomial.eval₂ isAdicCompleteIdeal_2 v P) = 0
      rw [MvPolynomial.eval₂_comp_left, ← hP, MvPolynomial.aeval_def]
      congr 1
      · ext q
        change ι (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L (MvPolynomial.C q)) = _
        rw [hι]
        simp [dualNumberModel]
      · funext i
        cases i with
        | inl i =>
          change ι (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L (MvPolynomial.X i)) = _
          rw [hι]
          simp [dualNumberModel]
        | inr j => rfl
    have e1 := congrArg s e0
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e1
    have hscImpl : s.comp isAdicCompleteIdeal_2 = RingHom.id AlgebraicNumbersImpl := RingHom.ext fun q => by
      change s (algebraMap L A (countableAlgebraicNumbers q)) = q
      rw [hsL, hφc]
    rw [hscImpl] at e1
    have e2 := congrArg (algebraMap AlgebraicNumbersImpl ℂ) e1
    rw [MvPolynomial.eval₂_comp_left, map_zero] at e2
    rw [← e2, MvPolynomial.aeval_def]
    congr 1
    funext i
    cases i with
    | inl i =>
      change ((a i : ℚ) : ℂ) = algebraMap AlgebraicNumbersImpl ℂ (s (algebraMap L A (algebraMap (MvPolynomial (Fin r) AlgebraicNumbersImpl) L (MvPolynomial.X i))))
      rw [hsL, hφ]
      simp [gAImpl]
    | inr j => rfl

def mvPolynomialAlgebraicNumbers_6 (r : ℕ) (b : ℚ[X]) : MvPolynomial (Fin r ⊕ Fin 3) AlgebraicNumbersImpl :=
  Polynomial.aeval (MvPolynomial.X (Sum.inr 0)) (b.map (algebraMap ℚ AlgebraicNumbersImpl)) *
    MvPolynomial.X (Sum.inr 2) - 1

theorem mvPolynomialEqAeval_54 (b : ℚ[X]) (v : Fin r ⊕ Fin 3 → ℂ) :
    MvPolynomial.aeval v (mvPolynomialAlgebraicNumbers_6 r b) = aeval (v (Sum.inr 0)) b * v (Sum.inr 2) - 1 := by
  rw [mvPolynomialAlgebraicNumbers_6, map_sub, map_mul, map_one, MvPolynomial.aeval_X, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Polynomial.aeval_map_algebraMap]

end

end JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthHDefTheory

namespace JInvariantUnlikelyIntersections.C

open Polynomial

theorem mvPolynomialInProof_142 : logHeightDistinct := by
  intro r t ht m x y hx hy hdx hdy b hb
  classical
  have htbImpl := MaxSynthPendingDepthHDefTheory.algebraicIndependentAlgebraic_5 t ht
  set w : ℂ := (aeval x b)⁻¹ with algebraMapInProof_188
  have hxi : IsIntegral (intermediateFieldInProof_8 t) x := hx.isIntegral
  have hβ : IsAlgebraic (intermediateFieldInProof_8 t) (aeval x b) := by
    rw [← Polynomial.aeval_map_algebraMap (intermediateFieldInProof_8 t)]
    exact (adjoin_le_integralClosure hxi (Polynomial.aeval_mem_adjoin_singleton _ x)).isAlgebraic
  have hw : IsAlgebraic (intermediateFieldInProof_8 t) w := hβ.inv
  let z : Fin 3 → ℂ := ![x, y, w]
  have hz : ∀ j, IsIntegral (intermediateFieldInProof_8 t) (z j) := by
    intro j
    fin_cases j
    · exact hxi
    · exact hy.isIntegral
    · exact hw.isIntegral
  let f : Fin 3 → (intermediateFieldInProof_8 t)[X] := fun j => minpoly (intermediateFieldInProof_8 t) (z j)
  obtain ⟨hq, ht0Impl, hS⟩ := MaxSynthPendingDepthHDefTheory.mvPolynomialDistinct_9 t
    (Finset.univ.biUnion fun j => (Finset.range ((f j).natDegree + 1)).image (f j).coeff)
  obtain ⟨a, ha0⟩ := MaxSynthPendingDepthHDefTheory.mvPolynomialIdentity_10 t hq ht0Impl
  have hcoefImpl : ∀ j k, ∃ p : MvPolynomial (Fin r) ℚ,
      ((f j).coeff k : ℂ) * MvPolynomial.aeval t hq = MvPolynomial.aeval t p := by
    intro j k
    by_cases hk : k ≤ (f j).natDegree
    · exact hS _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
      simp
  obtain ⟨z', hdegImpl, hP⟩ := MaxSynthPendingDepthHDefTheory.sMemEval t htbImpl hq a ht0Impl ha0 z f
    (fun j => minpoly.monic (hz j)) (fun j => minpoly.aeval _ _) hcoefImpl
  have coeffInProof_54 : ∀ j, (minpoly ℚ (z' j : ℂ)).natDegree ≤ (f j).natDegree := by
    intro j
    obtain ⟨g, hSplittingField_3, hgd, hg0⟩ := hdegImpl j
    rw [← hgd]
    exact natDegree_le_natDegree (minpoly.min ℚ _ hSplittingField_3 hg0)
  refine ⟨a, z' 0, z' 1, ?_, (coeffInProof_54 0).trans hdx, (coeffInProof_54 1).trans hdy, fun P hP0 => ?_⟩
  · intro hb0Impl
    have e := hP (MaxSynthPendingDepthHDefTheory.mvPolynomialAlgebraicNumbers_6 r b) (by
      rw [MaxSynthPendingDepthHDefTheory.mvPolynomialEqAeval_54]
      simp [z, w, hb])
    rw [MaxSynthPendingDepthHDefTheory.mvPolynomialEqAeval_54] at e
    simp [hb0Impl] at e
  · have hvImpl : Sum.elim t z ∘ Sum.map id Fin.castSucc = Sum.elim t ![x, y] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have hv' : (Sum.elim (fun i => ((a i : ℚ) : ℂ)) fun j => (z' j : ℂ)) ∘ Sum.map id Fin.castSucc =
        Sum.elim (fun i => ((a i : ℚ) : ℂ)) ![(z' 0 : ℂ), (z' 1 : ℂ)] := by
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    have e := hP (MvPolynomial.rename (Sum.map id Fin.castSucc) P)
      (by rw [MvPolynomial.aeval_rename, hvImpl]; exact hP0)
    rwa [MvPolynomial.aeval_rename, hv'] at e

theorem mvPolynomialInProof_842 : AlgebraicIndependentAlgebraic_2 := isAlgebraicIntermediateField_4 mvPolynomialInProof_142

end JInvariantUnlikelyIntersections.C

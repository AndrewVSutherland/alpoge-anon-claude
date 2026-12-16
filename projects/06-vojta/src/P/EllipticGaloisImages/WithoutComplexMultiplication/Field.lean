module
public import P.EllipticGaloisImages.WithoutComplexMultiplication.MulLeOfLeOneOfLeXRep
public import P.EllipticGaloisImages.WithoutComplexMultiplication.SubmoduleAddSubmonoid
public import P.EllipticGaloisImages.WithoutComplexMultiplication.Split
public import P.EllipticGaloisImages.WithoutComplexMultiplication.ExistsIsFrobeniusAt

@[expose] public section

open Corollaries AbcStatement UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace LargeGaloisImage.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ : matrixZMod_2 p}

theorem injOnDistinct (hE : Ext) (hC : ClosedConditionDimCondition_2) (hI : FrameSubringCondition) (hp : 37 ≤ p) {K : Type} [Field K] [NumberField K] {ι : K →+* ℂ}
    {τ : ℍ} {j : K} (hj : ι j = modularFormDiscriminant τ) (S : AddBoundPderivGtSubmoduleAndData ι τ φ) (ce : CardFilterCondition p τ) : ∃ (T : Type) (_ : Fintype T) (Q : T → frameInProof)
    (U : T → Sub p), Fintype.card T ≤ 2 * finrank ℚ K ∧
    (∀ t, MvPolynomialSubringCondition (if φ.det = 0 then 3 else 2) (U t) ∧ ∃ σ : ℂ ≃+* ℂ, σ (modularFormDiscriminant τ) = modularFormDiscriminant (Q t).τ) ∧
    (∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (modularFormDiscriminant τ) = modularFormDiscriminant (Q t).τ ∧ (∀ a, a ≠ 0 → ρ (matrixInProof_32 p a τ) = matrixInProof_32 p (N *ᵥ a) (Q t).τ) ∧
      ρ (zModStdAddChar p) = zModStdAddChar p ^ N.det.val) ∧
    ∑ t, (1 + finInf (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (U t) τ (Q t).τ) ≤
      150 * (finrank ℚ K + mulIdentity_5 φ * √(finrank ℚ K)) := by
  obtain ⟨P, rfl⟩ := D.fieldIdentity τ
  obtain ⟨W, V, w2Impl, -, hW, -, evalEqFderiv⟩ := la hp S.ne S.tr 0
  choose rep hrep using cardCondition_2.1.1
  have ex : ∀ (σ : ℂ ≃+* ℂ) (P : frameInProof) (t : ℍ), WithoutComplexMultiplicationImpl P.τ → σ (modularFormDiscriminant P.τ) = modularFormDiscriminant t → ∃ (Q : frameInProof) (M : matrixZMod_2 p), Q.τ = t ∧
      ValuationSubmonoidCondition σ P Q p M ∧ σ (zModStdAddChar p) = zModStdAddChar p ^ M.det.val := fun σ P t c e => by
    obtain ⟨Q, a, b, d⟩ := D.mulEqCard P e
    obtain ⟨M, h⟩ := ((hC σ P).2 Q c b d).2 p (by omega)
    exact ⟨Q, M, a, h⟩
  choose σ hσ using (hE K ι).1
  choose Q M eQImpl r _ using fun κ => ex (σ κ) P (rep (κ j)) S.cm (by rw [← hj, hσ, hrep])
  have u := fun κ => (r κ).2.2.1
  have u' : ∀ {A B : matrixZMod_2 p}, IsUnit A.det → IsUnit B.det → IsUnit (A⁻¹ * B).det := fun a b => by
    rw [det_mul]; exact (isUnit_nonsing_inv_det _ a).mul b
  have tr : ∀ {A B C : matrixZMod_2 p}, IsUnit B.det → matrixInProof_2 φ (A⁻¹ * B) → matrixInProof_2 φ (B⁻¹ * C) → matrixInProof_2 φ (A⁻¹ * C) := fun b x y => by
    simpa only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ b] using matrixInProof_260 x y
  let s : Setoid (K →+* ℂ) := ⟨fun a b => (Q a).τ = (Q b).τ ∧ matrixInProof_2 φ ((M a)⁻¹ * M b),
    fun a => ⟨rfl, 1, by simp [nonsing_inv_mul _ (u a)]⟩, fun {a b} h => ⟨h.1.symm, by
      simpa only [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (u a)] using matrixInProof_628 S.ne (u' (u a) (u b)) h.2⟩,
    fun a b => ⟨a.1.trans b.1, tr (u _) a.2 b.2⟩⟩
  have cd : Fintype.card (Quotient s) ≤ finrank ℚ K := (Fintype.card_quotient_le s).trans_eq (Embeddings.card K ℂ)
  refine ⟨Quotient s × W, inferInstance, fun t => Q t.1.out, fun t => valuationStrictBound (M t.1.out) 1 t.2, ?_,
    fun t => ⟨submoduleEquivMapOfInjective (u _).ne_zero (by simp) (hW _ t.2.2).1, _, D.powIdentityMapPowEq (r _)⟩, fun ρ => ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_coe, mul_comm]; exact Nat.mul_le_mul w2Impl cd
  · let κ := ρ.toRingHom.comp ι
    obtain ⟨oneMemPow, powBoundInProof⟩ : s.r (Quotient.mk s κ).out κ := Quotient.mk_out κ
    have fx : ∀ x, (ρ.trans (σ κ).symm) (ι x) = ι x := fun x => (RingEquiv.symm_apply_eq _).2 (hσ κ x).symm
    obtain ⟨P₁, P₁', M₁, c, e1, e2, r1, n1⟩ := S.fix _ fx
    obtain ⟨P₃, M₃, e3Impl, addBound, -⟩ := ex (σ κ) P₁' (Q κ).τ (e2 ▸ S.cm) (e2 ▸ D.powIdentityMapPowEq (r κ))
    have z : ∀ x, ρ x = σ κ ((ρ.trans (σ κ).symm) x) := fun x => by simp
    have zMod_4 : ValuationSubmonoidCondition ρ P₁ P₃ p (M₃ * M₁) := ⟨by rw [z, r1.1, addBound.1], by rw [z, r1.2.1, addBound.2.1],
      by rw [det_mul]; exact addBound.2.2.1.mul r1.2.2.1, fun a ha => by
        rw [z, r1.2.2.2 a ha, addBound.2.2.2 _ fun x => ha (eq_zero_of_mulVec_eq_zero r1.2.2.1.ne_zero x), mulVec_mulVec]⟩
    obtain ⟨P', N, e5, hboundaryEq, ζ⟩ := ex ρ P P₃.τ S.cm (e1 ▸ D.powIdentityMapPowEq zMod_4)
    have nm : matrixInProof_2 φ ((M κ)⁻¹ * N) := by
      have n1 : matrixInProof_2 φ M₁ := ⟨c, n1⟩
      rcases outPrimeEq_3 hC hI (e1 ▸ S.cm) zMod_4 hboundaryEq e1.symm e5 with rfl | rfl <;>
        rcases outPrimeEq_3 hC hI S.cm (r κ) addBound e2 e3Impl with rfl | rfl <;>
        simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, nonsing_inv_mul_cancel_left _ _ (u κ), n1, unfoldSupportNegEq_2 n1]
    obtain ⟨U, hU, m⟩ := (evalEqFderiv _ (u' (u _) hboundaryEq.2.2.1).ne_zero (tr (u κ) powBoundInProof nm)).1
    refine ⟨(.mk s κ, ⟨U, hU⟩), N, ?_, ?_, fun a ha => ?_, ζ⟩
    · simpa only [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ (u _)] using
        (iffSubmoduleMemMapEquiv (h := 1) (u (Quotient.mk s κ).out).ne_zero (by simp)).2 m
    · rw [oneMemPow, ← e3Impl, ← e5, D.powIdentityMapPowEq hboundaryEq]
    · rw [oneMemPow, ← e3Impl, ← e5, toCIdentity_2, toCIdentity_2, ← hboundaryEq.1, ← hboundaryEq.2.1, ← hboundaryEq.2.2.2 a ha]; simp [map_ofNat]
  · have q := (mulIdentityIdentity_2 φ).1
    have d1 : 1 ≤ √(finrank ℚ K) := one_le_sqrt.2 (Nat.one_le_cast.2 finrank_pos)
    rw [Fintype.sum_prod_type_right]
    refine (sum_le_card_nsmul _ _ (75 * (finrank ℚ K + mulIdentity_5 φ * √(finrank ℚ K))) fun U _ => ?_).trans ?_
    · choose b m h1 h2 using fun t : Quotient s => existsFinInfDet (u t.out) (hW _ U.2).2.1 (hW _ U.2).2.2 (τ' := (Q t.out).τ) S.cm
      have k : ∀ c, ∑ t with b t = c, 1 / √(m t) ≤ 3 * √(finrank ℚ K) := fun c => by
        rw [← sum_filter_of_ne (p := fun t => m t ≠ 0) fun t _ h z => h (by simp [z]),
          ← sum_image (f := fun n : ℕ => 1 / √n) fun t ht t' ht' e => ?_]
        · refine (sumLeCard_29 _).trans ?_
          have := sqrt_le_sqrt ((Nat.cast_le (α := ℝ)).2 ((card_image_le (f := m)).trans
            ((card_le_univ ((univ.filter (b · = c)).filter (m · ≠ 0))).trans cd)))
          linarith
        · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ht'
          obtain ⟨X, a1, a2, a3⟩ := h2 t ht.2
          obtain ⟨X', b1Impl, b2Impl, b3Impl⟩ := h2 t' ht'.2
          rw [ht'.1, ← ht.1, ← e] at b3Impl
          obtain ⟨x, y⟩ := matrixInProof_620 S.ne S.tr S.cm ce (D.powIdentityMapPowEq (r _)) (D.powIdentityMapPowEq (r _)) (u _) (u _) a1 b1Impl a2 b2Impl a3 b3Impl
          rw [eQImpl, eQImpl, hrep, hrep] at x
          have x : (Q t.out).τ = (Q t'.out).τ := by rw [eQImpl, eQImpl, x]
          exact Quotient.out_equiv_out.1 ⟨x, y x⟩
      refine (sum_le_sum fun t _ => add_le_add_right (h1 t) 1).trans ?_
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
      rw [← sum_fiberwise univ b, Fintype.sum_bool]
      have : (Fintype.card (Quotient s) : ℝ) ≤ finrank ℚ K := Nat.cast_le.2 cd
      nlinarith [k true, k false, Nat.cast_nonneg (α := ℝ) (finrank ℚ K)]
    · rw [nsmul_eq_mul, card_univ, Fintype.card_coe, ← mul_assoc]
      have : (W.card : ℝ) ≤ 2 := by exact_mod_cast w2Impl
      gcongr; linarith

theorem injectiveGtOfComplex {l : ℕ} (hl : l.Prime) {τ : ℍ} (c : WithoutComplexMultiplicationImpl τ) : Function.Injective fun B => modularFormDiscriminant (ofComplexInProof l B τ) := by
  intro B B' e
  obtain ⟨g, e⟩ := (cardCondition_2.1.2 _ _).1 e
  have k := nullConditionEqL hl.pos
  have := Fact.mk hl
  have s := D.iccBound c (D.subgroupCondition_2 ((k B' τ).2 ▸ (D.mvPolynomialPolynomial l).squarefree)) (k B' τ).1 (e ▸ nullCondition_3 (nullCondition_4 g _) (k B τ).1)
    (by rw [det_mul, g.2, one_mul, (k B τ).2, (k B' τ).2])
  have s := s.imp (congrArg (polynomialIdentity l)) (congrArg (polynomialIdentity l))
  rw [polynomialIdentityIdentity] at s
  generalize polynomialIdentity l g.1 = G at s
  rcases B with _ | a <;> rcases B' with _ | b <;> simp [existsNeZeroInjective, matrixInProof_134, polynomialIdentity, mul_apply] at s ⊢
  · grind
  · exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by grind)) a.2 b.2)

theorem cardConditionCardNe {τ : ℍ} (c : WithoutComplexMultiplicationImpl τ) : modularFormDiscriminant τ ≠ 0 ∧ modularFormDiscriminant τ ≠ 1728 := by
  have e := cardCondition_2.2.2.2.2.2 τ
  have : Nat.card {g : SL(2, ℤ) // g • τ = τ} ≤ 2 := (Set.ncard_le_ncard (s := {g : SL(2, ℤ) | g • τ = τ}) (t := {1, -1})
    fun g h => (D.iccBound c (D.subgroupCondition_2 (by simp)) (D.singleInProof_5 τ) (by simpa only [h.out] using nullCondition_4 g τ) (by simp)).imp
      Subtype.ext Subtype.ext).trans ((Set.ncard_insert_le _ _).trans (by simp))
  rw [e] at this
  constructor <;> intro z <;> simp [z] at this

theorem isAlgebraicAdjoin_2 {z : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, IsIntegral ℚ x → x ∈ O) → z ∈ O) : IsIntegral ℚ z := by
  by_contra c
  have : IsIntegrallyClosedIn (integralClosure ℚ ℂ).toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℚ ℂ) ℂ)
  obtain ⟨O, a, b⟩ := (integralClosure ℚ ℂ).toSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn c
  exact b (h O a)

theorem field {Z : Set ℂ} (f : Z.Finite) (h : ∀ z ∈ Z, IsIntegral ℚ z) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Z ⊆ L := by
  let g := ∏ z ∈ f.toFinset, minpoly ℚ z
  have := IntermediateField.adjoin_rootSet_isSplittingField (p := g) (IsAlgClosed.splits (g.map (algebraMap ℚ ℂ)))
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ (g.rootSet ℂ)) g
  refine ⟨IntermediateField.adjoin ℚ (g.rootSet ℂ), Polynomial.IsSplittingField.finiteDimensional _ g, ⟨⟩, fun z hz => IntermediateField.subset_adjoin _ _
    (Polynomial.mem_rootSet.2 ⟨prod_ne_zero_iff.2 fun z hz => minpoly.ne_zero (h z (by simpa using hz)), ?_⟩)⟩
  rw [map_prod]
  exact prod_eq_zero (f.mem_toFinset.2 hz) (minpoly.aeval _ _)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : HeightOneSpectrum (𝓞 L))

theorem valuationIdentity_20 {z : L} (h : ∀ σ, ValuationCondition_2 w σ → σ z = z) (v : w.valuation L z < 1) :
    w.valuation L z ≤ w.valuation L (F.matrixInProof_12 w) := by
  let K := IntermediateField.fixedField (w.asIdeal.inertia (L ≃ₐ[ℚ] L))
  have n := (F.algebraMapIdentity_155 w K).2 fun σ a x => x.2 ⟨σ, (F.asIdealIff_6 w σ).1 a⟩
  rw [F.idealInProof_7, F.asIdealIff_2] at n
  obtain ⟨z, rfl⟩ : ∃ y : K, algebraMap K L y = z := ⟨⟨z, fun σ => h _ ((F.asIdealIff_6 w _).2 σ.2)⟩, rfl⟩
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have hl := F.matrixPrime w
  have := Fact.mk hl
  rw [← map_natCast (algebraMap K L)]
  simp only [← HeightOneSpectrum.valuation_liesOver L (w.under (𝓞 K)) w] at v ⊢
  refine pow_le_pow_left' ?_ _
  have v := lt_of_not_ge fun c => v.not_ge (one_le_pow_of_one_le' c _)
  have k : ¬(w.under (𝓞 K)).valuation K (F.matrixInProof_12 w) ≤ WithZero.exp (-(2 : ℕ) : ℤ) := fun c => n (by
    rw [← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_le_pow_iff_dvd] at c
    simpa using pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(F.matrixInProof_12 w : ℤ)}) (w.asIdeal.under (𝓞 K)) 2
      (by simpa using hl.ne_zero) (by rwa [Ideal.map_span, Set.image_singleton, map_natCast]))
  generalize (w.under (𝓞 K)).valuation K z = a at v
  generalize (w.under (𝓞 K)).valuation K _ = b at k
  rcases eq_or_ne a 0 with rfl | a0
  · exact zero_le
  rcases eq_or_ne b 0 with rfl | b0Impl
  · exact absurd zero_le k
  rw [← WithZero.exp_log a0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at v
  rw [← WithZero.exp_log b0Impl, WithZero.exp_le_exp] at k
  rw [← WithZero.exp_log a0, ← WithZero.exp_log b0Impl, WithZero.exp_le_exp]
  omega

theorem valuationBound_3 : ∃ σ : L ≃ₐ[ℚ] L, (∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x - x ^ F.matrixInProof_12 w) < 1) ∧
    ∀ x, w.valuation L x ≤ 1 → (∀ ρ, ValuationCondition_2 w ρ → ρ x = x) → w.valuation L (σ x - x ^ F.matrixInProof_12 w) ≤ w.valuation L (F.matrixInProof_12 w) := by
  have hl := F.matrixPrime w
  obtain ⟨σ, h⟩ := existsIsFrobeniusAt (K := ℚ) (w.under (𝓞 ℚ)) _ hl (by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem (w.under (𝓞 ℚ)).asIdeal).2
      (show (F.matrixInProof_12 w : 𝓞 ℚ) ∈ _ from Ideal.mem_comap.2 (by rw [map_natCast]; exact (F.castRingHomMembership w _).2 dvd_rfl)))
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one] at this
    exact ((Nat.dvd_prime hl).1 this).resolve_left (HeightOneSpectrum.one_lt_absNorm _).ne') w rfl
  have a : ∀ x, w.valuation L x ≤ 1 → w.valuation L (σ x) ≤ 1 := fun x hx => by
    simpa using Valuation.map_add_le _ (h x hx).le (show w.valuation L (x ^ F.matrixInProof_12 w) ≤ 1 by
      rw [map_pow]; exact pow_le_one' hx _)
  refine ⟨σ, h, fun x hx f => valuationIdentity_20 w (fun ρ r => ?_) (h x hx)⟩
  have := f (σ⁻¹ * ρ * σ) fun y hy => by
    by_contra! c
    have k := a _ ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ c))
    have n : σ ((σ⁻¹ * ρ * σ) y - y) ≠ 0 := fun z => by rw [(map_eq_zero σ).1 z] at c; simp at c
    rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff] using n)] at k
    exact (r _ (a y hy)).not_ge (by simpa using k)
  rw [map_sub, map_pow, f ρ r, show ρ (σ x) = σ x by simpa using congrArg σ this]

end
end LargeGaloisImage.I

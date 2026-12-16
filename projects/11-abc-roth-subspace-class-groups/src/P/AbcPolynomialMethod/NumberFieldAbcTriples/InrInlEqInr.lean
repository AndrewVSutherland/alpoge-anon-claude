import P.AbcPolynomialMethod.NumberFieldAbcTriples.NumberFieldMaxCondition
import P.AbcPolynomialMethod.NumberFieldAbcTriples.EvalTaylorNonneg

noncomputable section

namespace ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

open MvPolynomial NumberField Module _root_.AbcStatement

theorem valueEqZero_19 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

theorem addLeLog_2 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [div_le_iff₀ hd]
  calc _ ≤ _ := h
    _ = _ := by field_simp

theorem mulLeAdd_2 {F : Type} [Field F] [NumberField F] (x y : F) :
    ht (x * y) ≤ ht x + ht y := by
  simp only [ht, ← add_div]
  gcongr
  exact Height.logHeight₁_mul_le x y

theorem logBound_11 {F : Type} [Field F] [NumberField F] (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  refine (mulLeAdd_2 x y⁻¹).trans_eq ?_
  simp [ht, Height.logHeight₁_inv]

theorem derivationLeAdd_2 {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L →
      (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht (mvPolynomialInProof_13 c x P) ≤ A * (L + 1) := by
  have differentiableOnEqExp : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ c x L hL _ _ => ?_⟩
    rw [show mvPolynomialInProof_13 c x (C a) = a by simp [mvPolynomialInProof_13]]
    exact (abcStatementLeLog a).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  | add p q hp hq =>
    obtain ⟨expAevalIdentity, hLamMembership, hp⟩ := hp
    obtain ⟨subalgebraInProof_20, hALeAdd, hq⟩ := hq
    refine ⟨expAevalIdentity + subalgebraInProof_20 + Real.log 2, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have := addLeLog_2 (mvPolynomialInProof_13 c x p) (mvPolynomialInProof_13 c x q)
    have := hp F c x L hL hc hx
    have := hq F c x L hL hc hx
    rw [map_add]
    nlinarith [mul_nonneg differentiableOnEqExp hL]
  | mul_X p v hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x L hL hc hx => ?_⟩
    have hvImpl : ht (Sum.elim c x v) ≤ L := by cases v <;> simp [hc, hx]
    have := mulLeAdd_2 (mvPolynomialInProof_13 c x p) (Sum.elim c x v)
    have := hp F c x L hL hc hx
    rw [map_mul, show mvPolynomialInProof_13 c x (X v) = Sum.elim c x v by simp [mvPolynomialInProof_13]]
    linarith

theorem addBound_239 {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ),
      0 ≤ L → (∀ g, ht (c g) ≤ L) → (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L →
        ht (evalMvPolynomial c x ϑ P) ≤ A * (L + 1) := by
  have differentiableOnEqExp : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, hA, ha⟩ := derivationLeAdd_2 a
    exact ⟨A, hA, fun F _ _ c x ϑ L hL hc hx _ => by
      simpa [evalMvPolynomial] using ha F c x L hL hc hx⟩
  | add p q hp hq =>
    obtain ⟨expAevalIdentity, hLamMembership, hp⟩ := hp
    obtain ⟨subalgebraInProof_20, hALeAdd, hq⟩ := hq
    refine ⟨expAevalIdentity + subalgebraInProof_20 + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx hValuePos_4 => ?_⟩
    have := addLeLog_2 (evalMvPolynomial c x ϑ p) (evalMvPolynomial c x ϑ q)
    have := hp F c x ϑ L hL hc hx hValuePos_4
    have := hq F c x ϑ L hL hc hx hValuePos_4
    simp only [evalMvPolynomial, Polynomial.eval₂_add] at *
    nlinarith [mul_nonneg differentiableOnEqExp hL]
  | monomial n a hp =>
    obtain ⟨A, hA, hp⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx hValuePos_4 => ?_⟩
    have := hp F c x ϑ L hL hc hx hValuePos_4
    have := mulLeAdd_2 (evalMvPolynomial c x ϑ (Polynomial.C a * Polynomial.X ^ n)) ϑ
    simp only [evalMvPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, pow_succ, ← mul_assoc] at *
    linarith

theorem algebraMapEqDerivation {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (mvPolynomialInProof_13 c x P) =
      mvPolynomialInProof_13 (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  rw [mvPolynomialInProof_13, mvPolynomialInProof_13, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂,
    RingHom.ext_int ((algebraMap (𝓞 F) F).comp (Int.castRingHom (𝓞 F))) (Int.castRingHom F)]
  congr 1
  ext (g | l) <;> rfl

private theorem evalEqSupport {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R]
    (f : S →+* R) (g : MvPolynomial γ S) {D : ℕ} (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g =
      ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdegImpl : a.degree ≤ D := (le_totalDegree ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [← Nat.sub_add_cancel hdegImpl, pow_add, Nat.add_sub_cancel]
  ring

theorem mulGt_11 {γ F R : Type} [Fintype γ] [Field F] [NumberField F]
    [CommRing R] {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : AevalCondition_3 I c) (N : ℕ)
    (y : γ → 𝓞 F) (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s N * u = 1) : AevalCondition_3 I fun g => u * s (y g) := by
  intro P hP
  obtain ⟨D, hD⟩ : ∃ D, P.totalDegree = D := ⟨_, rfl⟩
  let Q : 𝓞 F := ∑ a ∈ P.support, (P.coeff a : 𝓞 F) * (N : 𝓞 F) ^ (D - a.degree) * ∏ g, y g ^ a g
  have hQ : Q = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    have h0 := hc P hP
    rw [aeval_def, algebraMap_int_eq] at h0
    have h := evalEqSupport (Int.castRingHom F) P hD.le (N : F) c
    rw [h0, mul_zero] at h
    rw [map_zero, h]
    simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast, map_natCast, eq_intCast, hy]
  have hSMemQ : s Q = 0 := by rw [hQ, map_zero]
  simp only [Q, map_sum, map_mul, map_pow, map_prod, map_intCast] at hSMemQ
  have hR := evalEqSupport (Int.castRingHom R) P hD.le (s N) fun g => u * s (y g)
  simp only [eq_intCast, ← mul_assoc, hu, one_mul] at hR
  rw [hSMemQ] at hR
  rw [aeval_def, algebraMap_int_eq]
  exact ((isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D).mul_right_eq_zero.mp hR

theorem supportDegree_3 {σ F : Type} [Fintype σ] [Field F] [NumberField F] {κ : ℕ}
    {r : ℝ} (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F)
    (hP0 : P none = N) (hPs : ∀ l, P (some l) = y l)
    (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : MvPolynomialIsHomogeneousCondition_24 κ r P) : MvPolynomialTotalDegreeCondition_4 κ r t := by
  classical
  obtain ⟨H, hH0, hconstInProof, hHc, hSumElim⟩ := h
  have hdegImpl : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun hNeInProof => mem_support_iff.mp ha (hconstInProof.coeff_eq_zero hNeInProof)
  have hsplit (a : Option σ →₀ ℕ) : a.degree = a none + ∑ l, a.some l := by
    simp [Finsupp.degree_eq_sum, Fintype.sum_option]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext (_ | l)
    · have h1 := hsplit a
      have h2 := hsplit b
      rw [hdegImpl a ha, hab] at h1
      rw [hdegImpl b hb] at h2
      omega
    · rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F :=
    ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with hHImpl
  have hcoeff (a) (ha : a ∈ H.support) : H'.coeff a.some = algebraMap (𝓞 F) F (H.coeff a) := by
    rw [hHImpl, coeff_sum, Finset.sum_eq_single_of_mem a ha fun b hb hNeInProof => ?_, coeff_monomial,
      ite_eq_left rfl]
    rw [coeff_monomial, ite_eq_right fun h => hNeInProof (hinj b hb a ha h)]
  have hQExpansionIdentity_2 (b) (hb : ∀ a ∈ H.support, a.some ≠ b) : H'.coeff b = 0 := by
    rw [hHImpl, coeff_sum]
    exact Finset.sum_eq_zero fun a ha => by rw [coeff_monomial, ite_eq_right (hb a ha)]
  obtain ⟨a0, ha0⟩ := support_nonempty.mpr hH0
  refine ⟨H', fun h0 => ?_, ?_, fun b => ?_, ?_⟩
  · have hc := hcoeff a0 ha0
    rw [h0] at hc
    exact mem_support_iff.mp ha0 (IsFractionRing.injective (𝓞 F) F (by simpa using hc.symm))
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha =>
      (totalDegree_monomial_le _ _).trans ?_)
    have := hsplit a
    rw [hdegImpl a ha] at this
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [Finsupp.some_apply, id_eq] at this ⊢
    omega
  · by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [hcoeff a ha]
      exact (oneNeZeroHspanLe _).trans (hHc a)
    · rw [hQExpansionIdentity_2 b fun a ha h => hb ⟨a, ha, h⟩, valueEqZero_19]
      exact (valueNonneg_7 _).trans (hHc a0)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, hHImpl, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod,
        Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by simpa [hsplit a] using hdegImpl a ha
      rw [← hk, pow_add]
      ring
    rw [hSumElim, map_zero, eq_comm, mul_eq_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ F)).mpr hN
    exact key.resolve_left (pow_ne_zero _ hN')

theorem inrInlEqInr {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : ArithmeticFixedDegreeCarrier ι φ → F) (D : F)
    (B : φ → F) (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    inrInl_2 A x D B j s =
      (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (ArithmeticFixedDegreeCarrier.polynomialMvPolynomial_5 f s) ^ A / (B f / D) := by
  classical
  unfold inrInl_2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

end ExplicitBounds.AbcToolkit.AlgOfSizeQuotOfSizeCondition

module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.SimpleMatrix
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.SpaceAnalyticAtCondition

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, he⟩

private theorem coeffEqRange_17 {M : Type} [Field M] (p : M[X]) (a : M) (j : ℕ) :
    (p.comp (X + C a)).coeff j =
      ∑ k ∈ Finset.range (p.natDegree + 1), (k.choose j : M) * p.coeff k * a ^ (k - j) := by
  rw [← taylor_apply, taylor_coeff, hasseDeriv_apply, Polynomial.sum_over_range]
  · simp [eval_finsetSum, mul_comm]
  · simp

private def polynomialMvPolynomial_40 (n j : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  ∑ k ∈ Finset.range (n + 1), MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j)

private theorem boundedDegree_96 (n j : ℕ) : Bounded (3 * n + 2) (polynomialMvPolynomial_40 n j) := by
  have h : ∀ k ∈ Finset.range (n + 1), Bounded (2 * n + 1)
      (MvPolynomial.C (k.choose j : ℤ) * MvPolynomial.X (some k) * MvPolynomial.X none ^ (k - j) :
        MvPolynomial (Option ℕ) ℤ) := by
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hc : Bounded n (MvPolynomial.C (k.choose j : ℤ) : MvPolynomial (Option ℕ) ℤ) :=
      MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by simpa using (Nat.choose_le_two_pow k j).trans (Nat.pow_le_pow_right two_pos hk'))
    have h1 := MvPolynomialBoundedDegreeCondition.boundedDegree_3 (MvPolynomialBoundedDegreeCondition.boundedDegree_3 hc (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial (some k)))
      (MvPolynomialBoundedDegreeCondition.boundedDegree_4 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial (σ := Option ℕ) none) (k - j))
    exact MvPolynomialBoundedDegreeCondition.boundedDegree (by omega) h1
  have := MvPolynomialBoundedDegreeCondition.boundedDegreeMembership_2 _ _ h
  exact MvPolynomialBoundedDegreeCondition.boundedDegree (by simp; omega) this

private theorem mvPolynomialEqCoeff_29 {M : Type} [Field M] [CharZero M] (p : M[X]) (a : M) (j : ℕ) :
    MvPolynomial.aeval (fun o : Option ℕ => o.elim a p.coeff) (polynomialMvPolynomial_40 p.natDegree j) = (p.comp (X + C a)).coeff j := by
  rw [coeffEqRange_17, polynomialMvPolynomial_40, map_sum]
  simp [mul_comm, mul_left_comm]

private theorem famInProof_5 {E : FieldCharZeroCharZeroQuotData} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g') (hw : E.FamImpl g w) :
    E.FamImpl g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => algOfSize h (hw.2.2 l)⟩

private theorem algOfSize_24 {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) {E : FieldCharZeroCharZeroQuotData} {g : ℕ} {u v : E.K}
    (hu : AlgOfSize g E.y u) (hvImpl : AlgOfSize g E.y v) : AlgOfSize (G (G g)) E.y (u / v) := by
  rw [div_eq_mul_inv]
  exact (hA E (G g) u v⁻¹ (algOfSize (hG.valuationStrictBound_2 g).le hu) (hA E g v v hvImpl hvImpl).2.2.2.1).2.1

private theorem addLePow_19 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 3 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  calc 3 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem isIntegralLtN {M : Type} [Field M] [CharZero M] {K₀ : IntermediateField ℚ M} {a c : M} {N : ℕ}
    (hai : IsIntegral K₀ a) (hdegImpl : (minpoly K₀ a).natDegree < N) (hc : c ∈ IntermediateField.adjoin K₀ {a}) :
    IsIntegral K₀ c ∧ (minpoly K₀ c).natDegree < N := by
  have : FiniteDimensional K₀ (IntermediateField.adjoin K₀ {a}) := IntermediateField.adjoin.finiteDimensional hai
  have : Module.Free K₀ (IntermediateField.adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  refine ⟨(IntermediateField.isIntegral_iff (x := (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _), ?_⟩
  calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : IntermediateField.adjoin K₀ {a})).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank K₀ (IntermediateField.adjoin K₀ {a}) := minpoly.natDegree_le _
    _ < N := (IntermediateField.adjoin.finrank hai).trans_lt hdegImpl

private theorem strictInProof_2 {E : FieldCharZeroCharZeroQuotData} {O : ValuationSubring E.K} {strict : Prop} {D : Derivation ℚ E.K E.K}
    {L : Set E.K} {b b' : ℕ} (h : b ≤ b') (hD : AlgOfSizeStrictCondition E O strict D L b') : AlgOfSizeStrictCondition E O strict D L b :=
  fun f hf hs => hD f hf (algOfSize h hs)

private theorem strictGen (simple : CharZeroValuationSubringCondition_2) (matrixInProof_15 : ValuationSubringMultisetCondition) (isOpenMemTarget : CharZeroIsAlgClosedCondition_40) {G : ℕ → ℕ}
    (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) (oneLeExpExp : PolynomialCardCondition G) (hminImpl : FamAlgOfSizeCondition_2 G) (E : FieldCharZeroCharZeroQuotData) [IsAlgClosed E.K]
    (O : ValuationSubring E.K) (hO : ∀ q : ℚ, (q : E.K) ∈ O) {g : ℕ} {γ : Type} [Fintype γ] (c : γ → E.K)
    (hc : E.FamImpl g c) (strict : Prop) (D : Derivation ℚ E.K E.K) (n : ℕ) :
    ∀ b, g ≤ b → AlgOfSizeStrictCondition E O strict D (gen c) ((G^[5])^[n] b) → ∀ x, AlgOfSize b E.y x → IsIntegral (gen c) x →
      (minpoly (gen c) x).natDegree ≤ n → ValuationStrictCondition O strict D x := by
  classical
  induction n with
  | zero =>
    intro b _ _ x _ hxi hN
    have := minpoly.natDegree_pos hxi
    omega
  | succ n ih =>
  intro b hb hD x hxb hxi hN
  have hL : ∀ k ≤ 5, ∀ f ∈ gen c, AlgOfSize (G^[k] b) E.y f → ValuationStrictCondition O strict D f := by
    intro k hk
    refine strictInProof_2 ?_ hD
    rw [← Function.iterate_mul]
    exact hG.powLeSize (by nlinarith) le_rfl
  have hD' : AlgOfSizeStrictCondition E O strict D (gen c) ((G^[5])^[n] (G^[5] b)) := by
    rwa [← Function.iterate_succ_apply]
  have hBernoulliEqBernoulli'EqZeroOfOdd : g ≤ G^[5] b := hb.trans (hG.bLePow 5 b)
  obtain ⟨hMulIdentityEqSqrt, hcoeff⟩ := hminImpl E b γ c x (famInProof_5 hb hc) hxb hxi.isAlgebraic
  by_cases hx0 : x = 0
  · exact hx0 ▸ strictInProof_3 O strict D
  set K₀ := gen c with hK₀
  set F := (minpoly K₀ x).map (algebraMap K₀ E.K) with hF
  have hFc : ∀ k, AlgOfSize (G b) E.y (F.coeff k) := fun k => by
    rw [hF, coeff_map]
    exact hcoeff k
  have tagInProof_11 : ∀ k, F.coeff k ∈ K₀ := fun k => by
    rw [hF, coeff_map]
    exact Subtype.prop _
  have hmonImpl : F.Monic := (minpoly.monic hxi).map _
  have coreInProof_96 : F.natDegree = (minpoly K₀ x).natDegree := natDegree_map _
  have hPolynomialIdentity_9 : x ∈ F.roots :=
    (mem_roots hmonImpl.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, injectiveAlgebraMap_26⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase hPolynomialIdentity_9).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ E.K))
    rw [← hF, injectiveAlgebraMap_26] at h
    exact (Multiset.nodup_cons.1 h).1
  have hSubMemIdeal : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic hmonImpl
    rwa [injectiveAlgebraMap_26, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases hfarImpl : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine strictInProof_4 simple matrixInProof_15 O strict D x R hx0 hxR hfarImpl fun i j => ?_
    rw [← hSubMemIdeal]
    exact strictCoeff O strict D F i j fun _ _ =>
      hL 3 (by norm_num) _ (K₀.div_mem (tagInProof_11 i) (tagInProof_11 j)) (algOfSize_24 hG bGt.1 (hFc i) (hFc j))
  simp only [not_forall, not_le] at hfarImpl
  obtain ⟨y₁, hStrict_3, hy₁⟩ := hfarImpl
  obtain ⟨y₀, hToFinsetExistsMinImage_2, hToFinsetExistsMinImage⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 hStrict_3⟩
  rw [Multiset.mem_toFinset] at hToFinsetExistsMinImage_2
  have hminImpl_2 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => hToFinsetExistsMinImage y (Multiset.mem_toFinset.2 hy)
  have hStrict : y₀ ≠ x := fun h => hxR (h ▸ hToFinsetExistsMinImage_2)
  have hlt : O.valuation (x - y₀) < O.valuation x := (hminImpl_2 y₁ hStrict_3).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := isOpenMemTarget E.K O hO x y₀ R hToFinsetExistsMinImage_2 hStrict hminImpl_2
  rw [← hSubMemIdeal] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have hd0Impl : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hsa : AlgOfSize (G^[4] b) E.y a := by
    have hP0 : derivative F ≠ 0 := by
      rw [hF, derivative_map]
      exact (Polynomial.map_ne_zero_iff (algebraMap K₀ E.K).injective).2 hd0Impl
    have hPc : ∀ k, AlgOfSize (G^[3] b) E.y ((derivative F).coeff k) := by
      intro k
      rw [coeff_derivative]
      by_cases hk : F.coeff (k + 1) = 0
      · rw [hk, zero_mul]
        exact algOfSize (hG.powLeSize (i := 1) (by norm_num) le_rfl) (hk ▸ hFc (k + 1))
      have hkN : k + 1 ≤ G b := (le_natDegree_of_ne_zero hk).trans (coreInProof_96 ▸ hMulIdentityEqSqrt)
      have hm := (bGt.1 E (G b) _ _ (hFc 0) (hFc 0)).2.2.2.2.2 ((k : ℤ) + 1)
        (by have := Nat.lt_two_pow_self (n := G b); omega)
      push_cast at hm
      exact (bGt.1 E (G (G b)) _ _ (algOfSize (hG.valuationStrictBound_2 _).le (hFc (k + 1))) hm).2.1
    refine oneLeExpExp E (G^[3] b) _ a ?_ hP0 ?_ hPc ha
    · exact hc.1.trans (hb.trans (hG.bLePow 3 b))
    · calc (derivative F).natDegree ≤ F.natDegree := natDegree_derivative_le F |>.trans (Nat.sub_le _ _)
        _ ≤ G^[3] b := coreInProof_96 ▸ hMulIdentityEqSqrt.trans (hG.powLeSize (i := 1) (by norm_num) le_rfl)
  rw [hF, derivative_map, eval_map_algebraMap] at ha
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, hd0Impl, ha⟩
  have hMinpolyIdentity_14 : (minpoly K₀ a).natDegree < (minpoly K₀ x).natDegree :=
    (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) hd0Impl).trans_lt (natDegree_derivative_lt hf1)
  have hStrictIdentity : ValuationStrictCondition O strict D a :=
    ih (G^[5] b) hBernoulliEqBernoulli'EqZeroOfOdd hD' a (algOfSize (hG.powLeSize (by norm_num) le_rfl) hsa) hai (by omega)
  set subgroupInProof_8 := F.comp (X + C a) with hMvPolynomialEqZero
  have hSubgroupEqProd : subgroupInProof_8 = (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
    rw [hMvPolynomialEqZero, hSubMemIdeal, prodIdentity_53]
  have logMax_19 : ∀ i, subgroupInProof_8.coeff i ∈ IntermediateField.adjoin K₀ {a} := by
    intro i
    have e : subgroupInProof_8 = (((minpoly K₀ x).map (algebraMap K₀ (IntermediateField.adjoin K₀ {a}))).comp
        (X + C (⟨a, IntermediateField.mem_adjoin_simple_self K₀ a⟩ : IntermediateField.adjoin K₀ {a}))).map
          (algebraMap (IntermediateField.adjoin K₀ {a}) E.K) := by
      rw [hMvPolynomialEqZero, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have hsr : ∀ i j, subgroupInProof_8.coeff j ≠ 0 → AlgOfSize (G^[5] b) E.y (subgroupInProof_8.coeff i / subgroupInProof_8.coeff j) := by
    intro i j hj
    have hw : ∀ l, AlgOfSize (G^[4] b) E.y ((fun o : Option ℕ => o.elim a F.coeff) l) := by
      rintro (_ | k)
      · exact hsa
      · exact algOfSize (hG.powLeSize (i := 1) (by norm_num) le_rfl) (hFc k)
    have hbdImpl : ∀ k, Bounded (G^[4] b) (polynomialMvPolynomial_40 F.natDegree k) := by
      intro k
      refine MvPolynomialBoundedDegreeCondition.boundedDegree ?_ (boundedDegree_96 _ k)
      calc 3 * F.natDegree + 2 ≤ 3 * G b + 2 := by rw [coreInProof_96]; omega
        _ ≤ G (G b) := addLePow_19 hG _
        _ ≤ G^[4] b := hG.powLeSize (i := 2) (by norm_num) le_rfl
    refine (bGt.2.1 E (G^[4] b) (Option ℕ)).1 _ _ hw ⟨_, _, hbdImpl i, hbdImpl j, ?_, ?_⟩
    · rw [mvPolynomialEqCoeff_29]
      exact hj
    · rw [mvPolynomialEqCoeff_29, mvPolynomialEqCoeff_29, mul_div_cancel₀ _ hj]
  have hEncodeBoundDistinct : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 hStrict.symm ((Valuation.zero_iff _).1 hva.symm)
  refine strictInProof_5 O strict D x a hx0 (hva.trans_lt hlt) ?_ hStrictIdentity
  refine strictInProof_4 simple matrixInProof_15 O strict D (x - a) (R.map fun y => y - a) hEncodeBoundDistinct ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact hminImpl_2 y hy
  · rw [← hSubgroupEqProd]
    refine strictCoeff O strict D subgroupInProof_8 i j fun _ hj => ?_
    have hmem := (IntermediateField.adjoin K₀ {a}).div_mem (logMax_19 i) (logMax_19 j)
    obtain ⟨hri, hReflectEqNatDegreeReflectLe⟩ := isIntegralLtN hai hMinpolyIdentity_14 hmem
    exact ih (G^[5] b) hBernoulliEqBernoulli'EqZeroOfOdd hD' _ (hsr i j (mem_support_iff.1 hj)) hri (by omega)

theorem liftCondition_40 : LiftCondition_106 := by
  intro simple matrixInProof_15 isOpenMemTarget G G' hJImpl bGt oneLeExpExp hminImpl E _ O g γ _ c hO hc strict D hD x hx hxs
  have hG : ValuationCondition G := hJImpl.1
  have hxi : IsIntegral (gen c) x := hx.isIntegral
  have hN := (hminImpl E g γ c x hc hxs hx).1
  refine strictGen simple matrixInProof_15 isOpenMemTarget hG bGt oneLeExpExp hminImpl E O hO c hc strict D (G g) g le_rfl
    (strictInProof_2 ?_ hD) x hxs hxi hN
  rw [← Function.iterate_mul]
  calc G^[5 * G g] g ≤ jump G g := by
        refine hG.powLeJump_2 ?_
        refine hG.up (hG.mulLeMax (i := 2) (le_trans (by norm_num) (hG.powBoundInProof_7 g))
          (hG.powLeSize (i := 1) (by norm_num) le_rfl)) (by norm_num)
    _ ≤ G' g := by simpa using hJImpl.2 g

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl

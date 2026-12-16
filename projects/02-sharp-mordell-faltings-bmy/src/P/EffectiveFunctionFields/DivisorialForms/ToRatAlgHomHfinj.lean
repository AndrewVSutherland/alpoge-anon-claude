import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality


namespace toRatAlgHomHfinj

theorem algOfSize_14 {K L τ : Type} [CommRing K] [CommRing L] (φ : K →+* L)
    (hφ : Function.Injective φ) {g : ℕ} {y : τ → K} {x : K}
    (h : AlgOfSize g (φ ∘ y) (φ x)) : AlgOfSize g y x := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  refine ⟨H, hH0, boundedDegree_138, hφ ?_⟩
  have e : (fun o : Option τ => o.elim (φ x) (φ ∘ y)) =
      φ ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← hH, e]
  exact DFunLike.congr_fun
    (MvPolynomial.comp_aeval (R := ℤ) (f := fun o : Option τ => o.elim x y) φ.toIntAlgHom) H

theorem algOfSize {K τ : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K}
    {x : K} (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  exact ⟨H, hH0, (boundedDegree_2 (Option τ) Empty g g' H 0).1 hg boundedDegree_138, hH⟩

theorem aevalEqRange_3 {K σ : Type} [CommRing K] (z : σ → K) (r : K)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim r z) R =
      (optionEquivLeft ℤ σ R).eval₂ (aeval z).toRingHom r := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem algOfSizeGtAlgebraMap_2 {K : Type} [CommRing K] {n b : ℕ} (z : Fin n → K)
    (W : Polynomial (MvPolynomial (Fin n) ℤ)) (hW : W.Monic) (hb : NatDegreeBoundedDegreeCondition b W) (r : K)
    (hr : W.eval₂ (aeval z).toRingHom r = 0) : AlgOfSize (2 * b + 1) z r := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, depInProof_132⟩ :=
    boundedDegree_2 (Fin n) Empty b b 0 0
  refine ⟨(optionEquivLeft ℤ (Fin n)).symm W, ?_, ?_, ?_⟩
  · simpa using hW.ne_zero
  · exact depInProof_132 _ (by simpa using hb)
  · rw [aevalEqRange_3]; simpa using hr

theorem algOfSize_10 {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (z : Fin n → K)
    (l : Fin n) : AlgOfSize 2 z (z l) := by
  obtain ⟨-, -, h3, -, -, -, -⟩ := boundedDegree_2 (Option (Fin n)) Empty 1 1 0 0
  obtain ⟨-, -, -, -, h5, -⟩ := boundedDegree_2 (Option (Fin n)) Empty 1 1 (X (some l)) 0
  obtain ⟨-, -, -, -, -, h6Impl, -⟩ := boundedDegree_2 (Option (Fin n)) Empty 1 1 (X none) (-X (some l))
  refine ⟨X none - X (some l), ?_, ?_, ?_⟩
  · rw [sub_ne_zero]; intro h
    exact Option.some_ne_none l (MvPolynomial.X_injective h).symm
  · rw [sub_eq_add_neg]; exact h6Impl (h3 _) (h5 (h3 _))
  · simp

theorem boundedDegreeMvPolynomial_16 (m j : ℕ) :
    Bounded (j + m.choose j) (MvPolynomial.esymm (Fin m) ℤ j) := by
  obtain ⟨-, -, h3, -, -, -, -, -, -, -, -, -, h13, -⟩ := boundedDegree_2 (Fin m) (Fin m) 1 0 0 0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hValuation_2, -⟩ :=
    boundedDegree_2 (Fin m) (Finset (Fin m)) j 0 0 0
  have hprodImpl : ∀ t ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      Bounded j (∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) := by
    intro t ht
    have hc := (Finset.mem_powersetCard.mp ht).2
    simpa [hc] using (h13 t (fun i => X i) (fun i _ => h3 i)).2
  have := (hValuation_2 _ (fun t => ∏ i ∈ t, (X i : MvPolynomial (Fin m) ℤ)) hprodImpl).1
  simpa [MvPolynomial.esymm, Finset.card_powersetCard] using this

theorem algOfSizeCoeff (G : ℕ → ℕ) (toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) (EB : FieldCharZeroCharZeroQuotData) (p : Polynomial EB.K)
    (hp : p.Monic) (hsplit : p.roots.card = p.natDegree) (b M g2 : ℕ)
    (oneLeExpExp : ∀ r ∈ p.roots, AlgOfSize b EB.y r) (hdegImpl : p.natDegree ≤ M) (hb : b ≤ g2)
    (hM : M + 2 ^ M ≤ g2) (k : ℕ) (hk : k ≤ p.natDegree) :
    AlgOfSize (G g2) EB.y (p.coeff k) := by
  have hvImpl := Polynomial.coeff_eq_esymm_roots_of_card hsplit hk
  rw [hp.leadingCoeff, one_mul] at hvImpl
  set j := p.natDegree - k with hJInvEqPow
  have hj : j ≤ M := by omega
  set R := p.roots
  let v : Fin R.toList.length → EB.K := R.toList.get
  have hv' : R.esymm j = aeval v (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Fin.univ_val_map, List.ofFn_get,
      Multiset.coe_toList]
  have hlen : R.toList.length = p.natDegree := by rw [Multiset.length_toList, hsplit]
  have hvs : ∀ i, AlgOfSize g2 EB.y (v i) := fun i =>
    algOfSize hb (oneLeExpExp _ (Multiset.mem_toList.mp (List.get_mem _ _)))
  have hB : Bounded g2 (MvPolynomial.esymm (Fin R.toList.length) ℤ j) := by
    have h1 := boundedDegreeMvPolynomial_16 R.toList.length j
    have h2 := Nat.choose_le_two_pow R.toList.length j
    have h3 : 2 ^ R.toList.length ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (boundedDegree_2 _ Empty _ g2 _ 0).1 (by omega) h1
  have hB1 : Bounded g2 (1 : MvPolynomial (Fin R.toList.length) ℤ) := by
    have := (boundedDegree_2 (Fin R.toList.length) Empty g2 0 0 0).2.2.2.1 1
      (by simpa using Nat.one_le_two_pow)
    simpa using this
  refine (toSInProof EB g2 (Fin R.toList.length)).1 v _ hvs ?_
  rcases neg_one_pow_eq_or EB.K j with h1 | h1
  · refine ⟨_, 1, hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, hvImpl, h1, one_mul, hv']
  · refine ⟨_, 1, (boundedDegree_2 _ Empty g2 0 _ 0).2.2.2.2.1 hB, hB1, by simp, ?_⟩
    rw [map_one, one_mul, hvImpl, h1, neg_one_mul, hv', map_neg]

end toRatAlgHomHfinj


theorem toRatAlgHomHfinj : LiftSubmoduleConditionCondition := by
  intro esymmInProof G G' liftInProof_39 hL leMaxRight s n X Y ι hι hS
  obtain ⟨-, toSInProof, -⟩ := hL
  have filterInProof_55 := liftInProof_39.1
  obtain ⟨y, W, ⟨maximalIdealValuation_2, hWyImpl, -, hgen⟩, hsizeInProof_2, -⟩ := leMaxRight s Y.K n Y.τ hS
  let f : X.K →ₐ[ℚ] Y.K := ι.toRatAlgHom
  have hfinj : Function.Injective f := ι.injective
  let L : IntermediateField ℚ Y.K := f.fieldRange
  have hfτ : ∀ l, f (X.τ l) = Y.τ l := fun l => congrFun hι l
  have hGenEqIntermediateField_2 : gen Y.τ ≤ L := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨l, rfl⟩; exact ⟨X.τ l, hfτ l⟩)
  let subfieldInProof_4 := gen Y.τ
  let K : IntermediateField subfieldInProof_4 Y.K := IntermediateField.extendScalars hGenEqIntermediateField_2
  let toOverBaseChange : MvPolynomial (Fin n) ℤ →+* subfieldInProof_4 :=
    (aeval fun i => (⟨Y.τ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : subfieldInProof_4)).toRingHom
  have hConstantCoeffEqZero : (algebraMap subfieldInProof_4 Y.K).comp toOverBaseChange = (aeval Y.τ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [toOverBaseChange]
    · intro i; simp [toOverBaseChange]
  have hy0 : Polynomial.aeval y (W.map toOverBaseChange) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hConstantCoeffEqZero]; exact hWyImpl
  have hint : IsIntegral subfieldInProof_4 y := ⟨W.map toOverBaseChange, maximalIdealValuation_2.map toOverBaseChange, by rwa [Polynomial.aeval_def] at hy0⟩
  have hprim : IntermediateField.adjoin subfieldInProof_4 {y} = ⊤ := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, ← hgen]
    congr 1
    ext x; simp [Option.exists, eq_comm]
  have := IntermediateField.adjoin.finiteDimensional hint
  have : FiniteDimensional subfieldInProof_4 Y.K :=
    LinearEquiv.finiteDimensional
      ((IntermediateField.equivOfEq hprim).trans IntermediateField.topEquiv).toLinearEquiv
  have hCoeffsIdentity := IntermediateField.adjoin_minpoly_coeff_of_exists_primitive_element subfieldInProof_4 hprim K
  have hIsIntegralEqIntermediateField : IsIntegral K y := hint.tower_top
  set g := (minpoly K y).map (algebraMap K Y.K) with hg
  set M := (minpoly K y).natDegree with hM
  have hNatDegreeMapOfLeadingCoeffNeZero : g.natDegree = M := by simp [g, M, Polynomial.natDegree_map]
  let c : Fin (M + 1) → Y.K := fun k => g.coeff k
  have hcKImpl : ∀ k, c k ∈ K := fun k => by simp [c, g, Polynomial.coeff_map]
  have hKc : IntermediateField.adjoin subfieldInProof_4 (Set.range c) = K := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨k, rfl⟩; exact hcKImpl k
    · rw [← hCoeffsIdentity]; apply IntermediateField.adjoin.mono
      intro a ha
      obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.mp ha
      have : k ≤ M := hNatDegreeMapOfLeadingCoeffNeZero ▸ Polynomial.le_natDegree_of_mem_supp k hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have hLc : L = IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) := by
    rw [← IntermediateField.adjoin_adjoin_left, hKc]; rfl
  have hpre : ∀ k, ∃ x, f x = c k := fun k => hcKImpl k
  choose pre hpre using hpre
  let w : Fin (n + (M + 1)) → X.K := Fin.append X.τ pre
  let E := AlgebraicClosure Y.K
  let e : Y.K →+* E := algebraMap Y.K E
  let EB : FieldCharZeroCharZeroQuotData := ⟨E, Fin n, e ∘ Y.τ, Y.basis.1.map' (f := e.toRatAlgHom) e.injective⟩
  let AlgEtaleCoordinatesCondition : Polynomial E := W.map (aeval (e ∘ Y.τ)).toRingHom
  have withTopInProof_5 : AlgEtaleCoordinatesCondition.Monic := maximalIdealValuation_2.map _
  have hdvd : g.map e ∣ AlgEtaleCoordinatesCondition := by
    have h1 : minpoly K y ∣ (W.map toOverBaseChange).map (algebraMap subfieldInProof_4 K) :=
      (minpoly.dvd_map_of_isScalarTower subfieldInProof_4 K y).trans
        (Polynomial.map_dvd _ (minpoly.dvd subfieldInProof_4 y hy0))
    have h2 := Polynomial.map_dvd e (Polynomial.map_dvd (algebraMap K Y.K) h1)
    have h3 : ((((W.map toOverBaseChange).map (algebraMap subfieldInProof_4 K)).map (algebraMap K Y.K)).map e) = AlgEtaleCoordinatesCondition := by
      simp only [Polynomial.map_map, AlgEtaleCoordinatesCondition]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp [toOverBaseChange, e]
    rwa [h3] at h2
  have hgEImpl : (g.map e).Monic := ((minpoly.monic hIsIntegralEqIntermediateField).map _).map _
  have hsplit : (g.map e).roots.card = (g.map e).natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _)
  have hSupportIdentity_2 : (g.map e).natDegree = M := by rw [Polynomial.natDegree_map, hNatDegreeMapOfLeadingCoeffNeZero]
  have hle : (g.map e).roots ≤ AlgEtaleCoordinatesCondition.roots := Polynomial.roots.le_of_dvd withTopInProof_5.ne_zero hdvd
  have hMle : M ≤ G s := by
    have a1 := Multiset.card_le_card hle
    have a2 := Polynomial.card_roots' AlgEtaleCoordinatesCondition
    have a3 : AlgEtaleCoordinatesCondition.natDegree ≤ W.natDegree := Polynomial.natDegree_map_le
    have a4Impl := hsizeInProof_2.1
    omega
  have oneLeExpExp : ∀ r ∈ (g.map e).roots, AlgOfSize (2 * G s + 1) EB.y r := by
    intro r hr
    have hr' : AlgEtaleCoordinatesCondition.IsRoot r := (Polynomial.mem_roots withTopInProof_5.ne_zero).mp (Multiset.mem_of_le hle hr)
    apply toRatAlgHomHfinj.algOfSizeGtAlgebraMap_2 (e ∘ Y.τ) W maximalIdealValuation_2 hsizeInProof_2 r
    have := hr'.eq_zero
    rwa [Polynomial.eval_map] at this
  obtain ⟨BinaryPolynomialImpl, hP2⟩ : ∃ BinaryPolynomialImpl, 2 ^ G s = BinaryPolynomialImpl := ⟨_, rfl⟩
  obtain ⟨g2, hMulIdentity_126⟩ : ∃ g2, g2 = 2 * G s + 1 + BinaryPolynomialImpl := ⟨_, rfl⟩
  have hg2 : G g2 ≤ G' s := by
    have b1Impl : G s ≤ G^[1] s := le_rfl
    have b2Impl : 2 ≤ G^[1] s := by
      have := filterInProof_55.addBound_4 s; simp only [Function.iterate_one]; omega
    have b3Impl : 2 * G s ≤ G^[2] s := filterInProof_55.mulLeMax b2Impl b1Impl
    have b4Impl : 1 ≤ G^[2] s := filterInProof_55.up (by omega : 1 ≤ G^[1] s) (by norm_num)
    have pointSubmoduleLePow : 2 * G s + 1 ≤ G^[3] s := filterInProof_55.add_memInProof b3Impl b4Impl
    have phiInProof : BinaryPolynomialImpl ≤ G^[3] s := hP2 ▸ filterInProof_55.up (filterInProof_55.powLeExp b1Impl) (by norm_num)
    have phiInProof_2 : g2 ≤ G^[4] s := hMulIdentity_126 ▸ filterInProof_55.add_memInProof pointSubmoduleLePow phiInProof
    exact liftInProof_39.le (filterInProof_55.powBoundInProof_4 phiInProof_2) (by norm_num)
  have hcoefImpl : ∀ k, AlgOfSize (G' s) X.τ (pre k) := by
    intro k
    have hk : (k : ℕ) ≤ (g.map e).natDegree := by rw [hSupportIdentity_2]; omega
    have hGoodIdentity : 2 ^ M ≤ BinaryPolynomialImpl := hP2 ▸ Nat.pow_le_pow_right (by norm_num) hMle
    have hE : AlgOfSize (G g2) EB.y ((g.map e).coeff k) :=
      toRatAlgHomHfinj.algOfSizeCoeff G toSInProof EB _ hgEImpl hsplit (2 * G s + 1) M g2 oneLeExpExp hSupportIdentity_2.le
        (by omega) (hMulIdentity_126 ▸ Nat.add_le_add (by omega) hGoodIdentity) k hk
    rw [Polynomial.coeff_map] at hE
    have hY : AlgOfSize (G g2) Y.τ (c k) := toRatAlgHomHfinj.algOfSize_14 e e.injective hE
    rw [← hpre k, ← hι] at hY
    exact toRatAlgHomHfinj.algOfSize hg2
      (toRatAlgHomHfinj.algOfSize_14 ι ι.injective hY)
  have hsG : s ≤ G s := (filterInProof_55.valuationStrictBound_2 s).le
  have liftInProof_38 : 2 * G s + 1 ≤ G' s := le_trans (by omega) (le_trans (filterInProof_55.valuationStrictBound_2 g2).le hg2)
  refine ⟨X.basis.1, by have := hS.2.1; omega, n + (M + 1), by have := hS.2.1; omega, w, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun l => ?_) (fun k => ?_) i
    · have h2 := filterInProof_55.addBound_4 s
      simpa [w] using toRatAlgHomHfinj.algOfSize (g' := G' s) (by omega)
        (toRatAlgHomHfinj.algOfSize_10 X.τ l)
    · simpa [w] using hcoefImpl k
  · rw [eq_top_iff]; intro x _
    have hx : f x ∈ L := ⟨x, rfl⟩
    rw [hLc] at hx
    have hsub :
        IntermediateField.adjoin ℚ (Set.range Y.τ ∪ Set.range c) ≤ (gen w).map f := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
      · exact ⟨X.τ l,
          IntermediateField.subset_adjoin _ _ ⟨Fin.castAdd _ l, by simp [w]⟩, hfτ l⟩
      · exact ⟨pre k,
          IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd _ k, by simp [w]⟩, hpre k⟩
    obtain ⟨z, hz, hzx⟩ := hsub hx
    rwa [← hfinj hzx]

end Arithmetic.MilnorWood.Cone

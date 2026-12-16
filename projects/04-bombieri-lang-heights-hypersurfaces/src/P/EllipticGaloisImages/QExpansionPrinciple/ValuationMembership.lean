module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt
public import P.EllipticGaloisImages.FrickeFunctions.PrimeZModCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
public import P.EllipticGaloisImages.QExpansionPrinciple.UpperHalfPlaneIdentity
public import P.EllipticGaloisImages.FrickeFunctions.ModularFormDenomEq

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma zModEqOne_3 (p : ℕ) (γ : SL(2, ℤ)) :
    γ.1.map ((↑) : ℤ → ZMod p) * (γ⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 ∧
      (γ⁻¹).1.map ((↑) : ℤ → ZMod p) * γ.1.map ((↑) : ℤ → ZMod p) = 1 := by
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B = 1 →
      A.map ((↑) : ℤ → ZMod p) * B.map ((↑) : ℤ → ZMod p) = 1 := by
    intro A B h
    have := congrArg (Int.castRingHom (ZMod p)).mapMatrix h
    simpa [map_mul, RingHom.mapMatrix_apply] using this
  refine ⟨key _ _ ?_, key _ _ ?_⟩
  · rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  · rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

private lemma zModAdjugate_2 (withTopInProof_6 : PrimeZModCondition_2) (k : Fin 3) (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (τ : ℍ) :
    periodPair_2 k p a (γ • τ) = periodPair_2 k p (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ := by
  have h := withTopInProof_6 k p γ (((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a) τ
  rwa [Matrix.mulVec_mulVec, (zModEqOne_3 p γ).1, Matrix.one_mulVec] at h

private def equivPerm_27 {p : ℕ} (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)) (h₁ : M' * M = 1)
    (h₂ : M * M' = 1) : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0} where
  toFun i := ⟨M *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₁, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  invFun i := ⟨M' *ᵥ i.1, fun h => i.2 (by
    rw [← Matrix.one_mulVec i.1, ← h₂, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero])⟩
  left_inv i := Subtype.ext (by
    change M' *ᵥ (M *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec])
  right_inv i := Subtype.ext (by
    change M *ᵥ (M' *ᵥ i.1) = i.1
    rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec])

private lemma cIdentity_4 {c : ℕ} (hc : c = 0 ∨ c = 1728) : modularFormDiscriminant (upperHalfPlane c) = c := by
  rcases hc with rfl | rfl
  · have h : upperHalfPlane 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [upperHalfPlane, UpperHalfPlane.ρ]
    rw [h, upperHalfPlaneEqZero]
    simp
  · have h : upperHalfPlane 1728 = UpperHalfPlane.I := by simp [upperHalfPlane]
    rw [h, upperHalfPlaneIdentity]
    norm_num

private lemma valueEqZero_688 (p : ℕ) (τ : ℍ) : periodPairWeierstrassP p 0 τ = 0 := by
  simp [periodPairWeierstrassP, elimCexp, PeriodPair.weierstrassP_zero]

private lemma isIntegralInProof_14 (p : ℕ) [Fact p.Prime] {z : ℂ}
    (hz : z ∈ subringInProof_6 p) : IsIntegral ℚ z := by
  have hζ : IsIntegral ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    have h : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    rw [h]
    exact isIntegral_one
  have hle : subringInProof_6 p ≤ (integralClosure ℚ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma isIntegralInProof_31 {Q : Polynomial ℂ} (hQ : Q.Monic)
    (hc : ∀ n, IsIntegral ℚ (Q.coeff n)) {x : ℂ} (hx : Q.eval x = 0) : IsIntegral ℚ x := by
  have hl : Q ∈ Polynomial.lifts (algebraMap (integralClosure ℚ ℂ) ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hQ
  have h : IsIntegral (integralClosure ℚ ℂ) x :=
    ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩
  exact isIntegral_trans x h

private lemma isIntegralInProof_86 (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (hAddLeS : IdealEquivCondition)
    (p : ℕ) [Fact p.Prime] {τ₀ : ℍ} (hj : IsIntegral ℚ (modularFormDiscriminant τ₀)) (k : Fin 3)
    (v : Fin 2 → ZMod p) : IsIntegral ℚ (periodPair_2 k p v τ₀) := by
  by_cases hvImpl : v = 0
  · subst hvImpl
    have h : periodPair_2 k p 0 τ₀ = 0 := by fin_cases k <;> simp [periodPair_2, valueEqZero_688]
    rw [h]
    exact isIntegral_zero
  let F : {v : Fin 2 → ZMod p // v ≠ 0} → ℍ → ℂ := fun i τ =>
    corollariesInProof_2 k p * periodPair_2 k p i.1 τ
  have hβ : ∀ i : {v : Fin 2 → ZMod p // v ≠ 0}, ∃ β : ℕ → ℂ,
      (∀ n, β n ∈ subringInProof_6 p) ∧ MDiffHasSumCondition p p (F i) β := fun i => withTopInProof_5 k p i.1 i.2
  choose β hSubringMembership_2 hNotMemEraseIdentity using hβ
  have permInProof_11 : ∀ γ : SL(2, ℤ), ∃ e : Equiv.Perm {v : Fin 2 → ZMod p // v ≠ 0},
      ∀ i (τ : ℍ), F i (γ • τ) = F (e i) τ := by
    intro γ
    obtain ⟨h₁, h₂⟩ := zModEqOne_3 p γ
    refine ⟨equivPerm_27 _ _ h₁ h₂, fun i τ => ?_⟩
    simp only [F, equivPerm_27, Equiv.coe_fn_mk]
    rw [zModAdjugate_2 withTopInProof_6]
  have hsym := hAddLeS (subringInProof_6 p) ⊤ {v : Fin 2 → ZMod p // v ≠ 0} F p p
    (fun i n => ⟨β i n, hSubringMembership_2 i n⟩) (Fact.out : p.Prime).pos permInProof_11 (fun _ _ => Submodule.mem_top)
    (fun i τ => (hNotMemEraseIdentity i).2 τ)
  set s := Finset.univ.val.map fun i => F i τ₀ with hs
  have hesymm : ∀ m, IsIntegral ℚ (s.esymm m) := by
    intro m
    obtain ⟨P, -, -, hP⟩ := hsym m
    rw [hP τ₀, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem (integralClosure ℚ ℂ) fun n _ => ?_
    exact Subalgebra.mul_mem _ (isIntegralInProof_14 p (P.coeff n).2)
      (Subalgebra.pow_mem _ hj _)
  have oneLeExpExp : IsIntegral ℚ (F ⟨v, hvImpl⟩ τ₀) := by
    refine isIntegralInProof_31 (Q := (s.map fun a => Polynomial.X - Polynomial.C a).prod)
      (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C a)
      (fun n => ?_) ?_
    · by_cases hn : n ≤ Multiset.card s
      · rw [Multiset.prod_X_sub_C_coeff s hn]
        exact (isIntegral_one.neg.pow _).mul (hesymm _)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]; omega)]
        exact isIntegral_zero
    · refine Polynomial.isRoot_of_mem_roots ?_
      rw [Polynomial.roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  have hm : (corollariesInProof_2 k p : ℂ) ≠ 0 := by
    simp [corollariesInProof_2, (Fact.out : p.Prime).ne_zero]
  have h : periodPair_2 k p v τ₀ = ((corollariesInProof_2 k p : ℚ)⁻¹ : ℚ) • F ⟨v, hvImpl⟩ τ₀ := by
    rw [Rat.smul_def]
    simp only [F]
    push_cast
    field_simp
  rw [h]
  exact oneLeExpExp.smul _

private lemma powMembership_40 {V : Set ℂ} (hV : V.Finite) {n : ℕ} (hn : 0 < n) :
    {y : ℂ | y ^ n ∈ V}.Finite := by
  refine (hV.biUnion fun z _ => (Polynomial.nthRoots n z).toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  exact ⟨y ^ n, hy, (Polynomial.mem_nthRoots hn).2 rfl⟩

private lemma powIdentity_277 {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728) (hJImpl : periodPair_7 τ = c)
    (p : ℕ) (a b : Fin 2 → ZMod p) :
    periodPair_9 p a b τ = 0 ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 2 = periodPair_2 1 p a τ ∧ y₂ ^ 2 = periodPair_2 1 p b τ ∧
        periodPair_9 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 4)) ∨
      (∃ y₁ y₂ : ℂ, y₁ ^ 3 = periodPair_2 2 p a τ ∧ y₂ ^ 3 = periodPair_2 2 p b τ ∧
        periodPair_9 p a b τ = (y₁ - y₂) ^ 12 * (1 / 1728 ^ 2)) := by
  have hPeriodPairIdentity_2 : periodPair_5 τ = (periodPair_6 τ ^ 3 - periodPair_8 τ ^ 2) / 1728 := rfl
  have hR : periodPair_9 p a b τ = (periodPairWeierstrassP p a τ - periodPairWeierstrassP p b τ) ^ 12 / periodPair_5 τ ^ 2 := rfl
  have h1 : periodPair_2 1 p a τ = periodPair_6 τ ^ 2 * periodPairWeierstrassP p a τ ^ 2 / periodPair_5 τ := rfl
  have h1Impl : periodPair_2 1 p b τ = periodPair_6 τ ^ 2 * periodPairWeierstrassP p b τ ^ 2 / periodPair_5 τ := rfl
  have h2 : periodPair_2 2 p a τ = periodPair_8 τ * periodPairWeierstrassP p a τ ^ 3 / periodPair_5 τ := rfl
  have h2' : periodPair_2 2 p b τ = periodPair_8 τ * periodPairWeierstrassP p b τ ^ 3 / periodPair_5 τ := rfl
  have hJ' : periodPair_6 τ ^ 3 / periodPair_5 τ = c := hJImpl
  generalize periodPair_5 τ = D at hPeriodPairIdentity_2 hR h1 h1Impl h2 h2' hJ'
  generalize periodPair_6 τ = C₄ at hPeriodPairIdentity_2 h1 h1Impl hJ'
  generalize periodPair_8 τ = C₆ at hPeriodPairIdentity_2 h2 h2'
  generalize periodPairWeierstrassP p a τ = xa at hR h1 h2
  generalize periodPairWeierstrassP p b τ = submoduleInProof_41 at hR h1Impl h2'
  rw [hR, h1, h1Impl, h2, h2']
  by_cases hD : D = 0
  · left
    simp [hD]
  rcases hc with rfl | rfl
  · have hValueNonneg_45 : C₄ = 0 := by simpa [hD] using hJ'
    have hValueNonneg_59 : C₆ ^ 2 = -1728 * D := by
      rw [hPeriodPairIdentity_2, hValueNonneg_45]
      ring
    have hHesymm : C₆ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination hValueNonneg_59 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₆) (by norm_num : 0 < 3)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD hHesymm
    right; right
    refine ⟨xa / s, submoduleInProof_41 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow,    show s ^ 12 = (s ^ 3) ^ 4 by ring, hs]
      field_simp
      rw [show C₆ ^ 4 = (C₆ ^    2) ^ 2 by ring, hValueNonneg_59]
      ring
  · have h3 : C₄ ^ 3 = 1728 * D := by
      field_simp at hJ'
      push_cast at hJ'
      linear_combination hJ'
    have hValueNonneg_59 : C₆ = 0 := by
      have h : C₆ ^ 2 = 0 := by
        linear_combination 1728 * hPeriodPairIdentity_2 + h3
      exact pow_eq_zero_iff (by norm_num) |>.1 h
    have hValueNonneg_45 : C₄ ≠ 0 := by
      rintro rfl
      apply hD
      linear_combination -h3 / 1728
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (D / C₄ ^ 2) (by norm_num : 0 < 2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num), eq_comm, div_eq_zero_iff] at hs
      exact hs.elim hD fun h => hValueNonneg_45 (pow_eq_zero_iff (by norm_num) |>.1 h)
    right; left
    refine ⟨xa / s, submoduleInProof_41 / s, ?_, ?_, ?_⟩
    · rw [div_pow, hs]
      field_simp
    · rw [div_pow, hs]
      field_simp
    · rw [← sub_div, div_pow, show s ^ 12 = (s ^ 2) ^ 6 by ring, hs]
      field_simp
      rw [show C₄ ^ 12 = (C₄ ^ 3) ^ 4 by ring, h3]
      ring

theorem zModMembership_2 (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (hBallMembership_2 : PrimeZModCondition_3)
    (withTopInProof_4 : SubringMulActionCondition) (hAddLeS : IdealEquivCondition) (hJImpl : PeriodPairCondition) (p : ℕ) [Fact p.Prime] {c : ℕ}
    (hc : c = 0 ∨ c = 1728) :
    ∃ S : Set ℂ, S.Finite ∧ (∀ s ∈ S, IsAlgebraic ℚ s) ∧ ∀ (γ : SL(2, ℤ)) (k : Fin 3)
      (a b : Fin 2 → ZMod p), periodPair_2 k p a (γ • upperHalfPlane c) ∈ S ∧
        periodPair_9 p a b (γ • upperHalfPlane c) ∈ S := by
  have hj : modularFormDiscriminant (upperHalfPlane c) = c := cIdentity_4 hc
  have hCardLeCardIdentity : IsIntegral ℚ (modularFormDiscriminant (upperHalfPlane c)) := by
    rw [hj, ← map_natCast (algebraMap ℚ ℂ)]
    exact isIntegral_algebraMap
  have hint : ∀ k v, IsIntegral ℚ (periodPair_2 k p v (upperHalfPlane c)) :=
    isIntegralInProof_86 withTopInProof_6 withTopInProof_5 hAddLeS p hCardLeCardIdentity
  set V : Set ℂ := Set.range fun q : Fin 3 × (Fin 2 → ZMod p) =>
    periodPair_2 q.1 p q.2 (upperHalfPlane c) with hV
  have hVfImpl : V.Finite := Set.finite_range _
  have hFilterIdentity : ∀ z ∈ V, IsIntegral ℚ z := by
    rintro _ ⟨q, rfl⟩
    exact hint q.1 q.2
  have hmemV : ∀ (γ : SL(2, ℤ)) k a, periodPair_2 k p a (γ • upperHalfPlane c) ∈ V := fun γ k a =>
    ⟨(k, ((γ⁻¹).1.map ((↑) : ℤ → ZMod p)) *ᵥ a), (zModAdjugate_2 withTopInProof_6 k p γ a _).symm⟩
  let D : ℕ → ℂ → Set ℂ := fun n r => (fun y : ℂ × ℂ => (y.1 - y.2) ^ 12 * r) ''
    ({y : ℂ | y ^ n ∈ V} ×ˢ {y : ℂ | y ^ n ∈ V})
  have hDf : ∀ n r, 0 < n → (D n r).Finite := fun n r hn =>
    ((powMembership_40 hVfImpl hn).prod (powMembership_40 hVfImpl hn)).image _
  have hDi : ∀ n r, 0 < n → IsIntegral ℚ r → ∀ z ∈ D n r, IsIntegral ℚ z := by
    rintro n r hn hr _ ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    exact ((((hFilterIdentity _ hy₁).of_pow hn).sub ((hFilterIdentity _ hy₂).of_pow hn)).pow 12).mul hr
  have hr : ∀ m : ℕ, IsIntegral ℚ (1 / 1728 ^ m : ℂ) := fun m => by
    have h := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := 1 / 1728 ^ m)
    simpa using h
  refine ⟨V ∪ D 2 (1 / 1728 ^ 4) ∪ D 3 (1 / 1728 ^ 2) ∪ {0}, ?_, ?_, ?_⟩
  · exact ((hVfImpl.union (hDf 2 _ (by norm_num))).union (hDf 3 _ (by norm_num))).union
      (Set.finite_singleton 0)
  · rintro s (((hs | hs) | hs) | hs)
    · exact (hFilterIdentity s hs).isAlgebraic
    · exact (hDi 2 _ (by norm_num) (hr 4) s hs).isAlgebraic
    · exact (hDi 3 _ (by norm_num) (hr 2) s hs).isAlgebraic
    · rw [Set.mem_singleton_iff.1 hs]
      exact isAlgebraic_zero
  · intro γ k a b
    refine ⟨Or.inl (Or.inl (Or.inl (hmemV γ k a))), ?_⟩
    have hMvPolynomialNeZero_2 : periodPair_7 (γ • upperHalfPlane c) = c := by rw [hJImpl, modularFormDenomEq, hj]
    rcases powIdentity_277 hc hMvPolynomialNeZero_2 p a b with h | ⟨y₁, y₂, h₁, h₂, h⟩ | ⟨y₁, y₂, h₁, h₂, h⟩
    · exact Or.inr h
    · refine Or.inl (Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩))
      · change y₁ ^ 2 ∈ V
        rw [h₁]
        exact hmemV γ 1 a
      · change y₂ ^ 2 ∈ V
        rw [h₂]
        exact hmemV γ 1 b
    · refine Or.inl (Or.inr ⟨(y₁, y₂), ⟨?_, ?_⟩, h.symm⟩)
      · change y₁ ^ 3 ∈ V
        rw [h₁]
        exact hmemV γ 2 a
      · change y₂ ^ 3 ∈ V
        rw [h₂]
        exact hmemV γ 2 b

theorem valuationMembership_2 {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (S : Set ℂ) (hS : S.Finite) (hIsRatBound : ∀ s ∈ S, IsAlgebraic ℚ s) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), S ⊆ K ∧
      VAddCondition ι w K hK v' := by
  set E : IntermediateField ℚ ℂ := ι.toRatAlgHom.fieldRange ⊔ IntermediateField.adjoin ℚ S with hE
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ ι.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField ι.toRatAlgHom).toLinearEquiv
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun s hs => (hIsRatBound s hs).isIntegral
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup _ _
  have : NumberField E := ⟨⟩
  have hLeSupLeftIdentity : ∀ x : L, ι x ∈ E := fun x => le_sup_left (a := ι.toRatAlgHom.fieldRange) ⟨x, rfl⟩
  let _ : Algebra L E := (ι.codRestrict E hLeSupLeftIdentity).toAlgebra
  have := w.isMaximal
  obtain ⟨Q, isMaximalInProof_12, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  let W : HeightOneSpectrum (𝓞 E) := ⟨Q, isMaximalInProof_12.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have coeEvalRingHom : AsIdealComapCondition W w := hQl.over.symm
  have he : 0 < asIdealRamificationIdx (F := L) W := W.asIdeal.ramificationIdx_pos (𝓞 L)
  set e := asIdealRamificationIdx (F := L) W with measurableEquivPiFinSuccAbove
  set c : ℝ≥0 := 2 ^ ((e : ℝ)⁻¹) with hc
  have hc1 : 1 < c := NNReal.one_lt_rpow (by norm_num) (by positivity)
  have hc0 : c ≠ 0 := (zero_lt_one.trans hc1).ne'
  let submoduleZMod_6 : Valuation E ℝ≥0 := (W.valuation E).map (WithZeroMulInt.toNNReal hc0)
    (WithZeroMulInt.toNNReal_strictMono hc1).monotone
  let g : E.toSubfield →+* E := RingHom.id E
  refine ⟨E.toSubfield, hLeSupLeftIdentity, submoduleZMod_6.comap g, fun s hs => le_sup_right (a := ι.toRatAlgHom.fieldRange)
    (IntermediateField.subset_adjoin ℚ S hs), ?_⟩
  intro x hx
  have hy : W.valuation E (algebraMap L E x) ≠ 0 := by simp [hx]
  change WithZeroMulInt.toNNReal hc0 (W.valuation E (algebraMap L E x)) = _
  rw [WithZeroMulInt.toNNReal_neg_apply hc0 hy]
  have differentiableOnEqExp : (WithZero.unzero hy).toAdd = WithZero.log (W.valuation E (algebraMap L E x)) := by
    conv_rhs => rw [← WithZero.coe_unzero hy]
    rfl
  have hordImpl : WithZero.log (W.valuation E (algebraMap L E x)) = -vAdd W (algebraMap L E x) := by
    simp [vAdd]
  rw [differentiableOnEqExp, hordImpl, vAddIdentity coeEvalRingHom x, hc, ← NNReal.rpow_intCast, ← NNReal.rpow_mul,
    ← NNReal.rpow_intCast]
  congr 1
  have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  rfl

end Corollaries

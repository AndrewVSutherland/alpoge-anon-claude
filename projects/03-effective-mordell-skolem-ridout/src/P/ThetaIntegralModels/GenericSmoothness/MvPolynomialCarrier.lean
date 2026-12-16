module
public import P.ThetaIntegralModels.GenericSmoothness.ANeAlgebraMap
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace AwayLocalizationTheory

universe w

open MvPolynomial

section Factorisation

variable {A σ : Type*} [CommRing A] [Finite σ]

noncomputable def finsuppFiniteOfDegreeLe (σ : Type*) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).toFinset

lemma sumIff_6 {n : ℕ} {m : σ →₀ ℕ} :
    m ∈ finsuppFiniteOfDegreeLe σ n ↔ (m.sum fun _ e => e) ≤ n := by
  simp only [finsuppFiniteOfDegreeLe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rfl

abbrev SideCarrier (σ : Type*) [Finite σ] (n : ℕ) : Type _ :=
  finsuppFiniteOfDegreeLe σ n ⊕ finsuppFiniteOfDegreeLe σ n

noncomputable def mvPolynomialInProof_996 (A σ : Type*) [CommRing A] [Finite σ] (n : ℕ)
    (side : finsuppFiniteOfDegreeLe σ n → SideCarrier σ n) : MvPolynomial σ (MvPolynomial (SideCarrier σ n) A) :=
  ∑ m : finsuppFiniteOfDegreeLe σ n, monomial (m : σ →₀ ℕ) (X (side m))

open Classical in
lemma mvPolynomialEqSide (n : ℕ) (side : finsuppFiniteOfDegreeLe σ n → SideCarrier σ n) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_996 A σ n side).coeff m = if h : m ∈ finsuppFiniteOfDegreeLe σ n then X (side ⟨m, h⟩) else 0 := by
  classical
  simp only [mvPolynomialInProof_996, coeff_sum, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right_iff]
      exact fun e => (hb (Subtype.ext e)).elim
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right_iff]
    rintro rfl
    exact (h b.2).elim

omit [Finite σ] in
lemma algebraMapLeTotalDegree {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

lemma mvPolynomialLeN_2 (n : ℕ) (side : finsuppFiniteOfDegreeLe σ n → SideCarrier σ n) :
    (mvPolynomialInProof_996 A σ n side).totalDegree ≤ n := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  exact (totalDegree_monomial_le _ _).trans (sumIff_6.1 m.2)

noncomputable def idealMvPolynomial_58 (F : MvPolynomial σ A) (n : ℕ) :
    Ideal (MvPolynomial (SideCarrier σ n) A) :=
  Ideal.span (Set.range fun m =>
    (mvPolynomialInProof_996 A σ n Sum.inl * mvPolynomialInProof_996 A σ n Sum.inr - map C F).coeff m)

abbrev MvPolynomialCarrier_8 (F : MvPolynomial σ A) (n : ℕ) : Type _ :=
  MvPolynomial (SideCarrier σ n) A ⧸ idealMvPolynomial_58 F n

lemma mulEqAlgebraMap_8 {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A) (n : ℕ)
    (φ : MvPolynomialCarrier_8 F n →ₐ[A] K) :
    ∃ G H : MvPolynomial σ K, G * H = map (algebraMap A K) F ∧ G.totalDegree ≤ n ∧
      H.totalDegree ≤ n := by
  set ψ : MvPolynomial (SideCarrier σ n) A →+* K :=
    (φ.comp (Ideal.Quotient.mkₐ A (idealMvPolynomial_58 F n))).toRingHom
  refine ⟨map ψ (mvPolynomialInProof_996 A σ n Sum.inl), map ψ (mvPolynomialInProof_996 A σ n Sum.inr), ?_,
    (algebraMapLeTotalDegree _ _).trans (mvPolynomialLeN_2 _ _),
    (algebraMapLeTotalDegree _ _).trans (mvPolynomialLeN_2 _ _)⟩
  have hMvPolynomialEqAlgebraMap : ψ.comp C = algebraMap A K := by
    ext a
    exact (φ.comp (Ideal.Quotient.mkₐ A (idealMvPolynomial_58 F n))).commutes a
  rw [← sub_eq_zero, ← map_mul, ← hMvPolynomialEqAlgebraMap, ← map_map, ← map_sub]
  ext m
  rw [coeff_map]
  have hm : (mvPolynomialInProof_996 A σ n Sum.inl * mvPolynomialInProof_996 A σ n Sum.inr - map C F).coeff m ∈
      idealMvPolynomial_58 F n := Ideal.subset_span ⟨m, rfl⟩
  change φ (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.2 hm, map_zero]
  simp

lemma mvPolynomialAevalMap {K : Type*} [CommRing K] [Algebra A K] (F : MvPolynomial σ A)
    (n : ℕ) (G H : MvPolynomial σ K) (hGH : G * H = map (algebraMap A K) F)
    (hG : G.totalDegree ≤ n) (hH : H.totalDegree ≤ n) :
    Nonempty (MvPolynomialCarrier_8 F n →ₐ[A] K) := by
  classical
  set ψ : MvPolynomial (SideCarrier σ n) A →ₐ[A] K :=
    aeval (Sum.elim (fun m => G.coeff (m : σ →₀ ℕ)) (fun m => H.coeff (m : σ →₀ ℕ)))
  have key : ∀ (P : MvPolynomial σ K) (side : finsuppFiniteOfDegreeLe σ n → SideCarrier σ n),
      P.totalDegree ≤ n → (∀ m, ψ (X (side m)) = P.coeff (m : σ →₀ ℕ)) →
      map ψ.toRingHom (mvPolynomialInProof_996 A σ n side) = P := by
    intro P side hP hCardBound_12
    ext m
    rw [coeff_map, mvPolynomialEqSide]
    split_ifs with h
    · exact hCardBound_12 _
    · symm
      by_contra hNeInProof
      exact h (sumIff_6.2 ((le_totalDegree (mem_support_iff.2 hNeInProof)).trans hP))
  have hKeyIdentity_7 := key G Sum.inl hG fun m => by simp [ψ]
  have hKeyIdentity_9 := key H Sum.inr hH fun m => by simp [ψ]
  have hMvPolynomialEqAlgebraMap : ψ.toRingHom.comp C = algebraMap A K := by
    ext a
    simp
  refine ⟨Ideal.Quotient.liftₐ _ ψ fun x hx => ?_⟩
  have hle : idealMvPolynomial_58 F n ≤ RingHom.ker ψ.toRingHom := by
    refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_
    rintro _ ⟨m, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, map_sub, map_mul, hKeyIdentity_7, hKeyIdentity_9, map_map,
      hMvPolynomialEqAlgebraMap, hGH, sub_self]
    simp
  exact hle hx

end Factorisation

lemma totalDegreeEqZero_8 {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : IsUnit P) : P.totalDegree = 0 :=
  (isUnit_iff_totalDegree_of_isReduced.1 h).2

lemma notIsUnit_3 {K σ : Type*} [Field K] {P : MvPolynomial σ K}
    (h : 0 < P.totalDegree) : ¬IsUnit P := fun hu => by
  rw [totalDegreeEqZero_8 hu] at h
  exact h.false

lemma isUnitInProof_29 {K σ : Type*} [Field K] {P : MvPolynomial σ K} (h0 : P ≠ 0)
    (h : P.totalDegree = 0) : IsUnit P := by
  rw [totalDegree_eq_zero_iff_eq_C] at h
  rw [h] at h0 ⊢
  exact (Ne.isUnit fun hc => h0 (by rw [hc, C_0])).map C

lemma totalDegreeIdentity_10 {A σ K : Type*} [CommRing A] [Field K] (f : A →+* K)
    (F : MvPolynomial σ A) (m : σ →₀ ℕ) (hm : (m.sum fun _ e => e) = F.totalDegree)
    (hc : f (F.coeff m) ≠ 0) : (map f F).totalDegree = F.totalDegree :=
  le_antisymm (algebraMapLeTotalDegree f F)
    (hm ▸ le_totalDegree (mem_support_iff.2 (by rwa [coeff_map])))

theorem aNeAlgebraMap_4 {A σ : Type*} (Ω : Type*) [CommRing A] [Finite σ] [Field Ω]
    [IsAlgClosed Ω] [Algebra A Ω] [FaithfulSMul A Ω] (F : MvPolynomial σ A)
    (hF : Irreducible (MvPolynomial.map (algebraMap A Ω) F)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      Irreducible (MvPolynomial.map (algebraMap A k) F) := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective A Ω
  set d := F.totalDegree with hd
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact hF.ne_zero (map_zero _)
  obtain ⟨m, isHomogeneousGt, hm⟩ := Finset.exists_mem_eq_sup F.support (support_nonempty.2 hF0)
    (fun s => s.sum fun _ e => e)
  have hmdImpl : (m.sum fun _ e => e) = d := hm.symm
  set c := F.coeff m
  have hc : c ≠ 0 := mem_support_iff.1 isHomogeneousGt
  have hAlgebraMapNeMapZero_3 : algebraMap A Ω c ≠ 0 := fun h => hc (hinj (by rw [h, map_zero]))
  have hAlgebraMapIdentity_120 : (map (algebraMap A Ω) F).totalDegree = d := totalDegreeIdentity_10 _ F m hmdImpl hAlgebraMapNeMapZero_3
  have hd1Impl : 0 < d := by
    rw [← hAlgebraMapIdentity_120, Nat.pos_iff_ne_zero]
    exact fun h => hF.not_isUnit (isUnitInProof_29 hF.ne_zero h)
  have hempty : IsEmpty (MvPolynomialCarrier_8 F (d - 1) →ₐ[A] Ω) := by
    refine ⟨fun φ => ?_⟩
    obtain ⟨G, H, hGH, hG, hH⟩ := mulEqAlgebraMap_8 F (d - 1) φ
    have hG0Impl : G ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, zero_mul])
    have hH0 : H ≠ 0 := by rintro rfl; exact hF.ne_zero (by rw [← hGH, mul_zero])
    have hsum := totalDegree_mul_of_isDomain hG0Impl hH0
    rw [hGH, hAlgebraMapIdentity_120] at hsum
    rcases hF.isUnit_or_isUnit hGH.symm with hu | hu <;>
      · rw [totalDegreeEqZero_8 hu] at hsum
        omega
  obtain ⟨a₁, ha₁, hSide_40⟩ := aNeAlgebraMap_3 A
    (MvPolynomialCarrier_8 F (d - 1)) Ω hempty
  refine ⟨c * a₁, fun h => ?_, fun k _ _ hk => ?_⟩
  · have := congrArg (algebraMap A Ω) h
    rw [map_mul, map_zero] at this
    exact mul_ne_zero hAlgebraMapNeMapZero_3 (fun h' => ha₁ (hinj (by rw [h', map_zero]))) this
  rw [map_mul] at hk
  have hTotalDegreeLePow : algebraMap A k c ≠ 0 := left_ne_zero_of_mul hk
  have hAlgebraMapNeRightNeZeroOfMul : algebraMap A k a₁ ≠ 0 := right_ne_zero_of_mul hk
  have hdk : (map (algebraMap A k) F).totalDegree = d := totalDegreeIdentity_10 _ F m hmdImpl hTotalDegreeLePow
  have hP0 : map (algebraMap A k) F ≠ 0 := by
    intro h
    rw [h, totalDegree_zero] at hdk
    omega
  refine ⟨notIsUnit_3 (hdk ▸ hd1Impl), fun G H hGH => ?_⟩
  by_contra hNeInProof
  rw [not_or] at hNeInProof
  have hG0Impl : G ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, zero_mul])
  have hH0 : H ≠ 0 := by rintro rfl; exact hP0 (by rw [hGH, mul_zero])
  have hsum := totalDegree_mul_of_isDomain hG0Impl hH0
  rw [← hGH, hdk] at hsum
  have hMatrixIdentity_2 : G.totalDegree ≠ 0 := fun h => hNeInProof.1 (isUnitInProof_29 hG0Impl h)
  have realInProof_46 : H.totalDegree ≠ 0 := fun h => hNeInProof.2 (isUnitInProof_29 hH0 h)
  obtain ⟨φ⟩ := mvPolynomialAevalMap F (d - 1) G H hGH.symm (by omega) (by omega)
  apply hAlgebraMapNeRightNeZeroOfMul
  rw [← φ.commutes, hSide_40, map_zero]

end AwayLocalizationTheory

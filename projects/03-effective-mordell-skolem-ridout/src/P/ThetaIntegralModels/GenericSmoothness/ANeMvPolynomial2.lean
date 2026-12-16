module
public import P.ThetaIntegralModels.GenericSmoothness.MvPolynomialAeval3
public import P.ThetaIntegralModels.GenericSmoothness.ANeMvPolynomial

@[expose] public section

namespace AwayLocalizationTheory

variable {A K H : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K] [CharZero K]
  [Algebra A K] [IsFractionRing A K] [CommRing H] [IsDomain H] [Algebra K H] [Algebra A H]
  [IsScalarTower A K H]

theorem aNeMvPolynomial_2 {C ι : Type*} [CommRing C] [Algebra A C]
    [Fintype ι] [DecidableEq ι] (φ : C →ₐ[A] H) (hφ : Function.Injective φ)
    (s : Set C) (hfin : s.Finite) (hgen : Algebra.adjoin A s = ⊤) (t : C) (t' : H)
    (ht : φ t * t' = 1) (x : ι → C) (d : ι → Derivation K H H) (w : H)
    (hw : w ∈ Algebra.adjoin K (insert t' (φ '' s)))
    (hdetImpl : w * (Matrix.of fun a j ↦ d a (φ (x j))).det = 1)
    (hs : ∀ y ∈ s, ∀ a, d a (φ y) ∈ Algebra.adjoin K (insert t' (φ '' s)))
    (htrImpl : Algebra.trdeg A C ≤ Fintype.card ι) :
    ∃ a : A, a ≠ 0 ∧ (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap A C a * t)) (x i)) :
        MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A C a * t)).toRingHom.Etale := by
  classical
  set C' := Algebra.adjoin K (insert t' (φ '' s)) with hC'
  have hAdjoinEqBy : ∀ c, φ c ∈ C' := by
    intro c
    have hc : c ∈ Algebra.adjoin A s := hgen ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A K H]
      exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hdmem : ∀ a c, d a (φ c) ∈ C' := by
    intro a c
    have hc : c ∈ Algebra.adjoin A s := hgen ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem y hy => exact hs y hy a
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply A K H, Derivation.map_algebraMap]
      exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz =>
      rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hAdjoinEqBy y) hz) (mul_mem (hAdjoinEqBy z) hy)
  have hdet' : ∀ M : Matrix ι ι H, (∀ i j, M i j ∈ C') → M.det ∈ C' := by
    intro M hM
    rw [Matrix.det_apply']
    exact Subalgebra.sum_mem _ fun σ _ ↦ mul_mem (intCast_mem _ _)
      (Subalgebra.prod_mem _ fun i _ ↦ hM _ _)
  refine aNeMvPolynomial φ hφ s hfin hgen t t' ht x d w hw hdetImpl ?_ htrImpl
  intro y _ i
  refine hdet' _ fun a j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa [Matrix.updateCol_self] using hdmem a y
  · simpa [Matrix.updateCol_ne hj] using hdmem a (x j)

private lemma wMemIdeal_2 {S : Type*} [CommRing S] {v w : S} (hvw : v ∣ w) :
    w ∈ (Ideal.span (Set.range fun _ : Unit ↦ v)).radical := by
  refine Ideal.le_radical ?_
  rw [Set.range_const, Ideal.mem_span_singleton]
  exact hvw

theorem aNeMvPolynomial_4 {R C ι σ Φ : Type*} [CommRing R] [CommRing C]
    [Algebra A R] [Algebra A C] [Algebra R C] [IsScalarTower A R C]
    [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Finite Φ]
    (φ : C →ₐ[A] H) (hφ : Function.Injective φ) (injectiveAlgebraMap_27 : Function.Injective (algebraMap R C))
    (matrixInProof_54 : Set R) (matrixInProof_970 : matrixInProof_54.Finite) (hAdjoinEqTop_7 : Algebra.adjoin A matrixInProof_54 = ⊤)
    (intermediateFieldSubmatrix : Set C) (hdmemInProof_2 : intermediateFieldSubmatrix.Finite) (hgenericPt : Algebra.adjoin A intermediateFieldSubmatrix = ⊤)
    (t : R) (W : Φ → R) (ht : t ∈ (Ideal.span (Set.range W)).radical) (f : Φ → ι → R)
    (u : C) (x : σ → C) (W' : Φ → H) (hW' : ∀ l, φ (algebraMap R C (W l)) * W' l = 1)
    (u' : H) (hu' : φ u * u' = 1)
    (E : Φ → ι → Derivation K H H) (δ : σ → Derivation K H H)
    (algebraMapInProof_166 : ∀ l i j, E l i (φ (algebraMap R C (f l j))) = if i = j then 1 else 0)
    (hAlgebraMapMembership : ∀ l i, ∀ y ∈ matrixInProof_54, E l i (φ (algebraMap R C y)) ∈
      Algebra.adjoin K (insert (W' l) ((fun r ↦ φ (algebraMap R C r)) '' matrixInProof_54)))
    (hECImpl : ∀ l i, ∀ y ∈ intermediateFieldSubmatrix, E l i (φ y) ∈ Algebra.adjoin K (insert (W' l * u') (φ '' intermediateFieldSubmatrix)))
    (algebraMapInProof_163 : ∀ j r, δ j (φ (algebraMap R C r)) = 0)
    (hdmemInProof : ∀ i j, δ i (φ (x j)) = if i = j then 1 else 0)
    (hMem_35 : ∀ l j, ∀ y ∈ intermediateFieldSubmatrix, δ j (φ y) ∈ Algebra.adjoin K (insert (W' l * u') (φ '' intermediateFieldSubmatrix)))
    (hTrdegLeCard_2 : Algebra.trdeg A R ≤ Fintype.card ι)
    (hTrdegLeCard : Algebra.trdeg A C ≤ (Fintype.card ι + Fintype.card σ : ℕ)) :
    ∃ a : A, a ≠ 0 ∧
      (∀ l, (MvPolynomial.aeval
        (fun i ↦ algebraMap R (Localization.Away (algebraMap A R a * W l)) (f l i)) :
        MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A R a * W l)).toRingHom.Etale) ∧
      Algebra.Smooth A (Localization.Away (algebraMap A R a * t)) ∧
      (MvPolynomial.aeval
        (fun i ↦ algebraMap C (Localization.Away (algebraMap R C (algebraMap A R a * t) * u)) (x i)) :
        MvPolynomial σ R →ₐ[R]
          Localization.Away (algebraMap R C (algebraMap A R a * t) * u)).toRingHom.Etale := by
  classical
  have := Fintype.ofFinite Φ
  have hR : ∀ l, ∃ a : A, a ≠ 0 ∧ (MvPolynomial.aeval
      (fun i ↦ algebraMap R (Localization.Away (algebraMap A R a * W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A R a * W l)).toRingHom.Etale := by
    intro l
    refine aNeMvPolynomial_2 (K := K) (φ.comp (IsScalarTower.toAlgHom A R C))
      (hφ.comp injectiveAlgebraMap_27) matrixInProof_54 matrixInProof_970 hAdjoinEqTop_7 (W l) (W' l) (hW' l) (f l) (E l) 1 (one_mem _) ?_ ?_ hTrdegLeCard_2
    · rw [one_mul]
      convert Matrix.det_one (n := ι) (R := H)
      ext i j
      simp [algebraMapInProof_166, Matrix.one_apply]
    · intro y hy i
      exact hAlgebraMapMembership l i y hy
  have hC : ∀ l, ∃ b : A, b ≠ 0 ∧ (MvPolynomial.aeval
      (fun i ↦ algebraMap C (Localization.Away (algebraMap A C b * (algebraMap R C (W l) * u)))
        (Sum.elim (fun i ↦ algebraMap R C (f l i)) x i)) :
      MvPolynomial (ι ⊕ σ) A →ₐ[A]
        Localization.Away (algebraMap A C b * (algebraMap R C (W l) * u))).toRingHom.Etale := by
    intro l
    refine aNeMvPolynomial_2 (K := K) φ hφ intermediateFieldSubmatrix hdmemInProof_2 hgenericPt
      (algebraMap R C (W l) * u) (W' l * u') ?_ _ (Sum.elim (E l) δ) 1 (one_mem _) ?_ ?_ ?_
    · rw [map_mul, mul_mul_mul_comm, hW', hu', one_mul]
    · rw [one_mul]
      have hM : (Matrix.of fun a j ↦ Sum.elim (E l) δ a
          (φ (Sum.elim (fun i ↦ algebraMap R C (f l i)) x j))) =
          Matrix.fromBlocks 1 (Matrix.of fun i j ↦ E l i (φ (x j))) 0 1 := by
        ext (a | a) (j | j) <;> simp [algebraMapInProof_166, algebraMapInProof_163, hdmemInProof, Matrix.one_apply]
      rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
    · rintro y hy (i | j)
      · exact hECImpl l i y hy
      · exact hMem_35 l j y hy
    · rwa [Fintype.card_sum]
  choose a ha hRLeA using hR
  choose b hb sizesInProof_6 using hC
  set c : A := ∏ l, a l * b l with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ mul_ne_zero (ha l) (hb l)
  have hac : ∀ l, a l ∣ c := fun l ↦
    (dvd_mul_right (a l) (b l)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have hbc : ∀ l, b l ∣ c := fun l ↦
    (dvd_mul_left (b l) (a l)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  have houseCoeff : ∀ l, (MvPolynomial.aeval
      (fun i ↦ algebraMap R (Localization.Away (algebraMap A R c * W l)) (f l i)) :
      MvPolynomial ι A →ₐ[A] Localization.Away (algebraMap A R c * W l)).toRingHom.Etale := by
    intro l
    refine mvPolynomialAeval_13 (f l) (fun _ : Unit ↦ algebraMap A R (a l) * W l) _
      (wMemIdeal_2 (mul_dvd_mul_right (map_dvd _ (hac l)) _)) fun _ ↦ hRLeA l
  have htc : algebraMap A R c * t ∈
      (Ideal.span (Set.range fun l ↦ algebraMap A R c * W l)).radical := by
    obtain ⟨n, hn⟩ := ht
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hn
    refine ⟨n + 1, ?_⟩
    have h1 : algebraMap A R c * t ^ n ∈
        Ideal.span (Set.range fun l ↦ algebraMap A R c * W l) := by
      rw [← hg, Finset.mul_sum]
      refine Ideal.sum_mem _ fun l _ ↦ ?_
      rw [mul_left_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)
    have h2 : (algebraMap A R c * t) ^ (n + 1) = (algebraMap A R c ^ n * t) *
        (algebraMap A R c * t ^ n) := by ring
    rw [h2]
    exact Ideal.mul_mem_left _ _ h1
  refine ⟨c, hc0, houseCoeff, ?_, ?_⟩
  · exact smoothLocalization _ _ htc fun l ↦ smoothInProof_2 (B := A) _ (houseCoeff l)
  · refine mvPolynomialAeval_26 (A := A) _ _ htc f u x houseCoeff fun l ↦ ?_
    refine mvPolynomialAeval_13 _
      (fun _ : Unit ↦ algebraMap A C (b l) * (algebraMap R C (W l) * u)) _ ?_ fun _ ↦ sizesInProof_6 l
    refine wMemIdeal_2 ?_
    rw [map_mul, ← mul_assoc, ← IsScalarTower.algebraMap_apply]
    exact mul_dvd_mul_right (mul_dvd_mul_right (map_dvd _ (hbc l)) _) _

end AwayLocalizationTheory

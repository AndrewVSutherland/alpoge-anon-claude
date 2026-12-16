module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.DiophantineApplications.SuperellipticHeights.LogarithmicRadicalLeLogIdeal
public import P.DiophantineApplications.SuperellipticHeights.LogBound
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum2
public import P.DiophantineApplications.SuperellipticHeights.AevalEqIntermediateField
public import P.DiophantineApplications.SuperellipticHeights.LogBound2
public import P.DiophantineApplications.SuperellipticHeights.ValuationLeOne
public import P.DiophantineApplications.SuperellipticHeights.NumberFieldExistsNatLeMulHeight

@[expose] public section

namespace NatMulToCompTheory

open NumberField IsDedekindDomain Module Polynomial AbcStatement Corollaries IntermediateField

private noncomputable def arithmeticInProof_113 (d n : ℕ) : ℝ :=
  2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)

private theorem valueNonneg_377 (d n : ℕ) : 0 ≤ arithmeticInProof_113 d n := by
  unfold arithmeticInProof_113
  positivity

private theorem logNonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem abcStatementLeLog_5 {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field Ω] [Algebra F Ω] (φ : F →+* K) (ι : K →+* Ω) (hι : ι.comp φ = algebraMap F Ω)
    {f : F[X]} (hf : f ≠ 0) {n : ℕ} (hfnImpl : f.natDegree ≤ n) {x : K} (hx : aeval (ι x) f = 0) :
    ht x ≤ (n + 2) * (1 + rangeNatDegree_4 f) := by
  let : Algebra F K := φ.toAlgebra
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, RingHom.algebraMap_toAlgebra, hι, ← aeval_def, hx]
  have hxg : aeval x (f * C f.leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hxf, zero_mul]
  have h1 := logBound_60 (monic_mul_leadingCoeff_inv hf) hxg
  have houseNonneg : ∀ i, 0 ≤ ht (f.coeff i) := fun i => valueNonneg_2 _
  have hS0 : 0 ≤ rangeNatDegree_4 f := Finset.sum_nonneg fun i _ => houseNonneg i
  have hlead : ht f.leadingCoeff ≤ rangeNatDegree_4 f :=
    Finset.single_le_sum (fun i _ => houseNonneg i) (Finset.self_mem_range_succ _)
  have h2 : rangeNatDegree_4 (f * C f.leadingCoeff⁻¹) ≤
      rangeNatDegree_4 f + (f.natDegree + 1) * ht f.leadingCoeff := by
    unfold rangeNatDegree_4
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f * C f.leadingCoeff⁻¹).coeff i)
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (ht (f.coeff i) + ht f.leadingCoeff) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coeff_mul_C]
          calc ht (f.coeff i * f.leadingCoeff⁻¹) ≤ ht (f.coeff i) + ht f.leadingCoeff⁻¹ :=
                mulLeAdd_2 _ _
            _ = ht (f.coeff i) + ht f.leadingCoeff := by rw [unfoldLogHeightEq]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hdegImpl : (f.natDegree : ℝ) + 1 ≤ n + 1 := by
    have : (f.natDegree : ℝ) ≤ n := by exact_mod_cast hfnImpl
    linarith
  have hAlgebraMapNeZero : 0 ≤ ht f.leadingCoeff := valueNonneg_2 _
  have h3 : (f.natDegree + 1 : ℝ) * ht f.leadingCoeff ≤ (n + 1) * rangeNatDegree_4 f :=
    mul_le_mul hdegImpl hlead hAlgebraMapNeZero (by positivity)
  have differentiableOnEqExp : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private theorem instNumberFieldAdjoin {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {α : Ω} (hα : IsIntegral K α) : NumberField K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have : CharZero K⟮α⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮α⟯).injective
  have : FiniteDimensional ℚ K⟮α⟯ := Module.Finite.trans K K⟮α⟯
  exact ⟨⟩

private theorem adjoinEqIntermediateField_2 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (α : Ω) :
    adjoin K ({AdjoinSimple.gen K α} : Set K⟮α⟯) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]

private theorem finrankLeLog_8 (hD : NumberFieldIntermediateField_2) {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) {g : K[X]} (hg : g ≠ 0) (hgn : g.natDegree ≤ n)
    {α : Ω} (hα : aeval α g = 0) [NumberField K⟮α⟯] (hFinrankLeFactorial : finrank ℚ K ≤ d * n ^ 2)
    (hFinrankIdentity : ht (AdjoinSimple.gen K α) ≤ (n + 2) * (1 + S)) :
    finrank K K⟮α⟯ ≤ n ∧
      Real.log |(discr K⟮α⟯ : ℝ)| ≤ n * Real.log |(discr K : ℝ)| + arithmeticInProof_113 d n * (1 + S) := by
  have hint : IsIntegral K α := (show IsAlgebraic K α from ⟨g, hg, hα⟩).isIntegral
  have hm : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd K α hα) hg).trans hgn
  refine ⟨hm, ?_⟩
  have h := hD K K⟮α⟯ (AdjoinSimple.gen K α) (adjoinEqIntermediateField_2 α)
  have hD0 := logNonneg K
  have listHeightLog : 0 ≤ ht (AdjoinSimple.gen K α) := valueNonneg_2 _
  have hMultiplicityEqBy : (finrank K K⟮α⟯ : ℝ) ≤ n := by exact_mod_cast hm
  have hdR : (finrank ℚ K : ℝ) ≤ d * n ^ 2 := by exact_mod_cast hFinrankLeFactorial
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd0Impl : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : (1 : ℝ) ≤ 1 + S := by linarith
  have key : (d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1 ≤
      ((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S) := by
    have e : (d * (n : ℝ) ^ 2 * n + 1) * ((n + 2) * (1 + S)) =
        (d * n ^ 3 + 1) * ((n : ℝ) + 2) * (1 + S) := by ring
    rw [e]
    nlinarith
  calc Real.log |(discr K⟮α⟯ : ℝ)|
      ≤ finrank K K⟮α⟯ * Real.log |(discr K : ℝ)| +
          2 * finrank ℚ K * (finrank K K⟮α⟯ : ℝ) ^ 2 *
            ((finrank ℚ K * finrank K K⟮α⟯ + 1) * ht (AdjoinSimple.gen K α) + 1) := h
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * ((d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1) := by
        gcongr
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * (((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S)) := by
        gcongr
    _ = n * Real.log |(discr K : ℝ)| + arithmeticInProof_113 d n * (1 + S) := by
        unfold arithmeticInProof_113
        ring

private theorem mulDistinct_24 (hD : NumberFieldIntermediateField_2) (d n : ℕ) : ∃ C : ℝ,
    C = (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmeticInProof_113 d n + (n + 2) ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ rootSetNcard (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤ C * (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ C * (1 + rangeNatDegree_4 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmeticInProof_113 d n + (n + 2), rfl,
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (valueNonneg_377 d n)))
      (by positivity), ?_⟩
  intro F _ _ hd f hfnImpl hcountImpl _
  have hf : f ≠ 0 := by
    rintro rfl
    unfold rootSetNcard at hcountImpl
    rw [rootSet_zero, Set.ncard_empty, natDegree_zero] at hcountImpl
    split_ifs at hcountImpl <;> omega
  have hS : 0 ≤ rangeNatDegree_4 f := Finset.sum_nonneg fun i _ => valueNonneg_2 _
  obtain ⟨a, ha, P, Q, hPQ, hdist⟩ : ∃ a : Fin 3 → AlgebraicClosure F, (∀ i, aeval (a i) f = 0) ∧
      ∃ P Q : Fin 3 → AlgebraicClosure F,
        (∀ i, (Q i = 1 ∧ P i = a i) ∨ (P i = 1 ∧ Q i = 0 ∧ f.natDegree < n)) ∧
        ∀ i j, i ≠ j → P i * Q j - P j * Q i ≠ 0 := by
    have hfin : (f.rootSet (AlgebraicClosure F)).Finite := rootSet_finite f _
    have hmem : ∀ x ∈ f.rootSet (AlgebraicClosure F), aeval x f = 0 :=
      fun x hx => (mem_rootSet.1 hx).2
    unfold rootSetNcard at hcountImpl
    by_cases h3 : 2 < (f.rootSet (AlgebraicClosure F)).ncard
    · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 h3
      refine ⟨![x, y, z], ?_, ![x, y, z], fun _ => 1, fun i => Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy, hmem z hz]
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [sub_eq_zero, hxy.symm, hxz.symm, hyz.symm]
    · have hlt : f.natDegree < n := by
        by_contra h
        simp only [h, ↓reduceIte, add_zero] at hcountImpl
        omega
      have h2 : 1 < (f.rootSet (AlgebraicClosure F)).ncard := by
        simp only [hlt, ↓reduceIte] at hcountImpl
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 h2
      refine ⟨![x, y, x], ?_, ![x, y, 1], ![1, 1, 0], ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy]
      · intro i
        fin_cases i <;> simp [hlt]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero, hxy.symm]
  have hn : 1 ≤ n := (natDegree_pos_of_aeval_root hf (ha 0)
    (fun x hx => (algebraMap F (AlgebraicClosure F)).injective (by rw [hx, map_zero]))).trans_le hfnImpl
  have hint : ∀ i, IsIntegral F (a i) :=
    fun i => (show IsAlgebraic F (a i) from ⟨f, hf, ha i⟩).isIntegral
  have hdn : ∀ k : ℕ, k ≤ 2 → d * n ^ k ≤ d * n ^ 2 := fun k hk =>
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn hk)
  set K₁ : IntermediateField F (AlgebraicClosure F) := F⟮a 0⟯
  have : NumberField K₁ := instNumberFieldAdjoin (hint 0)
  set g₁ : K₁[X] := f.map (algebraMap F K₁) with hg₁
  have hPolynomialDistinct_7 : g₁ ≠ 0 := Polynomial.map_ne_zero hf
  have hNatDegreeEqNatDegreeMap_4 : g₁.natDegree ≤ n := by rw [hg₁, natDegree_map]; exact hfnImpl
  have hAevalEqAevalMapAlgebraMap : ∀ i, aeval (a i) g₁ = 0 := fun i => by rw [hg₁, aeval_map_algebraMap]; exact ha i
  set K₂ : IntermediateField K₁ (AlgebraicClosure F) := adjoin K₁ {a 1}
  have : NumberField K₂ := instNumberFieldAdjoin (IsIntegral.tower_top (A := K₁) (hint 1))
  set g₂ : K₂[X] := g₁.map (algebraMap K₁ K₂) with hg₂
  have hPolynomialDistinct_10 : g₂ ≠ 0 := Polynomial.map_ne_zero hPolynomialDistinct_7
  have hNatDegreeEqNatDegreeMap_3 : g₂.natDegree ≤ n := by rw [hg₂, natDegree_map]; exact hNatDegreeEqNatDegreeMap_4
  have hAevalEqAevalMapAlgebraMap_2 : ∀ i, aeval (a i) g₂ = 0 := fun i => by rw [hg₂, aeval_map_algebraMap]; exact hAevalEqAevalMapAlgebraMap i
  set K₃ : IntermediateField K₂ (AlgebraicClosure F) := adjoin K₂ {a 2}
  have : NumberField K₃ :=
    instNumberFieldAdjoin (IsIntegral.tower_top (A := K₂) (IsIntegral.tower_top (A := K₁) (hint 2)))
  let φ₁ : F →+* K₁ := algebraMap F K₁
  let φ₂ : F →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let φ₃ : F →+* K₃ := (algebraMap K₂ K₃).comp φ₂
  have hφ₁ : (algebraMap K₁ (AlgebraicClosure F)).comp φ₁ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hφ₂ : (algebraMap K₂ (AlgebraicClosure F)).comp φ₂ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hAlgebraMapIdentity_211 : (algebraMap K₃ (AlgebraicClosure F)).comp φ₃ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hFinrankIdentity : ∀ {K : Type} [Field K] [NumberField K] (φ : F →+* K) (ι : K →+* AlgebraicClosure F),
      ι.comp φ = algebraMap F (AlgebraicClosure F) → ∀ x : K, (∃ i, ι x = a i) →
        ht x ≤ (n + 2) * (1 + rangeNatDegree_4 f) := by
    rintro K _ _ φ ι hι x ⟨i, hx⟩
    exact abcStatementLeLog_5 φ ι hι hf hfnImpl (by rw [hx]; exact ha i)
  obtain ⟨hm₁, hPowBound_73⟩ := finrankLeLog_8 (d := d) hD hS hf hfnImpl (ha 0) (by rw [hd]; simpa using hdn 0 (by norm_num))
    (hFinrankIdentity φ₁ _ hφ₁ _ ⟨0, AdjoinSimple.algebraMap_gen F (a 0)⟩)
  have hd₁ : finrank ℚ K₁ ≤ d * n := by
    rw [← Module.finrank_mul_finrank ℚ F K₁, hd]
    exact Nat.mul_le_mul_left d hm₁
  obtain ⟨hm₂, hPowBound_75⟩ := finrankLeLog_8 (d := d) hD hS hPolynomialDistinct_7 hNatDegreeEqNatDegreeMap_4 (hAevalEqAevalMapAlgebraMap 1)
    (hd₁.trans (by simpa using hdn 1 (by norm_num)))
    (hFinrankIdentity φ₂ _ hφ₂ _ ⟨1, AdjoinSimple.algebraMap_gen K₁ (a 1)⟩)
  have hd₂ : finrank ℚ K₂ ≤ d * n ^ 2 := by
    have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hd₁ hm₂
  obtain ⟨hMulIdentity_18, hValueNonnegIdentity⟩ := finrankLeLog_8 (d := d) hD hS hPolynomialDistinct_10 hNatDegreeEqNatDegreeMap_3 (hAevalEqAevalMapAlgebraMap_2 2) hd₂
    (hFinrankIdentity φ₃ _ hAlgebraMapIdentity_211 _ ⟨2, AdjoinSimple.algebraMap_gen K₂ (a 2)⟩)
  have hd₃ : finrank ℚ K₃ ≤ d * n ^ 3 := by
    have : Module.Free K₂ K₃ := Module.Free.of_divisionRing K₂ K₃
    rw [← Module.finrank_mul_finrank ℚ K₂ K₃, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul hd₂ hMulIdentity_18
  have hmem : ∀ i, a i ∈ K₃ := by
    intro i
    fin_cases i
    · exact K₃.algebraMap_mem ⟨a 0, K₂.algebraMap_mem ⟨a 0, mem_adjoin_simple_self F (a 0)⟩⟩
    · exact K₃.algebraMap_mem ⟨a 1, mem_adjoin_simple_self K₁ (a 1)⟩
    · exact mem_adjoin_simple_self K₂ (a 2)
  have hMvPolynomialIdentity_4 : ∀ i, P i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨-, h⟩ | ⟨h, -, -⟩ <;> rw [h]
    · exact hmem i
    · exact K₃.one_mem
  have hQmem : ∀ i, Q i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact K₃.one_mem
    · exact K₃.zero_mem
  have hE := valueNonneg_377 d n
  have hn0Impl : (0 : ℝ) ≤ n := n.cast_nonneg
  have hC : (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmeticInProof_113 d n + (n + 2) := by
    have : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * arithmeticInProof_113 d n := mul_nonneg (by positivity) hE
    nlinarith [pow_nonneg hn0Impl 3]
  refine ⟨K₃, inferInstance, inferInstance, φ₃.toAlgebra, fun i => ⟨P i, hMvPolynomialIdentity_4 i⟩,
    fun i => ⟨Q i, hQmem i⟩, hd₃, ?_, ?_, ?_, ?_⟩
  · have h0 := logNonneg F
    have e₂ := hPowBound_75.trans (add_le_add (mul_le_mul_of_nonneg_left hPowBound_73 hn0Impl) le_rfl)
    have e₃ := hValueNonnegIdentity.trans (add_le_add (mul_le_mul_of_nonneg_left e₂ hn0Impl) le_rfl)
    refine e₃.trans (le_of_sub_nonneg ?_)
    have key : ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmeticInProof_113 d n + (n + 2)) *
          (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)|) -
        (n * (n * (n * Real.log |(discr F : ℝ)| + arithmeticInProof_113 d n * (1 + rangeNatDegree_4 f)) +
          arithmeticInProof_113 d n * (1 + rangeNatDegree_4 f)) + arithmeticInProof_113 d n * (1 + rangeNatDegree_4 f)) =
        (n : ℝ) ^ 3 * (1 + rangeNatDegree_4 f) +
          ((n : ℝ) ^ 2 + n + 1) * arithmeticInProof_113 d n * Real.log |(discr F : ℝ)| +
          (n + 2) * (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)|) := by
      ring
    rw [key]
    positivity
  · intro i
    dsimp only
    have hC' : ((n : ℝ) + 2) * (1 + rangeNatDegree_4 f) ≤
        ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * arithmeticInProof_113 d n + (n + 2)) * (1 + rangeNatDegree_4 f) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, -⟩
    · have hq : (⟨Q i, hQmem i⟩ : K₃) = 1 := Subtype.ext hQ
      rw [hq, singleIdentity_7, add_zero]
      exact (hFinrankIdentity φ₃ _ hAlgebraMapIdentity_211 _ ⟨i, hP⟩).trans hC'
    · have hp : (⟨P i, hMvPolynomialIdentity_4 i⟩ : K₃) = 1 := Subtype.ext hP
      have hq : (⟨Q i, hQmem i⟩ : K₃) = 0 := Subtype.ext hQ
      rw [hp, hq, singleIdentity_7, valueEqZero_19, add_zero]
      exact (mul_nonneg (by linarith) (by linarith)).trans hC'
  · intro i j hij h
    apply hdist i j hij
    simpa using congrArg Subtype.val h
  · intro i
    dsimp only
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, hlt⟩
    · refine Or.inl ⟨Subtype.ext hQ, ?_⟩
      rw [IsRoot.def]
      apply (algebraMap K₃ (AlgebraicClosure F)).injective
      rw [map_zero, eval_map, hom_eval₂, RingHom.algebraMap_toAlgebra, hAlgebraMapIdentity_211, ← aeval_def]
      change aeval (P i) f = 0
      rw [hP]
      exact ha i
    · exact Or.inr ⟨Subtype.ext hP, Subtype.ext hQ, hlt⟩

def adjoinSimple_2 (d n : ℕ) : ℕ :=
  n ^ 3 + (n ^ 2 + n + 1) * (2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)) + (n + 2)

theorem mulNeAlgebraMap (d n : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (f : F[X]) (hfnImpl : f.natDegree ≤ n)
    (hroots : 3 ≤ rootSetNcard (AlgebraicClosure F) n f) (hcoefImpl : ∀ i, IsIntegral ℤ (f.coeff i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤
        adjoinSimple_2 d n * (1 + rangeNatDegree_4 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ adjoinSimple_2 d n * (1 + rangeNatDegree_4 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  obtain ⟨C, hCe, -, hC⟩ := mulDistinct_24 numberFieldExistsNatLeMulHeight d n
  have e : (adjoinSimple_2 d n : ℝ) = C := by
    rw [hCe, adjoinSimple_2, arithmeticInProof_113]
    push_cast
    ring
  rw [e]
  exact hC F hd f hfnImpl hroots hcoefImpl

private theorem aLeWithZero {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

private theorem valuationLeOne_88 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (n : ℕ) {g : L[X]} (hg : ∀ i, v.valuation L (g.coeff i) ≤ 1)
    {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1) :
    v.valuation L (rangeCoeff n g x z) ≤ 1 := by
  unfold rangeCoeff
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_one' (mul_le_one' (hg i) (pow_le_one' hx _)) (pow_le_one' hz _)

open Classical in
theorem logIdealBound_9 {L : Type} [Field L] [NumberField L] {ε A : ℝ}
    (hA : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε) * logarithmicRadical y + A * (1 + Real.log |(discr L : ℝ)|))
    (hε : 0 ≤ ε) {n : ℕ} {g : L[X]} (hg : g.natDegree ≤ n)
    (hcoefImpl : ∀ i, IsIntegral ℤ (g.coeff i)) (p q : Fin 3 → L)
    (hD : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (hptImpl : ∀ i, (q i = 1 ∧ g.IsRoot (p i)) ∨ (p i = 1 ∧ q i = 0 ∧ g.natDegree < n))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (μ w x z : L) (hμ : μ ≠ 0) (hw : ValuationCondition_11 S w)
    (hz : z ≠ 0) (hx : ValuationCondition_5 S x) (hCoeffMemS : ValuationCondition_5 S z)
    (hF : rangeCoeff n g x z = μ * w) :
    ht (x / z) ≤ (1 + ε) * (logIdeal_2 S + ht μ) +
      (1 + ε) * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) +
      A * (1 + Real.log |(discr L : ℝ)|) + 5 * ∑ i, (ht (p i) + ht (q i)) + 5 := by
  obtain ⟨D, denInProof_12⟩ : ∃ D : Fin 3 → Fin 3 → L, D = fun i j => p i * q j - p j * q i := ⟨_, rfl⟩
  obtain ⟨ℓ, contDiffAtInProof_19⟩ : ∃ ℓ : Fin 3 → L, ℓ = fun i => q i * x - p i * z := ⟨_, rfl⟩
  have hDne : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j h => by simpa [denInProof_12] using hD i j h
  have hwne : w ≠ 0 := hw.1
  have hAdjoinSimple_2 : ∀ i, ℓ i ≠ 0 := by
    intro i
    rcases hptImpl i with ⟨hq, hr⟩ | ⟨hp, hq, -⟩
    · intro h0
      have hxz : x / z = p i := by
        have : x = p i * z := by simpa [contDiffAtInProof_19, hq, sub_eq_zero] using h0
        rw [this, mul_div_cancel_right₀ _ hz]
      have := rangeCoeffEqEval hg x hz
      rw [hxz, hr.eq_zero, mul_zero, hF] at this
      exact mul_ne_zero hμ hwne this
    · simpa [contDiffAtInProof_19, hp, hq] using hz
  set matrixInr_5 := (heightOneSpectrum μ).filter (· ∉ S) with hTμ
  set B := heightOneSpectrum (p 0) ∪ heightOneSpectrum (p 1) ∪ heightOneSpectrum (p 2) ∪
    heightOneSpectrum (D 1 2) ∪ heightOneSpectrum (D 2 0) ∪ heightOneSpectrum (D 0 1) with hB
  set T := S ∪ matrixInr_5 ∪ B with hT
  have hint : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (g.coeff i) ≤ 1 :=
    fun v i => valuationLeOne_4 v (hcoefImpl i)
  have hunit : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), y ≠ 0 → v ∉ heightOneSpectrum y →
      v.valuation L y = 1 := fun {y} v hy hvImpl => by
    by_contra h
    exact hvImpl ((valuationIff_6 hy).2 h)
  have hle : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), v ∉ heightOneSpectrum y →
      v.valuation L y ≤ 1 := fun {y} v hvImpl => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hunit v hy hvImpl).le
  have hIdealInclusionEqDifPos : ∀ v ∉ T, ∀ i, v.valuation L (ℓ i) = 1 := by
    intro v hvImpl i
    have hvSImpl : v ∉ S := fun h => hvImpl (by simp [hT, h])
    have hSubtypeIdentity_2 : v ∉ matrixInr_5 := fun h => hvImpl (by simp [hT, h])
    have hp0 : v ∉ heightOneSpectrum (p 0) := fun h => hvImpl (by simp [hT, hB, h])
    have hp1 : v ∉ heightOneSpectrum (p 1) := fun h => hvImpl (by simp [hT, hB, h])
    have hp2 : v ∉ heightOneSpectrum (p 2) := fun h => hvImpl (by simp [hT, hB, h])
    have valuationEvalSubring : v.valuation L μ = 1 := by
      refine hunit v hμ fun h => hSubtypeIdentity_2 ?_
      simp [hTμ, h, hvSImpl]
    have hVolumeIdentity : v.valuation L (rangeCoeff n g x z) = 1 := by
      rw [hF, map_mul, valuationEvalSubring, hw.2 v hvSImpl, one_mul]
    have hpvImpl : ∀ j, v.valuation L (p j) ≤ 1 := by
      intro j
      fin_cases j
      · exact hle v hp0
      · exact hle v hp1
      · exact hle v hp2
    rcases hptImpl i with ⟨hq, hr⟩ | ⟨hp, hq, hlt⟩
    · simpa [contDiffAtInProof_19, hq] using
        valuationEqOne_114 v hg (hint v) hr (hpvImpl i) (hx v hvSImpl) (hCoeffMemS v hvSImpl) hVolumeIdentity
    · simpa [contDiffAtInProof_19, hp, hq] using
        valuationEqOne_78 v hlt (hint v) (hx v hvSImpl) (hCoeffMemS v hvSImpl) hVolumeIdentity
  have hDv : ∀ v ∉ T, v.valuation L (D 1 2) = 1 ∧ v.valuation L (D 2 0) = 1 ∧
      v.valuation L (D 0 1) = 1 := by
    intro v hvImpl
    have h12 : v ∉ heightOneSpectrum (D 1 2) := fun h => hvImpl (by simp [hT, hB, h])
    have memComplSingletonIff : v ∉ heightOneSpectrum (D 2 0) := fun h => hvImpl (by simp [hT, hB, h])
    have h01Impl : v ∉ heightOneSpectrum (D 0 1) := fun h => hvImpl (by simp [hT, hB, h])
    exact ⟨hunit v (hDne 1 2 (by decide)) h12, hunit v (hDne 2 0 (by decide)) memComplSingletonIff,
      hunit v (hDne 0 1 (by decide)) h01Impl⟩
  have hN : -(D 1 2 * ℓ 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (hDne 1 2 (by decide)) (hAdjoinSimple_2 0))
  have hDn : D 2 0 * ℓ 1 ≠ 0 := mul_ne_zero (hDne 2 0 (by decide)) (hAdjoinSimple_2 1)
  have hdiff : -(D 1 2 * ℓ 0) - D 2 0 * ℓ 1 = D 0 1 * ℓ 2 := by
    simp only [denInProof_12, contDiffAtInProof_19]
    ring
  have hCastNonnegIdentity_3 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 0 := div_ne_zero hN hDn
  have hPowDistinct_4 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hDn]
    intro h
    rw [h, sub_self] at hdiff
    exact mul_ne_zero (hDne 0 1 (by decide)) (hAdjoinSimple_2 2) hdiff.symm
  have hMulIdentity_470 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) - 1 = D 0 1 * ℓ 2 / (D 2 0 * ℓ 1) := by
    rw [div_sub_one hDn, hdiff]
  have hLogarithmicRadicalEqBy : logarithmicRadical (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ logIdeal_2 T := by
    refine logarithmicRadicalLeLogIdeal T fun v hvImpl => ⟨?_, ?_⟩
    · rw [map_div₀, Valuation.map_neg, map_mul, map_mul, (hDv v hvImpl).1, (hDv v hvImpl).2.1,
        hIdealInclusionEqDifPos v hvImpl 0, hIdealInclusionEqDifPos v hvImpl 1]
      simp
    · rw [hMulIdentity_470, map_div₀, map_mul, map_mul, (hDv v hvImpl).2.1, (hDv v hvImpl).2.2, hIdealInclusionEqDifPos v hvImpl 1,
        hIdealInclusionEqDifPos v hvImpl 2]
      simp
  have hLogIdealEqBy_3 : logIdeal_2 matrixInr_5 ≤ ht μ := by
    have h := logIdealBound_3 hμ matrixInr_5 1 fun v hvImpl => by
      rw [hTμ, Finset.mem_filter] at hvImpl
      have hNeInProof : v.valuation L μ ≠ 1 := (valuationIff_6 hμ).1 hvImpl.1
      have hIntermediateFieldIdentity_3 := valuationLeOne_88 v n (hint v) (hx v hvImpl.2) (hCoeffMemS v hvImpl.2)
      rw [hF, map_mul, hw.2 v hvImpl.2, mul_one] at hIntermediateFieldIdentity_3
      simpa using aLeWithZero (lt_of_le_of_ne hIntermediateFieldIdentity_3 hNeInProof)
    simpa using h
  have hBle : logIdeal_2 B ≤ 2 * (ht (p 0) + ht (p 1) + ht (p 2) + ht (D 1 2) + ht (D 2 0) +
      ht (D 0 1)) := by
    have u1 := logIdealBound (heightOneSpectrum (p 0) ∪ heightOneSpectrum (p 1) ∪ heightOneSpectrum (p 2) ∪
      heightOneSpectrum (D 1 2) ∪ heightOneSpectrum (D 2 0)) (heightOneSpectrum (D 0 1))
    have primrecGtUnpair := logIdealBound (heightOneSpectrum (p 0) ∪ heightOneSpectrum (p 1) ∪ heightOneSpectrum (p 2) ∪
      heightOneSpectrum (D 1 2)) (heightOneSpectrum (D 2 0))
    have wittVector := logIdealBound (heightOneSpectrum (p 0) ∪ heightOneSpectrum (p 1) ∪
      heightOneSpectrum (p 2)) (heightOneSpectrum (D 1 2))
    have u4 := logIdealBound (heightOneSpectrum (p 0) ∪ heightOneSpectrum (p 1)) (heightOneSpectrum (p 2))
    have hNLeT_2 := logIdealBound (heightOneSpectrum (p 0)) (heightOneSpectrum (p 1))
    have s0 := logIdealLeMul (p 0)
    have s1 := logIdealLeMul (p 1)
    have s2 := logIdealLeMul (p 2)
    have s3Impl := logIdealLeMul (D 1 2)
    have s4Impl := logIdealLeMul (D 2 0)
    have cardGt := logIdealLeMul (D 0 1)
    rw [hB]
    linarith
  have hTleImpl : logIdeal_2 T ≤ logIdeal_2 S + ht μ + logIdeal_2 B := by
    have u1 := logIdealBound (S ∪ matrixInr_5) B
    have primrecGtUnpair := logIdealBound S matrixInr_5
    rw [hT]
    linarith
  have isHomogeneousTotalDegree_4 : ∀ i j, ht (D i j) ≤ ht (p i) + ht (q j) + ht (p j) + ht (q i) + Real.log 2 := by
    intro i j
    have h1 := subLeLog (p i * q j) (p j * q i)
    have h2 := mulLeAdd_2 (p i) (q j)
    have h3 := mulLeAdd_2 (p j) (q i)
    rw [denInProof_12]
    linarith
  have hl2Impl : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hLogEqLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdetImpl : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) ≠ 0 := by
    have h : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) =
        D 1 2 * D 2 0 * D 1 0 := by
      simp only [denInProof_12]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (hDne 1 2 (by decide)) (hDne 2 0 (by decide)))
      (hDne 1 0 (by decide))
  have hHasStrictDerivAtSmulIdentity := logBound_389 (-(D 1 2 * q 0)) (D 1 2 * p 0) (D 2 0 * q 1)
    (-(D 2 0 * p 1)) x z hdetImpl
  have hAddIdentity_334 : (-(D 1 2 * q 0) * x + D 1 2 * p 0 * z) / (D 2 0 * q 1 * x + -(D 2 0 * p 1) * z) =
      -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) := by
    congr 1 <;> (simp only [contDiffAtInProof_19]; ring)
  rw [hAddIdentity_334, unfoldLogHeightEq_2, unfoldLogHeightEq_2] at hHasStrictDerivAtSmulIdentity
  have m1 := mulLeAdd_2 (D 1 2) (q 0)
  have prodEqMul := mulLeAdd_2 (D 1 2) (p 0)
  have maxLeMaxRightMap := mulLeAdd_2 (D 2 0) (q 1)
  have modelInProof := mulLeAdd_2 (D 2 0) (p 1)
  have habc := hA _ hCastNonnegIdentity_3 hPowDistinct_4
  have derivationMatrixGt := isHomogeneousTotalDegree_4 1 2
  have hAdjoinSimple := isHomogeneousTotalDegree_4 2 0
  have hMvPolynomialNeZero := isHomogeneousTotalDegree_4 0 1
  have hp0 := valueNonneg_2 (p 0)
  have hp1 := valueNonneg_2 (p 1)
  have hp2 := valueNonneg_2 (p 2)
  have hq0Impl := valueNonneg_2 (q 0)
  have hq1Impl := valueNonneg_2 (q 1)
  have hq2Impl := valueNonneg_2 (q 2)
  simp only [Fin.sum_univ_three]
  have hbig : logarithmicRadical (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ logIdeal_2 S + ht μ +
      (8 * (ht (p 0) + ht (q 0) + (ht (p 1) + ht (q 1)) + (ht (p 2) + ht (q 2))) + 6) := by
    linarith
  have := mul_le_mul_of_nonneg_left hbig (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end NatMulToCompTheory

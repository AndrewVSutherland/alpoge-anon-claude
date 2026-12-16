module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition4
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves.InvertibleNatDegreeMulLeTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section Algebra
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem valueEqZero_1019 {P : F[X][X]} {t y : K} (hM : IsModel P t y) (b : ℕ → F[X])
    (h : ∑ j ∈ Finset.range P.natDegree, aeval t (b j) * y ^ j = 0) :
    ∀ j < P.natDegree, b j = 0 := by
  classical
  have eNNRealOfReal_9 : t ∈ F⟮t⟯ := IntermediateField.mem_adjoin_simple_self F t
  let hEvalEqBy : F⟮t⟯ := ⟨t, eNNRealOfReal_9⟩
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)
  have hIsIntegralIdentity_2 : IsIntegral F⟮t⟯ y := IsIntegral.of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.adjoin_simple_adjoin_simple, IntermediateField.restrictScalars_top]
    exact hM.adjoin_eq
  have hdegImpl : (minpoly F⟮t⟯ y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hIsIntegralIdentity_2, htop, IntermediateField.finrank_top',
      hM.natDegree_eq]
  have logHeightLeFinrank : ∀ q : F[X], algebraMap F⟮t⟯ K (aeval hEvalEqBy q) = aeval t q := fun q => by
    rw [← aeval_algebraMap_apply]; rfl
  let p : F⟮t⟯[X] := ∑ j ∈ Finset.range P.natDegree, C (aeval hEvalEqBy (b j)) * X ^ j
  have hcoeff : ∀ m, p.coeff m = if m < P.natDegree then aeval hEvalEqBy (b m) else 0 := by
    intro m
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hp : aeval y p = 0 := by
    simp only [p, map_sum, map_mul, aeval_C, map_pow, aeval_X, logHeightLeFinrank]
    exact h
  have hp0 : p = 0 := by
    by_contra hNeInProof
    have h1 := minpoly.degree_le_of_ne_zero F⟮t⟯ y hNeInProof hp
    have h2 : p.degree < P.natDegree := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeff]
      split_ifs with hlt
      · omega
      · rfl
    rw [degree_eq_natDegree (minpoly.ne_zero hIsIntegralIdentity_2), hdegImpl] at h1
    exact absurd (h1.trans_lt h2) (lt_irrefl _)
  intro j hj
  have hc : p.coeff j = 0 := by rw [hp0, coeff_zero]
  rw [hcoeff] at hc
  simp only [hj, ite_true] at hc
  have h0 : aeval t (b j) = 0 := by rw [← logHeightLeFinrank, hc, map_zero]
  exact (transcendental_iff_injective.mp hM.transcendental) (by rw [h0, map_zero])

lemma aevalIdentity_888 (s : K) (hs : s ≠ 0) (f : F[X]) (N : ℕ) (hf : f.natDegree ≤ N) :
    aeval s⁻¹ f * s ^ N = aeval s (reflect N f) := by
  let _ : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  have h := eval₂_reflect_mul_pow (algebraMap F K) s⁻¹ N f hf
  rw [invOf_eq_inv, inv_inv] at h
  rw [aeval_def, aeval_def, ← h, mul_assoc, ← mul_pow, inv_mul_cancel₀ hs, one_pow, mul_one]

lemma aevalMemUpdate {t : K} (ht : t ≠ 0) {z : K} (hz : z ∈ Algebra.adjoin F {t}) :
    ∃ D, ∀ D', D ≤ D' → z * t⁻¹ ^ D' ∈ Algebra.adjoin F {t⁻¹} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨a, rfl⟩ := hz
  refine ⟨a.natDegree, fun D' hD' => ?_⟩
  have h := aevalIdentity_888 t⁻¹ (inv_ne_zero ht) a D' hD'
  rw [inv_inv] at h
  have h' : (aeval t).toRingHom a * t⁻¹ ^ D' = aeval t⁻¹ (reflect D' a) := h
  rw [h']
  exact aeval_mem_adjoin_singleton F t⁻¹

lemma isIntegralAdjoin_66 (t : K) (c : F[X]) :
    IsIntegral (Algebra.adjoin F {t⁻¹}) (aeval t⁻¹ c) := by
  have : IsIntegral (Algebra.adjoin F {t⁻¹})
      (algebraMap (Algebra.adjoin F {t⁻¹}) K ⟨aeval t⁻¹ c, aeval_mem_adjoin_singleton F t⁻¹⟩) :=
    isIntegral_algebraMap
  simpa using this

lemma existsIsIntegralAdjoin_3 {t x : K} (ht : t ≠ 0)
    (hx : IsIntegral (Algebra.adjoin F {t}) x) :
    ∃ N, IsIntegral (Algebra.adjoin F {t⁻¹}) (t⁻¹ ^ N * x) := by
  obtain ⟨p, hpmImpl, hp⟩ := hx
  set p' : K[X] := p.map (algebraMap (Algebra.adjoin F {t}) K) with hp'
  have hcoeff : ∀ i, ∃ D, ∀ D', D ≤ D' → p'.coeff i * t⁻¹ ^ D' ∈ Algebra.adjoin F {t⁻¹} :=
    fun i => aevalMemUpdate ht (by rw [hp', coeff_map]; exact (p.coeff i).2)
  choose D hD using hcoeff
  set N := (Finset.range (p.natDegree + 1)).sup D
  refine ⟨N, ?_⟩
  have hMonicEqPolynomial_3 : p'.Monic := hpmImpl.map _
  have hnd : p'.natDegree = p.natDegree := hpmImpl.natDegree_map _
  set Q := p'.scaleRoots (t⁻¹ ^ N)
  have isMaximalInProof_12 : Q.Monic := (monic_scaleRoots_iff _).2 hMonicEqPolynomial_3
  have hAevalGtElim : Q.eval (t⁻¹ ^ N * x) = 0 := by
    have h := scaleRoots_eval₂_mul (p := p') (RingHom.id K) x (t⁻¹ ^ N)
    have hx0 : p'.eval x = 0 := by rw [hp', eval_map]; exact hp
    simp only [RingHom.id_apply, eval₂_id] at h
    rw [h, hx0, mul_zero]
  have hl : Q ∈ lifts (algebraMap (Algebra.adjoin F {t⁻¹}) K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hnd]
    rcases lt_trichotomy i p.natDegree with hi | hi | hi
    · have hmem : p'.coeff i * t⁻¹ ^ (N * (p.natDegree - i)) ∈ Algebra.adjoin F {t⁻¹} := by
        refine hD i _ ?_
        have h1 : D i ≤ N := Finset.le_sup (Finset.mem_range.2 (by omega))
        have h2 : N ≤ N * (p.natDegree - i) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [← pow_mul]
      exact ⟨⟨_, hmem⟩, rfl⟩
    · subst hi
      rw [← hnd, hMonicEqPolynomial_3.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, map_one _⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact ⟨0, map_zero _⟩
  obtain ⟨q, hResidueEqMinpoly, -, hqm⟩ := lifts_and_degree_eq_and_monic hl isMaximalInProof_12
  refine ⟨q, hqm, ?_⟩
  rw [← eval_map, hResidueEqMinpoly, hAevalGtElim]

lemma isIntegralAdjoin_49 {t z : K} (q : F[X]) (hq : q.eval 0 ≠ 0) (N : ℕ)
    (h1 : IsIntegral (Algebra.adjoin F {t⁻¹}) (aeval t⁻¹ q * z))
    (h2 : IsIntegral (Algebra.adjoin F {t⁻¹}) (t⁻¹ ^ N * z)) :
    IsIntegral (Algebra.adjoin F {t⁻¹}) z := by
  have hX : IsCoprime (X : F[X]) q :=
    (irreducible_X.coprime_iff_not_dvd).2 (by rwa [X_dvd_iff, coeff_zero_eq_eval_zero])
  obtain ⟨a, b, hab⟩ := hX.pow_left (m := N)
  have key : z = aeval t⁻¹ a * (t⁻¹ ^ N * z) + aeval t⁻¹ b * (aeval t⁻¹ q * z) := by
    have := congrArg (aeval t⁻¹) hab
    simp only [map_add, map_mul, map_pow, aeval_X, map_one] at this
    linear_combination (-z) * this
  rw [key]
  exact ((isIntegralAdjoin_66 t a).mul h2).add ((isIntegralAdjoin_66 t b).mul h1)

theorem coeffEqZero_18 {P : F[X][X]} {t y : K} (hM : IsModel P t y) (e d : ℕ)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (B : F[X]) (hB : B ≠ 0) (M : ℕ → F[X]) (x : K) (hx : IsIntegral (Algebra.adjoin F {t}) x)
    (hAevalEqRange : aeval t B * x = ∑ j ∈ Finset.range P.natDegree, aeval t (M j) * y ^ j) :
    IsIntegral (Algebra.adjoin F {t⁻¹}) (x / t ^ d) ↔
      ∀ j < P.natDegree, ∀ m, d + B.natDegree < m + e * j → (M j).coeff m = 0 := by
  have ht : t ≠ 0 := fun h => hM.transcendental (h ▸ isAlgebraic_zero)
  set n := P.natDegree with hn
  constructor
  · intro hz j hj m hm
    obtain ⟨q, c, hq0Impl, hqc⟩ := hinf _ hz
    by_contra hNeInProof
    set MulNeZeroMapMulCondition := q.natDegree
    set L := (Finset.range n).sup fun j => (c j).natDegree
    have hAlgebraMapLeT : ∀ j ∈ Finset.range n, (c j).natDegree ≤ L := fun j hj =>
      Finset.le_sup (f := fun j => (c j).natDegree) hj
    have hidImpl : ∀ j < n, reflect MulNeZeroMapMulCondition q * X ^ (L + e * n) * M j =
        B * X ^ (d + e * (n - j) + MulNeZeroMapMulCondition) * reflect L (c j) := by
      have hsum : ∑ j ∈ Finset.range n, aeval t (reflect MulNeZeroMapMulCondition q * X ^ (L + e * n) * M j -
          B * X ^ (d + e * (n - j) + MulNeZeroMapMulCondition) * reflect L (c j)) * y ^ j = 0 := by
        have htermImpl : ∀ j ∈ Finset.range n, aeval t (reflect MulNeZeroMapMulCondition q * X ^ (L + e * n) * M j -
            B * X ^ (d + e * (n - j) + MulNeZeroMapMulCondition) * reflect L (c j)) * y ^ j =
            aeval t⁻¹ q * t ^ (MulNeZeroMapMulCondition + L + e * n) * (aeval t (M j) * y ^ j) -
              aeval t B * t ^ (d + MulNeZeroMapMulCondition + L + e * n) * (aeval t⁻¹ (c j) * (y / t ^ e) ^ j) := by
          intro j hj
          obtain ⟨k, hk⟩ : ∃ k, n = j + k := ⟨n - j, by have := Finset.mem_range.1 hj; omega⟩
          have hnk : n - j = k := by omega
          simp only [map_sub, map_mul, map_pow, aeval_X]
          rw [← aevalIdentity_888 t ht q MulNeZeroMapMulCondition le_rfl,
            ← aevalIdentity_888 t ht (c j) L (hAlgebraMapLeT j hj), hnk, hk, div_pow, ← pow_mul]
          field_simp
          ring
        rw [Finset.sum_congr rfl htermImpl, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← hAevalEqRange, ← hqc]
        field_simp
        ring
      have := valueEqZero_1019 hM _ hsum
      intro j hj
      exact sub_eq_zero.mp (this j hj)
    have h := hidImpl j hj
    have hQ : reflect MulNeZeroMapMulCondition q ≠ 0 ∧ MulNeZeroMapMulCondition ≤ (reflect MulNeZeroMapMulCondition q).natDegree := by
      have hc : (reflect MulNeZeroMapMulCondition q).coeff MulNeZeroMapMulCondition ≠ 0 := by
        rwa [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
      exact ⟨fun h0 => hc (by rw [h0, coeff_zero]), le_natDegree_of_ne_zero hc⟩
    have hMaxNonnegativeLeM : M j ≠ 0 := fun h0 => hNeInProof (by rw [h0, coeff_zero])
    have hml : m ≤ (M j).natDegree := le_natDegree_of_ne_zero hNeInProof
    have hlhs : (reflect MulNeZeroMapMulCondition q * X ^ (L + e * n) * M j).natDegree =
        (reflect MulNeZeroMapMulCondition q).natDegree + (L + e * n) + (M j).natDegree := by
      rw [natDegree_mul (mul_ne_zero hQ.1 (pow_ne_zero _ X_ne_zero)) hMaxNonnegativeLeM,
        natDegree_mul hQ.1 (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    have hrhs : (B * X ^ (d + e * (n - j) + MulNeZeroMapMulCondition) * reflect L (c j)).natDegree ≤
        B.natDegree + (d + e * (n - j) + MulNeZeroMapMulCondition) + L := by
      refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans
        (add_le_add le_rfl (natDegree_X_pow_le _))) ?_)
      exact (natDegree_reflect_le).trans (max_le le_rfl (hAlgebraMapLeT j (Finset.mem_range.2 hj)))
    rw [h] at hlhs
    have residueEqZero_2 : e * n = e * (n - j) + e * j := by rw [← mul_add, Nat.sub_add_cancel hj.le]
    generalize e * n = a₁ at *
    generalize e * (n - j) = a₂ at *
    generalize e * j = a₃ at *
    omega
  · intro hcondImpl
    set β := B.natDegree
    have hdegImpl : ∀ j < n, (M j).natDegree ≤ d + β - e * j := by
      intro j hj
      by_contra hlt
      rw [not_le] at hlt
      have hMaxNonnegativeLeM : M j ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hlt; omega
      have := hcondImpl j hj (M j).natDegree (by omega)
      exact hMaxNonnegativeLeM (leadingCoeff_eq_zero.1 this)
    have hz1Impl : aeval t⁻¹ (reverse B) * (x / t ^ d) = ∑ j ∈ Finset.range n,
        aeval t⁻¹ (reflect (d + β - e * j) (M j)) * (y / t ^ e) ^ j := by
      have hAevalIdentity_8 : aeval t⁻¹ (reverse B) = aeval t B * t⁻¹ ^ β := by
        have := aevalIdentity_888 t⁻¹ (inv_ne_zero ht) B β le_rfl
        rw [inv_inv] at this
        rw [reverse, ← this]
      have htermImpl : ∀ j ∈ Finset.range n, aeval t⁻¹ (reflect (d + β - e * j) (M j)) *
          (y / t ^ e) ^ j = t⁻¹ ^ (β + d) * (aeval t (M j) * y ^ j) := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        by_cases hle : e * j ≤ d + β
        · have := aevalIdentity_888 t⁻¹ (inv_ne_zero ht) (M j) _ (hdegImpl j hj')
          rw [inv_inv] at this
          rw [← this, div_pow, ← pow_mul]
          obtain ⟨k, hk⟩ : ∃ k, d + β = e * j + k := ⟨d + β - e * j, by omega⟩
          have hk' : d + β - e * j = k := by omega
          rw [hk', show β + d = e * j + k by omega]
          simp only [inv_pow]
          field_simp
          ring
        · have hM0Impl : M j = 0 := by
            have h0 : (M j).natDegree = 0 := by have := hdegImpl j hj'; omega
            rw [eq_C_of_natDegree_eq_zero h0, hcondImpl j hj' 0 (by omega), map_zero]
          simp [hM0Impl]
      rw [Finset.sum_congr rfl htermImpl, ← Finset.mul_sum, ← hAevalEqRange, hAevalIdentity_8]
      simp only [inv_pow]
      field_simp
      ring
    have h1 : IsIntegral (Algebra.adjoin F {t⁻¹}) (aeval t⁻¹ (reverse B) * (x / t ^ d)) := by
      rw [hz1Impl]
      exact IsIntegral.sum _ fun j _ => (isIntegralAdjoin_66 t _).mul (hw.pow j)
    obtain ⟨N, hN⟩ := existsIsIntegralAdjoin_3 ht hx
    have h2 : IsIntegral (Algebra.adjoin F {t⁻¹}) (t⁻¹ ^ N * (x / t ^ d)) := by
      have := (isIntegralAdjoin_66 t (X ^ d : F[X])).mul hN
      convert this using 1
      simp only [map_pow, aeval_X, inv_pow]
      field_simp
    refine isIntegralAdjoin_49 (reverse B) ?_ N h1 h2
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.2 hB

theorem isIntegralAdjoin_9 {P : F[X][X]} {t y : K} (hM : IsModel P t y) (hSubringGtMvPolynomial : P.Monic) :
    IsIntegral (Algebra.adjoin F {t}) y := by
  let φ : F[X] →+* Algebra.adjoin F {t} :=
    ((aeval t : F[X] →ₐ[F] K).codRestrict (Algebra.adjoin F {t})
      (fun p => by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩)).toRingHom
  refine ⟨P.map φ, hSubringGtMvPolynomial.map φ, ?_⟩
  rw [eval₂_map]
  convert hM.root using 2
  exact RingHom.ext fun p => rfl

theorem eval₂_eq_sum {R : F[X][X]} {t y : K} {n : ℕ} (hn : 0 < n)
    (hR : ∀ j, n ≤ j → R.coeff j = 0) :
    R.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
      ∑ j : Fin n, aeval t (R.coeff j) * y ^ (j : ℕ) := by
  have hd : R.natDegree < n := by
    have : R.natDegree ≤ n - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]; intro j hj; apply hR; omega
    omega
  rw [eval₂_eq_sum_range' _ hd, ← Fin.sum_univ_eq_sum_range
    (fun j => (aeval t : F[X] →ₐ[F] K).toRingHom (R.coeff j) * y ^ j)]
  rfl

end Algebra

section PairFilterLogUpdateCommData
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, coeffInProof_56, coeffInProof_57, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (coeffInProof_56 i j).trans hH, fun j => (coeffInProof_57 j).trans hH, he⟩

end PairFilterLogUpdateCommData

theorem bStrictBound {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem monotoneGtPow {G : ℕ → ℕ} (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hmono : Monotone G^[i] := hG.1.iterate i
  have hidImpl : ∀ x, x ≤ G^[k] x := by
    intro x
    clear hij
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (bStrictBound hG _).le
  calc G^[i] b ≤ G^[i] b' := hmono hb
    _ ≤ G^[i] (G^[k] b') := hmono (hidImpl b')
    _ = G^[i + k] b' := (Function.iterate_add_apply G i k b').symm

theorem powBoundInProof_1230 {G : ℕ → ℕ} (hG : ValuationCondition G) (i b m : ℕ) (hm : m ≤ G^[i] b) :
    m ^ m ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc m ^ m ≤ (m + 2) ^ m := Nat.pow_le_pow_left (by omega) _
    _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G m := hG.2 m
    _ ≤ G (G^[i] b) := hG.1 hm

theorem powBoundInProof_1101 {G : ℕ → ℕ} (hG : ValuationCondition G) (b k : ℕ) (hk : k ≤ 64) :
    (b + 1) ^ k ≤ G^[3] b := by
  have h4 : 4 ≤ G^[1] b := by
    simp only [Function.iterate_one]
    have h5 := hG.2 b
    have h4 : 4 ≤ (b + 2) ^ (b + 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb2 : b + 2 ≤ G^[1] b := by
    simp only [Function.iterate_one]
    exact (Nat.le_self_pow (by omega) _).trans (hG.2 b)
  set m := G^[1] b with hMEqAdd
  have h2 : m ^ m ≤ G^[2] b := powBoundInProof_1230 hG 1 b m le_rfl
  set N := G^[2] b with hN
  have hPowEqLeTrans_62 : 64 ≤ N := by
    have : 4 ^ 4 ≤ m ^ m :=
      (Nat.pow_le_pow_left h4 4).trans (Nat.pow_le_pow_right (by omega) h4)
    have : (4 : ℕ) ^ 4 = 256 := by norm_num
    omega
  have hMulIdentityEqSqrt : b + 1 ≤ N := by
    have : m ≤ m ^ m := Nat.le_self_pow (by omega) _
    omega
  have h3 : N ^ N ≤ G^[3] b := powBoundInProof_1230 hG 2 b N le_rfl
  calc (b + 1) ^ k ≤ N ^ k := Nat.pow_le_pow_left hMulIdentityEqSqrt _
    _ ≤ N ^ N := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[3] b := h3

theorem powBoundInProof_140 {G : ℕ → ℕ} (hG : ValuationCondition G) {g d : ℕ} (hg : 1 ≤ g) :
    g * (d + (g * g + (g + 1) ^ 2) + 1) + g ≤ G^[6] (g + d) ∧
    d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g ≤ G^[6] (g + d) ∧
    (g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) ≤ G^[6] (g + d) := by
  set b := g + d with hb
  set c := b + 1 with hc
  have hc2Impl : 2 ≤ c := by omega
  have hgcImpl : g ≤ c := by omega
  have hdc : d ≤ c := by omega
  have hCircleMap : g + 1 ≤ c := by omega
  have hg2 : g + 2 ≤ c + 1 := by omega
  have hc3 : 8 ≤ c ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ c ^ 3 := Nat.pow_le_pow_left hc2Impl 3
  have hPowEqLeSelfPow_64 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
  have hPowEqPowLePowRight_16 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hPowEqPowBound_48 : c ^ 6 ≤ G^[3] b := powBoundInProof_1101 hG b 6 (by norm_num)
  set mulIdentity := g * (d + (g * g + (g + 1) ^ 2) + 1) + g with hMulIdentityEqSqrt
  have hMulIdentityEqBy_2 : mulIdentity ≤ c ^ 6 := by
    have h1 : mulIdentity ≤ c * (c + (c * c + c ^ 2) + 1) + c := by
      rw [hMulIdentityEqSqrt]; gcongr
    have h2 : c * (c + (c * c + c ^ 2) + 1) + c ≤ 5 * c ^ 3 := by nlinarith
    calc mulIdentity ≤ 5 * c ^ 3 := h1.trans h2
      _ ≤ c ^ 3 * c ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = c ^ 6 := by ring
  have hDrestrict : d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g ≤ c ^ 6 := by
    have h1 : d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g ≤
        c + c * c + 2 * (c * c + c ^ 2) + 1 + c := by gcongr
    have h2 : c + c * c + 2 * (c * c + c ^ 2) + 1 + c ≤ 8 * c ^ 2 := by nlinarith
    calc _ ≤ 8 * c ^ 2 := h1.trans h2
      _ ≤ c ^ 3 * c ^ 3 := Nat.mul_le_mul hc3 hPowEqPowLePowRight_16
      _ = c ^ 6 := by ring
  set m := 4 * (c + 1) ^ 2 + 4 with hm
  have hmcImpl : m ≤ c ^ 6 := by
    have h1 : m ≤ 10 * c ^ 2 := by rw [hm]; nlinarith
    have h4 : 10 ≤ c ^ 4 := by
      calc 10 ≤ 2 ^ 4 := by norm_num
        _ ≤ c ^ 4 := Nat.pow_le_pow_left hc2Impl 4
    calc m ≤ 10 * c ^ 2 := h1
      _ ≤ c ^ 4 * c ^ 2 := Nat.mul_le_mul_right _ h4
      _ = c ^ 6 := by ring
  set reflectInProof_2 := 4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) with hAbsNonnegIdentity_8
  have hcmImpl : c + 1 ≤ m := by
    have := Nat.le_self_pow (n := 2) (by norm_num) (c + 1)
    rw [hm]; omega
  have hPowEqBy_452 : reflectInProof_2 ≤ m ^ m := by
    have h4 : 4 ≤ (c + 1) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (c + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : reflectInProof_2 ≤ (c + 1) ^ 2 * (c + 1) ^ 2 * (c + 1) ^ (4 * (c + 1) ^ 2) := by
      rw [hAbsNonnegIdentity_8]
      have ha : (g + 2) ^ 2 ≤ (c + 1) ^ 2 := Nat.pow_le_pow_left hg2 2
      have hb' : (g + 2) ^ (4 * (g + 2) ^ 2) ≤ (c + 1) ^ (4 * (c + 1) ^ 2) :=
        (Nat.pow_le_pow_left hg2 _).trans (Nat.pow_le_pow_right (by omega) (by gcongr))
      exact Nat.mul_le_mul (Nat.mul_le_mul h4 ha) hb'
    have h2 : (c + 1) ^ 2 * (c + 1) ^ 2 * (c + 1) ^ (4 * (c + 1) ^ 2) = (c + 1) ^ m := by
      rw [hm, ← pow_add, ← pow_add]
      congr 1
      ring
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_left hcmImpl m)
  have hT : m ^ m ≤ G^[4] b := powBoundInProof_1230 hG 3 b m (hmcImpl.trans hPowEqPowBound_48)
  set T := G^[4] b with hTdef
  have hcoordEach_2 : 4 ≤ T := by
    rw [hTdef, Function.iterate_succ_apply']
    have h5 := hG.2 (G^[3] b)
    have : 4 ≤ (G^[3] b + 2) ^ (G^[3] b + 2) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (G^[3] b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hReflect : reflectInProof_2 ≤ T := hPowEqBy_452.trans hT
  have hMulIdentityLePow : mulIdentity ≤ T := (hMulIdentityEqBy_2.trans hPowEqPowBound_48).trans (monotoneGtPow hG (by norm_num) le_rfl)
  have hQ : T ^ T ≤ G^[5] b := powBoundInProof_1230 hG 4 b T le_rfl
  set Q := T ^ T with hQEqAdd
  have hLogLePow_16 : T ≤ Q := Nat.le_self_pow (by omega) T
  have hMapSubLeIdentity : 4 ≤ Q := hcoordEach_2.trans hLogLePow_16
  have hfac : mulIdentity.factorial ≤ Q :=
    (Nat.factorial_le_pow mulIdentity).trans ((Nat.pow_le_pow_left hMulIdentityLePow mulIdentity).trans
      (Nat.pow_le_pow_right (by omega) hMulIdentityLePow))
  have hlinImpl : mulIdentity * reflectInProof_2 + 1 ≤ Q := by
    have h1 : mulIdentity * reflectInProof_2 + 1 ≤ T * T + 1 := by gcongr
    have h3 : T ^ 3 ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : T * T + 1 ≤ T ^ 3 := by
      have a : T * T * 4 ≤ T * T * T := Nat.mul_le_mul_left _ hcoordEach_2
      have b : 4 ≤ T * T := le_trans hcoordEach_2 (Nat.le_mul_of_pos_left T (by omega))
      rw [pow_succ, pow_two]
      generalize T * T * T = X at *
      generalize T * T = Y at *
      omega
    exact h1.trans (h2.trans h3)
  have hprodImpl : mulIdentity * (reflectInProof_2 + mulIdentity.factorial * (mulIdentity * reflectInProof_2 + 1) + 1) ≤ Q ^ Q := by
    have h1 : mulIdentity * (reflectInProof_2 + mulIdentity.factorial * (mulIdentity * reflectInProof_2 + 1) + 1) ≤ Q * (Q + Q * Q + 1) := by
      gcongr
      · exact hMulIdentityLePow.trans hLogLePow_16
      · exact hReflect.trans hLogLePow_16
    have h2 : Q * (Q + Q * Q + 1) ≤ Q ^ 4 := by
      have h3 : Q + Q * Q + 1 ≤ Q * Q * Q := by
        have a : Q * Q * 4 ≤ Q * Q * Q := Nat.mul_le_mul_left _ hMapSubLeIdentity
        have b : Q * 4 ≤ Q * Q := Nat.mul_le_mul_left _ hMapSubLeIdentity
        generalize Q * Q * Q = X at *
        generalize Q * Q = Y at *
        omega
      calc Q * (Q + Q * Q + 1) ≤ Q * (Q * Q * Q) := Nat.mul_le_mul_left _ h3
        _ = Q ^ 4 := by ring
    exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) hMapSubLeIdentity))
  have h6Impl : Q ^ Q ≤ G^[6] b := powBoundInProof_1230 hG 5 b Q hQ
  refine ⟨(hMulIdentityEqBy_2.trans hPowEqPowBound_48).trans (monotoneGtPow hG (by norm_num) le_rfl),
    (hDrestrict.trans hPowEqPowBound_48).trans (monotoneGtPow hG (by norm_num) le_rfl), hprodImpl.trans h6Impl⟩



end Corollaries.Curves.InvertibleNatDegreeMulLeTheory

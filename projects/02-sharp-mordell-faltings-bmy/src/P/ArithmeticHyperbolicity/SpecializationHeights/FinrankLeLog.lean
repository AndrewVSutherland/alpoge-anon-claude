import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition

noncomputable section

open MvPolynomial NumberField Module Height

namespace Arithmetic.BombieriLang.NatDegreeMapTotalWeightTheory

private lemma natDegreePos_3 {A : Type*} [CommRing A] [Nontrivial A] {n : ℕ}
    {g : Polynomial ℤ} (hg : g.Monic) (hdegImpl : g.natDegree = n) {y : A}
    (hy : Polynomial.aeval y g = 0) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, Polynomial.Monic.natDegree_eq_zero hg] at hdegImpl
    simp [hdegImpl] at hy
  · exact h

private lemma normLeAdd_6 {n : ℕ} {g : Polynomial ℤ} {B : ℝ} (hg : g.Monic)
    (hdegImpl : g.natDegree = n) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) {z : ℂ}
    (hz : Polynomial.aeval z g = 0) : ‖z‖ ≤ 1 + n * B := by
  by_contra h
  rw [not_le] at h
  have hn0Impl : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
  have h1 : 1 < ‖z‖ := by linarith
  have hlead : g.coeff n = 1 := by rw [← hdegImpl]; exact hg.coeff_natDegree
  have hsum : (∑ i ∈ Finset.range n, (g.coeff i : ℂ) * z ^ i) + z ^ n = 0 := by
    rw [← hz, Polynomial.aeval_eq_sum_range, hdegImpl, Finset.sum_range_succ, hlead]
    simp [zsmul_eq_mul]
  rcases n with _ | n
  · simp at hsum
  have hle : ‖z‖ ^ (n + 1) ≤ (n + 1 : ℕ) * B * ‖z‖ ^ n := by
    have heq : z ^ (n + 1) = -∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i := by
      linear_combination hsum
    calc ‖z‖ ^ (n + 1) = ‖∑ i ∈ Finset.range (n + 1), (g.coeff i : ℂ) * z ^ i‖ := by
          rw [← norm_pow, heq, norm_neg]
      _ ≤ ∑ i ∈ Finset.range (n + 1), ‖(g.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), B * ‖z‖ ^ n := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          have hi' : i < n + 1 := Finset.mem_range.1 hi
          exact mul_le_mul (hB i hi') (pow_le_pow_right₀ h1.le (by omega)) (by positivity) hB0
      _ = (n + 1 : ℕ) * B * ‖z‖ ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hpos : 0 < ‖z‖ ^ n := by positivity
  have : ‖z‖ ≤ (n + 1 : ℕ) * B := by
    rw [pow_succ] at hle
    exact le_of_mul_le_mul_right (by linarith) hpos
  linarith

private lemma powMemSubmodule_24 {E : Type*} [Field E] [CharZero E] {n : ℕ} {g : Polynomial ℤ}
    (hg : g.Monic) (hdegImpl : g.natDegree = n) {y : E} (hy : Polynomial.aeval y g = 0) (e : ℕ) :
    y ^ e ∈ Submodule.span ℚ (Set.range fun i : Fin n => y ^ (i : ℕ)) := by
  set G := g.map (algebraMap ℤ ℚ) with hG
  have monicInProof_33 : G.Monic := hg.map _
  have differentiableAtInProof_33 : G.natDegree = n := by rw [hG, hg.natDegree_map, hdegImpl]
  have polynomialEval_19 : Polynomial.aeval y G = 0 := by rw [hG, Polynomial.aeval_map_algebraMap, hy]
  have hG1Impl : G ≠ 1 := by
    intro h
    rw [h, map_one] at polynomialEval_19
    exact one_ne_zero polynomialEval_19
  have hlt : (Polynomial.X ^ e %ₘ G).natDegree < n :=
    differentiableAtInProof_33 ▸ Polynomial.natDegree_modByMonic_lt _ monicInProof_33 hG1Impl
  have hvalImpl : y ^ e = Polynomial.aeval y (Polynomial.X ^ e %ₘ G) := by
    rw [Polynomial.aeval_modByMonic_eq_self_of_root polynomialEval_19]; simp
  rw [hvalImpl, Polynomial.aeval_eq_sum_range' hlt]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩

private def arithmeticInProof_275 {E : Type*} [Field E] {m n : ℕ} (x : Fin m → E)
    (α : Fin m → Fin n) : E :=
  ∏ k, x k ^ (α k : ℕ)

private lemma submoduleSpanInProof_38 {E : Type*} [Field E] [CharZero E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} (hg : g.Monic) (hdegImpl : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤) :
    Submodule.span ℚ (Set.range (arithmeticInProof_275 (n := n) x)) = ⊤ := by
  classical
  let S := Submodule.span ℚ (Set.range (arithmeticInProof_275 (n := n) x))
  have hmul : ∀ k, ∀ s ∈ S, x k * s ∈ S := by
    intro k
    have key : ∀ α : Fin m → Fin n, x k * arithmeticInProof_275 x α ∈ S := by
      intro α
      let R := ∏ j ∈ Finset.univ.erase k, x j ^ (α j : ℕ)
      have hα : arithmeticInProof_275 x α = x k ^ (α k : ℕ) * R :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
      have hupd : ∀ i : Fin n, x k ^ (i : ℕ) * R ∈ S := by
        intro i
        have h : arithmeticInProof_275 x (Function.update α k i) = x k ^ (i : ℕ) * R := by
          rw [arithmeticInProof_275, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
            Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [← h]
        exact Submodule.subset_span ⟨_, rfl⟩
      have hspanImpl : Submodule.span ℚ (Set.range fun i : Fin n => x k ^ (i : ℕ)) ≤
          S.comap (LinearMap.mulRight ℚ R) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hupd i
      have h := hspanImpl (powMemSubmodule_24 hg hdegImpl (hx k) ((α k : ℕ) + 1))
      rw [hα, ← mul_assoc, ← pow_succ']
      exact h
    have hS : S ≤ S.comap (LinearMap.mulLeft ℚ (x k)) :=
      Submodule.span_le.2 (by rintro _ ⟨α, rfl⟩; exact key α)
    exact fun s hs => hS hs
  have honeImpl : (1 : E) ∈ S := by
    refine Submodule.subset_span ⟨fun k => ⟨0, natDegreePos_3 hg hdegImpl (hx k)⟩, ?_⟩
    simp [arithmeticInProof_275]
  have hclImpl : (Submonoid.closure (Set.range x) : Set E) ⊆ S := by
    intro z hz
    induction hz using Submonoid.closure_induction_left with
    | one => exact honeImpl
    | mul_left a ha b hb ih =>
      obtain ⟨k, rfl⟩ := ha
      exact hmul k _ ih
  have h : Subalgebra.toSubmodule (Algebra.adjoin ℚ (Set.range x)) ≤ S := by
    rw [Algebra.adjoin_eq_span]
    exact Submodule.span_le.2 hclImpl
  rw [hgen, Algebra.top_toSubmodule] at h
  exact eq_top_iff.2 h

private lemma normLePow_43 {E : Type*} [Field E] [NumberField E] {n m : ℕ}
    {g : Polynomial ℤ} {x : Fin m → E} {B : ℝ} (hg : g.Monic) (hdegImpl : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B)
    (σ : E →ₐ[ℚ] ℂ) (α : Fin m → Fin n) :
    ‖σ (arithmeticInProof_275 x α)‖ ≤ (1 + n * B) ^ (n * m) := by
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have oneLeExpExp : ∀ k, ‖σ (x k)‖ ≤ 1 + n * B := fun k =>
    normLeAdd_6 hg hdegImpl hB0 hB (by
      simpa [hx k] using Polynomial.aeval_algHom_apply (σ.restrictScalars ℤ) (x k) g)
  calc ‖σ (arithmeticInProof_275 x α)‖ = ∏ k, ‖σ (x k)‖ ^ (α k : ℕ) := by
        simp [arithmeticInProof_275, map_prod, norm_prod, norm_pow]
    _ ≤ ∏ _k : Fin m, (1 + n * B) ^ n := by
        refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
        exact (pow_le_pow_left₀ (norm_nonneg _) (oneLeExpExp k) _).trans
          (pow_le_pow_right₀ h1 (α k).isLt.le)
    _ = (1 + n * B) ^ (n * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private lemma discrIntegralBasis {E : Type*} [Field E] [NumberField E]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ ℚ E) (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(discr E : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := (integralBasis E).reindex ((integralBasis E).indexEquiv b)
  have he : Algebra.discr ℚ e = discr E := by
    rw [coe_discr, Basis.coe_reindex, Algebra.discr_reindex]
  have hd : Algebra.discr ℚ b = (e.toMatrix b).det ^ 2 * discr E := by
    rw [← he, ← Algebra.discr_of_matrix_vecMul]
    congr 1
    exact (e.toMatrix_map_vecMul b).symm
  have hint : ∀ i j, IsIntegral ℤ (e.toMatrix b i j) := by
    intro i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply]
    let y : 𝓞 E := ⟨b j, (mem_integralClosure_iff ℤ E).2 (hb j)⟩
    have hy : algebraMap (𝓞 E) E y = b j := rfl
    have key := integralBasis_repr_apply (K := E) y (((integralBasis E).indexEquiv b).symm i)
    rw [hy] at key
    rw [key]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.det hint)
  have hNeInProof : Algebra.discr ℚ b ≠ 0 := Algebra.discr_not_zero_of_basis ℚ b
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [hd, ← hr] at hNeInProof
    simp at hNeInProof
  have hr1 : (1 : ℚ) ≤ (r : ℚ) ^ 2 := by
    have : (1 : ℤ) ≤ r ^ 2 := by
      have := Int.one_le_abs hr0
      nlinarith [abs_mul_abs_self r, sq_abs r]
    exact_mod_cast this
  rw [hd, ← hr, abs_mul, algebraMap_int_eq, eq_intCast,
    abs_of_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) ^ 2)]
  exact le_mul_of_one_le_left (abs_nonneg _) hr1

theorem finrankLeLog_6 {E : Type} [Field E] [NumberField E] {n m : ℕ} {g : Polynomial ℤ}
    {x : Fin m → E} {B : ℝ} (hg : g.Monic) (hdegImpl : g.natDegree = n)
    (hx : ∀ k, Polynomial.aeval (x k) g = 0) (hgen : Algebra.adjoin ℚ (Set.range x) = ⊤)
    (hB0 : 0 ≤ B) (hB : ∀ i < n, |(g.coeff i : ℝ)| ≤ B) :
    finrank ℚ E ≤ n ^ m ∧
      Real.log |(discr E : ℝ)| ≤
        2 * (n ^ m : ℝ) * (Real.log (n ^ m : ℝ) + n * m * Real.log (1 + n * B)) := by
  classical
  have hspanImpl := submoduleSpanInProof_38 hg hdegImpl hx hgen
  have hrank : finrank ℚ E ≤ n ^ m := by
    have h := finrank_range_le_card (R := ℚ) (arithmeticInProof_275 (n := n) x)
    rw [Set.finrank, hspanImpl, finrank_top] at h
    simpa using h
  refine ⟨hrank, ?_⟩
  obtain ⟨t, ht, htsImpl, hli⟩ :=
    exists_linearIndependent ℚ (Set.range (arithmeticInProof_275 (n := n) x))
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : t → E)) := by
    rw [Subtype.range_coe, htsImpl, hspanImpl]
  let b := Basis.mk hli htop
  have : Finite t := (Set.finite_range _).subset ht
  let _ : Fintype t := Fintype.ofFinite t
  have hElimMembership : ∀ i, ∃ α, arithmeticInProof_275 x α = b i := fun i => by
    obtain ⟨α, hα⟩ := ht i.2
    exact ⟨α, by rw [hα, Basis.mk_apply]⟩
  have isIntegralInProof_186 : ∀ k, IsIntegral ℤ (x k) := fun k =>
    ⟨g, hg, by rw [← Polynomial.aeval_def]; exact hx k⟩
  have hIntegralClosureMvPolynomial : ∀ i, IsIntegral ℤ (b i) := by
    intro i
    obtain ⟨α, hα⟩ := hElimMembership i
    rw [← hα, arithmeticInProof_275]
    exact IsIntegral.prod _ fun k _ => (isIntegralInProof_186 k).pow _
  set d := Fintype.card t with hd
  have hSubmoduleIdentity_3 : finrank ℚ E = d := finrank_eq_card_basis b
  let e : t ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by rw [AlgHom.card, hSubmoduleIdentity_3])
  have hdisc := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  set c : ℝ := (1 + n * B) ^ (n * m) with hc
  have h1 : (1 : ℝ) ≤ 1 + n * B := by
    have : (0 : ℝ) ≤ n * B := mul_nonneg (Nat.cast_nonneg n) hB0
    linarith
  have hc0 : 0 < c := pow_pos (by linarith) _
  let abv : AbsoluteValue ℂ ℝ := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)
  have hentry : ∀ i j, abv (Algebra.embeddingsMatrixReindex ℚ ℂ b e i j) ≤ c := by
    intro i j
    obtain ⟨α, hα⟩ := hElimMembership i
    simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, Algebra.embeddingsMatrixReindex,
      Algebra.embeddingsMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm, Matrix.of_apply, ← hα]
    exact normLePow_43 hg hdegImpl hx hB0 hB _ α
  have hdetImpl := Matrix.det_le hentry
  simp only [abv, IsAbsoluteValue.toAbsoluteValue_apply, nsmul_eq_mul] at hdetImpl
  rw [← hd] at hdetImpl
  have h2 : ((|Algebra.discr ℚ b| : ℚ) : ℝ) =
      ‖(Algebra.embeddingsMatrixReindex ℚ ℂ b e).det‖ ^ 2 := by
    rw [← norm_pow, ← hdisc]
    simp
  have hD : |(discr E : ℝ)| ≤ ((d.factorial : ℝ) * c ^ d) ^ 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 (discrIntegralBasis b hIntegralClosureMvPolynomial)
    rw [h2] at h
    refine le_trans (by simpa using h) ?_
    exact pow_le_pow_left₀ (norm_nonneg _) hdetImpl 2
  have hpos : 0 < |(discr E : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero E))
  have differentiableOnEqExp := Real.log_le_log hpos hD
  set L := Real.log (1 + n * B) with hL
  have hL0Impl : 0 ≤ L := Real.log_nonneg h1
  have hLogCard : Real.log (((d.factorial : ℝ) * c ^ d) ^ 2) =
      2 * (Real.log (d.factorial : ℝ) + d * (n * m * L)) := by
    rw [Real.log_pow, Real.log_mul (Nat.cast_pos.2 (Nat.factorial_pos _)).ne' (pow_pos hc0 _).ne',
      Real.log_pow, hc, Real.log_pow]
    push_cast
    ring
  have hd1Impl : 1 ≤ d := hSubmoduleIdentity_3 ▸ Module.finrank_pos
  have hIsAbsoluteValue : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hDLeN : (d : ℝ) ≤ (n : ℝ) ^ m := by
    have : d ≤ n ^ m := hSubmoduleIdentity_3 ▸ hrank
    exact_mod_cast this
  have hfac : Real.log (d.factorial : ℝ) ≤ d * Real.log d := by
    rw [← Real.log_pow]
    refine Real.log_le_log (Nat.cast_pos.2 (Nat.factorial_pos _)) ?_
    exact_mod_cast Nat.factorial_le_pow d
  have hdd : (d : ℝ) * Real.log d ≤ (n : ℝ) ^ m * Real.log ((n : ℝ) ^ m) :=
    mul_le_mul hDLeN (Real.log_le_log (by linarith) hDLeN) (Real.log_nonneg hIsAbsoluteValue) (by linarith)
  have hdm : (d : ℝ) * (n * m * L) ≤ (n : ℝ) ^ m * (n * m * L) :=
    mul_le_mul_of_nonneg_right hDLeN (by positivity)
  rw [hLogCard] at differentiableOnEqExp
  linarith

end Arithmetic.BombieriLang.NatDegreeMapTotalWeightTheory

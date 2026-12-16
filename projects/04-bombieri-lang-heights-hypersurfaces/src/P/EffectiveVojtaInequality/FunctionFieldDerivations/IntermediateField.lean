module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.ArgConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.MvPolynomialPolynomialRootClsData

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def intermediateFieldInProof_128 : IntermediateField ℚ K where
  carrier := {z | ∃ a b : MvPolynomial (γ ⊕ ι) ℤ, derivationInProof_2 c x b ≠ 0 ∧ derivationInProof_2 c x b * z = derivationInProof_2 c x a}
  mul_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (derivationInProof_2 c x b' * z') * h + derivationInProof_2 c x a * h'
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination derivationInProof_2 c x b' * h + derivationInProof_2 c x b * h'
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.num : MvPolynomial (γ ⊕ ι) ℤ), (r.den : MvPolynomial (γ ⊕ ι) ℤ), ?_, ?_⟩
    · rw [map_natCast]
      exact Nat.cast_ne_zero.2 r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast, Rat.cast_def]
      have : (r.den : K) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      field_simp
  inv_mem' := by
    rintro z ⟨a, b, hb, h⟩
    by_cases hz : z = 0
    · exact ⟨0, 1, by simp, by simp [hz]⟩
    · have ha : derivationInProof_2 c x a ≠ 0 := by rw [← h]; exact mul_ne_zero hb hz
      refine ⟨b, a, ha, ?_⟩
      rw [← h]
      field_simp

theorem intermediateFieldIffDerivation {z : K} :
    z ∈ intermediateFieldInProof_128 c x ↔ ∃ a b, derivationInProof_2 c x b ≠ 0 ∧ derivationInProof_2 c x b * z = derivationInProof_2 c x a :=
  Iff.rfl

theorem derivationDistinct_2 {z : K} (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) :
    ∃ a b, derivationInProof_2 c x b ≠ 0 ∧ derivationInProof_2 c x b * z = derivationInProof_2 c x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) ≤ intermediateFieldInProof_128 c x := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (intermediateFieldIffDerivation c x).2 ⟨MvPolynomial.X i, 1, by simp, by simp [derivationInProof_2]⟩
  exact (intermediateFieldIffDerivation c x).1 (hle hz)

theorem derivationMemIntermediateField (b : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x b ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) := by
  induction b using MvPolynomial.induction_on with
  | C n => simp [derivationInProof_2]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have hi : derivationInProof_2 c x (MvPolynomial.X i) = Sum.elim c x i := by simp [derivationInProof_2]
    exact mul_mem hp (hi ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

theorem dNeMvPolynomial (p : Polynomial K)
    (hp : ∀ k, ∃ a b, derivationInProof_2 c x b ≠ 0 ∧ derivationInProof_2 c x b * p.coeff k = derivationInProof_2 c x a) :
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), derivationInProof_2 c x q ≠ 0 ∧
      a.map (derivationInProof_2 c x) = Polynomial.C (derivationInProof_2 c x q) * p := by
  have key : ∀ s : Finset ℕ, ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      derivationInProof_2 c x q ≠ 0 ∧
        a.map (derivationInProof_2 c x) = Polynomial.C (derivationInProof_2 c x q) * ∑ i ∈ s, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨q, a, hq, ha⟩ := ih
      obtain ⟨evalFderiv, bjImpl, hbj, hj'⟩ := hp j
      refine ⟨q * bjImpl, Polynomial.C bjImpl * a + Polynomial.C (q * evalFderiv) * Polynomial.X ^ j,
        by rw [map_mul]; exact mul_ne_zero hq hbj, ?_⟩
      rw [Finset.sum_insert hj]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ha,
        map_mul]
      rw [← hj']
      simp only [map_mul]
      ring
  obtain ⟨q, a, hq, ha⟩ := key p.support
  exact ⟨q, a, hq, by rw [ha, ← p.as_sum_support_C_mul_X_pow]⟩

omit [CharZero K] in
theorem derivationIdentity_60 (t : K) (b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalDerivation c x t b = (b.map (derivationInProof_2 c x)).eval t := by
  unfold evalDerivation
  rw [Polynomial.eval_map]

theorem intermediateFieldAdjoin_33 : CharZeroFiniteDimensionalCondition_12 := by
  intro K _ _ γ ι c x hfin
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) with hL
  have := hfin
  have hvalImpl : ∀ z : L, ∃ a b, derivationInProof_2 c x b ≠ 0 ∧ derivationInProof_2 c x b * (z : K) = derivationInProof_2 c x a :=
    fun z => derivationDistinct_2 c x z.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have hIsIntegralIdentity_9 : IsIntegral L α := IsIntegral.of_finite L α
  have hmonImpl : (minpoly L α).Monic := minpoly.monic hIsIntegralIdentity_9
  set toAffinePoint_10 := (minpoly L α).map (algebraMap L K) with hMinpolyIdentity
  have hMonicIdentity_15 : toAffinePoint_10.Monic := hmonImpl.map _
  obtain ⟨q, a, hq, ha⟩ := dNeMvPolynomial c x toAffinePoint_10 (fun k => by rw [hMinpolyIdentity, Polynomial.coeff_map]; exact hvalImpl _)
  set d := derivationInProof_2 c x q with hd
  set θ := d * α with hθ
  have hlift : toAffinePoint_10.scaleRoots d ∈ Polynomial.lifts (derivationInProof_2 c x) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i toAffinePoint_10.natDegree with hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, toAffinePoint_10.natDegree - i = j + 1 := ⟨toAffinePoint_10.natDegree - i - 1, by omega⟩
      refine ⟨a.coeff i * q ^ j, ?_⟩
      rw [hj, map_mul, map_pow, ← Polynomial.coeff_map, ha, Polynomial.coeff_C_mul, pow_succ, ← hd]
      ring
    · rcases hi.eq_or_lt with hi | hi
      · refine ⟨1, ?_⟩
        rw [← hi, Nat.sub_self, pow_zero, mul_one, hMonicIdentity_15.coeff_natDegree, map_one]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  have hScaleRootsEqPolynomial : (toAffinePoint_10.scaleRoots d).Monic := (Polynomial.monic_scaleRoots_iff d).2 hMonicIdentity_15
  obtain ⟨W, hPolynomialLiftsAndDegreeEqAndMonic_2, hNatDegreeIdentity, hPolynomialLiftsAndDegreeEqAndMonic⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hScaleRootsEqPolynomial
  have hMonicEqPolynomial_2 : W.Monic := hPolynomialLiftsAndDegreeEqAndMonic
  have oneLeExpExp : evalDerivation c x θ W = 0 := by
    rw [derivationIdentity_60, hPolynomialLiftsAndDegreeEqAndMonic_2]
    have h := Polynomial.scaleRoots_eval₂_mul (p := toAffinePoint_10) (RingHom.id K) α d
    simp only [RingHom.id_apply] at h
    change Polynomial.eval (d * α) (toAffinePoint_10.scaleRoots d) = 0
    rw [show Polynomial.eval (d * α) (toAffinePoint_10.scaleRoots d) = Polynomial.eval₂ (RingHom.id K) (d * α) (toAffinePoint_10.scaleRoots d)
      from rfl, h]
    rw [show Polynomial.eval₂ (RingHom.id K) α toAffinePoint_10 = toAffinePoint_10.eval α from rfl, hMinpolyIdentity, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have algebraMapInProof_150 : d⁻¹ ∈ L := inv_mem (derivationMemIntermediateField c x q)
  have hIntermediateFieldEqTop_11 : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have hd0Impl : d ≠ 0 := hq
    have hFinsuppIdentity_5 : α = algebraMap L K ⟨d⁻¹, algebraMapInProof_150⟩ * θ := by
      change α = d⁻¹ * (d * α)
      field_simp
    rw [hFinsuppIdentity_5]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self L θ)
  have hintInProof : IsIntegral L θ := IsIntegral.of_finite L θ
  have hdegImpl : (minpoly L θ).natDegree = (minpoly L α).natDegree := by
    rw [← IntermediateField.adjoin.finrank hintInProof, ← IntermediateField.adjoin.finrank hIsIntegralIdentity_9, hIntermediateFieldEqTop_11, hα]
  have hDegreeEqMinpoly : W.degree = (minpoly L θ).degree := by
    rw [hNatDegreeIdentity, Polynomial.degree_scaleRoots, hMinpolyIdentity, Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero hIsIntegralIdentity_9), Polynomial.degree_eq_natDegree (minpoly.ne_zero hintInProof),
      hdegImpl]
  have hminImpl : DegreeEvalDerivationCondition c x θ W := by
    intro b hb hMvPolynomialIdentity_42 k
    have hbl : b.map (derivationInProof_2 c x) ∈ Polynomial.lifts (algebraMap L K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, derivationMemIntermediateField c x _⟩, rfl⟩
    obtain ⟨bL, hbL⟩ := (Polynomial.mem_lifts _).1 hbl
    rw [← Polynomial.coeff_map, ← hbL]
    by_cases h0 : bL = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have hRenameInl : Polynomial.aeval θ bL = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hbL, ← derivationIdentity_60, hMvPolynomialIdentity_42]
      have hle := minpoly.degree_le_of_ne_zero L θ h0 hRenameInl
      have h1 : bL.degree ≤ b.degree := by
        rw [← Polynomial.degree_map bL (algebraMap L K), hbL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle.trans_lt (h1.trans_lt (hb.trans_eq hDegreeEqMinpoly)))
  refine ⟨θ, W, hMonicEqPolynomial_2, oneLeExpExp, ?_, hminImpl, ?_⟩
  ·
    intro hderImpl
    have hN : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        have h1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hMonicEqPolynomial_2 h
        rw [h1, derivationIdentity_60, Polynomial.map_one, Polynomial.eval_one] at oneLeExpExp
        exact one_ne_zero oneLeExpExp
      · exact h
    have hlt : (Polynomial.derivative W).degree < W.degree := Polynomial.degree_derivative_lt hMonicEqPolynomial_2.ne_zero
    have h := hminImpl _ hlt hderImpl (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, hMonicEqPolynomial_2.coeff_natDegree] at h
    rw [map_mul, map_one, one_mul, map_add, map_natCast, map_one] at h
    have hNeInProof : ((W.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (W.natDegree - 1)
    exact hNeInProof h
  ·
    intro y
    have hy : y ∈ IntermediateField.adjoin L {θ} := by rw [hIntermediateFieldEqTop_11]; exact IntermediateField.mem_top
    have hy' : y ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hintInProof.isAlgebraic]
      exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy'
    obtain ⟨q', a', hq', ha'⟩ := dNeMvPolynomial c x (p.map (algebraMap L K))
      (fun k => by rw [Polynomial.coeff_map]; exact hvalImpl _)
    refine ⟨q', a', hq', ?_⟩
    rw [derivationIdentity_60, ha', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def]

end Arithmetic.V.MvPolynomialPolynomialRootClsData

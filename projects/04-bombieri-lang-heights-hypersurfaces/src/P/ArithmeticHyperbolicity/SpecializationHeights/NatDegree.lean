import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.SpecializationHeights.Pull
import P.ArithmeticHyperbolicity.SpecializationHeights.MvPolynomialDistinct
import P.ArithmeticHyperbolicity.SpecializationHeights.InjectiveLeTotalWeight
import P.ArithmeticHyperbolicity.SpecializationHeights.PolynomialEqCoeff
import P.ArithmeticHyperbolicity.SpecializationHeights.FinrankLeLog

noncomputable section

open MvPolynomial Arithmetic.V NumberField Module Height

namespace Arithmetic.BombieriLang.NatDegreeMapTotalWeightTheory

open Arithmetic.BombieriLang Arithmetic.BombieriLang.LastTotalWeightTheory

section primeAlgebraicNumbers

variable {F E : Type} [Field F] [Field E]

theorem valueEqZero_112 (z : PointImpl F E) : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

theorem algebraMapMulInvCancelMem_2 {π : PointImpl F E} (hπ : ArithmeticCondition_4 π) {a : F} (ha : a ∈ π.A) (h0 : π.val a ≠ 0) :
    a⁻¹ ∈ π.A ∧ π.val a⁻¹ = (π.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (valueEqZero_112 π)
  rcases hπ a⁻¹ with h | ⟨h1, h2⟩
  · refine ⟨h, ?_⟩
    have hm := algebraMapInProof_2 π ha h
    rw [mul_inv_cancel₀ ha0, valuationEqOne] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm)
  · rw [inv_inv] at h2
    exact absurd h2 h0

theorem algebraMapEqSum {α : Type} (z : PointImpl F E) (s : Finset α) (c : α → F) (hc : ∀ x ∈ s, c x ∈ z.A) :
    (∑ x ∈ s, c x) ∈ z.A ∧ z.val (∑ x ∈ s, c x) = ∑ x ∈ s, z.val (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.A.zero_mem, valueEqZero_112]
  | insert x s hx ih =>
    have hcx : c x ∈ z.A := hc x (Finset.mem_insert_self x s)
    have ih' := ih fun y hy => hc y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨z.A.add_mem hcx ih'.1, by rw [addNePadicValRat z hcx ih'.1, ih'.2]⟩

variable [CharZero E]

theorem qIdentity_37 [CharZero F] {π : PointImpl F E} (hπ : ArithmeticCondition_4 π) (q : ℚ) : (q : F) ∈ π.A ∧ π.val q = q := by
  have hint : ∀ m : ℤ, (m : F) ∈ π.A ∧ π.val m = m := fun m => by
    have hm : (m : F) ∈ π.A := intCast_mem π.A m
    refine ⟨hm, ?_⟩
    rw [pointEq π hm]
    have : (⟨(m : F), hm⟩ : π.A) = (m : π.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  obtain ⟨hd, hRangeNotMem⟩ := hint q.den
  have hd0Impl : π.val ((q.den : ℤ) : F) ≠ 0 := by
    rw [hRangeNotMem]
    exact_mod_cast q.den_nz
  obtain ⟨hdi, hdivImpl⟩ := algebraMapMulInvCancelMem_2 hπ hd hd0Impl
  obtain ⟨hn, hValuationLeOne⟩ := hint q.num
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
    push_cast
    rfl
  rw [hq]
  refine ⟨π.A.mul_mem hn hdi, ?_⟩
  rw [algebraMapInProof_2 π hn hdi, hValuationLeOne, hdivImpl, hRangeNotMem, ← div_eq_mul_inv]
  push_cast
  exact_mod_cast (Rat.num_div_den q)

end primeAlgebraicNumbers

section CharZeroIntermediateFieldCondition_13

theorem denLeMulHeight {E : Type} [Field E] [NumberField E] (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ (q : E) := by
  obtain ⟨m, hm, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (q : E)
  have h1 : IsIntegral ℤ ((m : ℚ) * q) := by
    have : IsIntegral ℤ (algebraMap ℚ E ((m : ℚ) * q)) := by simpa using hint
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : q = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_intCast] at hz
    rw [hz]
    field_simp
  have hd : (q.den : ℤ) ∣ m := hq ▸ Rat.den_dvd z m
  have : q.den ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by exact_mod_cast hd)
  calc (q.den : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ _ := hle

theorem logHeightBound_88 {E : Type} [Field E] [NumberField E] (q : ℚ) :
    logHeight₁ q ≤ logHeight₁ (algebraMap ℚ E q) := by
  have h1 := denLeMulHeight (E := E) q
  have h2 : (q.num.natAbs : ℝ) ≤ mulHeight₁ (q : E) := by
    rcases eq_or_ne q 0 with rfl | hq0Impl
    · simp
    · have := denLeMulHeight (E := E) q⁻¹
      rwa [Rat.cast_inv, mulHeight₁_inv, Rat.den_inv_of_ne_zero hq0Impl] at this
  rw [logHeight₁, logHeight₁, Rat.mulHeight₁_eq_max, eq_ratCast]
  apply Real.log_le_log
  · have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le this (by push_cast; exact le_max_right _ _)
  · push_cast
    exact max_le (by exact_mod_cast h2) (by exact_mod_cast h1)

end CharZeroIntermediateFieldCondition_13

section Values

variable {F E : Type} [Field F] [Field E]

theorem powIdentity_272 (z : PointImpl F E) {a : F} (ha : a ∈ z.A) (j : ℕ) : a ^ j ∈ z.A ∧ z.val (a ^ j) = z.val a ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact z.A.one_mem, by simp [valuationEqOne]⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ⟨z.A.mul_mem ih.1 ha, by rw [algebraMapInProof_2 z ih.1 ha, ih.2]⟩

variable [CharZero F] [CharZero E]

theorem mvPolynomialIdentity_514 {π : PointImpl F E} (hπ : ArithmeticCondition_4 π) {r : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) (R : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t R ∈ π.A ∧ π.val (MvPolynomial.aeval t R) = (MvPolynomial.eval t₀ R : E) := by
  obtain ⟨h1, h2⟩ := mvPolynomialIdentity_16 π (qIdentity_37 hπ) t (fun j => (ht j).1) R
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [fun j => (ht j).2]
  clear h1 h2
  induction R using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mvPolynomialIdentity_552 {π : PointImpl F E} (hπ : ArithmeticCondition_4 π) {r n : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) {θ : F} (hθ : θ ∈ π.A) (a : Fin n → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) (hb : MvPolynomial.eval t₀ b ≠ 0) :
    (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) ∈ π.A ∧
      π.val (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ∑ j, ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := by
  obtain ⟨hb1, hb2⟩ := mvPolynomialIdentity_514 (E := E) hπ ht b
  have hb0Impl : π.val (MvPolynomial.aeval t b) ≠ 0 := by
    rw [hb2]
    exact_mod_cast hb
  obtain ⟨hi1, hi2Impl⟩ := algebraMapMulInvCancelMem_2 hπ hb1 hb0Impl
  have htermImpl : ∀ j : Fin n, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) ∈ π.A ∧
      π.val (MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := fun j => by
    obtain ⟨ha1Impl, ha2Impl⟩ := mvPolynomialIdentity_514 (E := E) hπ ht (a j)
    obtain ⟨hp1, hp2⟩ := powIdentity_272 π hθ j
    rw [div_eq_mul_inv]
    have hq : MvPolynomial.aeval t (a j) * (MvPolynomial.aeval t b)⁻¹ ∈ π.A := π.A.mul_mem ha1Impl hi1
    refine ⟨π.A.mul_mem hq hp1, ?_⟩
    rw [algebraMapInProof_2 π hq hp1, algebraMapInProof_2 π ha1Impl hi1, ha2Impl, hi2Impl, hb2, hp2]
    push_cast
    rw [div_eq_mul_inv]
  obtain ⟨hs1, hs2Impl⟩ := algebraMapEqSum π Finset.univ _ fun j _ => (htermImpl j).1
  exact ⟨hs1, by rw [hs2Impl]; exact Finset.sum_congr rfl fun j _ => (htermImpl j).2⟩

end Values

end Arithmetic.BombieriLang.NatDegreeMapTotalWeightTheory

namespace Arithmetic.BombieriLang

open NatDegreeMapTotalWeightTheory LastTotalWeightTheory Polynomial

theorem natDegreeInProof_6 : ArithmeticCondition_402 := by
  intro hMulIdentity_11 commuteInProof_56 F ι _ _ _ r t C hFG hT
  classical
  obtain ⟨θ, P, u, v, ρ, hmonImpl, hirr, hdegImpl, oneLeExpExp, hadj, hρ, huv, hrep⟩ := mvPolynomialDistinct_5 hFG hT
  obtain ⟨A1, B1Impl, hB1, hLagrangeIdentity⟩ := injectiveLeTotalWeight P.natDegree
  obtain ⟨A2, B2Impl, hB2, hrtImpl⟩ := polynomialEqLogHeight P hmonImpl hdegImpl
  obtain ⟨D, K, hD, hBaseChangeIdentity_3⟩ := polynomialEqCoeff P hmonImpl
  choose a b hb hx using hrep
  have hComapAlgebraMap : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 → MvPolynomial.aeval t c ≠ 0 := fun c hc h0 =>
    hc (hT.1 (by rw [h0, map_zero]))
  have hCDistinct : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 →
      algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  let coord : (ι → F) → (ι × Fin P.natDegree → FractionRing (MvPolynomial (Fin r) ℚ)) := fun σ p =>
    algebraMap _ _ (a (σ p.1) p.2) / algebraMap _ _ (b (σ p.1))
  have hValuationIff : ∀ (x : F) (a' : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b' : MvPolynomial (Fin r) ℚ), b' ≠ 0 →
      (∀ j, algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (a x j) / algebraMap _ _ (b x) *
        algebraMap _ _ b' = algebraMap _ _ (a' j)) →
      x = ∑ j, MvPolynomial.aeval t (a' j) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) := by
    intro x a' b' hb' h
    rw [hx x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := h j
    rw [div_mul_eq_mul_div, div_eq_iff (hCDistinct _ (hb x)), ← map_mul, ← map_mul] at h1
    have h2 := congrArg (MvPolynomial.aeval t) (IsFractionRing.injective _ _ h1)
    simp only [map_mul] at h2
    rw [div_eq_div_iff (hComapAlgebraMap _ (hb x)) (hComapAlgebraMap _ hb')]
    exact h2
  have hinj : Function.Injective coord := by
    intro σ σ' h
    funext i
    refine (hValuationIff (σ i) (a (σ' i)) (b (σ' i)) (hb _) fun j => ?_).trans (hx (σ' i)).symm
    have hij := congrFun h (i, j)
    simp only [coord] at hij
    rw [hij, div_mul_cancel₀ _ (hCDistinct _ (hb _))]
  let n := P.natDegree
  let N : ℕ := n ^ n
  let subgroupEquiv_3 : ℝ := ∑ e ∈ Finset.range (N + 1), |C e|
  let IsOpenIsConnectedCondition : ℝ := 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K|
  let FrameElimCondition : ℝ := N * |A1| + B1Impl * n * (N * |A2| + B2Impl * N + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition + N))
  refine ((commuteInProof_56 r (ι × Fin P.natDegree) ρ FrameElimCondition hρ).preimage hinj.injOn).subset ?_
  intro σ hσ
  rw [Set.mem_ofPred_eq] at hσ
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro a' b' t0 hab hNeInProof p
  obtain ⟨i0, j0Impl⟩ := p
  let finiteIndexInProof_78 : Fin r → ℚ := fun j => (t0 j : ℚ)
  have kInProof : MvPolynomial.eval finiteIndexInProof_78 ρ ≠ 0 := fun h0 => hNeInProof (by rw [map_mul]; exact mul_eq_zero_of_left h0 _)
  have hb0Impl : MvPolynomial.eval finiteIndexInProof_78 b' ≠ 0 := fun h0 => hNeInProof (by rw [map_mul]; exact mul_eq_zero_of_right _ h0)
  have hMaxEqLeMaxRight : b' ≠ 0 := fun h0 => hb0Impl (by rw [h0, map_zero])
  have hMvPolynomialIdentity_119 : ∀ i, σ i = ∑ j, MvPolynomial.aeval t (a' (i, j)) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) :=
    fun i => hValuationIff (σ i) (fun j => a' (i, j)) b' hMaxEqLeMaxRight fun j => hab (i, j)

  let f : Polynomial ℚ := P.map (MvPolynomial.eval finiteIndexInProof_78)
  have hMonicEqMonicProdOfMonic_2 : f.Monic := hmonImpl.map _
  have hfdegImpl : f.natDegree = n := hmonImpl.natDegree_map _
  have hSeparableEqBy : f.Separable := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval finiteIndexInProof_78)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (MvPolynomial.eval finiteIndexInProof_78 ρ)⁻¹ * u.map (MvPolynomial.eval finiteIndexInProof_78),
      Polynomial.C (MvPolynomial.eval finiteIndexInProof_78 ρ)⁻¹ * v.map (MvPolynomial.eval finiteIndexInProof_78), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ kInProof, Polynomial.C_1]
  let E := f.SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := ⟨⟩
  have hcard : Fintype.card (f.rootSet E) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree hSeparableEqBy (Polynomial.SplittingField.splits f), hfdegImpl]
  let e : Fin n ≃ f.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let rk : Fin n → E := fun k => (e k : E)
  have iEqJ : Function.Injective rk := Subtype.val_injective.comp e.injective
  have finiteDimensionalLePow : ∀ k, Polynomial.aeval (rk k) f = 0 := fun k => (Polynomial.mem_rootSet.mp (e k).2).2
  have hOverBound : ∀ k, ∃ π : PointImpl F E, ArithmeticCondition_4 π ∧ θ ∈ π.A ∧ π.val θ = rk k ∧
      ∀ i, t i ∈ π.A ∧ π.val (t i) = finiteIndexInProof_78 i := fun k =>
    hMulIdentity_11 F E r t θ P finiteIndexInProof_78 (rk k) hT.1 hadj hmonImpl hirr oneLeExpExp (finiteDimensionalLePow k)
      (hSeparableEqBy.aeval_derivative_ne_zero (finiteDimensionalLePow k))
  choose π hπ hLamMembership_3 algebraMapInProof_168 ht using hOverBound
  have hvalImpl : ∀ k i, σ i ∈ (π k).A ∧ (π k).val (σ i) =
      ∑ j, ((MvPolynomial.eval finiteIndexInProof_78 (a' (i, j)) / MvPolynomial.eval finiteIndexInProof_78 b' : ℚ) : E) * rk k ^ (j : ℕ) := by
    intro k i
    rw [hMvPolynomialIdentity_119 i, ← algebraMapInProof_168 k]
    exact mvPolynomialIdentity_552 (hπ k) (ht k) (hLamMembership_3 k) (fun j => a' (i, j)) b' hb0Impl

  obtain ⟨g, hSplittingField_3, hNatDegreeMapOfLeadingCoeffNeZero, hPolynomialIdentity_22, hSplittingField_4⟩ := hBaseChangeIdentity_3 t0
  let submoduleInProof_7 : ℝ := ∑ j, logHeight₁ ((t0 j : ℚ))
  let submoduleZMod_4 : ℝ := 1 + submoduleInProof_7
  have hSubmoduleEqSumNonneg : 0 ≤ submoduleInProof_7 := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hX1 : 1 ≤ submoduleZMod_4 := by simp only [submoduleZMod_4]; linarith
  have hClosedBallMembership : 0 ≤ submoduleZMod_4 := by linarith
  have hgen : Algebra.adjoin ℚ (Set.range fun k => (D : E) * rk k) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet f]
    refine Algebra.adjoin_le fun x hx => ?_
    have hD0 : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    have hx' : x = algebraMap ℚ E (D : ℚ)⁻¹ * ((D : E) * rk (e.symm ⟨x, hx⟩)) := by
      simp only [rk, Equiv.apply_symm_apply, map_inv₀, map_natCast]
      field_simp
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hdisc := finrankLeLog_6 (E := E) (n := n) (m := n) (g := g) (x := fun k => (D : E) * rk k)
    (B := Real.exp (K * submoduleZMod_4)) hSplittingField_3 hNatDegreeMapOfLeadingCoeffNeZero (fun k => hPolynomialIdentity_22 E (rk k) (finiteDimensionalLePow k)) hgen (Real.exp_pos _).le
    (fun i _ => hSplittingField_4 i)
  let d := finrank ℚ E
  have hd1Impl : 1 ≤ d := Module.finrank_pos
  have hDLeN : d ≤ N := hdisc.1
  have hNatDenominator : (d : ℝ) ≤ N := by exact_mod_cast hDLeN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hd1Impl.trans hDLeN
  have htwImpl : (totalWeight E : ℝ) = d := by exact_mod_cast NumberField.totalWeight_eq_finrank E
  let L : ℝ := Real.log |(discr E : ℝ)|
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have logInProof_152 : Real.log (1 + n * Real.exp (K * submoduleZMod_4)) ≤ Real.log (1 + n) + |K| * submoduleZMod_4 := by
    have he1 : 1 ≤ Real.exp (|K| * submoduleZMod_4) := Real.one_le_exp (by positivity)
    have he2Impl : Real.exp (K * submoduleZMod_4) ≤ Real.exp (|K| * submoduleZMod_4) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) hClosedBallMembership)
    have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc Real.log (1 + n * Real.exp (K * submoduleZMod_4)) ≤ Real.log ((1 + n) * Real.exp (|K| * submoduleZMod_4)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (1 + n) + |K| * submoduleZMod_4 := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have logDiscr_23 : L ≤ IsOpenIsConnectedCondition * submoduleZMod_4 := by
    have h := hdisc.2
    have hLogBound_38 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hLogLeAdd_2 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have hNBound_4 : (0 : ℝ) ≤ 2 * N * (n * n) := by positivity
    have hcast : ((n ^ n : ℕ) : ℝ) = (n : ℝ) ^ n := by push_cast; rfl
    calc L ≤ 2 * (n : ℝ) ^ n * (Real.log ((n : ℝ) ^ n) + n * n * Real.log (1 + n * Real.exp (K * submoduleZMod_4))) := h
      _ = 2 * N * (Real.log N + n * n * Real.log (1 + n * Real.exp (K * submoduleZMod_4))) := by
          simp only [N]; push_cast; ring
      _ ≤ 2 * N * (Real.log N + n * n * (Real.log (1 + n) + |K| * submoduleZMod_4)) := by gcongr
      _ = 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K| * submoduleZMod_4 := by ring
      _ ≤ 2 * N * Real.log N * submoduleZMod_4 + 2 * N * (n * n) * Real.log (1 + n) * submoduleZMod_4 + 2 * N * (n * n) * |K| * submoduleZMod_4 := by
          have h1 : 0 ≤ 2 * N * Real.log N := by positivity
          have h2 : 0 ≤ 2 * N * (n * n) * Real.log (1 + n) := by positivity
          nlinarith
      _ = IsOpenIsConnectedCondition * submoduleZMod_4 := by simp only [IsOpenIsConnectedCondition]; ring
  have hLogHeightEqBy_17 : ∀ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E) ≤ d * logHeight₁ ((t0 j : ℚ)) := by
    intro j
    have h1 := logHeightLeFinrank_6 (F := E) (t0 j)
    rw [htwImpl] at h1
    have h2 : Real.log (t0 j).natAbs ≤ logHeight₁ ((t0 j : ℚ)) := by
      rw [Rat.logHeight₁_eq_log_max]
      rcases Nat.eq_zero_or_pos (t0 j).natAbs with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
      · apply Real.log_le_log (by exact_mod_cast h0)
        simp
    calc logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E) = logHeight₁ ((t0 j : ℤ) : E) := by simp [finiteIndexInProof_78]
      _ ≤ d * Real.log (t0 j).natAbs := h1
      _ ≤ d * logHeight₁ ((t0 j : ℚ)) := by gcongr
  have hSE : ∑ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E) ≤ N * submoduleInProof_7 := by
    calc ∑ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E) ≤ ∑ j, (d : ℝ) * logHeight₁ ((t0 j : ℚ)) :=
          Finset.sum_le_sum fun j _ => hLogHeightEqBy_17 j
      _ = d * submoduleInProof_7 := by rw [← Finset.mul_sum]
      _ ≤ N * submoduleInProof_7 := by gcongr

  have hr : ∀ k, logHeight₁ (rk k) ≤ N * |A2| + B2Impl * (N * submoduleInProof_7) := by
    intro k
    have h := hrtImpl E finiteIndexInProof_78 (rk k) (finiteDimensionalLePow k)
    rw [htwImpl] at h
    have h1 : (d : ℝ) * A2 ≤ N * |A2| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A2) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right hNatDenominator (abs_nonneg A2))
    have h2 : B2Impl * ∑ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E) ≤ B2Impl * (N * submoduleInProof_7) := mul_le_mul_of_nonneg_left hSE hB2
    linarith
  let subalgebraInProof_5 := C d
  have carrierInProof_16 : |subalgebraInProof_5| ≤ subgroupEquiv_3 :=
    Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hDLeN))
  have hAddNonneg_3 : 0 ≤ subgroupEquiv_3 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∀ k, logHeight₁ ((π k).val (σ i0)) ≤ subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7) := by
    intro k
    have h := hσ E (π k) (hπ k) (fun j => (ht k j).1) (fun i => (hvalImpl k i).1) i0
    simp only [fun j => (ht k j).2] at h
    have hY : 0 ≤ 1 + L + ∑ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E) :=
      add_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
    calc logHeight₁ ((π k).val (σ i0)) ≤ subalgebraInProof_5 * (1 + L + ∑ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E)) := h
      _ ≤ |subalgebraInProof_5| * (1 + L + ∑ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hY
      _ ≤ subgroupEquiv_3 * (1 + L + ∑ j, logHeight₁ ((finiteIndexInProof_78 j : ℚ) : E)) := mul_le_mul_of_nonneg_right carrierInProof_16 hY
      _ ≤ subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7) := by gcongr
  let γ : Fin n → ℚ := fun j => MvPolynomial.eval finiteIndexInProof_78 (a' (i0, j)) / MvPolynomial.eval finiteIndexInProof_78 b'
  have hSplittingField_2 := hLagrangeIdentity E rk (fun k => (π k).val (σ i0)) (fun j => (γ j : E)) iEqJ (fun k => (hvalImpl k i0).2) j0Impl
  rw [htwImpl] at hSplittingField_2
  have hsum : ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
      n * (N * |A2| + B2Impl * (N * submoduleInProof_7) + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7)) := by
    calc ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
          ∑ _k : Fin n, (N * |A2| + B2Impl * (N * submoduleInProof_7) + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7)) :=
          Finset.sum_le_sum fun k _ => add_le_add (hr k) (hs k)
      _ = n * (N * |A2| + B2Impl * (N * submoduleInProof_7) + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA1 : (d : ℝ) * A1 ≤ N * |A1| * submoduleZMod_4 := by
    have h1 : (d : ℝ) * A1 ≤ N * |A1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A1) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right hNatDenominator (abs_nonneg A1))
    have h2 : (N : ℝ) * |A1| ≤ N * |A1| * submoduleZMod_4 := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have hLogEqBy_20 : 0 ≤ IsOpenIsConnectedCondition := by
    have hLogBound_38 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hLogLeAdd_2 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [IsOpenIsConnectedCondition]
    positivity
  have hinner : N * |A2| + B2Impl * (N * submoduleInProof_7) + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7) ≤
      (N * |A2| + B2Impl * N + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition + N)) * submoduleZMod_4 := by
    have hSubmoduleEqSubmoduleZMod_2 : submoduleInProof_7 ≤ submoduleZMod_4 := by simp only [submoduleZMod_4]; linarith
    have e1 : (N : ℝ) * |A2| ≤ N * |A2| * submoduleZMod_4 := le_mul_of_one_le_right (by positivity) hX1
    have e2 : B2Impl * (N * submoduleInProof_7) ≤ B2Impl * N * submoduleZMod_4 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSubmoduleEqSubmoduleZMod_2 (Nat.cast_nonneg N)) hB2
    have e3Impl : 1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7 ≤ (1 + IsOpenIsConnectedCondition + N) * submoduleZMod_4 := by
      have : (N : ℝ) * submoduleInProof_7 ≤ N * submoduleZMod_4 := mul_le_mul_of_nonneg_left hSubmoduleEqSubmoduleZMod_2 (Nat.cast_nonneg N)
      have h' : (1 + IsOpenIsConnectedCondition + N) * submoduleZMod_4 = submoduleZMod_4 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleZMod_4 := by ring
      rw [h']
      linarith
    have e4 : subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7) ≤ subgroupEquiv_3 * ((1 + IsOpenIsConnectedCondition + N) * submoduleZMod_4) := mul_le_mul_of_nonneg_left e3Impl hAddNonneg_3
    calc N * |A2| + B2Impl * (N * submoduleInProof_7) + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition * submoduleZMod_4 + N * submoduleInProof_7) ≤
          N * |A2| * submoduleZMod_4 + B2Impl * N * submoduleZMod_4 + subgroupEquiv_3 * ((1 + IsOpenIsConnectedCondition + N) * submoduleZMod_4) := add_le_add (add_le_add e1 e2) e4
      _ = (N * |A2| + B2Impl * N + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition + N)) * submoduleZMod_4 := by ring
  calc logHeight₁ (MvPolynomial.eval (fun j => (t0 j : ℚ)) (a' (i0, j0Impl)) /
        MvPolynomial.eval (fun j => (t0 j : ℚ)) b') = logHeight₁ (γ j0Impl) := rfl
    _ ≤ logHeight₁ (algebraMap ℚ E (γ j0Impl)) := logHeightBound_88 _
    _ = logHeight₁ ((γ j0Impl : ℚ) : E) := by rw [eq_ratCast]
    _ ≤ d * A1 + B1Impl * ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) := hSplittingField_2
    _ ≤ N * |A1| * submoduleZMod_4 + B1Impl * (n * ((N * |A2| + B2Impl * N + subgroupEquiv_3 * (1 + IsOpenIsConnectedCondition + N)) * submoduleZMod_4)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n))
    _ = FrameElimCondition * (1 + ∑ j, logHeight₁ ((t0 j : ℚ))) := by simp only [FrameElimCondition, submoduleZMod_4, submoduleInProof_7]; ring

end Arithmetic.BombieriLang

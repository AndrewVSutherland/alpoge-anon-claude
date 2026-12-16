import P.MumfordTateHeights.ThetaValueBounds.DivNatReplicateRow
import P.MumfordTateHeights.ThetaValueBounds.UnivEraseDivNat
import P.MumfordTateHeights.ThetaValueBounds.TryFromBlocksApply
set_option autoImplicit false
noncomputable section
section
namespace OptimalSubvarieties.OfVectorSpaceIndexCoeFinsetSumTheory
open Matrix
theorem submoduleInProof_365 (hC : OptimalSubvarieties.EffectiveLieBounds.ContainsSpecialLinearCardCondition_31) : OptimalSubvarieties.ThetaValueBounds.ContainsSpecialLinearCardCondition_41 := by
  intro m n _ _ R₀ hB₀ β β'
  obtain ⟨e, hAevalEqDFunLike, he⟩ := hC (m × n) _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  rw [SiegelOptimalBounds.addIdentity_3] at hAevalEqDFunLike
  have hCardEqPolynomialIdentity : Fintype.card m * Fintype.card n ≤ SiegelOptimalBounds.E 1 R₀ := (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  set s := Fintype.card m * Fintype.card n with hs
  refine ⟨(s + 4) * e, (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), ?_⟩
  clear β β' hAevalEqDFunLike hCardEqPolynomialIdentity hB₀
  intro X 𝒮 x hx hS
  choose hab E Z hE0 hEX hEZ using hS
  set N : ℕ := (s + 1) * (X + 1) ^ 3 with hN
  let A : 𝒮 → m × n → ℤ := fun i k => (E i.1 i.2 : ℤ) * i.1 k.1 k.2
  let B : 𝒮 → ℤ := fun i => Z i.1 i.2
  have hreImpl : ∀ a (ha : a ∈ 𝒮), (E a ha : ℝ) * ∑ i, ∑ j, (a i j : ℝ) * (x i j).re = Z a ha := by
    intro a ha
    have h := congrArg Complex.re (hEZ a ha)
    simpa [Complex.re_sum, Complex.mul_re] using h
  have hNX : (N + 2) ^ e ≤ (X + 2) ^ ((s + 4) * e) := by
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    calc N + 2 ≤ (s + 2) * (X + 2) ^ 3 := by
          have h1 : (X + 1) ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : 2 ^ 3 ≤ (X + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h3 := Nat.mul_le_mul_left (s + 1) h1
          rw [hN]
          nlinarith
      _ ≤ (X + 2) ^ (s + 1) * (X + 2) ^ 3 := by
          apply Nat.mul_le_mul_right
          calc s + 2 ≤ 2 ^ (s + 1) := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := s + 1))
            _ ≤ (X + 2) ^ (s + 1) := Nat.pow_le_pow_left (by omega) _
      _ = (X + 2) ^ (s + 4) := by rw [← pow_add]
  have ecInProof_2 : X * X ≤ N := by
    rw [hN]
    calc X * X ≤ (X + 1) ^ 3 := by nlinarith [Nat.zero_le X]
      _ ≤ (s + 1) * (X + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
  have hSumMemSupport : s * (X * X * X) ≤ N := by
    rw [hN]
    apply Nat.mul_le_mul (Nat.le_succ s)
    calc X * X * X = X ^ 3 := by ring
      _ ≤ (X + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hbdImpl : ∀ i, |B i| ≤ N ∧ ∀ k, |A i k| ≤ N := by
    rintro ⟨a, ha⟩
    constructor
    · have hS1 : |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ ∑ i : m, ∑ j : n, (X : ℝ) * X := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have hai : |(a i j : ℝ)| ≤ (X : ℝ) := by exact_mod_cast hab a ha i j
        exact mul_le_mul hai (hx i j) (abs_nonneg _) (Nat.cast_nonneg _)
      have hS2 : ∑ i : m, ∑ j : n, (X : ℝ) * X = (s : ℝ) * (X * X) := by
        simp [Finset.sum_const, hs]; ring
      have hR : |(Z a ha : ℝ)| ≤ (N : ℝ) := by
        rw [← hreImpl a ha, abs_mul, Nat.abs_cast]
        have hE : (E a ha : ℝ) ≤ X := by exact_mod_cast hEX a ha
        calc (E a ha : ℝ) * |∑ i, ∑ j, (a i j : ℝ) * (x i j).re| ≤ (X : ℝ) * ((s : ℝ) * (X * X)) := by
              rw [← hS2]; exact mul_le_mul hE hS1 (abs_nonneg _) (Nat.cast_nonneg _)
          _ = ((s * (X * X * X) : ℕ) : ℝ) := by push_cast; ring
          _ ≤ N := by exact_mod_cast hSumMemSupport
      exact_mod_cast hR
    · intro k
      simp only [A, abs_mul, Nat.abs_cast]
      have h1 : (E a ha : ℤ) ≤ X := by exact_mod_cast hEX a ha
      have h2 := hab a ha k.1 k.2
      calc (E a ha : ℤ) * |a k.1 k.2| ≤ (X : ℤ) * X :=
            mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
        _ ≤ N := by exact_mod_cast ecInProof_2
  obtain ⟨hkerImpl, aevalElim_16⟩ := he 𝒮 N A B hbdImpl
  obtain ⟨q, z', hq0Impl, hq, lineInProof_2, hz'⟩ := aevalElim_16 ⟨fun k => (x k.1 k.2).re, by
    rintro ⟨a, ha⟩
    simp only [A, B, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast]
    rw [← hreImpl a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring⟩
  let U : Submodule ℚ (Matrix m n ℚ) :=
    { carrier := {w | ∀ a ∈ 𝒮, ∑ i, ∑ j, (a i j : ℚ) * w i j = 0}
      add_mem' := by
        intro u v hu hvImpl a ha
        simp [mul_add, Finset.sum_add_distrib, hu a ha, hvImpl a ha]
      zero_mem' := by
        intro a ha
        simp
      smul_mem' := by
        intro c u hu a ha
        have h := hu a ha
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : ℚ) * (c * u i j) = c * ∑ i, ∑ j, (a i j : ℚ) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [h, mul_zero] }
  have hcXImpl : ((N : ℤ) + 2) ^ e ≤ ((X : ℤ) + 2) ^ ((s + 4) * e) := by exact_mod_cast hNX
  have hPowEqBy_256 : OptimalSubvarieties.SubmoduleSpanCondition U ((X + 2) ^ ((s + 4) * e)) := by
    intro w hw
    let φ : (m × n → ℚ) →ₗ[ℚ] Matrix m n ℚ :=
      { toFun := fun y => Matrix.of fun i j => y (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hw' : (fun k : m × n => w k.1 k.2) ∈ Submodule.span ℚ
        {y | ∃ z : m × n → ℤ, (∀ k, |z k| ≤ ((N : ℤ) + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧
          y = fun k => (z k : ℚ)} := by
      apply hkerImpl
      rintro ⟨a, ha⟩
      have h : ∑ i, ∑ j, (a i j : ℚ) * w i j = 0 := hw a ha
      simp only [A, Fintype.sum_prod_type, Int.cast_mul, Int.cast_natCast, mul_assoc, ← Finset.mul_sum, h,
        mul_zero]
    have hφ : φ (fun k : m × n => w k.1 k.2) = w := by ext i j; rfl
    have h2 := Submodule.mem_map_of_mem (f := φ) hw'
    rw [← Submodule.span_image, hφ] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨y, ⟨z, hzb, hz0Impl, rfl⟩, rfl⟩
    refine ⟨?_, Matrix.of fun i j => z (i, j), ?_, ?_⟩
    · intro a ha
      have h := hz0Impl ⟨a, ha⟩
      simp only [A, Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum] at h
      have h' := (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (hE0 a ha).ne')
      have h'' := congrArg (Int.cast : ℤ → ℚ) h'
      push_cast at h''
      exact h''
    · intro i j
      have := hzb (i, j)
      simp only [Matrix.of_apply]
      push_cast
      exact this.trans hcXImpl
    · ext i j
      rfl
  refine ⟨q, fun i j => -z' (i, j), U, hq0Impl, hq.trans hNX, ?_, hPowEqBy_256, fun w => Iff.rfl, ?_, ?_⟩
  · intro i j
    rw [abs_neg]
    exact (lineInProof_2 (i, j)).trans hcXImpl
  · intro a ha
    have h1 := hEZ a ha
    have h2 := congrArg (Int.cast : ℤ → ℂ) (hz' ⟨a, ha⟩)
    simp only [A, B, Fintype.sum_prod_type] at h2
    push_cast at h2
    have hE : (E a ha : ℂ) ≠ 0 := by exact_mod_cast (hE0 a ha).ne'
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0Impl.ne'
    set S1 := ∑ i, ∑ j, (a i j : ℂ) * x i j with hS1
    set S2Impl := ∑ i, ∑ j, (a i j : ℂ) * (z' (i, j) : ℂ) with hS2
    have h2' : (E a ha : ℂ) * S2Impl = q * Z a ha := by
      rw [← h2, hS2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsplit : ∑ i, ∑ j, (a i j : ℂ) * (x i j + ((-z' (i, j) : ℤ) : ℂ) / (q : ℂ)) = S1 - S2Impl / q := by
      rw [hS1, hS2, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hsplit]
    have key : (E a ha : ℂ) * (S1 - S2Impl / q) = 0 := by
      rw [mul_sub, ← mul_div_assoc, h1, h2']
      field_simp
      ring
    exact (mul_eq_zero.mp key).resolve_left hE
  · intro K _ _ w
    constructor
    · intro hw a ha
      refine Submodule.span_induction (p := fun w _ => ∑ i, ∑ j, (a i j : K) * w i j = 0) ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨u, hu, rfl⟩
        have h : ∑ i, ∑ j, (a i j : ℚ) * u i j = 0 := hu a ha
        have h' := congrArg (Rat.cast : ℚ → K) h
        push_cast at h'
        simpa [Matrix.map_apply] using h'
      · simp
      · intro u v _ _ hu hvImpl
        simp [mul_add, Finset.sum_add_distrib, hu, hvImpl]
      · intro c u _ hu
        simp only [Matrix.smul_apply, smul_eq_mul]
        calc ∑ i, ∑ j, (a i j : K) * (c * u i j) = c * ∑ i, ∑ j, (a i j : K) * u i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 0 := by rw [hu, mul_zero]
    · intro hw
      classical
      let b := Module.Basis.ofVectorSpace ℚ K
      let T : Finset (Module.Basis.ofVectorSpaceIndex ℚ K) :=
        Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (b.repr (w i j)).support
      have hrep : ∀ i j, w i j = ∑ l ∈ T, b l * ((b.repr (w i j) l : ℚ) : K) := by
        intro i j
        have hsub : (b.repr (w i j)).support ⊆ T := by
          intro l hl
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hl⟩⟩
        conv_lhs => rw [← b.linearCombination_repr (w i j)]
        rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun l (c : ℚ) => c • b l) (fun l _ => zero_smul ℚ _)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Rat.smul_def, mul_comm]
      let v : Module.Basis.ofVectorSpaceIndex ℚ K → Matrix m n ℚ := fun l => Matrix.of fun i j => b.repr (w i j) l
      have hvImpl : ∀ l, v l ∈ U := by
        intro l a ha
        have h0 : ∑ i, ∑ j, (a i j : ℚ) • w i j = 0 := by
          rw [← hw a ha]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Rat.smul_def]
          push_cast
          rfl
        have h1 := congrArg (fun y => b.repr y l) h0
        simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
          map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
        simpa [v] using h1
      have hw2Impl : w = ∑ l ∈ T, b l • (v l).map (Rat.cast : ℚ → K) := by
        ext i j
        rw [hrep i j, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp [v]
      rw [hw2Impl]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨v l, hvImpl l, rfl⟩)
end OptimalSubvarieties.OfVectorSpaceIndexCoeFinsetSumTheory
end
section
namespace OptimalSubvarieties.ModNatDivNatTheory
open Matrix OptimalSubvarieties OptimalSubvarieties.ThetaValueBounds OptimalSubvarieties.MulDenEqNumDenPosTheory SiegelModularVarieties
theorem submoduleInProof_311 (logLeMul : SiegelModularVarieties.ModelSequenceOfBlowupsCondition) (hA : OptimalSubvarieties.ThetaValueBounds.ContainsSpecialLinearCardCondition_41) : OptimalSubvarieties.ThetaValueBounds.ContainsSpecialLinearSubring := by
  intro g r m R₀ hB₀ β β' hCardEqPolynomialIdentity
  obtain ⟨c, hAevalEqDFunLike, hc⟩ := hA (idealMvPowerSeries_2 g) (Fin r) _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  rw [SiegelOptimalBounds.addIdentity_3] at hAevalEqDFunLike
  refine ⟨(m * r + 3 + 2 + m) * c, (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), fun τ hτ v ψ D X hvImpl hψ hE hR => ?_⟩
  clear β β' hAevalEqDFunLike hCardEqPolynomialIdentity hB₀
  have hreImpl := fun b => divNatIdentity ψ D (fun l => (hψ l).1) b v
  generalize (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (derivationInProof (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ = V at hR hreImpl
  obtain ⟨B, hB⟩ : ∃ B, B = {b : Fin (m * r) → ℤ | (∀ j, |(b j : ℝ)| ≤ X) ∧ ∃ (e : ℕ) (a : idealMvPowerSeries_2 g → ℤ), 0 < e ∧ (e : ℝ) ≤ X ∧
    e • (V *ᵥ fun j => (b j : ℝ)) = fun i => (a i : ℝ)} := ⟨_, rfl⟩
  obtain ⟨q, z, U, q0, q1Impl, z1Impl, U1Impl, U2Impl, submonoidInProof_8, NumberFieldWeierstrassCurveCondition_18⟩ := hc (m * r * (X * ((X + 2) ^ m * X)) + X + 1)
    {a | ∃ b ∈ B, ∃ i, a = matrixInProof_476 ψ D b i} (matrixInProof_12 v) (fun i j => (hvImpl i j).trans (by exact_mod_cast Nat.le_add_left 1 _)) (by
      rintro _ ⟨b, hb, i, rfl⟩
      rw [hB] at hb
      obtain ⟨b1Impl, e, a, e0, e1, e2⟩ := hb
      have e3Impl : e ≤ X := by exact_mod_cast e1
      refine ⟨fun k j => (matrixMatrix_10 ψ D b i (fun p => by exact_mod_cast b1Impl p) (fun l => (hψ l).2.2.2) (fun l => (hψ l).2.1)
        k j).trans ?_, e, (∏ l, D l : ℕ) * a i, e0, by omega, ?_⟩
      · push_cast
        linarith [Int.natCast_nonneg X]
      · have h1 : (e : ℝ) * ∑ k, ∑ j, ((matrixInProof_476 ψ D b i k j : ℤ) : ℝ) * v k j = (∏ l, D l : ℕ) * (a i : ℝ) := by
          rw [matrixIdentity_490, hreImpl, mul_left_comm, ← congrFun e2 i, Pi.smul_apply, nsmul_eq_mul]
        have h2 := congrArg Complex.ofReal h1
        simp only [matrixInProof_12, map_apply]
        push_cast at h2 ⊢
        exact h2)
  have hb : (m * r * (X * ((X + 2) ^ m * X)) + X + 1 + 2) ^ c ≤ (X + 2) ^ ((m * r + 3 + 2 + m) * c) := by
    rw [pow_mul, pow_add _ _ m]
    exact Nat.pow_le_pow_left (isIntegralEqAdd _ _ _ (Nat.one_le_pow _ _ (by omega))) _
  have hU : ∀ w, w ∈ U ↔ ∀ b ∈ B, ∀ i, univEraseDivNat ψ D b w i = 0 := fun w => (U2Impl w).trans
    ⟨fun h b hb i => (matrixIdentity_490 ψ D b w i).symm.trans (h _ ⟨b, hb, i, rfl⟩), by
      rintro h _ ⟨b, hb, i, rfl⟩
      exact (matrixIdentity_490 ψ D b w i).trans (h b hb i)⟩
  refine ⟨q, z, U, q0, q1Impl.trans hb, fun i j => (z1Impl i j).trans (by exact_mod_cast hb), wordInProof U1Impl hb, fun a ha w hw => ?_,
    (NumberFieldWeierstrassCurveCondition_18 ℝ _).2 fun a ha => ?_, fun φ hφ ⟨b, hb⟩ w hw => ?_⟩
  · obtain ⟨𝔷, h1, h2⟩ := (logLeMul g).2.2.2.1 (Set.range fun l => derivationInProof (ψ l))
    have h3 := (h1 a).1 (((logLeMul g).2.2.2.2 τ hτ).2 𝔷 ((h2 _).2 (by
      rintro _ ⟨l, rfl⟩
      have : -ofRealIdentity τ * toR (derivationInProof (ψ l)) = toR (derivationInProof (ψ l)) * -ofRealIdentity τ := (hψ l).2.2.1
      rwa [neg_mul, mul_neg, neg_inj] at this)) ha)
    refine (hU _).2 fun b hb i => ?_
    rw [mulEqSum_4 ψ D b a fun l => h3 _ ⟨l, rfl⟩]
    exact Finset.sum_eq_zero fun i' _ => by rw [(hU w).1 hw b hb, mul_zero]
  · have h1 := submonoidInProof_8 a ha
    have h2 : ∀ i j, (v + matrixInProof_4 (algebraMapIdentity_5 q z)) i j = v i j + z i j / q := fun i j => by
      simp [matrixInProof_4, algebraMapIdentity_5, div_eq_inv_mul]
    simp only [matrixInProof_12, map_apply] at h1
    simp only [h2]
    exact_mod_cast h1
  · choose t ht using fun j => (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hE (hφ j))
    have h1 : ∀ j i k, φ j i k = ∑ l, t j l * (ψ l i k : ℚ) := fun j i k => by
      rw [← ht j, Matrix.sum_apply]
      rfl
    obtain ⟨N, inlInr_2, n, hn⟩ := mulIdentity_314 fun p : Fin (m * r) => t p.modNat p.divNat * D p.divNat
    obtain ⟨e, e0, a, ha⟩ := mulIdentity_314 fun i => N * b i
    have P0 : (∏ l, D l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => (hψ l).1.ne'
    obtain ⟨s, s0, hs⟩ := hR n ⟨e, a, e0, funext fun i => by
      have h2 : ∑ j, ∑ k, ((φ j i k : ℚ) : ℝ) * v k j = b i := by
        rw [← congrFun hb i, Finset.sum_apply]
        rfl
      have h3 := (hreImpl n i).symm.trans (sumIdentity_212 ψ D φ t h1 N n hn v i)
      rw [h2, mul_assoc, mul_left_comm] at h3
      rw [Pi.smul_apply, nsmul_eq_mul, mul_left_cancel₀ (Nat.cast_ne_zero.2 P0) h3]
      exact_mod_cast ha i⟩
    rw [← hB] at hs
    funext i
    have h2 : ∀ x ∈ Submodule.span ℤ B, univEraseDivNat ψ D x w i = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact (hU w).1 hw x hx i
      | zero => simp [univEraseDivNat]
      | add _ _ _ _ p p' => rw [addIdentity_313, p, p', add_zero]
      | smul _ _ _ p => rw [mulIdentity_454, p, mul_zero]
    have h3 := h2 _ hs
    rw [mulIdentity_454, sumIdentity_212 ψ D φ t h1 N n hn w i] at h3
    rw [Finset.sum_apply]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (Int.cast_ne_zero.2 s0))).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.2 inlInr_2.ne') (Nat.cast_ne_zero.2 P0))
end OptimalSubvarieties.ModNatDivNatTheory
end
section
namespace OptimalSubvarieties.MulDenEqNumDenPosTheory
open Matrix OptimalSubvarieties OptimalSubvarieties.ThetaValueBounds SiegelModularVarieties
open OptimalSubvarieties.ThetaGaloisOrbits (IsSymmSubCondition)
theorem submoduleInProof_335 (hA : OptimalSubvarieties.ThetaValueBounds.ContainsSpecialLinearCardCondition_41) : OptimalSubvarieties.ThetaValueBounds.ContainsSpecialLinearSubmodule_4 := by
  intro g r R₀ hB₀ β β'
  obtain ⟨isAdicCompleteIdeal_2, hAevalEqDFunLike, hCNotMemAdjoin⟩ := hA (Fin r) (Fin r) _ (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  rw [SiegelOptimalBounds.addIdentity_3] at hAevalEqDFunLike
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (idealMvPowerSeries_2 g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * isAdicCompleteIdeal_2) * isAdicCompleteIdeal_2 + k₁ * isAdicCompleteIdeal_2 := ⟨_, rfl⟩
  refine ⟨c, SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hB₀ (by rw [hc, hk₁, hm₀]; repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)), ?_⟩
  clear β β' hAevalEqDFunLike hB₀
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have hLeAddLeftIdentity_4 : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : OptimalSubvarieties.subringInProof_9 g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = matrixInProof_325 B B') ∨
      ∃ i j, a = starIdentity_4 i j}
  have hCardIdentity_4 : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have hJImpl : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := oneBound_133
      have h1 := mulLeCard_4 (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (mulLeCard_4 B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) hJImpl) hB i j
      have h2 := mulLeCard_4 (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (mulLeCard_4 Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) hJImpl) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, matrixInProof_325, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact starIdentityLeN i' j' i j (by exact_mod_cast hLeAddLeftIdentity_4)
  obtain ⟨-, -, W, -, -, -, hWithReducible_5, hW, -, -⟩ := hCNotMemAdjoin X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨hCardIdentity_4 a ha, 1, 0, one_pos, hLeAddLeftIdentity_4, by simp⟩
  have hSpanIdentity_2 : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → NegZeroBoxCondition χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (starIdentity_4 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [starIdentityEqSub] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : OptimalSubvarieties.subringInProof_9 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : OptimalSubvarieties.subringInProof_9 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * bkImpl w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← matrixCast_8, traceIdentity_18 _ hsym]
      have h := hχ' (matrixInProof_325 B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => submoduleEqZero_11 _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, hspanImpl⟩ := evalEqZero_3 W hWithReducible_5
  have hIsSymmIdentity : ∀ l, (χ l).IsSymm := fun l => (hSpanIdentity_2 _ (hχ l).1).1
  have hPowEqBy_304 : (X₁ + 2) ^ isAdicCompleteIdeal_2 ≤ (X + 2) ^ (k₁ * isAdicCompleteIdeal_2) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ isAdicCompleteIdeal_2
    rw [hX₁, hk₁]; exact uniformPoints_5 m₀ X
  refine ⟨χ, fun l => ⟨hSpanIdentity_2 _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ isAdicCompleteIdeal_2 ≤ (X + 2) ^ c :=
      hPowEqBy_304.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ isAdicCompleteIdeal_2 : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn logInProof_151 hs hXY hsY arithmeticAllDegreesForm
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ isAdicCompleteIdeal_2 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have hLeAddLeftIdentity_7 : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have hByIdentity_235 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = starIdentity_4 i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := matrixSumApply_3 b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact starIdentityLeN i' j' i j (by exact_mod_cast hLeAddLeftIdentity_7)
  have hSe : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, hIdealIdentity_6, hSingleIdentityDivisibility⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have hWithReducible : e ≤ Y := by exact_mod_cast hIdealIdentity_6
        calc e * n ≤ Y * Y := Nat.mul_le_mul hWithReducible logInProof_151
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun hSingleIdentityDivisibility ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [aevalEqSum_3, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [traceIdentity_18 _ (hIsSymmIdentity l)]
        ring
    · exact ⟨1, 0, one_pos, hLeAddLeftIdentity_7, by rw [starIdentityEqSub, matrixTransposeApplyEq hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, hWithReducible_6, hL, heightLeFinrank, hK⟩ := hCNotMemAdjoin X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast hByIdentity_235)) (fun A hA => ⟨hS A hA, hSe A hA⟩)
  have hPowEqBy_156 : (X₂ + 2) ^ isAdicCompleteIdeal_2 ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have hNLePow_3 : N₁ ≤ (Y + 2) ^ (k₁ * isAdicCompleteIdeal_2) := by
      rw [hN₁]; exact hPowEqBy_304.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * isAdicCompleteIdeal_2) := by
      rw [pow_add, hX₂]
      exact (powBoundInProof_29 (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl hNLePow_3)
    calc (X₂ + 2) ^ isAdicCompleteIdeal_2 ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * isAdicCompleteIdeal_2)) ^ isAdicCompleteIdeal_2 := Nat.pow_le_pow_left h1 isAdicCompleteIdeal_2
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * isAdicCompleteIdeal_2) * isAdicCompleteIdeal_2) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have hq0Impl : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hWithReducible_2 : ∀ i j, z j i = z i j := by
    intro i j
    have h := heightLeFinrank (starIdentity_4 i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (starIdentityEqSub (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [matrixTransposeApplyEq hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' hq0Impl] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans hPowEqBy_156, fun i j => (hzb i j).trans (by exact_mod_cast hPowEqBy_156),
    wordInProof hWithReducible_6 hPowEqBy_156, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [algebraMapIdentity_5, Matrix.smul_apply, Matrix.map_apply, hWithReducible_2 i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (starIdentity_4 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [starIdentityEqSub] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [aevalEqSum_3]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← traceIdentity_18 _ (hIsSymmIdentity l), (hSpanIdentity_2 _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [starIdentityEqSub, matrixTransposeApplyEq (isSymmInProof_2 w w') i j, sub_self]
  · have existsNeZeroInjective : ∀ i j, (s + matrixInProof_12 (matrixInProof_4 (algebraMapIdentity_5 q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [matrixInProof_12, matrixInProof_4, algebraMapIdentity_5, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [existsNeZeroInjective]
    exact heightLeFinrank a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← matrixCast_8, traceIdentity_18 _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [starIdentityEqSub]; simp only [Matrix.map_apply]; rw [matrixTransposeApplyEq hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hspanImpl hW')
    obtain ⟨N, hN, m, hm⟩ := aevalIdentity_34 t
    have hSumEqMul : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have hNormLeX : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hSumEqMul i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => traceIdentity_18 _ (hIsSymmIdentity l) s
      simp only [e1]
      rw [← aevalEqSum_3 m χ s, ← hβ, traceIdentity_18 _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hNormLeX ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := arithmeticAllDegreesForm m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, hIdealIdentity_6, hSingleIdentityDivisibility⟩ := hx
          rw [← aevalEqSum_3 x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, hIdealIdentity_6, hSingleIdentityDivisibility⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← aevalEqSum_3 m χ S'] at hz
    simp only [hNormLeX ℚ] at hz
    rw [traceIdentity_18 _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
end OptimalSubvarieties.MulDenEqNumDenPosTheory
end
section
namespace OptimalSubvarieties.ThetaValueBounds
open Matrix SiegelModularVarieties
theorem xMemSubmodule_18 (cardFactorial_4 : EffectiveLieBounds.ContainsSpecialLinearCardCondition_31) (κ : Type) [Fintype κ] (k : ℕ) {R₀ : ℕ} (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀)
    (β : Fintype.card κ ≤ R₀) (β' : k ≤ R₀) : ∃ c, c ≤ SiegelOptimalBounds.E 2 R₀ ∧ ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), IBImpl X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, hAevalEqDFunLike, he⟩ := cardFactorial_4 κ R₀ hB₀ β
  refine ⟨(k + 2) * e, (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), fun ε X A hA x hx => ?_⟩
  clear β β' hAevalEqDFunLike hB₀
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have h6Impl : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
theorem mulMemSubmodule_38 (cardFactorial_4 : EffectiveLieBounds.ContainsSpecialLinearCardCondition_31) (g r : ℕ) {R₀ : ℕ} (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀)
    (hValuePos_27 : g ≤ R₀) (β' : r ≤ R₀) : ∃ c, c ≤ SiegelOptimalBounds.E 4 R₀ ∧ ∀ (𝔩 : Submodule ℚ (matrixSymplecticGroup g ℚ)) (U : Submodule ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) (X : ℕ),
    SubmoduleSpanCondition 𝔩 X → SubmoduleSpanCondition U X → ∀ a ∈ 𝔩, SubringIsHomogeneousOneData a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ SubringIsHomogeneousOneData a ∧ ∀ w ∈ U, a * w ∈ U) ∧ IBImpl X c a} := by
  obtain ⟨c, hAevalEqDFunLike, hc⟩ := xMemSubmodule_18 cardFactorial_4 (Fin (Module.finrank ℚ (matrixSymplecticGroup g ℚ)) ⊕
    Fin (Module.finrank ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ)) × Fin (Module.finrank ℚ (OptimalSubvarieties.subringInProof_9 g r ℚ))) (Fintype.card (idealMvPowerSeries_2 g) + 3) (hB₀.E 1) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))) (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity)))
  rw [SiegelOptimalBounds.addIdentity_3] at hAevalEqDFunLike
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (matrixSymplecticGroup g ℚ))) + (c + 1), (SiegelOptimalBounds.polynomialIdentity_2 (k := 3) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  clear hValuePos_27 β' hAevalEqDFunLike hB₀
  obtain ⟨β, hβ, hβ'⟩ := sumEqW_2 h1
  obtain ⟨ω, hω, hScIdentity_4⟩ := sumEqW_2 h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => hScIdentity_4 _ (h4 _ (hω j).1)
  have hA := inlIff_7 β ω
  refine wMembership_14 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (existsMvPolynomialSingle β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, h6Impl⟩
    obtain ⟨h7, h8Impl⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, IBImpl.mprInProof fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := hScIdentity_4 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← h8Impl]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h9Impl, e⟩ := h6Impl (.inl i)
      exact e ▸ IBImpl.smul h9Impl (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.algebraicIndependentEqZero.mul (IBImpl.J g)).add ((IBImpl.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact IBImpl.aevalIff p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.existsCharZeroIsAlgClosed.mono (by omega) _ _, IBImpl.aevalIff p q]
theorem cardFactorialCard (cardFactorial_4 : EffectiveLieBounds.ContainsSpecialLinearCardCondition_31) (m1 : SubringSubalgebraCondition) (prodEqMul : CharZeroSymplecticGroupCondition) : ContainsSpecialLinearSubmodule_10 := by
  intro g r R₀ hB₀ β β'
  obtain ⟨c, hAevalEqDFunLike, hc⟩ := mulMemSubmodule_38 cardFactorial_4 g r hB₀ β β'
  refine ⟨Fintype.card (idealMvPowerSeries_2 (g + r)) + (Fintype.card (idealMvPowerSeries_2 (g + r)) + (2 * Fintype.card (idealMvPowerSeries_2 g) + 7 + (Fintype.card (idealMvPowerSeries_2 g) + c + 1)) +
    (2 * Fintype.card (idealMvPowerSeries_2 g) + 7)), (SiegelOptimalBounds.polynomialIdentity_2 (k := 4) hB₀ (by repeat' first | (apply SiegelOptimalBounds.Le.succPos; with_reducible assumption) | (apply SiegelOptimalBounds.Le.primrecGtUnpair_3; with_reducible assumption; decide) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.primrecGtFactorial | apply SiegelOptimalBounds.Le.cardInProof_13 | apply SiegelOptimalBounds.Le.cardInProof_14 | apply SiegelOptimalBounds.Le.cardInProof_16 | apply SiegelOptimalBounds.Le.cardInProof_17 | apply SiegelOptimalBounds.Le.cardInProof_15 | apply SiegelOptimalBounds.Le.cardInProof_12 | apply SiegelOptimalBounds.Le.finrankIdentity))), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl _ h A hA => ?_⟩
  clear β β' hAevalEqDFunLike hB₀
  have g1 := IBImpl.mulMembership h5 h6Impl h7 h8Impl h9Impl h10Impl
  have g2 := IBImpl.mulMembership (v := -v₀) (s := -s₀) h5 h6Impl h7 h8Impl (by simpa using h9Impl) (by simpa using h10Impl)
  have e1 : mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀) * mulMembership 1 (algebraMapIdentity_5 q (-v₀)) (algebraMapIdentity_5 q' (-s₀)) = 1 := by
    rw [(((prodEqMul g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((prodEqMul g r).1 ℚ).2.1]
    simp [submoduleEq, bkImpl]
  rw [inv_eq_right_inv e1] at h
  generalize mulMembership 1 (algebraMapIdentity_5 q v₀) (algebraMapIdentity_5 q' s₀) = G at *
  generalize mulMembership 1 (algebraMapIdentity_5 q (-v₀)) (algebraMapIdentity_5 q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (matrixSymplecticGroup (g + r) ℚ)) = W
  clear h5 h6Impl h7 h8Impl h9Impl h10Impl cardFactorial_4 prodEqMul
  have lin : ∀ (t t' u : ℚ) a a' (v v' : OptimalSubvarieties.subringInProof_9 g r ℚ) S S', G' * analyticAtIdentity t a v S * G + u • (G' * analyticAtIdentity t' a' v' S' * G) =
      G' * analyticAtIdentity (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : matrixSymplecticGroup g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ SubringIsHomogeneousOneData a ∧ ∀ w ∈ U, a * w ∈ U) → IBImpl X c a → IBImpl X 1 v →
      IBImpl X 1 S → G' * analyticAtIdentity (t : ℚ) a v S * G ∈ W := fun t a v hvImpl S hS ht ha b1Impl b2Impl b3Impl => by
    have b4Impl : IBImpl X (Fintype.card (idealMvPowerSeries_2 g) + c + 1) ((1 : ℚ) • analyticAtIdentity (t : ℚ) a v S) := by
      refine IBImpl.detEqFromCols 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [b1Impl.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), b2Impl.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (b2Impl.algebraicIndependentEqZero.mul (IBImpl.J g)).existsCharZeroIsAlgClosed.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), b3Impl.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (IBImpl.smul (a := 0) ht IBImpl.ackMembership).existsCharZeroIsAlgClosed.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (IBImpl.smul (a := 0) ht IBImpl.ackMembership).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B pointSubmoduleLePow phiInProof using (g2.mul b4Impl).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at phiInProof
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, hvImpl, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast pointSubmoduleLePow i j, Matrix.ext phiInProof⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : matrixSymplecticGroup g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ SubringIsHomogeneousOneData (0 : matrixSymplecticGroup g ℚ) ∧ ∀ w ∈ U, (0 : matrixSymplecticGroup g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [SubringIsHomogeneousOneData], fun w _ => by simp⟩
  obtain ⟨t, a, v, hvImpl, S, hS, e, p1, ⟨b, hb, p2⟩, p3Impl⟩ := (h A).1 hA
  have w1Impl := wMembership_14 W (fun a => G' * analyticAtIdentity 0 a (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 IBImpl.aevalIff IBImpl.aevalIff) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 p3Impl)
  have w2Impl := wMembership_14 W (fun v => G' * analyticAtIdentity 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 IBImpl.aevalIff (IBImpl.int hB) IBImpl.aevalIff) v (h3 hvImpl)
  have submoduleExpSym := wMembership_14 W (fun S => G' * analyticAtIdentity 0 0 (0 : OptimalSubvarieties.subringInProof_9 g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 IBImpl.aevalIff IBImpl.aevalIff (IBImpl.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem w1Impl (W.smul_mem 1 w2Impl)) (W.smul_mem 1 submoduleExpSym))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 IBImpl.aevalIff IBImpl.aevalIff IBImpl.aevalIff))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this
end OptimalSubvarieties.ThetaValueBounds
end

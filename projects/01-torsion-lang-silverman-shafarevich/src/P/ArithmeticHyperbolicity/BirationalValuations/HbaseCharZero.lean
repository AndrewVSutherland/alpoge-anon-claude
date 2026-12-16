import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData
import P.ArithmeticHyperbolicity.BirationalValuations.Derivation2
import P.ArithmeticHyperbolicity.BirationalValuations.ValuationLeOne
import P.ArithmeticHyperbolicity.BirationalValuations.FEqMatrixDependent
import P.ArithmeticHyperbolicity.BirationalValuations.IsTranscendenceBasisGtToRatAlgHom

namespace Arithmetic.BombieriLang.ToRatAlgHomProdDivDistribTheory

variable {K : Type} [Field K]

theorem prodBound_25 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (g : Fin n → Γ)
    (hg : ∀ j, g j ≤ 1) (j : Fin n) : ∏ j', g j' ≤ g j := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ j)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun j' _ => hg j')

theorem ptsLeEval (O : ValuationSubring K) {ι₁ : Type} [Fintype ι₁] {n m : ℕ} {t : ι₁ → ℕ} {level : ℕ}
    (hlevel : 0 < level) (c : ∀ i, Fin (t i) → K) (z : ∀ i, Fin (t i) → Fin m → Fin n → K)
    (wt : ∀ i, Fin (t i) → Fin m → Fin n → ℕ) (q : ∀ i, Fin (t i) → Fin m → K)
    (hc : ∀ i a, O.valuation (c i a) ^ level ≤ ∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j)
    (ValuationCondition : K → Prop) (x₀ : K) (hx₀ : x₀ ≠ 0) (valuationCondition_100 : ValuationCondition x₀)
    (mulLeAdd : ∀ i a e, ∃ y, ValuationCondition y ∧
      (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤ O.valuation y) :
    ∃ y, ValuationCondition y ∧ y ≠ 0 ∧ ∀ i, (∑ a, c i a * ∏ e, q i a e) ^ level / y ^ m ∈ O := by
  classical
  choose y hy hMaxBound_3 using mulLeAdd
  let g : Option (Σ i, Fin (t i) × Fin m) → K := fun r => match r with
    | none => x₀
    | some ⟨i, a, e⟩ => if y i a e = 0 then x₀ else y i a e
  have hg0 : ∀ r, g r ≠ 0 := by
    rintro (_ | ⟨i, a, e⟩)
    · exact hx₀
    · simp only [g]
      split_ifs with h
      exacts [hx₀, h]
  have hDerivativeIdentity_2 : ∀ r, ValuationCondition (g r) := by
    rintro (_ | ⟨i, a, e⟩)
    · exact valuationCondition_100
    · simp only [g]
      split_ifs
      exacts [valuationCondition_100, hy i a e]
  have hgleImpl : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level ≤
      O.valuation (g (some ⟨i, a, e⟩)) := by
    intro i a e
    simp only [g]
    split_ifs with h
    · have := hMaxBound_3 i a e
      rw [h, map_zero] at this
      exact this.trans zero_le
    · exact hMaxBound_3 i a e
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => O.valuation (g r)
  refine ⟨g r, hDerivativeIdentity_2 r, hg0 r, fun i => ?_⟩
  have htermImpl : ∀ a, O.valuation (c i a * ∏ e, q i a e) ^ level ≤ O.valuation (g r) ^ m := by
    intro a
    calc O.valuation (c i a * ∏ e, q i a e) ^ level
        = O.valuation (c i a) ^ level * ∏ e, O.valuation (q i a e) ^ level := by
          rw [map_mul, map_prod, mul_pow, Finset.prod_pow]
      _ ≤ (∏ e, ∏ j, O.valuation (z i a e j) ^ wt i a e j) * ∏ e, O.valuation (q i a e) ^ level :=
          mul_le_mul_left (hc i a) _
      _ = ∏ e, ((∏ j, O.valuation (z i a e j) ^ wt i a e j) * O.valuation (q i a e) ^ level) :=
          Finset.prod_mul_distrib.symm
      _ ≤ ∏ _e : Fin m, O.valuation (g r) :=
          Finset.prod_le_prod fun e _ => (hgleImpl i a e).trans (hr (some ⟨i, a, e⟩))
      _ = O.valuation (g r) ^ m := by simp
  have hpos : 0 < O.valuation (g r) ^ m := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (hg0 r))) m
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, map_pow, map_pow, div_le_one₀ hpos]
  rcases isEmpty_or_nonempty (Fin (t i)) with h | h
  · simp [Finset.univ_eq_empty, zero_pow hlevel.ne']
  · obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => O.valuation (c i a * ∏ e, q i a e)
    exact (pow_le_pow_left' (Valuation.map_sum_le _ fun a _ => ha₀ a) level).trans (htermImpl a₀)

end Arithmetic.BombieriLang.ToRatAlgHomProdDivDistribTheory

namespace Arithmetic.BombieriLang

open Arithmetic.V Arithmetic.V.SchemeSetting ToRatAlgHomProdDivDistribTheory

theorem hbaseCharZero : ArithmeticCondition_567 := by
  intro hLF hVolumeBound k K _ _ _ _ Y Δ p m τ f P ι h τ₀ f₀ hSLeUniv hbase O hValuationIdentity_9
  classical
  subst h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨-, hτ, -, isSymmInProof_32, hderImpl⟩ := hbase
  have hτ' : ∀ i, ι (τ₀ i) = τ i := fun i => by simpa using hτ i
  choose t c z lab hlab hc heq using fun i => hSLeUniv.2.2 i O hValuationIdentity_9
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin P.n => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  have hLogIdentity_18 : ∀ a : ℚ, algebraMap ℚ K a ∈ O := fun a => by simpa using hValuationIdentity_9 (a : k)
  obtain ⟨u', D, hSumMemIdentity, hKaehlerDifferentialIdentity, hJ0Impl, hJImpl⟩ := hLF ℚ K O ι.toRatAlgHom.fieldRange P.n
    (fun i => ⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩) T hLogIdentity_18 (isTranscendenceBasisGtToRatAlgHom ι τ₀ isSymmInProof_32)
  choose u hu using fun i => AlgHom.mem_fieldRange.1 (hSumMemIdentity i)
  have hu' : ∀ i, ι (u i) = u' i := hu
  have hcomp : ∀ a y, D a (ι y) = ι (P.aevalEqPolynomial a y) := fun a =>
    mapAddMapMulEq ι (D a) (P.aevalEqPolynomial a) τ₀ isSymmInProof_32 fun i => by
      rw [show ι (τ₀ i) = ((⟨ι (τ₀ i), ⟨τ₀ i, rfl⟩⟩ : ι.toRatAlgHom.fieldRange) : K) from rfl, hKaehlerDifferentialIdentity a i, hderImpl a i]
      split_ifs <;> simp
  set J := matrixDependent D u' with hJdef
  have hDifferentiableOnIdentity_2 : ι (P.matrixDet u) = J := by
    rw [hJdef, matrixDependent, ← Matrix.det_transpose, AbcStatement.Pair.matrixDet, RingHom.map_det]
    congr 1
    ext i a
    simp only [Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀,
      ← hu', hcomp]
  let D' : Fin P.n → Derivation k K K := fun a => derivationInProof_57 (D a)
  obtain ⟨-, logHeightLeFinrank⟩ := hVolumeBound k K P.n
  obtain ⟨ev, logHeightLeFinrank⟩ := logHeightLeFinrank m D'
  have hLevel_2 : ∀ a i, D' a (τ i) = if a = i then 1 else 0 := fun a i => by
    rw [derivationInProof_54, ← hτ' i]
    exact hKaehlerDifferentialIdentity a i
  have hjacImpl : ∀ w : Fin P.n → K, matrixDependent D' w = matrixDependent D w := fun w => by
    simp [matrixDependent, D', derivationInProof_54]
  have hf : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (matrixDependent D (z i a e) / J) := fun i => by
    rw [fEqMatrixDependent D' ev logHeightLeFinrank τ hLevel_2 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
    simp [hjacImpl]
  have hJvImpl : O.valuation J ≠ 0 := (map_ne_zero _).2 hJ0Impl
  have hz1Impl : ∀ i a e j, O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := hlab i a e j
    cases hl : lab i a e j with
    | none => simp
    | some jjImpl =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (valuationLeOne_24 Δ O hValuationIdentity_9 h) _
      · simp [hw]
  have hq1Impl : ∀ i a e, O.valuation (matrixDependent D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hJvImpl)]
    exact (hJImpl _ fun j => hT i a e j).1
  have hValuationLab : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight) *
      O.valuation (matrixDependent D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => hz1Impl i a e j) (pow_le_one' (hq1Impl i a e) _)
  refine ⟨u, ?_⟩
  have hL0Impl : P.matrixDet u ≠ 0 := fun h0 => hJ0Impl (by rw [← hDifferentiableOnIdentity_2, h0, map_zero])
  by_cases hunit : ∀ i, O.valuation (u' i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := ptsLeEval O Δ.valuePos_15 c z (fun i a e j => (lab i a e j).elim 0 Δ.weight)
      (fun i a e => matrixDependent D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using hValuationLab i a e⟩
    refine ⟨1, hL0Impl, one_ne_zero, fun i => ?_, Or.inl ⟨fun i => by rw [hu']; exact hunit i, rfl⟩⟩
    rw [hDifferentiableOnIdentity_2, hf]
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u' i₀ ≠ 0 := fun h0 => hJ0Impl (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, hNeZeroOfMemUnitSphereDistinct, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u' i₀, hu0, hlt⟩
      · refine ⟨(u' i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let ValuationCondition : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.GroundMvPolynomialMonicDownData O j x ∧ y = x ^ Δ.weight j)
    have mulLeAdd : ∀ i a e, ∃ y, ValuationCondition y ∧ (∏ j, O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight) *
        O.valuation (matrixDependent D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := hlab i a e j
        cases hl : lab i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some jjImpl =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight jjImpl, ⟨x, hx1, Or.inr ⟨jjImpl, hx, rfl⟩⟩, by simpa [hw] using hValuationLab i a e⟩
          replace hj := lt_of_le_of_ne (valuationLeOne_24 Δ O hValuationIdentity_9 hlj) hj
          refine ⟨z i a e j ^ Δ.weight jjImpl, ⟨z i a e j, hj, Or.inr ⟨jjImpl, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (lab i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (hq1Impl i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (lab i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prodBound_25 _ (fun j' => hz1Impl i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight jjImpl) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (matrixDependent D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hJvImpl)]
          exact (hJImpl _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(matrixDependent D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, hPowEqAeval, hy0, hy⟩ := ptsLeEval O Δ.valuePos_15 c z (fun i a e j => (lab i a e j).elim 0 Δ.weight)
      (fun i a e => matrixDependent D (z i a e) / J) hc ValuationCondition (x₀ ^ Δ.level) (pow_ne_zero _ hNeZeroOfMemUnitSphereDistinct)
      ⟨x₀, hx₀, Or.inl rfl⟩ mulLeAdd
    refine ⟨y, hL0Impl, hy0, fun i => ?_, Or.inr hPowEqAeval⟩
    rw [hDifferentiableOnIdentity_2, hf]
    exact hy i

end Arithmetic.BombieriLang

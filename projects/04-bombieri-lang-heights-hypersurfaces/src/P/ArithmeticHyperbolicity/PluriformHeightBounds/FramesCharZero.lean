import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData
import P.ArithmeticHyperbolicity.SpecializationHeights.LogHeightLeTotalWeight
import P.ArithmeticHyperbolicity.SpecializationHeights.Pull

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height

namespace Arithmetic.BombieriLang.LastTotalWeightTheory

theorem insertDistinct_2 {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} (Δ : ModelCountSizeEqnData Y) {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (hΔ : Δ.IndependentRatiosValuationSubring m τ f) :
    f 0 ≠ 0 ∧ AlgebraicIndependent k fun l : Fin p => f l.succ / f 0 := by
  obtain ⟨-, ⟨h0, g, hg, hgf⟩, -⟩ := hΔ
  have hT : (PiTensorProduct.tprod K fun _ => wedgeD k p τ : PluriForm k K p m) ≠ 0 := by
    intro h
    apply h0
    simp [existsSubalgebraAlgebraicIndependent, h]
  have rEqZero : f 0 ≠ 0 := by
    intro h
    apply h0
    simp [existsSubalgebraAlgebraicIndependent, h]
  refine ⟨rEqZero, ?_⟩
  convert hg using 1
  funext l
  have h1 := hgf l
  simp only [existsSubalgebraAlgebraicIndependent, smul_smul] at h1
  rw [div_eq_iff rEqZero]
  exact smul_left_injective K hT h1

theorem formEqNull {K₀ : Type} [Field K₀] [CharZero K₀] {p M : ℕ} {τ₀ : Fin p → K₀}
    (hτ : IsTranscendenceBasis ℚ τ₀) (f₀ : Fin (p + 1) → K₀) (rEqZero : f₀ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0) (x : Fin (M + 1) → K₀) :
    ∃ (G : Finset K₀) (C₃ C₄ : ℝ), 0 ≤ C₃ ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K₀ F),
      (∀ a ∈ G, a ∈ z.A) → (∀ q : ℚ, (q : K₀) ∈ z.A ∧ z.val q = q) →
        logHeight (fun i => z.val (x i)) ≤ C₃ * logHeight (fun i => z.val (f₀ i)) + C₄ * finrank ℚ F := by
  classical
  set g : Fin p → K₀ := fun l => f₀ l.succ / f₀ 0
  choose N R hlead hrel using fun i => monicEqZero hτ hind (x i)
  choose A E hE hMulLeExp_5 using fun (i : Fin (M + 1)) (j : Fin (N i + 2)) => logHeightLeTotalWeight_3 (R i j)
  refine ⟨Finset.univ.image f₀ ∪ {(f₀ 0)⁻¹} ∪ Finset.univ.image x ∪
      Finset.univ.image (fun i => (aeval g (R i (Fin.last _)))⁻¹),
    ∑ i, ∑ j, E i j * p, ∑ i, (Real.log (N i + 1) + ∑ j, A i j),
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hE i j) (Nat.cast_nonneg p), ?_⟩
  intro F _ _ z hG hq
  have hf : ∀ j, f₀ j ∈ z.A := fun j => hG _ (by simp)
  have hLogHeight_10 : (f₀ 0)⁻¹ ∈ z.A := hG _ (by simp)
  have hx : ∀ i, x i ∈ z.A := fun i => hG _ (by simp)
  have hli : ∀ i, (aeval g (R i (Fin.last _)))⁻¹ ∈ z.A := fun i => hG _ (by simp)
  have hgeImpl : ∀ l, g l = f₀ l.succ * (f₀ 0)⁻¹ := fun l => div_eq_mul_inv _ _
  have hgA : ∀ l, g l ∈ z.A := fun l => by
    rw [hgeImpl]
    exact z.A.mul_mem (hf _) hLogHeight_10
  set H := logHeight fun i => z.val (f₀ i)
  have hv0Impl : z.val (f₀ 0) * z.val (f₀ 0)⁻¹ = 1 := by
    rw [← algebraMapInProof_2 z (hf 0) hLogHeight_10, mul_inv_cancel₀ rEqZero, valuationEqOne]
  have hgvImpl : ∀ l, z.val (g l) = z.val (f₀ l.succ) / z.val (f₀ 0) := fun l => by
    rw [hgeImpl, algebraMapInProof_2 z (hf _) hLogHeight_10, eq_div_iff (left_ne_zero_of_mul_eq_one hv0Impl), mul_assoc,
      mul_comm (z.val (f₀ 0)⁻¹), hv0Impl, mul_one]
  have hgh : ∀ l, logHeight₁ (z.val (g l)) ≤ H := fun l => by
    rw [hgvImpl, logHeight₁_div_eq_logHeight]
    have : ![z.val (f₀ l.succ), z.val (f₀ 0)] = (fun i => z.val (f₀ i)) ∘ ![l.succ, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (z.val (g l)) ≤ p * H := by
    calc _ ≤ ∑ _l : Fin p, H := Finset.sum_le_sum fun l _ => hgh l
      _ = p * H := by simp
  have hi : ∀ i, logHeight₁ (z.val (x i)) ≤
      (∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F := by
    intro i
    have hc := fun j => mvPolynomialIdentity_16 z hq g hgA (R i j)
    have hEvalIdentity_2 := sumEqZero_10 z _ (x i) (fun j => (hc j).1) (hx i) (hrel i)
    have hCoeffNeHlead := valuationNeZero z (hlead i) (hc _).1 (hli i)
    have h1 := logHeightLeTotalWeight _ _ hCoeffNeHlead hEvalIdentity_2
    have h2 := heightBound_2 fun j => z.val (aeval g (R i j))
    have h3 : ∀ j, logHeight₁ (z.val (aeval g (R i j))) ≤ finrank ℚ F * A i j + E i j * p * H := fun j => by
      rw [(hc j).2, ← totalWeight_eq_finrank]
      calc _ ≤ _ := hMulLeExp_5 i j F fun l => z.val (g l)
        _ ≤ totalWeight F * A i j + E i j * (p * H) := by gcongr; exact hE i j
        _ = _ := by ring
    have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
    rw [totalWeight_eq_finrank] at h1
    linarith
  calc logHeight (fun i => z.val (x i)) ≤ ∑ i, logHeight₁ (z.val (x i)) := heightBound_2 _
    _ ≤ ∑ i, ((∑ j, E i j * p) * H + (Real.log (N i + 1) + ∑ j, A i j) * finrank ℚ F) :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]

end Arithmetic.BombieriLang.LastTotalWeightTheory

namespace Arithmetic.BombieriLang

open LastTotalWeightTheory

theorem framesCharZero : FramesCondition_8 := by
  classical
  intro frames valuesDsimp_2 arithmeticCondition_39 k K _ _ _ _ Y Δ p m τ f hΔ ε hε
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨P, ι, h, τ₀, f₀, hB⟩ := valuesDsimp_2 k K Y Δ p m τ f hΔ
  obtain ⟨r, u, G₁, C₁, hu, logHeightInProof_9⟩ := arithmeticCondition_39 k K Y Δ p m τ f P ι h τ₀ f₀ hΔ hB
  obtain ⟨-, -, hf, hInjectiveEqRingHom, -⟩ := hB
  obtain ⟨hInsertDistinct_2, hAlgebraicIndependentIdentity_11⟩ := insertDistinct_2 Δ hΔ
  have rEqZero : f₀ 0 ≠ 0 := fun h0 => hInsertDistinct_2 (by rw [← hf 0, h0, map_zero])
  have hind : AlgebraicIndependent ℚ fun l : Fin p => f₀ l.succ / f₀ 0 := by
    have h1 : AlgebraicIndependent ℚ fun l : Fin p => f l.succ / f 0 :=
      hAlgebraicIndependentIdentity_11.restrictScalars (algebraMap ℚ k).injective
    apply AlgebraicIndependent.of_comp ι.toRatAlgHom
    convert h1 using 1
    funext l
    simp [hf, map_div₀]
  subst h
  obtain ⟨G₀, C₃, C₄, hValuePos_31, hbound⟩ := formEqNull hInjectiveEqRingHom f₀ rEqZero hind P.x
  set ε' := ε / ((1 + ε) * (m * C₃ + 1)) with logHeightInProof_21
  have hmC : 0 < (m : ℝ) * C₃ + 1 := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hValuePos_31
    linarith
  have hε' : 0 < ε' := by positivity
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 => hu β (by
    unfold AbcStatement.Pair.matrixDet
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  obtain ⟨G₂, hG₂⟩ := frames P (Fin r) u hu0 hu ε' hε'
  refine ⟨G₁ ∪ (G₀ ∪ G₂).image ι, fun d => ?_⟩
  obtain ⟨C₂, hC₂⟩ := hG₂ d (Set.mem_univ d)
  refine ⟨(1 + ε) * (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d), fun F _ _ _ hd z hG hLogLeZ_2 => ?_⟩
  have hkA : ∀ a : k, algebraMap k K a ∈ z.A := fun a => by
    by_contra hn
    have h1 := hLogLeZ_2 a
    rw [valueEqZero_543 z hn] at h1
    have ha : a = 0 := (map_eq_zero_iff _ (algebraMap k F).injective).mp h1.symm
    exact hn (by rw [ha, map_zero]; exact z.A.zero_mem)
  have hIrreducibleIdentity : ∀ q : ℚ, (q : K) ∈ z.A ∧ z.val q = q := fun q => by
    have e : (q : K) = algebraMap k K (q : k) := (map_ratCast _ q).symm
    refine ⟨e ▸ hkA q, ?_⟩
    rw [e, hLogLeZ_2, map_ratCast]
  set z' := pull ι z
  have hq' : ∀ q : ℚ, (q : P.K) ∈ z'.A ∧ z'.val q = q := fun q => by
    have e : ι q = q := map_ratCast ι q
    refine ⟨show ι q ∈ z.A from e ▸ (hIrreducibleIdentity q).1, ?_⟩
    rw [pullIdentity_15, e, (hIrreducibleIdentity q).2]
  have hSumIdentity_15 : ∀ a ∈ G₀ ∪ G₂, a ∈ z'.A := fun a ha => show ι a ∈ z.A from
    hG _ (Finset.mem_union_right _ (Finset.mem_image_of_mem ι ha))
  have hG₁ : ∀ a ∈ G₁, a ∈ z.A := fun a ha => hG _ (Finset.mem_union_left _ ha)
  obtain ⟨a, b, hH⟩ := logHeightInProof_9 F z hG₁ hLogLeZ_2
  have hLinearIndependentGt := hC₂ F hd z' (fun g hg => hSumIdentity_15 g (Finset.mem_union_right _ hg)) (fun q => (hq' q).1) a b
  have hX := hbound F z' (fun g hg => hSumIdentity_15 g (Finset.mem_union_left _ hg)) hq'
  simp only [z', pullIdentity_15, hf] at hLinearIndependentGt hX
  rw [hd] at hH hX
  set H := logHeight fun i => z.val (f i)
  set X := logHeight fun i => z.val (ι (P.x i))
  set B := Δ.heightOneSpectrumValuation_4 fun i => z.val (Y.x i)
  set L := Real.log |(discr F : ℝ)|
  have hH0 : 0 ≤ H := logHeight_nonneg _
  have hB0 : 0 ≤ B := finsum_nonneg fun w => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hL0Impl : 0 ≤ L := Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hδ : (1 + ε) * (m * ε' * C₃) ≤ ε := by
    have e : (1 + ε) * (m * ε' * C₃) = ε * (m * C₃) / (m * C₃ + 1) := by
      rw [logHeightInProof_21]
      field_simp
    rw [e, div_le_iff₀ hmC]
    nlinarith
  have e2 := mul_le_mul_of_nonneg_left hLinearIndependentGt hm0
  have e3Impl := mul_le_mul_of_nonneg_left hX (mul_nonneg hm0 hε'.le)
  have e4 : H ≤ m * ε' * C₃ * H + (m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d) + m * B := by nlinarith
  have e5 := mul_le_mul_of_nonneg_right hδ hH0
  have e6 := mul_le_mul_of_nonneg_left e4 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have hK : m * ε' * C₄ * d + m * C₂ * (1 + L) + C₁ * d ≤
      (m * ε' * |C₄| * d + m * |C₂| + |C₁| * d) * (1 + L) := by
    have k1Impl : m * ε' * C₄ * d ≤ m * ε' * |C₄| * d := by
      have := le_abs_self C₄
      have := mul_nonneg (mul_nonneg hm0 hε'.le) hd0Impl
      nlinarith
    have k2Impl : m * C₂ ≤ m * |C₂| := mul_le_mul_of_nonneg_left (le_abs_self C₂) hm0
    have k3 : C₁ * d ≤ |C₁| * d := mul_le_mul_of_nonneg_right (le_abs_self C₁) hd0Impl
    have k4 : 0 ≤ m * ε' * |C₄| * d := by positivity
    have k5 : 0 ≤ |C₁| * d := by positivity
    nlinarith [mul_nonneg k4 hL0Impl, mul_nonneg k5 hL0Impl, mul_le_mul_of_nonneg_right k2Impl (by linarith : (0 : ℝ) ≤ 1 + L)]
  have e7Impl := mul_le_mul_of_nonneg_left hK (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end Arithmetic.BombieriLang

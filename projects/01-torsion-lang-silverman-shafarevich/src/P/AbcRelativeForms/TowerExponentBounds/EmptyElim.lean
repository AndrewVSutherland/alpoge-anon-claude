import P.AbcRelativeForms.TowerExponentBounds.TowerFactorialCondition
import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg
import P.AbcRelativeForms.TowerExponentBounds.ValueNonnegUnfold

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht logarithmicRadical)

theorem lStrictBound (d n L : ℕ) : L < factorialInProof_18 d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem lLePow (d n : ℕ) : ∀ s L, L ≤ (fun L => factorialInProof_18 d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := lStrictBound d n L; omega : L ≤ factorialInProof_18 d n L + d + 3).trans (lLePow d n s _)

theorem powBoundInProof_551 (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_42 {σ : Type} {r g g' : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} (hg : g ≤ g') (h : 𝓛.CardNatAbsCondition g) : 𝓛.CardNatAbsCondition g' :=
  ⟨h.1.trans hg, fun i => boundedDegree hg (h.2.1 i), fun i => boundedDegree hg (h.2.2 i)⟩

def emptyElim_2 (d : ℕ) : IsAlgClosedCharZeroCondition_2 (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem emptyElim_5 (d g : ℕ) : (emptyElim_2 d).CardNatAbsCondition g :=
  ⟨by
    have : IsEmpty (emptyElim_2 d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [emptyElim_2], by simp [emptyElim_2]⟩, fun i => i.elim0⟩

theorem emptyElim_6 {k : Type} [Field k] (d : ℕ) (c : (emptyElim_2 d).γ → k) (a : Fin d → k) :
    LamAevalCondition (emptyElim_2 d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ hvImpl _ => funext fun l => hvImpl l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem heightEqOne_2 {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (emptyElim_2 d).γ → k) : heightImpl c = 1 := by
  have : IsEmpty (emptyElim_2 d).γ := (inferInstance : IsEmpty Empty)
  simp [heightImpl]

theorem valueNonneg_123 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mulLePow_85 (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem hcLeH {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (hJImpl : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have powerSeries : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have D0Impl : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ D0Impl]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) powerSeries
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem dualContractionCoordinateCompare : AbcRelativeFixedDegreeCondition := by
  intro hL hN hZImpl hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have updateEqArithmeticAction : ∀ B : ℕ, 1 ≤ logFinrank B k := fun B => ((hL k).2 B).1
  have submoduleInProof_269 : ∀ B B' : ℕ, B ≤ B' → logFinrank B k ≤ logFinrank B' k := fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := valueNonneg_123 x₀
  have ContainsSpecialLinearPtsCondition : 0 ≤ logarithmicRadical x₀ + cfInProof F := add_nonneg (abcStatementNonneg x₀) (valueNonneg_11 F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + cfInProof F) := mul_nonneg (by positivity) ContainsSpecialLinearPtsCondition
  have S0 : 0 ≤ (arithmeticRelativeForm_2 d n : ℝ) * logFinrank (arithmeticRelativeForm_3 d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [updateEqArithmeticAction (arithmeticRelativeForm_3 d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + cfInProof F) +
      arithmeticRelativeForm_2 d n * logFinrank (arithmeticRelativeForm_3 d n) k < ht x₀ := by
    simp only [logFinrank, cfInProof]; linarith
  have hX : ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (logarithmicRadical x₀ + cfInProof F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [integralIdentityCoeffIdentity, div_le_iff₀ (by positivity)]
    linarith
  have binaryPolynomialLam : ∀ (s L : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.CardNatAbsCondition (2 ^ 2 ^ L) → LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) →
      2 ^ 2 ^ (fun L => factorialInProof_18 d n L + d + 3)^[s] L ≤ arithmeticRelativeForm_3 d n →
      (valuationEqAlgebraMap d n s L : ℝ) * (heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ heightLeFinrank hst _ hJImpl
      have z := hZImpl d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpoly k d x₀) le_rfl heightLeFinrank hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ heightImpl c := by
        unfold heightImpl; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valueNonneg_123 (c i); linarith
      have : (existsLogCard d 3 (2 ^ 2 ^ L) : ℝ) * heightImpl c ≤
          (valuationEqAlgebraMap d n 0 L : ℝ) * (heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k) := by
        rw [valuationEqAlgebraMap]; exact mul_le_mul_of_nonneg_left (by linarith [updateEqArithmeticAction (arithmeticRelativeForm_3 d n)]) (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL heightLeFinrank hst hE hJImpl
      have hl := lStrictBound d n L
      have hitImpl : (fun L => factorialInProof_18 d n L + d + 3)^[s + 1] L =
          (fun L => factorialInProof_18 d n L + d + 3)^[s] (factorialInProof_18 d n L + d + 3) := Function.iterate_succ_apply _ s L
      have hFactorialEqBy_6 : 2 ^ 2 ^ factorialInProof_18 d n L ≤ arithmeticRelativeForm_3 d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := lLePow d n s (factorialInProof_18 d n L + d + 3)
        rw [hitImpl]; omega
      have hc0 : 0 ≤ heightImpl c := by
        unfold heightImpl; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => valueNonneg_123 (c i); linarith
      have A0Impl : 0 ≤ heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k := by linarith [updateEqArithmeticAction (arithmeticRelativeForm_3 d n)]
      rw [valuationEqAlgebraMap] at hJImpl
      have LamAlgebraicNumbersCondition : (((2 * (2 ^ 2 ^ factorialInProof_18 d n L + 1) ^ d * valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3) + 2) ^
          2 ^ 2 ^ factorialInProof_18 d n L : ℕ) : ℝ) * (heightImpl c + logFinrank (2 ^ 2 ^ factorialInProof_18 d n L) k) ≤ ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [submoduleInProof_269 _ _ hFactorialEqBy_6]) (Nat.cast_nonneg _)) hJImpl
      have rel := hS k F d n L (2 * (2 ^ 2 ^ factorialInProof_18 d n L + 1) ^ d * valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 heightLeFinrank hst (by omega) hL hX LamAlgebraicNumbersCondition
      have hFactorialIdentity_6 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ factorialInProof_18 d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨renameInProof_8, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ factorialInProof_18 d n L) 𝓛 c (lmulCharpoly k d x₀) _
        (boundedDegree_42 hFactorialIdentity_6 heightLeFinrank) hst rel
      have T2Impl := mulLePow_85 (valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3)) (2 ^ 2 ^ factorialInProof_18 d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3) : ℝ) * (heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ A0Impl) hJImpl
        exact_mod_cast T2Impl
      refine ih (factorialInProof_18 d n L + d + 3) renameInProof_8 c' (by omega) (by omega)
        (boundedDegree_42 (powBoundInProof_551 _ _) sz') st' (hitImpl ▸ hE) (hcLeH H0 hh' hJ2)
  refine binaryPolynomialLam d (d + n + 2) (emptyElim_2 d) (fun i => Empty.elim i) rfl le_rfl (emptyElim_5 _ _) (emptyElim_6 _ _ _)
    le_rfl ?_
  rw [heightEqOne_2]
  have hF : (arithmeticRelativeForm_2 d n : ℝ) = 2 * valuationEqAlgebraMap d n d (d + n + 2) := by rw [arithmeticRelativeForm_2]; push_cast; ring
  have pairIdentity : (0 : ℝ) ≤ valuationEqAlgebraMap d n d (d + n + 2) := Nat.cast_nonneg _
  have := updateEqArithmeticAction (arithmeticRelativeForm_3 d n)
  calc (valuationEqAlgebraMap d n d (d + n + 2) : ℝ) * (1 + logFinrank (arithmeticRelativeForm_3 d n) k)
      ≤ valuationEqAlgebraMap d n d (d + n + 2) * (2 * logFinrank (arithmeticRelativeForm_3 d n) k) := mul_le_mul_of_nonneg_left (by linarith) pairIdentity
    _ = arithmeticRelativeForm_2 d n * logFinrank (arithmeticRelativeForm_3 d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end Arithmetic.RelativeForm

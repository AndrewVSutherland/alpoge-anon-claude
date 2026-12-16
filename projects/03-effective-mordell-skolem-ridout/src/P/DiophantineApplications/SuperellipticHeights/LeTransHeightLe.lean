module
public import P.DiophantineApplications.SuperellipticHeights.LiftConditionCondition
import P.DiophantineApplications.SuperellipticHeights.MulEqHsz
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
import P.DiophantineApplications.CurveFunctionFields.ToAlgebra

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData
open Corollaries.Curves.ModEqZeroIsUnitIffDegreeEqZeroTheory

section Instances
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private theorem MatrixIsSymmHermiteHermiteData.valueEqZero_1199 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t (p a) * 𝓑.ω a = 0) (a : Fin (𝓑.m + 1)) : p a = 0 := by
  have hgen : ∀ r : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) r) =
      aeval 𝓑.t r := by
    intro r
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen]
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent
    (fun a => aeval (IntermediateField.AdjoinSimple.gen F 𝓑.t) (p a)) (by
      simp only [Algebra.smul_def, hgen]
      exact hp) a
  have h0 : aeval 𝓑.t (p a) = 0 := by rw [← hgen, hli, map_zero]
  by_contra hNeInProof
  exact 𝓑.transcendental ⟨p a, hNeInProof, h0⟩

omit [NumberField F] in
private theorem MatrixIsSymmHermiteHermiteData.valueEqZero_988 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (p : Fin (𝓑.m + 1) → F[X])
    (hp : ∑ a, aeval 𝓑.t⁻¹ (p a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) = 0) (a : Fin (𝓑.m + 1)) :
    p a = 0 := by
  have ht0Impl : 𝓑.t ≠ 0 := Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_8.valueNeZero_28 𝓑.transcendental
  let r : Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun a =>
    aeval (Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_8.adjoinSimpleGen_2 (k := F) 𝓑.t) (p a) /
      IntermediateField.AdjoinSimple.gen F 𝓑.t ^ 𝓑.d a
  have hr : ∀ a, algebraMap F⟮𝓑.t⟯ K (r a) = aeval 𝓑.t⁻¹ (p a) / 𝓑.t ^ 𝓑.d a := by
    intro a
    simp only [r, map_div₀, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    rw [← Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_8.aevalInProof_25]
    rfl
  have hli := Fintype.linearIndependent_iff.mp 𝓑.ω.linearIndependent r (by
    simp only [Algebra.smul_def, hr]
    rw [← hp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]) a
  have h0 : aeval 𝓑.t⁻¹ (p a) = 0 := by
    have := hr a
    rw [hli, map_zero] at this
    exact (div_eq_zero_iff.mp this.symm).resolve_right (pow_ne_zero _ ht0Impl)
  by_contra hNeInProof
  exact Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_8.transcendentalInProof_2 𝓑.transcendental ⟨p a, hNeInProof, h0⟩

private def MatrixIsSymmHermiteHermiteData.reflectTable (𝓑 : MatrixIsSymmHermiteHermiteData F K) (l l' a : Fin (𝓑.m + 1)) : F[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

omit [NumberField F] in
private theorem MatrixIsSymmHermiteHermiteData.powEqAeval_12 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (l l' : Fin (𝓑.m + 1)) :
    𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.ω l' / 𝓑.t ^ 𝓑.d l') =
      ∑ a, aeval 𝓑.t⁻¹ (𝓑.reflectTable l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have ht0Impl : 𝓑.t ≠ 0 := Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_8.valueNeZero_28 𝓑.transcendental
  have htermImpl : ∀ a, aeval 𝓑.t⁻¹ (𝓑.reflectTable l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) =
      aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') := by
    intro a
    by_cases hT : 𝓑.table l l' a = 0
    · simp [MatrixIsSymmHermiteHermiteData.reflectTable, hT]
    have hle := 𝓑.hTableLeAdd l l' a hT
    have key := Arithmetic.CurveFunctionFields.CharZeroTranscendentalCondition_8.aevalIdentity_81 ht0Impl
      (N := 𝓑.d l + 𝓑.d l' - 𝓑.d a) (p := 𝓑.table l l' a) (by omega)
    have hpowImpl : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
      rw [← pow_add]
      congr 1
      omega
    have keyImpl : aeval 𝓑.t⁻¹ (𝓑.reflectTable l l' a) =
        aeval 𝓑.t (𝓑.table l l' a) / 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) :=
      eq_div_of_mul_eq (pow_ne_zero _ ht0Impl) key
    rw [keyImpl, hpowImpl]
    field_simp
  rw [Finset.sum_congr rfl fun a _ => htermImpl a, ← Finset.sum_div, ← 𝓑.mul_eq, pow_add]
  field_simp

private theorem MatrixIsSymmHermiteHermiteData.reflectTable_3 (𝓑 : MatrixIsSymmHermiteHermiteData F K) {n : ℕ} {h : ℝ} (l l' a : Fin (𝓑.m + 1))
    (hp : NatDegreeCoeffCondition_10 n h (𝓑.table l l' a)) (hd : 𝓑.d l + 𝓑.d l' ≤ n) :
    NatDegreeCoeffCondition_10 n h (𝓑.reflectTable l l' a) := by
  refine ⟨natDegree_reflect_le.trans (max_le (by omega) hp.1), fun j => ?_⟩
  rw [MatrixIsSymmHermiteHermiteData.reflectTable, coeff_reflect]
  exact hp.2 _

omit [NumberField F] in
private theorem MatrixIsSymmHermiteHermiteData.powEqAlgebraMap_21 (𝓑 : MatrixIsSymmHermiteHermiteData F K) :
    ((𝓑.t ^ 2) • 𝓑.D) 𝓑.t⁻¹ = algebraMap F K (-1) := by
  have ht0Impl : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have h := 𝓑.D.leibniz_inv 𝓑.t
  rw [Derivation.smul_apply, h, 𝓑.hOneIdentity, smul_eq_mul]
  simp only [map_neg, map_one, smul_eq_mul, mul_one]
  field_simp

omit [NumberField F] in
private theorem MatrixIsSymmHermiteHermiteData.detEqPow_4 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (a b : 𝓑.CardCarrier) :
    𝓑.t ^ 6 * 𝓑.detInProof a b = 𝓑.t ^ 2 * 𝓑.s a * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s b) -
      𝓑.t ^ 2 * 𝓑.s b * ((𝓑.t ^ 2) • 𝓑.D) (𝓑.t ^ 2 * 𝓑.s a) := by
  simp only [Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.leibniz_pow,
    𝓑.hOneIdentity, MatrixIsSymmHermiteHermiteData.detInProof]
  ring

private def MatrixIsSymmHermiteHermiteData.tableIndep (𝓑 : MatrixIsSymmHermiteHermiteData F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : NatDegreeCoeffCondition_10 n (c * A) q) (finiteIndexInProof_17 : ∀ l l' a, NatDegreeCoeffCondition_10 n (c * A) (𝓑.table l l' a))
    (hderImpl : ∀ i, 𝓑.PrimeIsAlgClosedCondition n (c * A) (fun _ : Unit => (1 : K)) (aeval 𝓑.t q * 𝓑.elimInProof_71 i)) :
    NumberFieldDerivationIndepMulEqData F K (𝓑.m + 1) n c A where
  x := 𝓑.t
  b l := 𝓑.ω l
  T := 𝓑.table
  δ := 𝓑.D
  ε := 1
  Q := q
  e i a := (hderImpl i).choose a ()
  indep := 𝓑.valueEqZero_1199
  mul_eq := 𝓑.mul_eq
  polynomialEqMul := by rw [𝓑.hOneIdentity, map_one]
  ε_eq := Or.inl rfl
  valueNeZero_77 := hq
  fderivEqElim i := by
    have h := (hderImpl i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    exact h
  mulEq_4 := finiteIndexInProof_17
  mulEq_3 := hqs
  mulEq_2 i a := (hderImpl i).choose_spec.1 a ()

private def MatrixIsSymmHermiteHermiteData.reflectTableIndep (𝓑 : MatrixIsSymmHermiteHermiteData F K) (n c : ℕ) (A : ℝ) (q : F[X]) (hq : q ≠ 0)
    (hqs : NatDegreeCoeffCondition_10 n (c * A) q) (finiteIndexInProof_17 : ∀ l l' a, NatDegreeCoeffCondition_10 n (c * A) (𝓑.reflectTable l l' a))
    (hderImpl : ∀ i, 𝓑.NatDegreeCoeffCondition_8 n (c * A) (fun _ : Unit => (1 : K))
      (aeval 𝓑.t⁻¹ q * 𝓑.elimInProof_50 i)) :
    NumberFieldDerivationIndepMulEqData F K (𝓑.m + 1) n c A where
  x := 𝓑.t⁻¹
  b l := 𝓑.ω l / 𝓑.t ^ 𝓑.d l
  T := 𝓑.reflectTable
  δ := (𝓑.t ^ 2) • 𝓑.D
  ε := -1
  Q := q
  e i a := (hderImpl i).choose a ()
  indep := 𝓑.valueEqZero_988
  mul_eq := 𝓑.powEqAeval_12
  polynomialEqMul := 𝓑.powEqAlgebraMap_21
  ε_eq := Or.inr rfl
  valueNeZero_77 := hq
  fderivEqElim i := by
    have h := (hderImpl i).choose_spec.2
    simp only [Finset.univ_unique, Finset.sum_singleton, mul_one] at h
    rw [← h]
    cases i <;> simp [MatrixIsSymmHermiteHermiteData.elimInProof_50, Derivation.smul_apply, smul_eq_mul]
  mulEq_4 := finiteIndexInProof_17
  mulEq_3 := hqs
  mulEq_2 i a := (hderImpl i).choose_spec.1 a ()

end Instances

private theorem hformHchartLePow (G : ℕ → ℕ) (hG : ValuationCondition G) {g M : ℕ} (hg : 1 ≤ g) (hM : M ≤ g) :
    hformHchart M (G g) (G g) + 1 ≤ G^[2] g := by
  have h2 : G^[2] g = G (G g) := rfl
  rw [h2, hformHchart]
  set B := G g with hB
  have hgB : (g + 2) ^ (g + 2) ≤ B := hG.2 g
  have memComplSingletonIff_3 : 27 ≤ B := by
    have h1 : 3 ^ 3 ≤ 3 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have : (3 : ℕ) ^ 3 = 27 := by norm_num
    omega
  have hgleImpl : g ≤ B := by
    have : g < (g + 2) ^ (g + 2) := by
      calc g < g + 2 := by omega
        _ = (g + 2) ^ 1 := (pow_one _).symm
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : (M + B + B + 2) ^ 20 < (3 * (B + 2)) ^ 20 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h3 : (3 : ℕ) ^ 20 ≤ (B + 2) ^ 9 := by
    calc (3 : ℕ) ^ 20 ≤ 29 ^ 9 := by norm_num
      _ ≤ (B + 2) ^ 9 := Nat.pow_le_pow_left (by omega) _
  have h4 : (B + 2) ^ 29 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (M + B + B + 2) ^ 20 + 1 ≤ (3 * (B + 2)) ^ 20 := hlt
    _ = 3 ^ 20 * (B + 2) ^ 20 := by rw [mul_pow]
    _ ≤ (B + 2) ^ 9 * (B + 2) ^ 20 := Nat.mul_le_mul_right _ h3
    _ = (B + 2) ^ 29 := by rw [← pow_add]
    _ ≤ (B + 2) ^ (B + 2) := h4
    _ ≤ G B := hG.2 B

private theorem sizeLePow_24 (G : ℕ → ℕ) (hG : ValuationCondition G) {g Z : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hZImpl : Z + 1 ≤ G^[2] g) :
    (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A) ≤ (G^[3] g : ℝ) * A := by
  have h3 : G^[3] g = G (G^[2] g) := Function.iterate_succ_apply' G 2 g
  set G2 := G^[2] g
  have hnatImpl : (Z + 2) ^ (Z + 2) * (Z + 1) ≤ G^[3] g := by
    rw [h3]
    calc (Z + 2) ^ (Z + 2) * (Z + 1) ≤ (Z + 2) ^ (Z + 2) * (Z + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = (Z + 2) ^ (Z + 3) := by rw [← pow_succ]
      _ ≤ (G2 + 2) ^ (Z + 3) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G2 + 2) ^ (G2 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G G2 := hG.2 G2
  have hPowIdentity_27 : (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1) ≤ (G^[3] g : ℝ) := by
    exact_mod_cast hnatImpl
  have hpos : (0 : ℝ) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) := by positivity
  have hZord : 1 + (Z : ℝ) * A ≤ ((Z : ℝ) + 1) * A := by nlinarith
  calc (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + Z * A)
      ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (((Z : ℝ) + 1) * A) := mul_le_mul_of_nonneg_left hZord hpos
    _ = ((((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * ((Z : ℝ) + 1)) * A := by ring
    _ ≤ (G^[3] g : ℝ) * A := mul_le_mul_of_nonneg_right hPowIdentity_27 (by linarith)

private theorem NatDegreeCoeffCondition_12.imLmEqReLm {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {x : K} {M : ℕ} {b : Fin M → K} {n : ℕ} {h : ℝ} {f : K}
    (hf : NatDegreeCoeffCondition_12 F x b n h (fun _ : Unit => (1 : K)) f) :
    ∃ p : Fin M → F[X], (∀ a, NatDegreeCoeffCondition_10 n h (p a)) ∧ f = ∑ a, aeval x (p a) * b a := by
  obtain ⟨c, hc, rfl⟩ := hf
  exact ⟨fun a => c a (), fun a => hc a (), by simp⟩

public theorem leTransHeightLe : ValuationConditionCondition_33 := by
  intro hAlgebraMapIdentity_8 hValueNonneg_31 hS G hG hCD F K _ _ _ _ 𝓑 P y g H hs a b
  have hH : 0 ≤ H := by
    refine le_trans ?_ hs.height_le
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => valueNonneg_2 _
  have hA : (1 : ℝ) ≤ 1 + H := by linarith
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hs.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]; exact hs.degree.1
  have hg : 1 ≤ g := le_trans (Nat.le_add_left 1 _) hm
  have hFInProof : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ hFInProof
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hG1Impl : (1 : ℝ) ≤ (G g : ℝ) := by exact_mod_cast (by omega : 1 ≤ G g)
  obtain ⟨q, q', hq, hq', hNatDegreeStrictBound, hAlgebraMapIdentity_89, hqc, hderImpl, hform⟩ := hCD F K 𝓑 P y g H hs
  have hsq : NatDegreeCoeffCondition_10 (G g) (G g * (1 + H)) q := ⟨hNatDegreeStrictBound, fun j => (hqc j).1⟩
  have hSqrtEqSqrtNonneg : NatDegreeCoeffCondition_10 (G g) (G g * (1 + H)) q' := ⟨hAlgebraMapIdentity_89, fun j => (hqc j).2⟩
  have realInProof_55 : H ≤ (G g : ℝ) * (1 + H) := by nlinarith
  have finiteIndexInProof_17 : ∀ l l' a, NatDegreeCoeffCondition_10 (G g) (G g * (1 + H)) (𝓑.table l l' a) := by
    intro l l' a
    refine ⟨?_, fun j => (hs.table l l' a j).trans realInProof_55⟩
    by_cases h0 : 𝓑.table l l' a = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · have := 𝓑.hTableLeAdd l l' a h0
      have := hs.cardBound_5 l; have := hs.cardBound_5 l'
      omega
  have hReflectTableEqBy : ∀ l l' a, NatDegreeCoeffCondition_10 (G g) (G g * (1 + H)) (𝓑.reflectTable l l' a) := by
    intro l l' a
    refine 𝓑.reflectTable_3 l l' a (finiteIndexInProof_17 l l' a) ?_
    have := hs.cardBound_5 l; have := hs.cardBound_5 l'
    omega
  set 𝓒 := 𝓑.tableIndep (G g) (G g) (1 + H) q hq hsq finiteIndexInProof_17 (fun i => (hderImpl i).1) with hHsmooth_4
  set hqInProof_3 := 𝓑.reflectTableIndep (G g) (G g) (1 + H) q' hq' hSqrtEqSqrtNonneg hReflectTableEqBy (fun i => (hderImpl i).2)
    with tableInProof_20
  set Z := hformHchart (𝓑.m + 1) (G g) (G g) with hZImpl
  have hZLePow : Z + 1 ≤ G^[2] g := hformHchartLePow G hG hg hm
  have hPowEqLeTrans_7 : Z ≤ G^[3] g := by
    have := (hAlgebraMapIdentity_8 G hG).2.2.2.1 2 3 g g (by norm_num) le_rfl
    omega
  have hC := sizeLePow_24 G hG hA hZLePow
  have hM : 0 < 𝓑.m + 1 := Nat.succ_pos _
  obtain ⟨fa, hfaImpl, hfa'⟩ := NatDegreeCoeffCondition_12.imLmEqReLm (hform a).1
  obtain ⟨fb, hfb, hTranscendentalDistinct⟩ := NatDegreeCoeffCondition_12.imLmEqReLm (hform b).1
  obtain ⟨ga, hga, hAddBound_25⟩ := NatDegreeCoeffCondition_12.imLmEqReLm (hform a).2
  obtain ⟨gb, hgb, hGcdDvdRightIdentity_3⟩ := NatDegreeCoeffCondition_12.imLmEqReLm (hform b).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (𝓒.hformHchart_2 hS hA hM (𝓑.s a) fa hfa' hfaImpl (hValueNonneg_31 F K 𝓑 P y g H hs a b).1).mono hPowEqLeTrans_7 hC
  · exact (hqInProof_3.hformHchart_2 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) ga hAddBound_25 hga
      (hValueNonneg_31 F K 𝓑 P y g H hs a b).2.1).mono hPowEqLeTrans_7 hC
  · exact (𝓒.hformHchart_3 hS hA hM (𝓑.s a) (𝓑.s b) fa fb hfa' hTranscendentalDistinct hfaImpl hfb
      (hValueNonneg_31 F K 𝓑 P y g H hs a b).2.2.1).mono hPowEqLeTrans_7 hC
  · rw [𝓑.detEqPow_4 a b]
    have h4 := (hValueNonneg_31 F K 𝓑 P y g H hs a b).2.2.2
    rw [𝓑.detEqPow_4 a b] at h4
    exact (hqInProof_3.hformHchart_3 hS hA hM (𝓑.t ^ 2 * 𝓑.s a) (𝓑.t ^ 2 * 𝓑.s b) ga gb hAddBound_25 hGcdDvdRightIdentity_3 hga hgb
      h4).mono hPowEqLeTrans_7 hC

end Corollaries.Curves

module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.EffectiveForm
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.AevalIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MatrixLePow
import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.MvPolynomialIdentity2
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm MatrixSpanCondition

private theorem powBoundInProof_1577 {G : ℕ → ℕ} (hG : ValuationCondition G) {g r n m : ℕ} (hr : r + 1 ≤ m)
    (hg : g ≤ m) (hn : n ≤ r) : ((r + 2) * 2 ^ (g + 1)) ^ n ≤ G^[2] m ∧ g * n ≤ G^[2] m := by
  have h1 : (r + 2) * 2 ^ (g + 1) ≤ G^[1] m := by
    calc (r + 2) * 2 ^ (g + 1) ≤ (m + 2) * (m + 2) ^ (m + 1) :=
          Nat.mul_le_mul (by omega)
            ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (m + 2) ^ (m + 2) := by ring
      _ ≤ G^[1] m := hG.2 m
  have h2 : n ≤ G^[1] m := (by omega : n ≤ m).trans (hG.bLePow 1 m)
  exact ⟨hG.derivIdealSheafIterate_pow_le h1 h2, hG.mulLeMax (hg.trans (hG.bLePow 1 m)) h2⟩

section NumberFieldMvPolynomialRelationsData
variable {r : ℕ} {B : Finset (Fin (r + 1))} {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k]
  {θ : k} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
  {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
  {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ}

open Classical in
private theorem NumberFieldMvPolynomialRelationsData.powGtUniv (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G)
    (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀) (hrm : r + 1 ≤ IsDomainHenselianLocalRingCondition.m) :
    Field.FormsNcardCondition (G^[11] IsDomainHenselianLocalRingCondition.m) (fun t : IsDomainHenselianLocalRingCondition.T => IsDomainHenselianLocalRingCondition.w t)
      ((Finset.univ.image fun p : Fin IsDomainHenselianLocalRingCondition.Z.n × EffectiveFormCarrier r B => IsDomainHenselianLocalRingCondition.Z.D p.1 (IsDomainHenselianLocalRingCondition.w p.2)) ∪
        Finset.univ.image fun b' : B => (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b'))⁻¹) := by
  classical
  let E : FieldCharZeroCharZeroQuotData := { K := IsDomainHenselianLocalRingCondition.Z.K, τ := IsDomainHenselianLocalRingCondition.T, y := fun t => IsDomainHenselianLocalRingCondition.w t, indep := IsDomainHenselianLocalRingCondition.indep }
  have heightLeFinrank : ∀ i, AlgOfSize (G IsDomainHenselianLocalRingCondition.m) E.y (IsDomainHenselianLocalRingCondition.w i) := IsDomainHenselianLocalRingCondition.size
  have hn := IsDomainHenselianLocalRingCondition.addBound_6
  have finsuppSingle_53 : ∀ c : ℤ, c.natAbs ≤ 1 → AlgOfSize (G^[2] IsDomainHenselianLocalRingCondition.m) E.y (c : IsDomainHenselianLocalRingCondition.Z.K) :=
    fun c hc => hframesInProof.algOfSizeNatAbs.natAbsMvPolynomial (heightLeFinrank EffectiveFormCarrier.aevalIdentity_4) c (hc.trans Nat.one_le_two_pow)
  have hcard : Fintype.card E.τ ≤ G^[2] IsDomainHenselianLocalRingCondition.m :=
    (IsDomainHenselianLocalRingCondition.cardLeR_2.trans (by omega)).trans (hG.bLePow 2 IsDomainHenselianLocalRingCondition.m)
  have hD : ∀ j i, AlgOfSize (G^[3] IsDomainHenselianLocalRingCondition.m) E.y (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w i)) := by
    intro j i
    refine hframesInProof.tendstoBound E (G^[2] IsDomainHenselianLocalRingCondition.m) (IsDomainHenselianLocalRingCondition.Z.D j) (IsDomainHenselianLocalRingCondition.w i) ⟨hcard, hcard, fun t => ?_⟩
      ((heightLeFinrank i).mono
        (show G^[1] IsDomainHenselianLocalRingCondition.m ≤ G^[2] IsDomainHenselianLocalRingCondition.m from hG.powLeSize (by norm_num) le_rfl))
    have h := IsDomainHenselianLocalRingCondition.dual j (IsDomainHenselianLocalRingCondition.free.symm t)
    rw [Equiv.apply_symm_apply] at h
    change AlgOfSize _ _ (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w t.1))
    rw [h]
    split_ifs
    · exact_mod_cast finsuppSingle_53 1 (by simp)
    · exact_mod_cast finsuppSingle_53 0 (by simp)
  have hinv : ∀ b' : B, AlgOfSize (G^[2] IsDomainHenselianLocalRingCondition.m) E.y (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b'))⁻¹ := fun b' =>
    hframesInProof.algOfSizeNatAbs.fderivIdentity (heightLeFinrank (EffectiveFormCarrier.isClosedImmersionEqRange b'))
  refine ⟨?_, fun x hx => ?_⟩
  · have hB : B.card ≤ r + 1 := (Finset.card_le_univ B).trans (by simp)
    calc _ ≤ _ := Finset.card_union_le _ _
      _ ≤ IsDomainHenselianLocalRingCondition.Z.n * Fintype.card (EffectiveFormCarrier r B) + B.card := by
          gcongr
          · exact Finset.card_image_le.trans (by simp)
          · exact Finset.card_image_le.trans (by simp)
      _ ≤ IsDomainHenselianLocalRingCondition.m * (1 + (IsDomainHenselianLocalRingCondition.m + (IsDomainHenselianLocalRingCondition.m * IsDomainHenselianLocalRingCondition.m + (IsDomainHenselianLocalRingCondition.m * IsDomainHenselianLocalRingCondition.m + IsDomainHenselianLocalRingCondition.m)))) + IsDomainHenselianLocalRingCondition.m := by
          rw [cardIdentity_78]
          gcongr <;> omega
      _ ≤ (IsDomainHenselianLocalRingCondition.m + 1) ^ 4 := by nlinarith [Nat.zero_le IsDomainHenselianLocalRingCondition.m]
      _ ≤ G^[3] IsDomainHenselianLocalRingCondition.m := hG.derivIdealSheafIterate_pow_le (by have := hG.addLeMax 2 IsDomainHenselianLocalRingCondition.m; omega)
          ((by norm_num : 4 ≤ 1000).trans (hG.powBoundInProof_7 IsDomainHenselianLocalRingCondition.m))
      _ ≤ G^[11] IsDomainHenselianLocalRingCondition.m := hG.powLeSize (by norm_num) le_rfl
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨⟨j, i⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hD j i).mono (hG.powLeSize (by norm_num) le_rfl)
  · obtain ⟨b', -, rfl⟩ := Finset.mem_image.mp hx
    exact (hinv b').mono (hG.powLeSize (by norm_num) le_rfl)

open Classical in
private theorem NumberFieldMvPolynomialRelationsData.existsMatrixLeadAeval (hG : ValuationCondition G) {g : ℕ} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : MvPolynomialHomogeneousIsData_2 ρ)
    (hBoundedDegreeIdentity_3 : ∀ a b l, ∃ Q, Bounded g Q ∧ specialise θ Q = ω.c a b l) (hq : Bounded g qs)
    (hs : (specialise θ qs).IsHomogeneous e) (heightLeFinrank : aeval z (specialise θ qs) ≠ 0)
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀) (hgm : g ≤ IsDomainHenselianLocalRingCondition.m)
    (hrm : r + 1 ≤ IsDomainHenselianLocalRingCondition.m) (hn : IsDomainHenselianLocalRingCondition.Z.n ≤ r) (φ : Arithmetic.V.PointImpl IsDomainHenselianLocalRingCondition.Z.K F) (hzo : z o ≠ 0)
    (hD : ∀ j i, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w i) ∈ φ.A) (hinv : ∀ b' : B, (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b'))⁻¹ ∈ φ.A)
    (hw : ∀ i, IsDomainHenselianLocalRingCondition.w i ∈ φ.A ∧ φ.val (IsDomainHenselianLocalRingCondition.w i) = algebraMapAeval θ qs e z o i)
    (v : AbsoluteValue F ℝ) (b : Fin (r + 1)) (hvb : ∀ b', v (z b') ≤ v (z b)) :
    ∃ I : Fin IsDomainHenselianLocalRingCondition.Z.n → EffectiveFormCarrier r B, matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ I ≠ 0 ∧
      univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v b ≤
        (if IsNonarchimedean v then 1 else (G^[2] IsDomainHenselianLocalRingCondition.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] IsDomainHenselianLocalRingCondition.m) * v (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ I) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
          (I t = EffectiveFormCarrier.adjoinRootMaximalIdeal l b' ∨ I t = EffectiveFormCarrier.shift l b')) ∨
        ∃ b' : B, b'.1 = b ∧ I t = EffectiveFormCarrier.isClosedImmersionEqRange b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (IsDomainHenselianLocalRingCondition.w (I t))) = 1 ∨
        ∃ b' : B, I t = EffectiveFormCarrier.isClosedImmersionEqRange b' ∧ v (φ.val (IsDomainHenselianLocalRingCondition.w (I t))) ≤ 1) := by
  have hzb : z b ≠ 0 := fun h =>
    hzo (v.eq_zero.mp (le_antisymm (by simpa [h] using hvb o) (v.nonneg _)))
  set b' : B := ⟨b, (hB b).2 hzb⟩ with hb'
  have hValueNeZero_22 : IsDomainHenselianLocalRingCondition.Z.ξ b ≠ 0 := IsDomainHenselianLocalRingCondition.valueNeZero_65 b'
  have hAevalIdentity_92 : ∀ l, φ.val (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b')) = z l / z b := fun l => by
    rw [(hw _).2]
    change (z l / z o) / (z b / z o) = z l / z b
    field_simp
  have polynomialAeval_26 : ∀ l, v (z l / z b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hvb l) (v.nonneg _)
  have hCoef_3 : φ.val (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b')) ≠ 0 := by
    have hσ := hs.mvPolynomialIdentity_19 (z o)⁻¹ z
    rw [show (fun i => (z o)⁻¹ * z i) = fun l => z l / z o from funext fun i => by ring] at hσ
    rw [(hw _).2]
    change aeval (fun l => z l / z o) (specialise θ qs) / (z b / z o) ^ e ≠ 0
    rw [hσ]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hzo)) heightLeFinrank)
      (pow_ne_zero _ (div_ne_zero hzb hzo))
  let U : Option (Fin (r + 1)) → EffectiveFormCarrier r B := fun κ => κ.elim (EffectiveFormCarrier.isClosedImmersionEqRange b') fun l =>
    if v (z l / z b) = 1 then EffectiveFormCarrier.adjoinRootMaximalIdeal l b' else EffectiveFormCarrier.shift l b'
  have hU : ∀ l, (φ.val (IsDomainHenselianLocalRingCondition.w (U (some l))) ≠ 0 ∧ v (φ.val (IsDomainHenselianLocalRingCondition.w (U (some l)))) ≤ 2 ∧
      (IsNonarchimedean v → v (φ.val (IsDomainHenselianLocalRingCondition.w (U (some l)))) = 1)) ∧
      ∀ j, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (U (some l))) = IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b')) := by
    intro l
    by_cases h : v (z l / z b) = 1
    · simp only [U, Option.elim, h, ↓reduceIte, hAevalIdentity_92]
      exact ⟨⟨fun h0 => by simp [h0] at h, by linarith, fun _ => trivial⟩, fun _ => trivial⟩
    · simp only [U, Option.elim, h, ↓reduceIte, IsDomainHenselianLocalRingCondition.shiftEqAdd, map_add,
        Derivation.map_one_eq_zero, zero_add]
      have hsh : φ.val (1 + IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b')) = 1 + z l / z b := by
        have := (mvPolynomialIdentity_3 φ (fun _ : Unit => IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b')) (fun _ => (hw _).1)
          (1 + X ())).2
        simpa [hAevalIdentity_92] using this
      rw [hsh]
      refine ⟨⟨fun h0 => h ?_, ?_, fun hvImpl => le_antisymm ?_ ?_⟩, fun _ => trivial⟩
      · rw [show z l / z b = -1 by linear_combination h0, map_neg_eq_map, map_one]
      · exact (v.add_le 1 _).trans (by rw [map_one]; linarith [polynomialAeval_26 l])
      · exact (hvImpl 1 _).trans (max_le (map_one v).le (polynomialAeval_26 l))
      · have h1 := hvImpl (1 + z l / z b) (-(z l / z b))
        rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h1
        exact (le_max_iff.mp h1).resolve_right (not_le.mpr (lt_of_le_of_ne (polynomialAeval_26 l) h))
  let V : Option (Fin (r + 1)) → Fin IsDomainHenselianLocalRingCondition.Z.n → F := fun κ j =>
    φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (U κ))) / φ.val (IsDomainHenselianLocalRingCondition.w (U κ))
  have loopInProof : ∀ L : Fin IsDomainHenselianLocalRingCondition.Z.n → Option (Fin (r + 1)),
      matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (U ∘ L) = (Matrix.of fun i j => V (L i) j).det := fun L => by
    rw [matrixLead, ← Matrix.det_transpose]
    rfl
  have hAdjoinMembership_3 : ∀ l j, φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b'))) =
      φ.val (IsDomainHenselianLocalRingCondition.w (U (some l))) * V (some l) j := fun l j => by
    simp only [V]
    rw [(hU l).2 j]
    field_simp [(hU l).1.1]
  have hAevalNeMapZero_2 : ∀ l, IsDomainHenselianLocalRingCondition.Z.ξ l ∈ φ.A := fun l => IsDomainHenselianLocalRingCondition.hCoordIdentity l ▸ (hw _).1
  have hex : ∃ L : Fin IsDomainHenselianLocalRingCondition.Z.n → Option (Fin (r + 1)), matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (U ∘ L) ≠ 0 := by
    have hlt : ∀ t : Fin IsDomainHenselianLocalRingCondition.Z.n, ∃ l, EffectiveFormCarrier.coordImpl l = ((IsDomainHenselianLocalRingCondition.free t : IsDomainHenselianLocalRingCondition.T) : EffectiveFormCarrier r B) :=
      fun t => by
        obtain ⟨l, -, hl⟩ := Finset.mem_image.mp (IsDomainHenselianLocalRingCondition.hTSubsetUnivErase (IsDomainHenselianLocalRingCondition.free t).2)
        exact ⟨l, hl⟩
    choose lt hlt using hlt
    have hK : ∀ l j, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.Z.ξ l) = IsDomainHenselianLocalRingCondition.Z.ξ b * IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b')) -
        IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b') * IsDomainHenselianLocalRingCondition.Z.ξ b ^ 2 * IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal o b')) := by
      intro l j
      have h1 := congrArg (IsDomainHenselianLocalRingCondition.Z.D j) (IsDomainHenselianLocalRingCondition.mulIdentity_391 l b')
      have h2 := congrArg (IsDomainHenselianLocalRingCondition.Z.D j) (IsDomainHenselianLocalRingCondition.mulIdentity_391 o b')
      have h3 := IsDomainHenselianLocalRingCondition.mulIdentity_391 o b'
      rw [IsDomainHenselianLocalRingCondition.oneIdentity_114] at h2 h3
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1 h2
      rw [Derivation.map_one_eq_zero] at h2
      linear_combination (-1 : IsDomainHenselianLocalRingCondition.Z.K) * h1 + (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b') * IsDomainHenselianLocalRingCondition.Z.ξ b) * h2 -
        (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b') * IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.Z.ξ b)) * h3
    let γ : Fin IsDomainHenselianLocalRingCondition.Z.n → Option (Fin (r + 1)) → F := fun t κ => κ.elim 0 fun l =>
      φ.val (IsDomainHenselianLocalRingCondition.w (U (some l))) * ((if l = lt t then φ.val (IsDomainHenselianLocalRingCondition.Z.ξ b) else 0) -
        if l = o then φ.val (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal (lt t) b')) * φ.val (IsDomainHenselianLocalRingCondition.Z.ξ b) ^ 2 else 0)
    have mulLeAdd : (Matrix.of fun t j => ∑ κ, γ t κ * V κ j) = 1 := by
      ext t j
      rw [Matrix.one_apply, Matrix.of_apply, Fintype.sum_option]
      have hvalImpl := mvPolynomialIdentity_3 φ ![IsDomainHenselianLocalRingCondition.Z.ξ b, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal (lt t) b')),
        IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal (lt t) b'), IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal o b'))]
        (fun i => by fin_cases i <;> simp [hAevalNeMapZero_2, hD, (hw _).1]) (X 0 * X 1 - X 2 * X 0 ^ 2 * X 3)
      simp only [map_sub, map_mul, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hvalImpl
      have transcendentalAlgebraMap_9 : IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.Z.ξ (lt t)) = if j = t then 1 else 0 := by
        rw [← IsDomainHenselianLocalRingCondition.hCoordIdentity, hlt t]
        exact IsDomainHenselianLocalRingCondition.dual j t
      rw [← hK, transcendentalAlgebraMap_9] at hvalImpl
      have hsum : ∑ l, γ t (some l) * V (some l) j = φ.val (IsDomainHenselianLocalRingCondition.Z.ξ b) *
          φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal (lt t) b'))) -
          φ.val (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal (lt t) b')) * φ.val (IsDomainHenselianLocalRingCondition.Z.ξ b) ^ 2 *
            φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal o b'))) := by
        have hl : ∀ l, γ t (some l) * V (some l) j =
            ((if l = lt t then φ.val (IsDomainHenselianLocalRingCondition.Z.ξ b) else 0) -
              if l = o then φ.val (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal (lt t) b')) * φ.val (IsDomainHenselianLocalRingCondition.Z.ξ b) ^ 2
              else 0) * φ.val (IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b'))) := fun l => by
          simp only [γ, Option.elim]
          rw [hAdjoinMembership_3]
          ring
        simp only [hl, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum, ← hvalImpl.2]
      simp only [γ, Option.elim, zero_mul, zero_add]
      by_cases h : t = j
      · simp [h, φ.valuationEqOne]
      · simp [h, Ne.symm h, φ.valueEqZero_2]
    have hdetImpl := congrArg Matrix.det mulLeAdd
    rw [matrixGtDet, Matrix.det_one] at hdetImpl
    obtain ⟨L, -, hL⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hdetImpl ▸ one_ne_zero)
    exact ⟨L, (loopInProof L).symm ▸ right_ne_zero_of_mul hL⟩
  obtain ⟨L₀, hnGe⟩ := Finite.exists_max fun L : Fin IsDomainHenselianLocalRingCondition.Z.n → Option (Fin (r + 1)) =>
    v (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (U ∘ L))
  have hmax : ∀ L : Fin IsDomainHenselianLocalRingCondition.Z.n → Option (Fin (r + 1)),
      v (Matrix.of fun i j => V (L i) j).det ≤ v (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (U ∘ L₀)) :=
    fun L => loopInProof L ▸ hnGe L
  have hNeInProof : matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (U ∘ L₀) ≠ 0 := fun h0 => by
    obtain ⟨L, hL⟩ := hex
    have := hnGe L
    rw [h0, map_zero] at this
    exact hL (v.eq_zero.mp (le_antisymm this (v.nonneg _)))
  choose AevalIdentitySubmoduleSystem coefInProof_3 hQc using hBoundedDegreeIdentity_3
  set N := max 1 (v (algebraMap k F θ)) with hN
  have hN1 : 1 ≤ N := le_max_left _ _
  let optionInProof_5 : Option (Fin (r + 1)) → EffectiveFormCarrier r B := fun o' =>
    o'.elim EffectiveFormCarrier.aevalIdentity_4 fun l => EffectiveFormCarrier.adjoinRootMaximalIdeal l b'
  let coef : Fin ω.g → Fin (r + 1) → IsDomainHenselianLocalRingCondition.Z.K := fun a l =>
    aeval (fun o' => IsDomainHenselianLocalRingCondition.w (optionInProof_5 o')) (AevalIdentitySubmoduleSystem a b l)
  have hIrreducibleIdentity : ∀ l, IsDomainHenselianLocalRingCondition.Z.ξ l / IsDomainHenselianLocalRingCondition.Z.ξ b = IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b') := fun l =>
    (eq_div_of_mul_eq hValueNeZero_22 (IsDomainHenselianLocalRingCondition.mulIdentity_391 l b')).symm
  have hcoefImpl : ∀ a l, aeval (fun l' => IsDomainHenselianLocalRingCondition.Z.ξ l' / IsDomainHenselianLocalRingCondition.Z.ξ b) (ω.c a b l) = coef a l :=
    fun a l => by
      rw [← hQc, aevalIdentity_37]
      congr 2
      funext o'
      cases o' with
      | none => exact IsDomainHenselianLocalRingCondition.hAevalIdentityEqAlgebraMap.symm
      | some l' => exact hIrreducibleIdentity l'
  have hcvImpl : ∀ a l, coef a l ∈ φ.A ∧ v (φ.val (coef a l)) ≤ 2 ^ g * N ^ g ∧
      (IsNonarchimedean v → v (φ.val (coef a l)) ≤ N ^ g) := fun a l => by
    obtain ⟨hm, hvImpl⟩ := mvPolynomialIdentity_3 φ (fun o' => IsDomainHenselianLocalRingCondition.w (optionInProof_5 o')) (fun o' => (hw _).1) (AevalIdentitySubmoduleSystem a b l)
    refine ⟨hm, ?_⟩
    rw [hvImpl]
    refine mvPolynomialLeSupport_2 v (coefInProof_3 a b l) _ hN1 fun o' => ?_
    cases o' with
    | none => exact (congrArg v ((hw _).2)).le.trans (le_max_right _ _)
    | some l' => exact (congrArg v (hAevalIdentity_92 l')).le.trans ((polynomialAeval_26 l').trans hN1)
  let β : Fin ω.g → Option (Fin (r + 1)) → F := fun a κ => κ.elim 0 fun l =>
    φ.val (coef a l) * φ.val (IsDomainHenselianLocalRingCondition.w (U (some l)))
  let A : ℝ := (if IsNonarchimedean v then 1 else 2 ^ (g + 1)) * N ^ g
  have hA1 : 1 ≤ A := by
    simp only [A]
    split_ifs
    · simpa using one_le_pow₀ hN1
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hN1)
  have hβ : ∀ a κ, v (β a κ) ≤ A := fun a κ => by
    cases κ with
    | none => simpa [β] using zero_le_one.trans hA1
    | some l =>
      simp only [β, Option.elim, map_mul, A]
      have hc := hcvImpl a l
      have hu := (hU l).1
      split_ifs with hvImpl
      · rw [hu.2.2 hvImpl, mul_one, one_mul]
        exact hc.2.2 hvImpl
      · calc v (φ.val (coef a l)) * v (φ.val (IsDomainHenselianLocalRingCondition.w (U (some l)))) ≤ (2 ^ g * N ^ g) * 2 :=
            mul_le_mul hc.2.1 hu.2.1 (v.nonneg _) (by positivity)
          _ = 2 ^ (g + 1) * N ^ g := by ring
  have hW : ∀ a j, effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω a j ∈ φ.A ∧
      φ.val (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω a j) = ∑ κ, β a κ * V κ j := by
    intro a j
    have hform : effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω a j =
        ∑ l, coef a l * IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.adjoinRootMaximalIdeal l b')) := by
      simp only [effectiveForm_5]
      rw [IsDomainHenselianLocalRingCondition.Z.aevalIdentity_363 hρ ω IsDomainHenselianLocalRingCondition.eqns a b hValueNeZero_22 (IsDomainHenselianLocalRingCondition.Z.D j)]
      exact Finset.sum_congr rfl fun l _ => by rw [hcoefImpl, hIrreducibleIdentity]
    rw [hform]
    obtain ⟨h1, h2⟩ := algebraMapEqSum φ Finset.univ _ fun l => φ.A.mul_mem (hcvImpl a l).1 (hD j _)
    refine ⟨h1, h2.trans ?_⟩
    rw [Fintype.sum_option]
    simp only [β, Option.elim, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [φ.algebraMapInProof_2 (hcvImpl a l).1 (hD j _), hAdjoinMembership_3]
    ring
  have hs' : aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs) / IsDomainHenselianLocalRingCondition.Z.ξ b ^ e = IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b') := by
    rw [← IsDomainHenselianLocalRingCondition.powEqAeval_2 b']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hValueNeZero_22)
  have hPowEqBy_225 : IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b') ≠ 0 := fun h => hCoef_3 (by rw [h, φ.valueEqZero_2])
  have hS : ∀ j, IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b j ∈ φ.A ∧
      φ.val (IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b j) = V none j := by
    intro j
    simp only [IsAlgClosedCharZeroCondition_2.updateRowInProof_2, IsAlgClosedCharZeroCondition_2.evalLeUniv, hs', Pi.smul_apply, smul_eq_mul]
    refine ⟨φ.A.mul_mem (hinv b') (hD j _), (φ.algebraMapInProof_2 (hinv b') (hD j _)).trans ?_⟩
    have hi := φ.algebraMapInProof_2 (hinv b') (hw (EffectiveFormCarrier.isClosedImmersionEqRange b')).1
    rw [inv_mul_cancel₀ hPowEqBy_225, φ.valuationEqOne] at hi
    simp only [V, U, Option.elim]
    rw [eq_inv_of_mul_eq_one_left hi.symm, div_eq_inv_mul]
  have hbound : ∀ α : Fin IsDomainHenselianLocalRingCondition.Z.n → Option (Fin (r + 1)) → F, (∀ i κ, v (α i κ) ≤ A) →
      v (Matrix.of fun i j => ∑ κ, α i κ * V κ j).det ≤
        (if IsNonarchimedean v then 1 else (G^[2] IsDomainHenselianLocalRingCondition.m : ℝ)) *
          N ^ (G^[2] IsDomainHenselianLocalRingCondition.m) * v (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (U ∘ L₀)) := by
    intro α hα
    have h := matrixLePow_23 v α V (zero_le_one.trans hA1) hα (v.nonneg _) hmax
    obtain ⟨hc1, hc2Impl⟩ := powBoundInProof_1577 hG (g := g) hrm hgm hn
    have hpowImpl : (N ^ g) ^ IsDomainHenselianLocalRingCondition.Z.n ≤ N ^ (G^[2] IsDomainHenselianLocalRingCondition.m) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hN1 hc2Impl
    have hM0Impl := v.nonneg (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (U ∘ L₀))
    simp only [A] at h
    split_ifs at h ⊢ with hvImpl
    · refine (h.2 hvImpl).trans ?_
      rw [one_mul, one_mul]
      exact mul_le_mul_of_nonneg_right hpowImpl hM0Impl
    · refine h.1.trans ?_
      rw [Fintype.card_option, Fintype.card_fin, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hpowImpl (by positivity) (by positivity)) hM0Impl
      exact_mod_cast hc1
  refine ⟨U ∘ L₀, hNeInProof, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun f => ?_) (by positivity)
    obtain ⟨f, hf⟩ := f
    simp only [IsAlgClosedCharZeroCondition_2.univImage_3, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hf
    rcases hf with ⟨I, rfl⟩ | ⟨⟨J, i₀⟩, rfl⟩
    · change v (φ.val (Matrix.of fun i => effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω (I i)).det) ≤ _
      rw [(detEqMatrix φ (Matrix.of fun i => effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω (I i)) fun i j => (hW _ _).1).2]
      have hM : (Matrix.of fun i j => φ.val ((Matrix.of fun i => effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω (I i)) i j)) =
          Matrix.of fun i j => ∑ κ, β (I i) κ * V κ j := by
        ext i j
        exact (hW _ _).2
      rw [hM]
      exact hbound _ fun i κ => hβ _ _
    · let α : Fin IsDomainHenselianLocalRingCondition.Z.n → Option (Fin (r + 1)) → F := fun i κ =>
        if i = i₀ then κ.elim 1 fun _ => 0 else β (J i) κ
      have hmem : ∀ i j, Matrix.updateRow (Matrix.of fun i => effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω (J i)) i₀
          (IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b) i j ∈ φ.A := by
        intro i j
        rw [Matrix.updateRow_apply]
        split_ifs
        exacts [(hS j).1, (hW _ _).1]
      change v (φ.val (Matrix.updateRow (Matrix.of fun i => effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω (J i)) i₀
        (IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b)).det) ≤ _
      rw [(detEqMatrix φ _ hmem).2]
      have hM : (Matrix.of fun i j => φ.val (Matrix.updateRow
          (Matrix.of fun i => effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω (J i)) i₀
          (IsDomainHenselianLocalRingCondition.Z.updateRowInProof_2 (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b) i j)) =
          Matrix.of fun i j => ∑ κ, α i κ * V κ j := by
        ext i j
        simp only [Matrix.of_apply, Matrix.updateRow_apply, α]
        split_ifs
        · rw [(hS j).2, Fintype.sum_option]
          simp
        · exact (hW _ _).2
      rw [hM]
      refine hbound α fun i κ => ?_
      simp only [α]
      split_ifs
      · cases κ with
        | none => simpa using hA1
        | some l => simpa using zero_le_one.trans hA1
      · exact hβ _ _
  · intro t
    cases h : L₀ t with
    | none => exact Or.inr ⟨b', rfl, by simp [U, h]⟩
    | some l =>
      refine Or.inl ⟨l, b', rfl, ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      split_ifs
      exacts [Or.inl rfl, Or.inr rfl]
  · intro hvImpl hθ t
    cases h : L₀ t with
    | none =>
      refine Or.inr ⟨b', by simp [U, h], ?_⟩
      simp only [Function.comp_apply, h, U, Option.elim]
      have hσ := hs.mvPolynomialIdentity_19 (z b / z o) fun l => z l / z b
      rw [show (fun i => z b / z o * (z i / z b)) = fun l => z l / z o from
        funext fun i => by field_simp] at hσ
      rw [(hw _).2]
      change v (aeval (fun l => z l / z o) (specialise θ qs) / (z b / z o) ^ e) ≤ 1
      rw [hσ, mul_div_cancel_left₀ _ (pow_ne_zero _ (div_ne_zero hzb hzo)), aevalIdentity_37]
      refine ((mvPolynomialLeSupport_2 v hq _ le_rfl fun o' => ?_).2 hvImpl).trans (by simp)
      cases o' with
      | none => exact hθ
      | some l => exact polynomialAeval_26 l
    | some l =>
      left
      simp only [Function.comp_apply, h]
      exact (hU l).1.2.2 hvImpl

end NumberFieldMvPolynomialRelationsData

variable {r : ℕ} {B : Finset (Fin (r + 1))}

open Classical in
theorem matrixLeadNeAeval {G : ℕ → ℕ} (hG : ValuationCondition G) (hframesInProof : SizeCalculus.ModelCondition G) {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k}
    {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {deg : ι → ℕ}
    (hρ : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : MvPolynomialHomogeneousIsData_2 ρ) (hdata : IntermediateFieldAdjoinCondition_2 g θ ρ ω)
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} (hq : Bounded g qs) {e : ℕ}
    (hs : (specialise θ qs).IsHomogeneous e) {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} (heightLeFinrank : aeval z (specialise θ qs) ≠ 0) {o : Fin (r + 1)}
    (hB : ∀ b, b ∈ B ↔ z b ≠ 0) {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀)
    (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀) :
    ∃ 𝒢 : Finset IsDomainHenselianLocalRingCondition.Z.K, Field.FormsNcardCondition (G^[11] IsDomainHenselianLocalRingCondition.m) (fun t : IsDomainHenselianLocalRingCondition.T => IsDomainHenselianLocalRingCondition.w t) 𝒢 ∧
      (∀ j i, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w i) ∈ 𝒢) ∧
      ∀ φ : Arithmetic.V.PointImpl IsDomainHenselianLocalRingCondition.Z.K F, IsDomainHenselianLocalRingCondition.Z.PrimeDepCondition_6 𝒢 z φ →
      (∀ i, IsDomainHenselianLocalRingCondition.w i ∈ φ.A ∧ φ.val (IsDomainHenselianLocalRingCondition.w i) = algebraMapAeval θ qs e z o i) →
        ∀ (v : AbsoluteValue F ℝ) (b : Fin (r + 1)), (∀ b', v (z b') ≤ v (z b)) →
          ∃ I : Fin IsDomainHenselianLocalRingCondition.Z.n → EffectiveFormCarrier r B, matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ I ≠ 0 ∧
            univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v b ≤
              (if IsNonarchimedean v then 1 else (G^[2] IsDomainHenselianLocalRingCondition.m : ℝ)) *
                max 1 (v (algebraMap k F θ)) ^ (G^[2] IsDomainHenselianLocalRingCondition.m) * v (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ I) ∧
            (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = b ∧
                (I t = EffectiveFormCarrier.adjoinRootMaximalIdeal l b' ∨ I t = EffectiveFormCarrier.shift l b')) ∨
              ∃ b' : B, b'.1 = b ∧ I t = EffectiveFormCarrier.isClosedImmersionEqRange b') ∧
            (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (IsDomainHenselianLocalRingCondition.w (I t))) = 1 ∨
              ∃ b' : B, I t = EffectiveFormCarrier.isClosedImmersionEqRange b' ∧ v (φ.val (IsDomainHenselianLocalRingCondition.w (I t))) ≤ 1) := by
  classical
  have hgm : g ≤ IsDomainHenselianLocalRingCondition.m := ((hG.valuationStrictBound_2 g).le.trans hm₀).trans IsDomainHenselianLocalRingCondition.powBoundInProof_64
  have hrm : r + 1 ≤ IsDomainHenselianLocalRingCondition.m := hdata.addLeG.trans hgm
  have hD : ∀ j i, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w i) ∈ (Finset.univ.image fun p : Fin IsDomainHenselianLocalRingCondition.Z.n × EffectiveFormCarrier r B =>
      IsDomainHenselianLocalRingCondition.Z.D p.1 (IsDomainHenselianLocalRingCondition.w p.2)) ∪ Finset.univ.image fun b' : B => (IsDomainHenselianLocalRingCondition.w (EffectiveFormCarrier.isClosedImmersionEqRange b'))⁻¹ :=
    fun j i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))
  refine ⟨_, IsDomainHenselianLocalRingCondition.powGtUniv hG hframesInProof hrm, hD, fun φ isIntegralInProof_181 hw v b hvb => ?_⟩
  exact IsDomainHenselianLocalRingCondition.existsMatrixLeadAeval hG hρ ω hdata.arithmeticIdentity hq hs heightLeFinrank hB hgm hrm IsDomainHenselianLocalRingCondition.addBound_6 φ (IsDomainHenselianLocalRingCondition.valuationIdentityIdentity_15 ▸ isIntegralInProof_181.1)
    (fun j i => isIntegralInProof_181.2.1 _ (hD j i))
    (fun b' => isIntegralInProof_181.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b'))))
    hw v b hvb

end EffectiveFormImpl

end Corollaries.GeneratedCotangent

module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition2
public import P.FaltingsHeightBounds.ThetaAffineCharts.EquivRefl
public import P.FaltingsHeightBounds.ThetaAffineCharts.EvalNeEq
public import P.FaltingsHeightBounds.ThetaAffineCharts.ArithmeticAbelianHeights
public import P.FaltingsHeightBounds.ThetaAffineCharts.LamLamBound
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.LamBoundCexp
public import P.FaltingsHeightBounds.RelativeFaltingsHeight.MvPolynomialEval
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial MeasureTheory

private lemma equivIdentity_23 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    idealMvPolynomial_7 L i τ M (Equiv.refl _) (fun _ => 1) = idealMvPolynomial_3 L i τ M := by
  unfold idealMvPolynomial_7 idealMvPolynomial_3
  congr 2
  funext c z
  simp

private lemma differentiableOnUnivDifferentiable_3 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (hρ : RingHomKerCondition L i τ M F ρ) :
    InterSubsetInterComplInterTheory.UltrafilterTendstoTendstoCharZero i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (lamLamBound g M τ hτ c).differentiableOn,
    evalNeEq lamLamBound arithmeticAbelianHeights_11 g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (CharZeroDerivationRankGermData g M) L' →ₐ[L'] F'}

private lemma mvPolynomialIdentity_497 (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) (z : Fin g → ℂ) :
    InterSubsetInterComplInterTheory.integralClosureLocalRing i' τ (MvPolynomial.map (algebraMap L L') P) z =
      InterSubsetInterComplInterTheory.integralClosureLocalRing i τ P z := by
  simp only [InterSubsetInterComplInterTheory.integralClosureLocalRing, mvPolynomialEval_3, MvPolynomial.eval₂_map, hi]

private lemma mvPolynomialIff_22 (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ idealMvPolynomial_3 L' i' τ M ↔
      P ∈ idealMvPolynomial_3 L i τ M := by
  simp only [idealMvPolynomial_3, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma mvPolynomialIff_14 (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ')
    (P : MvPolynomial (CharZeroDerivationRankGermData g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from hLamBound_4,
    show RingHom.ker ρ = _ from hρ]
  exact mvPolynomialIff_22 hi P

private def mvPolynomialAlgebraMap_18 (hM : 0 < M) (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (CharZeroDerivationRankGermData g M) L' →ₐ[L'] F') (k : intermediateFieldInProof_4 hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (InterSubsetInterComplInterTheory.evalDistinct_4 k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (InterSubsetInterComplInterTheory.evalDistinct_4 k).choose_spec.choose)

private lemma mvPolynomialIdentity_608 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ')
    (k : intermediateFieldInProof_4 hM ρ) {P Q : MvPolynomial (CharZeroDerivationRankGermData g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    mvPolynomialAlgebraMap_18 hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold mvPolynomialAlgebraMap_18
  generalize_proofs h
  obtain ⟨inrInProof_38, hk₀⟩ := h.choose_spec.choose_spec
  have hNotIdentity := (mvPolynomialIff_14 hi hρ hLamBound_4 h.choose_spec.choose).not.mpr inrInProof_38
  have hQ' := (mvPolynomialIff_14 hi hρ hLamBound_4 Q).not.mpr hQ
  rw [div_eq_div_iff hNotIdentity hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff inrInProof_38 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (mvPolynomialIff_14 hi hρ hLamBound_4 _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def intermediateFieldInProof_36 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ') :
    intermediateFieldInProof_4 hM ρ →+* F' where
  toFun := mvPolynomialAlgebraMap_18 hM ρ ρ'
  map_one' := by
    change mvPolynomialAlgebraMap_18 hM ρ ρ' 1 = 1
    rw [mvPolynomialIdentity_608 hi hρ hLamBound_4 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change mvPolynomialAlgebraMap_18 hM ρ ρ' (a * b) = mvPolynomialAlgebraMap_18 hM ρ ρ' a * mvPolynomialAlgebraMap_18 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := InterSubsetInterComplInterTheory.evalDistinct_4 a
    obtain ⟨P', Q', hQ', hb⟩ := InterSubsetInterComplInterTheory.evalDistinct_4 b
    rw [mvPolynomialIdentity_608 hi hρ hLamBound_4 a hQ ha, mvPolynomialIdentity_608 hi hρ hLamBound_4 b hQ' hb,
      mvPolynomialIdentity_608 hi hρ hLamBound_4 (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change mvPolynomialAlgebraMap_18 hM ρ ρ' 0 = 0
    rw [mvPolynomialIdentity_608 hi hρ hLamBound_4 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change mvPolynomialAlgebraMap_18 hM ρ ρ' (a + b) = mvPolynomialAlgebraMap_18 hM ρ ρ' a + mvPolynomialAlgebraMap_18 hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := InterSubsetInterComplInterTheory.evalDistinct_4 a
    obtain ⟨P', Q', hQ', hb⟩ := InterSubsetInterComplInterTheory.evalDistinct_4 b
    have isMaximalInProof_12 := (mvPolynomialIff_14 hi hρ hLamBound_4 Q).not.mpr hQ
    have hNotIdentity_2 := (mvPolynomialIff_14 hi hρ hLamBound_4 Q').not.mpr hQ'
    rw [mvPolynomialIdentity_608 hi hρ hLamBound_4 a hQ ha, mvPolynomialIdentity_608 hi hρ hLamBound_4 b hQ' hb,
      mvPolynomialIdentity_608 hi hρ hLamBound_4 (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ isMaximalInProof_12 hNotIdentity_2]
    simp only [map_add, map_mul]
    ring

private lemma intermediateFieldInProof_93 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ') (a : L) :
    intermediateFieldInProof_36 (hM := hM) hi hρ hLamBound_4 (algebraMap L (intermediateFieldInProof_4 hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change mvPolynomialAlgebraMap_18 hM ρ ρ' _ = _
  rw [mvPolynomialIdentity_608 hi hρ hLamBound_4 _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma intermediateFieldInProof_112 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ') (c : CharZeroDerivationRankGermData g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ intermediateFieldInProof_4 hM ρ) :
    intermediateFieldInProof_36 (hM := hM) hi hρ hLamBound_4 ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change mvPolynomialAlgebraMap_18 hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (CharZeroDerivationRankGermData g M) L) = 0
  · have h0Impl := (mvPolynomialIff_14 hi hρ hLamBound_4 _).mpr h0
    rw [MvPolynomial.map_X] at h0Impl
    rw [mvPolynomialIdentity_608 hi hρ hLamBound_4 _ (P := 0) (Q := 1) (by simp) (by simp [h0]), h0Impl]
    simp
  · rw [mvPolynomialIdentity_608 hi hρ hLamBound_4 _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma intermediateFieldMembership_22 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ')
    (k : intermediateFieldInProof_4 hM ρ) : intermediateFieldInProof_36 hi hρ hLamBound_4 k ∈ intermediateFieldInProof_4 hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := intermediateFieldInProof_112 (hM := hM) hi hρ hLamBound_4 c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        intermediateFieldInProof_4 hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : intermediateFieldInProof_4 hM ρ) =
      algebraMap L (intermediateFieldInProof_4 hM ρ) a from rfl, intermediateFieldInProof_93 hi hρ hLamBound_4]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : intermediateFieldInProof_4 hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : intermediateFieldInProof_4 hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : intermediateFieldInProof_4 hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def intermediateFieldInProof_100 {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ') :
    intermediateFieldInProof_4 hM ρ →+* intermediateFieldInProof_4 hM ρ' :=
  (intermediateFieldInProof_36 hi hρ hLamBound_4).codRestrict _ (intermediateFieldMembership_22 hi hρ hLamBound_4)

private lemma intermediateFieldIdentity_66 {hM : 0 < M} (hτ : SiegelImpl τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : RingHomKerCondition L i τ M F ρ) (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ')
    (k : intermediateFieldInProof_4 hM ρ) :
    ∀ᵐ z, InterSubsetInterComplInterTheory.equivRefl_4 i' τ ρ' ((intermediateFieldInProof_100 hi hρ hLamBound_4 k : _) : F') z =
      InterSubsetInterComplInterTheory.equivRefl_4 i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := InterSubsetInterComplInterTheory.evalDistinct_4 k
  have hQ' := (mvPolynomialIff_14 hi hρ hLamBound_4 Q).not.mpr hQ
  have h1 := InterSubsetInterComplInterTheory.equivReflDistinct (differentiableOnUnivDifferentiable_3 hτ hρ) hQ hk
  have h2 := InterSubsetInterComplInterTheory.equivReflDistinct (differentiableOnUnivDifferentiable_3 hτ hLamBound_4) hQ'
    (k := ((intermediateFieldInProof_100 hi hρ hLamBound_4 k : _) : F')) (mvPolynomialIdentity_608 hi hρ hLamBound_4 k hQ hk)
  refine InterSubsetInterComplInterTheory.measureMonoNull ?_
  filter_upwards [h1, h2] with z hz1Impl hz2
  rw [hz2.2, hz1Impl.2, mvPolynomialIdentity_497 hi, mvPolynomialIdentity_497 hi]

end Lift

private lemma isAlgebraicNeSum {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (hNeInProof : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, hMulLeAdd⟩ := Function.ne_iff.mp hNeInProof
  have hIsAlgebraicEqBy_9 : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (hIsAlgebraicEqBy_9 j₀)).mul (hIsAlgebraicEqBy_9 j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ hMulLeAdd, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma finiteDimensionalInProof_20 {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma algebraMapEqIsPrimitiveRoot_2 (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma existsMvPolynomial_5 {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (idealMvPolynomial_3 L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F), RingHomKerCondition L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (CharZeroDerivationRankGermData g M) L ⧸ idealMvPolynomial_3 L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (CharZeroDerivationRankGermData g M) L ⧸ idealMvPolynomial_3 L i τ M)
      (FractionRing (MvPolynomial (CharZeroDerivationRankGermData g M) L ⧸ idealMvPolynomial_3 L i τ M))).comp
      (Ideal.Quotient.mkₐ L (idealMvPolynomial_3 L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma intermediateFieldNeSum {g M : ℕ} (hM : 0 < M) (cyclotomicField : MatrixSiegelCondition_123 g M hM)
    (cyclotomicField_2 : MatrixSiegelCondition_46 g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : CharZeroDerivationRankGermData g M → L}
    (hy : ArithmeticAbelianHeightsCondition i (expInProof M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CharZeroDerivationRankGermData g M) L →ₐ[L] F} (hρ : RingHomKerCondition L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (CharZeroDerivationRankGermData g M) L' →ₐ[L'] F'} (hLamBound_4 : RingHomKerCondition L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → intermediateFieldInProof_4 hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * mvPolynomialInProof_34 i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : intermediateFieldInProof_4 hM ρ) : F) z = 0) :
    ∃ e : Fin n → intermediateFieldInProof_4 hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : ArithmeticAbelianHeightsCondition i' (expInProof M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have hdefImpl : IdealMvPolynomialCondition_10 L' i' τ M := by
    refine le_antisymm ?_ (cyclotomicField_2 τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [idealMvPolynomial_3, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * mvPolynomialInProof_34 i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((intermediateFieldInProof_100 hi hρ hLamBound_4 (r j) : intermediateFieldInProof_4 hM ρ') : F') z = 0 := by
    have hallImpl := ae_all_iff.mpr fun j => intermediateFieldIdentity_66 hτ hi hρ hLamBound_4 (r j)
    filter_upwards [hz, hallImpl] with z hz1Impl hz2
    simp only [InterSubsetInterComplInterTheory.equivRefl_4] at hz2
    simp only [hz2]
    exact hz1Impl
  have hkerImpl : RingHom.ker ρ' = idealMvPolynomial_7 L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [equivIdentity_23]
    exact hLamBound_4
  obtain ⟨e', halg, hNeInProof, hsum⟩ := cyclotomicField τ hτ L' i' _ hy' hdefImpl F' ρ' hLamBound_4 i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) hkerImpl n (fun j => intermediateFieldInProof_100 hi hρ hLamBound_4 (r j)) c hc hz'
  let _ : Algebra (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ') :=
    (intermediateFieldInProof_100 hi hρ hLamBound_4).toAlgebra
  have hΦ : ∀ a, algebraMap (intermediateFieldInProof_4 hM ρ) (intermediateFieldInProof_4 hM ρ')
      (algebraMap L (intermediateFieldInProof_4 hM ρ) a) =
      algebraMap L' (intermediateFieldInProof_4 hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (intermediateFieldInProof_93 hi hρ hLamBound_4 a)
  have htop : ∀ y : intermediateFieldInProof_4 hM ρ', y ∈ IntermediateField.adjoin
      (intermediateFieldInProof_4 hM ρ) (Set.range (algebraMap L' (intermediateFieldInProof_4 hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : intermediateFieldInProof_4 hM ρ) using 1
      exact Subtype.ext (intermediateFieldInProof_112 hi hρ hLamBound_4 c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := finiteDimensionalInProof_20 hΦ htop
  have : CharZero (intermediateFieldInProof_4 hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (intermediateFieldInProof_4 hM ρ)).injective
  exact isAlgebraicNeSum hΦ r e' halg hNeInProof hsum

theorem lcmLcmPos_5 : ArithmeticAbelianHeightsCondition_154 := by
  intro isIntegralInProof_181 hFieldIdentity g
  obtain ⟨M₁, hM₁, cyclotomicField⟩ := isIntegralInProof_181 g
  obtain ⟨M₂, hM₂, cyclotomicField_2⟩ := hFieldIdentity g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := algebraMapEqIsPrimitiveRoot_2 L i (M ^ 2)
  obtain ⟨F', _, _, ρ', hLamBound_4⟩ := existsMvPolynomial_5 L' i' τ M
    (mvPolynomialEval_20 lamBoundCexp g M L' i' τ hτ)
  exact intermediateFieldNeSum hM (cyclotomicField M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (cyclotomicField_2 M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ hLamBound_4 r c hc hz

end Arithmetic.AbelianHeights

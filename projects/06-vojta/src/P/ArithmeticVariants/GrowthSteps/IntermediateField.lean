module
public import P.ArithmeticVariants.GrowthSteps.Subst

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.FilterCondition
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)
open Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.LocLocalTensorTensorData

section hnotInProof

theorem algebraicIndependentIff_4 {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    AlgebraicIndependent (⊥ : IntermediateField ℚ F) x ↔ AlgebraicIndependent ℚ x := by
  have h := algebraicIndependent_ringHom_iff_of_comp_eq (x := x) (R := ℚ) (S := (⊥ : IntermediateField ℚ F))
    (A := F) (B := F) (IntermediateField.botEquiv ℚ F).symm.toRingEquiv (RingHom.id F) (fun _ _ h => h)
    (RingHom.ext_rat _ _)
  simpa using h

theorem isTranscendenceBasisIff {F ι : Type} [Field F] [CharZero F] (x : ι → F) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ F) x ↔ IsTranscendenceBasis ℚ x := by
  simp only [IsTranscendenceBasis, AlgebraicIndepOn, algebraicIndependentIff_4]

theorem isAlgebraicGtAlgebraMap_2 {k : Type} [Field k] [CharZero k] (G : Set k)
    (hG : IntermediateField.adjoin ℚ G = ⊤) : Algebra.IsAlgebraic (Algebra.adjoin ℚ G) k := by
  constructor
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ G := hG ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  by_cases h0 : s = 0
  · rw [h0, div_zero]
    exact isAlgebraic_zero
  · refine ⟨Polynomial.C (⟨s, hs⟩ : Algebra.adjoin ℚ G) * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
    · intro h
      have h1 := congrArg (fun p => Polynomial.coeff p 1) h
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at h1
      apply h0
      have h2 := congrArg Subtype.val h1
      simpa using h2
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring

end hnotInProof

section FilterCondition
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (matrixInProof_23 : γ → k)

abbrev AlgebraicClosureFractionRingCarrier (k : Type) [Field k] (s : ℕ) : Type := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) k))

def algebraMapMvPolynomial_6 : Fin s → AlgebraicClosureFractionRingCarrier k s := fun i => algebraMap (MvPolynomial (Fin s) k) _ (X i)

theorem algebraMapIdentity_479 (finrankInProof_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) (sumElimInProof_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) (K : Type) [Field K] [CharZero K] [Algebra k K] :
    ∃ δ : Derivation ℚ K K, ∀ x, δ (algebraMap k K x) = algebraMap k K (D x) := by
  classical
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  obtain ⟨G, hG⟩ := hfg
  have := isAlgebraicGtAlgebraMap_2 (G : Set k) hG
  obtain ⟨t, realInProof_49, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (A := k) (G : Set k)
  have : Fintype t := ((G.finite_toSet).subset realInProof_49).fintype
  obtain ⟨T', hT'⟩ := exists_isTranscendenceBasis k K
  have hx := ht.sumElim_comp (A := K) hT'
  rw [← isTranscendenceBasisIff] at hx
  obtain ⟨part, nonnegativeLeMax⟩ := finrankInProof_22 K ⊥ _ _ hx
  have hp : ∀ j i : t, part (Sum.inr j) (algebraMap k K i) = if j = i then 1 else 0 := fun j i => by
    simpa using nonnegativeLeMax.2 (Sum.inr j) (Sum.inr i)
  let δ : Derivation ℚ K K := ∑ i : t, algebraMap k K (D i) • part (Sum.inr i)
  refine ⟨δ, ?_⟩
  let d1 : Derivation ℚ k K := δ.compAlgebraMap k
  let d2 : Derivation ℚ k K := (Algebra.linearMap k K).compDer D
  have key := sumElimInProof_5 k ⊥ K t (↑) ((isTranscendenceBasisIff _).mpr ht) (d1 - d2) ?_ ?_
  · intro x
    have := congrArg (fun d : Derivation ℚ k K => d x) key
    simpa [sub_eq_zero, d1, d2] using this
  · intro x hx
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact Derivation.map_algebraMap _ q
  · intro i
    simp [d1, d2, δ, hp, Algebra.smul_def]

theorem valuationIdentityEqCoord {γ' σ' S : Type} [Fintype γ'] [Fintype σ'] [DecidableEq σ'] [Field S] {s' r' : ℕ}
    (𝒯 : FieldCharZeroCharZeroData γ' s' (σ' ⊕ Fin r')) (optionEquivLeftInProof_7 : DerivationPolynomialCondition) (d : Derivation ℤ S S) (c : γ' → S)
    (t : Fin s' → S) (ϑ : S) (hW : evalDerivation c t ϑ 𝒯.W = 0) (hW' : evalDerivation c t ϑ (Polynomial.derivative 𝒯.W) ≠ 0)
    (hB : evalDerivation c t ϑ 𝒯.B ≠ 0) (l : σ' ⊕ Fin r') (hA : evalDerivation c t ϑ (𝒯.A l) ≠ 0) :
    𝒯.valuationIdentity_9 c t ϑ (Sum.elim (d ∘ c) (d ∘ t)) l = d (𝒯.coordImpl c t ϑ l) / 𝒯.coordImpl c t ϑ l := by
  unfold FieldCharZeroCharZeroData.valuationIdentity_9 FieldCharZeroCharZeroData.coordImpl
  rw [← optionEquivLeftInProof_7 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW', ← optionEquivLeftInProof_7 γ' σ' S s' r' 𝒯 d c t ϑ _ hW hW',
    Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem isIntegralAdjoin_52 {k' K : Type} [Field k'] [Field K] [CharZero K] [Algebra k' K]
    (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' → x ∈ Set.range (algebraMap k' K)) (R : Set K) (x : K)
    (h : IsIntegral (Algebra.adjoin κ' R) x) : IsIntegral (Algebra.adjoin k' R) x := by
  have hle : ∀ y ∈ Algebra.adjoin κ' R, y ∈ Algebra.adjoin k' R := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap z =>
      obtain ⟨a, ha⟩ := hκ' z z.2
      change (z : K) ∈ _
      rw [← ha]
      exact Subalgebra.algebraMap_mem _ a
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  let φ : Algebra.adjoin κ' R →+* Algebra.adjoin k' R :=
    { toFun := fun a => ⟨a, hle a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) h

theorem isIntegralGtAeval_2 (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14) (optionEquivLeftInProof_7 : DerivationPolynomialCondition) {K : Type} [Field K]
    [CharZero K] [Algebra k K] (κ' : IntermediateField ℚ K) (hκ' : ∀ x, x ∈ κ' ↔ x ∈ Set.range (algebraMap k K))
    (hfg : (⊤ : IntermediateField κ' K).FG) (D : Derivation ℚ k k) (δ : Derivation ℚ K K)
    (hδ : ∀ x, δ (algebraMap k K x) = algebraMap k K (D x)) (t : Fin s → K) (ϑ : K)
    (hW : aeval (valuationIdentity_4 t ϑ) (subst matrixInProof_23 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I) ≠ 0) (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') / aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I)))
      (aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_352 𝒮 matrixInProof_23 (fun g => D (matrixInProof_23 g)) I l) /
        aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I)) := by
  classical
  have hP : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ≠ 0 := by
    rw [map_mul] at hd; exact left_ne_zero_of_mul hd
  have hμ : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I) ≠ 0 := by
    rw [map_mul] at hd; exact right_ne_zero_of_mul hd
  have hP' := hP
  simp only [mvPolynomialInProof_356, map_mul, map_prod] at hP'
  have hW' : evalDerivation (algebraMap k K ∘ matrixInProof_23) t ϑ (Polynomial.derivative 𝒮.W) ≠ 0 := by
    rw [evalDerivationEqAeval]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hB : evalDerivation (algebraMap k K ∘ matrixInProof_23) t ϑ 𝒮.B ≠ 0 := by
    rw [evalDerivationEqAeval]; exact right_ne_zero_of_mul (left_ne_zero_of_mul hP')
  have hA : ∀ l', evalDerivation (algebraMap k K ∘ matrixInProof_23) t ϑ (𝒮.A l') ≠ 0 := by
    intro l'; rw [evalDerivationEqAeval]
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP')) l' (Finset.mem_univ _)
  have hPolynomialGtAlgebraMap : evalDerivation (algebraMap k K ∘ matrixInProof_23) t ϑ 𝒮.W = 0 := by rw [evalDerivationEqAeval]; exact hW
  have hminImpl : ∀ J, 𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ J * aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ s =
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 J) := fun J => algebraMapEqAeval_9 𝒮 matrixInProof_23 t ϑ hP J
  have hmI : 𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ I ≠ 0 := by
    intro h; apply hμ; rw [← hminImpl I, h, zero_mul]
  have hz : algebraMap k K ∘ (Sum.elim (fun g => D (matrixInProof_23 g)) 0 : γ ⊕ Fin s → k) =
      Sum.elim (algebraMap k K ∘ fun g => D (matrixInProof_23 g)) 0 := by
    funext x; cases x <;> simp
  have differentiableOnEqExp : ∀ l', 𝒮.valuationIdentity_9 (algebraMap k K ∘ matrixInProof_23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrixInProof_23 g)) 0) l' *
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) = aeval (valuationIdentity_4 t ϑ) (polynomialMvPolynomial_24 𝒮 matrixInProof_23 (Sum.elim (fun g => D (matrixInProof_23 g)) 0) l') := by
    intro l'; rw [← hz]; exact valuationIdentityEqAeval_3 𝒮 matrixInProof_23 t ϑ _ hP l'
  have hV : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_352 𝒮 matrixInProof_23 (fun g => D (matrixInProof_23 g)) I l) /
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I) =
      (𝒮.valuationIdentity_9 (algebraMap k K ∘ matrixInProof_23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrixInProof_23 g)) 0) l *
          𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ I -
        ∑ i, 𝒮.valuationIdentity_9 (algebraMap k K ∘ matrixInProof_23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrixInProof_23 g)) 0) (I i) *
          𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ (Function.update I i l)) / 𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ I := by
    have hnum : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_352 𝒮 matrixInProof_23 (fun g => D (matrixInProof_23 g)) I l) =
        aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ (s + 1) *
        (𝒮.valuationIdentity_9 (algebraMap k K ∘ matrixInProof_23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrixInProof_23 g)) 0) l *
          𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ I -
        ∑ i, 𝒮.valuationIdentity_9 (algebraMap k K ∘ matrixInProof_23) t ϑ (Sum.elim (algebraMap k K ∘ fun g => D (matrixInProof_23 g)) 0) (I i) *
          𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ (Function.update I i l)) := by
      simp only [mvPolynomialInProof_352, map_sub, map_mul, map_sum, ← differentiableOnEqExp, ← hminImpl]
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    have hden : aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I) =
        aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23) ^ (s + 1) * 𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ I := by
      rw [map_mul, ← hminImpl]; ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hP)]
  by_contra hnot
  have hnot' : ¬ IsIntegral (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') / aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I)))
      (aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_352 𝒮 matrixInProof_23 (fun g => D (matrixInProof_23 g)) I l) /
        aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I)) :=
    fun h => hnot (isIntegralAdjoin_52 κ' (fun x hx => (hκ' x).1 hx) _ _ h)
  have hAdjoinRange : (Algebra.adjoin κ' (Set.range fun I' =>
      aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') / aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I))).FG := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image]
    exact Subalgebra.fg_adjoin_finset _
  obtain ⟨O, hAO, hAbsurdIdentity, hLe_84⟩ := hLog K κ' hfg _ hAdjoinRange _ hnot'
  have hpres : DerivationCharZeroTheory.ArithmeticCondition_47 κ' δ := by
    intro x hx
    obtain ⟨y, rfl⟩ := (hκ' x).1 hx
    rw [hδ]; exact (hκ' _).2 ⟨_, rfl⟩
  obtain ⟨E, hE, hAlgebraMapMemO_2⟩ := hLe_84 δ hpres
  have hdc : ((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ (algebraMap k K ∘ matrixInProof_23) =
      algebraMap k K ∘ fun g => D (matrixInProof_23 g) := by
    funext g
    simp only [Function.comp_apply, Derivation.restrictScalars_apply, Derivation.coe_sub, Pi.sub_apply, hδ,
      hE _ ((hκ' _).2 ⟨_, rfl⟩), sub_zero]
  have hw : ∀ l', 𝒮.valuationIdentity_9 (algebraMap k K ∘ matrixInProof_23) t ϑ
      (Sum.elim (algebraMap k K ∘ fun g => D (matrixInProof_23 g)) (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t)) l' ∈ O := by
    intro l'
    rw [← hdc, valuationIdentityEqCoord 𝒮 optionEquivLeftInProof_7 _ _ t ϑ hPolynomialGtAlgebraMap hW' hB l' (hA l')]
    exact hAlgebraMapMemO_2 _
  apply hAbsurdIdentity
  rw [hV, valuationIdentityIdentity_69 𝒮 (algebraMap k K ∘ matrixInProof_23) t ϑ I _ 0
    (((δ - E).restrictScalars ℤ : Derivation ℤ K K) ∘ t) l, sub_div, Finset.sum_div]
  refine sub_mem ?_ (sum_mem fun i _ => ?_)
  · rw [mul_div_assoc, div_self hmI, mul_one]; exact hw l
  · rw [mul_div_assoc]
    refine mul_mem (hw _) ?_
    have : 𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ (Function.update I i l) / 𝒮.adjugateEqPerm (algebraMap k K ∘ matrixInProof_23) t ϑ I =
        aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 (Function.update I i l)) / aeval (valuationIdentity_4 t ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I) := by
      rw [← hminImpl, ← hminImpl, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
    rw [this]
    exact hAO _ (Algebra.subset_adjoin ⟨_, rfl⟩)

abbrev intermediateFieldInProof_96 (ϑ : AlgebraicClosureFractionRingCarrier k s) : IntermediateField k (AlgebraicClosureFractionRingCarrier k s) :=
  IntermediateField.adjoin k (Set.range algebraMapMvPolynomial_6 ∪ {ϑ})

def intermediateFieldInProof_106 (ϑ : AlgebraicClosureFractionRingCarrier k s) : Fin s → intermediateFieldInProof_96 ϑ :=
  fun i => ⟨algebraMapMvPolynomial_6 i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

def intermediateFieldInProof_101 (ϑ : AlgebraicClosureFractionRingCarrier k s) : intermediateFieldInProof_96 ϑ :=
  ⟨ϑ, IntermediateField.subset_adjoin _ _ (Or.inr rfl)⟩

omit [CharZero k] in
theorem intermediateFieldEqValuation_2 (ϑ : AlgebraicClosureFractionRingCarrier k s) :
    (intermediateFieldInProof_96 ϑ).val ∘ valuationIdentity_4 (intermediateFieldInProof_106 ϑ) (intermediateFieldInProof_101 ϑ) = valuationIdentity_4 algebraMapMvPolynomial_6 ϑ := by
  funext o
  cases o <;> rfl

omit [CharZero k] in
theorem intermediateFieldEqAeval_2 (ϑ : AlgebraicClosureFractionRingCarrier k s) (p : MvPolynomial (Option (Fin s)) k) :
    (intermediateFieldInProof_96 ϑ).val (aeval (valuationIdentity_4 (intermediateFieldInProof_106 ϑ) (intermediateFieldInProof_101 ϑ)) p) = aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) p := by
  rw [MvPolynomial.comp_aeval_apply, ← intermediateFieldEqValuation_2 ϑ]
  rfl

abbrev intermediateFieldInProof_64 (K : Type) [Field K] [CharZero K] [Algebra k K] : IntermediateField ℚ K :=
  (⊥ : IntermediateField k K).restrictScalars ℚ

theorem xMemIntermediateField_3 {K : Type} [Field K] [CharZero K] [Algebra k K] (x : K) :
    x ∈ intermediateFieldInProof_64 (k := k) K ↔ x ∈ Set.range (algebraMap k K) := by
  rw [IntermediateField.mem_restrictScalars, IntermediateField.mem_bot]

theorem intermediateFieldIntermediateField_3 (ϑ : AlgebraicClosureFractionRingCarrier k s) :
    (⊤ : IntermediateField (intermediateFieldInProof_64 (k := k) (intermediateFieldInProof_96 ϑ)) (intermediateFieldInProof_96 ϑ)).FG := by
  classical
  refine ⟨(Finset.univ.image (intermediateFieldInProof_106 ϑ)) ∪ {intermediateFieldInProof_101 ϑ}, ?_⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  refine IntermediateField.adjoin_induction (p := fun y hy => (⟨y, hy⟩ : intermediateFieldInProof_96 ϑ) ∈
    IntermediateField.adjoin (intermediateFieldInProof_64 (k := k) (intermediateFieldInProof_96 ϑ))
      (↑((Finset.univ.image (intermediateFieldInProof_106 ϑ)) ∪ {intermediateFieldInProof_101 ϑ}) : Set (intermediateFieldInProof_96 ϑ))) k ?_ ?_ ?_ ?_ ?_ hx
  · rintro y (⟨i, rfl⟩ | rfl)
    · exact IntermediateField.subset_adjoin _ _ (by simp [intermediateFieldInProof_106])
    · exact IntermediateField.subset_adjoin _ _ (by simp [intermediateFieldInProof_101])
  · intro a
    have hmem : (algebraMap k (intermediateFieldInProof_96 ϑ) a) ∈ intermediateFieldInProof_64 (k := k) (intermediateFieldInProof_96 ϑ) :=
      (xMemIntermediateField_3 _).2 ⟨a, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : intermediateFieldInProof_64 (k := k) (intermediateFieldInProof_96 ϑ))
  · intro y z hy hz pyImpl primrecGtEncode
    exact IntermediateField.add_mem _ pyImpl primrecGtEncode
  · intro y hy pyImpl
    exact IntermediateField.inv_mem _ pyImpl
  · intro y z hy hz pyImpl primrecGtEncode
    exact IntermediateField.mul_mem _ pyImpl primrecGtEncode

omit [CharZero k] in
theorem isIntegralAdjoin_62 {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (R : Set A) {x : A} (hx : IsIntegral (Algebra.adjoin k R) x) : IsIntegral (Algebra.adjoin k (f '' R)) (f x) := by
  have hle : ∀ a : Algebra.adjoin k R, f a ∈ Algebra.adjoin k (f '' R) := fun a => by
    rw [← AlgHom.map_adjoin]
    exact ⟨a, a.2, rfl⟩
  refine IsIntegral.map_of_comp_eq (((f.comp (Algebra.adjoin k R).val).codRestrict _ hle).toRingHom)
    f.toRingHom ?_ hx
  ext a
  rfl

theorem isIntegralGtAeval (hLog : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_14) (finrankInProof_22 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5)
    (sumElimInProof_5 : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (optionEquivLeftInProof_7 : DerivationPolynomialCondition) (hfg : (⊤ : IntermediateField ℚ k).FG)
    (D : Derivation ℚ k k) (ϑ : AlgebraicClosureFractionRingCarrier k s) (hW : aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (subst matrixInProof_23 𝒮.W) = 0)
    (I : Fin s → σ ⊕ Fin r) (hd : aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I) ≠ 0)
    (l : σ ⊕ Fin r) :
    IsIntegral (Algebra.adjoin k (Set.range fun I' =>
        aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') / aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I)))
      (aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_352 𝒮 matrixInProof_23 (fun g => D (matrixInProof_23 g)) I l) /
        aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I)) := by
  obtain ⟨δ, hδ⟩ := algebraMapIdentity_479 finrankInProof_22 sumElimInProof_5 hfg D (intermediateFieldInProof_96 ϑ)
  have hW' : aeval (valuationIdentity_4 (intermediateFieldInProof_106 ϑ) (intermediateFieldInProof_101 ϑ)) (subst matrixInProof_23 𝒮.W) = 0 := by
    apply Subtype.val_injective
    exact (intermediateFieldEqAeval_2 ϑ _).trans hW
  have hd' : aeval (valuationIdentity_4 (intermediateFieldInProof_106 ϑ) (intermediateFieldInProof_101 ϑ)) (mvPolynomialInProof_356 𝒮 matrixInProof_23 * mvPolynomialInProof_359 𝒮 matrixInProof_23 I) ≠ 0 := by
    intro h
    apply hd
    rw [← intermediateFieldEqAeval_2, h]
    rfl
  have key := isIntegralGtAeval_2 𝒮 matrixInProof_23 hLog optionEquivLeftInProof_7 (intermediateFieldInProof_64 (k := k) (intermediateFieldInProof_96 ϑ)) xMemIntermediateField_3
    (intermediateFieldIntermediateField_3 ϑ) D δ hδ (intermediateFieldInProof_106 ϑ) (intermediateFieldInProof_101 ϑ) hW' I hd' l
  have hmapImpl := isIntegralAdjoin_62 (intermediateFieldInProof_96 ϑ).val _ key
  have hsetImpl : (intermediateFieldInProof_96 ϑ).val '' (Set.range fun I' =>
      aeval (valuationIdentity_4 (intermediateFieldInProof_106 ϑ) (intermediateFieldInProof_101 ϑ)) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') /
        aeval (valuationIdentity_4 (intermediateFieldInProof_106 ϑ) (intermediateFieldInProof_101 ϑ)) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I)) =
      Set.range fun I' => aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I') / aeval (valuationIdentity_4 algebraMapMvPolynomial_6 ϑ) (mvPolynomialInProof_359 𝒮 matrixInProof_23 I) := by
    rw [← Set.range_comp]
    congr 1
    funext I'
    rw [Function.comp_apply, map_div₀, intermediateFieldEqAeval_2, intermediateFieldEqAeval_2]
  rw [hsetImpl, map_div₀, intermediateFieldEqAeval_2, intermediateFieldEqAeval_2] at hmapImpl
  exact hmapImpl
end FilterCondition
end Arithmetic.Variants.Toolkit.ParameterDependence.CharZeroIsAlgClosedCondition_42.FilterCondition

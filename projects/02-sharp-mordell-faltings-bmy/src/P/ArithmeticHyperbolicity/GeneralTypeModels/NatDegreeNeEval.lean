import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

namespace trdegSimple

open MvPolynomial

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra L K] [Algebra F L] [Algebra F K]
  [IsScalarTower F L K]

def intermediateFieldGt (X : Model L K) (F : Type) [Field F] [Algebra F K] : IntermediateField F K :=
  IntermediateField.adjoin F (Set.range X.x)

def cardIdentity (X : Model L K) : Model F (intermediateFieldGt X F) where
  M := X.M
  x i := ⟨X.x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  x_zero := Subtype.ext X.x_zero
  x_ne b h := X.x_ne b (congrArg Subtype.val h)
  adjoin_x := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem subfieldIff_6 (X : Model L K) (a : K) : a ∈ subfieldInProof_26 X F ↔ a ∈ intermediateFieldGt X F := by
  rw [subfieldInProof_26, intermediateFieldGt, ← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield,
    IsScalarTower.algebraMap_eq F L K]
  rfl

theorem polynomialIdentity_6 {ι : Type} (E : IntermediateField F K) (z : ι → E) (P : MvPolynomial ι F) :
    ((aeval z P : E) : K) = aeval (fun i => (z i : K)) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show (E.val.comp (aeval z)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

theorem algebraMapEqAeval_12 {ι : Type} (y : ι → F) (P : MvPolynomial ι F) :
    algebraMap F L (aeval y P) = aeval (algebraMap F L ∘ y) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show ((Algebra.ofId F L).comp (aeval y)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

def natDegreeNeEval {ι : Type} (φ : L →ₗ[F] F) : MvPolynomial ι L →+ MvPolynomial ι F where
  toFun P := AddMonoidAlgebra.map φ.toAddMonoidHom P
  map_zero' := by ext m; exact map_zero φ
  map_add' P Q := by ext m; exact map_add φ _ _

theorem coeffIdentity_225 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (d : ι →₀ ℕ) :
    (natDegreeNeEval φ P).coeff d = φ (P.coeff d) := rfl

theorem monomialIdentity_69 {ι : Type} (φ : L →ₗ[F] F) (d : ι →₀ ℕ) (c : L) :
    natDegreeNeEval φ (monomial d c) = monomial d (φ c) := by
  classical
  ext m
  rw [coeffIdentity_225, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem algebraMapEqMul_15 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (h : MvPolynomial ι F) :
    natDegreeNeEval φ (P * map (algebraMap F L) h) = natDegreeNeEval φ P * h := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction h using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [map_monomial, monomial_mul_monomial, monomialIdentity_69, monomialIdentity_69, monomial_mul_monomial,
        mul_comm c,
        ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]

theorem aevalIdentity_103 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (y : ι → F) :
    aeval y (natDegreeNeEval φ P) = φ (aeval (algebraMap F L ∘ y) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [monomialIdentity_69, aeval_monomial, aeval_monomial]
    have h : (d.prod fun i k => (algebraMap F L ∘ y) i ^ k) =
        algebraMap F L (d.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm c, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem isHomogeneousInProof_6 {ι : Type} (φ : L →ₗ[F] F) {P : MvPolynomial ι L} {e : ℕ}
    (h : P.IsHomogeneous e) : (natDegreeNeEval φ P).IsHomogeneous e :=
  fun {d} hd => h fun h0 => hd (by rw [coeffIdentity_225, h0, map_zero])

theorem valueNeZero_534 {v : L} (hvImpl : v ≠ 0) : ∃ φ : L →ₗ[F] F, φ v ≠ 0 := by
  by_contra h
  push Not at h
  exact hvImpl ((Module.forall_dual_apply_eq_zero_iff F v).1 h)

theorem cardinalLeTrdeg_2 (X : Model L K) {n n' : ℕ} (hn : HasTrdeg L K n) (hn' : HasTrdeg F (intermediateFieldGt X F) n') :
    n ≤ n' := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨s', hs'⟩ := hn'
  have : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range X.x)) K := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.adjoin_x ▸ trivial
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases h0 : t = 0
    · rw [h0, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨t, ht⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => h0 ?_, ?_⟩
      · have h1 := congrArg (Polynomial.coeff · 1) h
        simp at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change t * (r / t) - r = 0
        rw [mul_div_cancel₀ _ h0, sub_self]
  obtain ⟨t, htsImpl, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range X.x)
  have h1 : Cardinal.mk t = n := by
    rw [ht.cardinalMk_eq_trdeg, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hind : AlgebraicIndependent F
      (fun u : t => (⟨u, IntermediateField.subset_adjoin F _ (htsImpl u.2)⟩ : intermediateFieldGt X F)) := by
    apply AlgebraicIndependent.of_comp (intermediateFieldGt X F).val
    exact ht.1.restrictScalars (algebraMap F L).injective
  have h2 := hind.cardinalMk_le_trdeg
  rw [← hs'.cardinalMk_eq_trdeg, Cardinal.mk_fin, h1] at h2
  exact_mod_cast h2

theorem cardIdentity_168 (X : Model L K) (y : Fin (X.M + 1) → F)
    (hy : AdditiveToMulCondition X (algebraMap F L ∘ y)) : AdditiveToMulCondition (cardIdentity X (F := F)) y := by
  refine ⟨fun h => hy.1 ?_, fun G e hG h0 => ?_⟩
  · funext i
    change algebraMap F L (y i) = 0
    rw [show y i = 0 from congrFun h i, map_zero]
  · apply (algebraMap F L).injective
    rw [map_zero]
    refine (algebraMapEqAeval_12 (L := L) (ι := Fin (X.M + 1)) y G).trans ?_
    apply hy.2 _ e (hG.map _)
    have h1 := congrArg Subtype.val h0
    rw [polynomialIdentity_6 (L := L)] at h1
    exact h1

theorem algebraMapEqMul_7 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (k : ι) (c : F) :
    natDegreeNeEval φ (P * (X k - C (algebraMap F L c))) = natDegreeNeEval φ P * (X k - C c) := by
  rw [show (X k - C (algebraMap F L c) : MvPolynomial ι L) = map (algebraMap F L) (X k - C c) by
    simp, algebraMapEqMul_15]

theorem cardIdentity_148 (X : Model L K) (y : Fin (X.M + 1) → F) {n n' : ℕ} (hle : n ≤ n')
    (hD : ∀ b (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval (fun a => X.x a / X.x b) G = 0 →
          aeval (fun a => X.x a / X.x b) (map (algebraMap F L) G') = 0)
    (hs : InjectiveConditionDimCondition X n (algebraMap F L ∘ y)) : InjectiveConditionDimCondition (cardIdentity X (F := F)) n' y := by
  obtain ⟨b, σ, hb, h⟩ := hs
  refine ⟨b, fun j => if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b, fun h0 => hb ?_,
    fun (i : Fin (X.M + 1)) => ?_⟩
  · change algebraMap F L (y b) = 0
    rw [h0, map_zero]
  obtain ⟨s, r, hs0, hrel⟩ := h i
  simp only [Function.comp_apply, ← map_div₀] at hs0 hrel
  have hs0Impl : aeval (algebraMap F L ∘ fun a => y a / y b) s ≠ 0 := by
    exact hs0
  obtain ⟨φ, hφ⟩ := valueNeZero_534 (F := F) hs0Impl
  refine ⟨natDegreeNeEval φ s, fun j => if hj : (j : ℕ) < n then natDegreeNeEval φ (r ⟨j, hj⟩) else 0, ?_, ?_⟩
  · exact (aevalIdentity_103 (ι := Fin (X.M + 1)) φ s (fun a => y a / y b)).trans_ne hφ
  · have key := hD b φ _ _ (fun d => coeffIdentity_225 φ _ d) hrel
    have hP : natDegreeNeEval φ (s * (MvPolynomial.X i - C (algebraMap F L (y i / y b))) -
        ∑ x, r x * (MvPolynomial.X (σ x) - C (algebraMap F L (y (σ x) / y b)))) =
        natDegreeNeEval φ s * (MvPolynomial.X i - C (y i / y b)) - ∑ j : Fin n',
          (if hj : (j : ℕ) < n then natDegreeNeEval φ (r ⟨j, hj⟩) else 0) *
            (MvPolynomial.X (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) -
              C (y (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) / y b)) := by
      rw [map_sub, map_sum, algebraMapEqMul_7]
      simp only [algebraMapEqMul_7]
      congr 1
      refine Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle) _ _ ?_ ?_
      · intro j hj
        have hj' : ¬ (j : ℕ) < n := fun h' => hj ⟨⟨j, h'⟩, Fin.ext rfl⟩
        simp [hj']
      · intro j
        simp
    rw [hP] at key
    apply Subtype.val_injective
    rw [polynomialIdentity_6 (L := L), ZeroMemClass.coe_zero]
    exact key

theorem isHomogeneousNeAeval_4 (X : Model L K) (y : Fin (X.M + 1) → F)
    (hy : AdditiveToMulCondition X (algebraMap F L ∘ y))
    (hD : ∀ (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval X.x G = 0 → aeval X.x (map (algebraMap F L) G') = 0)
    (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ) (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (polynomialEval_20 : aeval (algebraMap F L ∘ y) H ≠ 0) (hmem : aeval X.x G / aeval X.x H ∈ intermediateFieldGt X F) :
    ∃ G' H' : MvPolynomial (Fin (X.M + 1)) F, G'.IsHomogeneous e ∧ H'.IsHomogeneous e ∧
      aeval y H' ≠ 0 ∧
      aeval X.x G / aeval X.x H =
        aeval X.x (map (algebraMap F L) G') / aeval X.x (map (algebraMap F L) H') ∧
      aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H =
        algebraMap F L (aeval y G' / aeval y H') := by
  have hAevalIdentity_5 : aeval X.x H ≠ 0 := fun h => polynomialEval_20 (hy.2 H e hH h)
  set a := aeval X.x G / aeval X.x H with ha
  obtain ⟨g, h, hh, hgh⟩ : ∃ g h : MvPolynomial (Fin (X.M + 1)) F,
      aeval X.x (map (algebraMap F L) h) ≠ 0 ∧
        a * aeval X.x (map (algebraMap F L) h) = aeval X.x (map (algebraMap F L) g) := by
    obtain ⟨r, hr, t, ht, hrtImpl⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨g, rfl⟩ := hr
    obtain ⟨h, rfl⟩ := ht
    by_cases h0 : aeval X.x h = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrtImpl]
      simp [h0]
    · refine ⟨g, h, by rwa [aeval_map_algebraMap], ?_⟩
      rw [aeval_map_algebraMap, aeval_map_algebraMap, hrtImpl]
      exact div_mul_cancel₀ _ h0
  obtain ⟨φ, hφ⟩ := valueNeZero_534 (F := F) polynomialEval_20
  have hAevalIdentity_188 : aeval y (natDegreeNeEval φ H) = φ (aeval (algebraMap F L ∘ y) H) := aevalIdentity_103 φ H y
  have hAevalDistinct_60 : aeval (algebraMap F L ∘ y) (map (algebraMap F L) (natDegreeNeEval φ H)) ≠ 0 := by
    rw [← algebraMapEqAeval_12, hAevalIdentity_188]
    exact fun h0 => hφ ((algebraMap F L).injective (by rw [h0, map_zero]))
  have hAevalDistinct_61 : aeval X.x (map (algebraMap F L) (natDegreeNeEval φ H)) ≠ 0 :=
    fun h0 => hAevalDistinct_60 (hy.2 _ e ((isHomogeneousInProof_6 φ hH).map _) h0)
  have hrel : aeval X.x (G * map (algebraMap F L) h - H * map (algebraMap F L) g) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hgh, ha]
    have hGH : aeval X.x G / aeval X.x H * aeval X.x H = aeval X.x G := div_mul_cancel₀ _ hAevalIdentity_5
    linear_combination (-(aeval X.x (map (algebraMap F L) h))) * hGH
  have hEvalIdentity_2 := hD φ _ (natDegreeNeEval φ (G * map (algebraMap F L) h - H * map (algebraMap F L) g))
    (fun d => coeffIdentity_225 φ _ d) hrel
  simp only [map_sub, map_mul, algebraMapEqMul_15] at hEvalIdentity_2
  have hAEqAeval : a = aeval X.x (map (algebraMap F L) (natDegreeNeEval φ G)) /
      aeval X.x (map (algebraMap F L) (natDegreeNeEval φ H)) := by
    rw [eq_div_iff hAevalDistinct_61]
    apply mul_right_cancel₀ hh
    linear_combination (aeval X.x (map (algebraMap F L) (natDegreeNeEval φ H))) * hgh - hEvalIdentity_2
  refine ⟨natDegreeNeEval φ G, natDegreeNeEval φ H, isHomogeneousInProof_6 φ hG, isHomogeneousInProof_6 φ hH, hAevalIdentity_188 ▸ hφ, hAEqAeval, ?_⟩
  have hEvalNeZero : aeval X.x G = a * aeval X.x H := by rw [ha, div_mul_cancel₀ _ hAevalIdentity_5]
  have hAevalIdentity_88 : aeval X.x (map (algebraMap F L) (natDegreeNeEval φ G)) =
      a * aeval X.x (map (algebraMap F L) (natDegreeNeEval φ H)) := by rw [hAEqAeval, div_mul_cancel₀ _ hAevalDistinct_61]
  have hvImpl := hy.2 (G * map (algebraMap F L) (natDegreeNeEval φ H) - H * map (algebraMap F L) (natDegreeNeEval φ G)) (e + e)
    ((hG.mul ((isHomogeneousInProof_6 φ hH).map _)).sub (hH.mul ((isHomogeneousInProof_6 φ hG).map _))) (by
      rw [map_sub, map_mul, map_mul, hEvalNeZero, hAevalIdentity_88]
      ring)
  rw [map_sub, map_mul, map_mul] at hvImpl
  rw [map_div₀, algebraMapEqAeval_12, algebraMapEqAeval_12, div_eq_div_iff polynomialEval_20 hAevalDistinct_60]
  linear_combination hvImpl

end trdegSimple

theorem trdegSimple : ArithmeticCondition_502 := by
  intro trdeg simple baseFieldInProof_6 definition L K _ _ _ _ X hX
  classical
  choose A hA using definition L K
  refine ⟨A _ X.x ∪ Finset.univ.biUnion (fun b => A _ (fun i => X.x i / X.x b)), ?_⟩
  intro F _ _ hF y hy
  let _ : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero F := RingHom.charZero (algebraMap F L)
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨n', hn'⟩ := trdeg F (trdegSimple.intermediateFieldGt X F) ⟨trdegSimple.cardIdentity X⟩
  have hle := trdegSimple.cardinalLeTrdeg_2 X hn hn'
  have hs := trdegSimple.cardIdentity_148 X y hle
    (fun b => hA _ (fun i => X.x i / X.x b) F (fun a ha => hF a
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ha⟩))))
    (simple L K X n _ hn hX hy)
  obtain ⟨A', φ', hvalImpl, hcen⟩ := baseFieldInProof_6 F (trdegSimple.intermediateFieldGt X F)
    (trdegSimple.cardIdentity X) n' y hn' (trdegSimple.cardIdentity_168 X y hy) hs
  let f : trdegSimple.intermediateFieldGt X F →+* K := algebraMap (trdegSimple.intermediateFieldGt X F) K
  let e := A'.equivMapOfInjective f f.injective
  have key : ∀ (a' : trdegSimple.intermediateFieldGt X F) (h : a' ∈ A') (c : K) (hc : c = f a')
      (h2 : c ∈ A'.map f), (φ'.comp e.symm.toRingHom) ⟨c, h2⟩ = φ' ⟨a', h⟩ := by
    intro a' h c hc h2
    subst hc
    have h3 : e.symm ⟨f a', h2⟩ = ⟨a', h⟩ := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    change φ' (e.symm ⟨f a', h2⟩) = _
    rw [h3]
  refine ⟨A'.map f, φ'.comp e.symm.toRingHom, ?_, ?_⟩
  · intro a ha
    rw [trdegSimple.subfieldIff_6] at ha
    rcases hvalImpl ⟨a, ha⟩ with h | ⟨h, h0⟩
    · exact Or.inl (Subring.mem_map.2 ⟨_, h, rfl⟩)
    · have hinv : a⁻¹ = f (⟨a, ha⟩⁻¹) := by
        rw [map_inv₀]
        rfl
      refine Or.inr ⟨hinv ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
      rw [key _ h _ hinv]
      exact h0
  · intro G H e' hG hH polynomialEval_20 hmem
    rw [trdegSimple.subfieldIff_6] at hmem
    obtain ⟨G', H', hG', hHImpl, hAevalIdentity_188, hx, hyv⟩ := trdegSimple.isHomogeneousNeAeval_4 X y hy
      (hA _ X.x F (fun a ha => hF a (Finset.mem_union_left _ ha))) G H e' hG hH polynomialEval_20 hmem
    obtain ⟨h, hvImpl⟩ := hcen G' H' e' hG' hHImpl hAevalIdentity_188
    have hf : MvPolynomial.aeval X.x G / MvPolynomial.aeval X.x H =
        f (MvPolynomial.aeval (trdegSimple.cardIdentity X).x G' /
          MvPolynomial.aeval (trdegSimple.cardIdentity X).x H') := by
      have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) F,
          f (MvPolynomial.aeval (trdegSimple.cardIdentity X).x P) =
            MvPolynomial.aeval X.x (MvPolynomial.map (algebraMap F L) P) :=
        fun P => trdegSimple.polynomialIdentity_6 (L := L) _ _ P
      rw [map_div₀, hcoe, hcoe, hx]
    refine ⟨hf ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
    rw [key _ h _ hf, hvImpl]
    exact hyv.symm

end Arithmetic.GeneralTypeModels

module

public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement MvPolynomial Module

namespace AbcStatementPairCondition

variable {K : Type} [Field K] [CharZero K]

theorem isAlgebraicIntermediateField {ι : Type} {g : ℕ} {y : ι → K} (hy : AlgebraicIndependent ℚ y) {a : K}
    (ha : AlgOfSize g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hH0, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have hmapImpl : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact hH0 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hmapImpl))

theorem isTranscendenceBasisInProof_2 {g : ℕ} (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (hP : AlgebraicIndependentAlgOfSize g P T) :
    IsTranscendenceBasis ℚ (P.x ∘ T) := by
  obtain ⟨-, hind, halg, -⟩ := hP
  refine hind.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set L := IntermediateField.adjoin ℚ (Set.range (P.x ∘ T))
  set E := IntermediateField.adjoin L (Set.range P.x)
  have hE : Algebra.IsAlgebraic L E := by
    refine (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L P.K).2 ?_
    rintro _ ⟨b, rfl⟩
    exact IntermediateField.isAlgebraic_adjoin_iff.2 (isAlgebraicIntermediateField hind (halg b))
  have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤ E.restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin L _)
  refine ⟨fun z => ?_⟩
  have hz : z ∈ E := (IntermediateField.mem_restrictScalars ℚ).1 (hle (P.hIntermediateFieldEqTop ▸ IntermediateField.mem_top))
  exact (hE.isAlgebraic ⟨z, hz⟩).algHom E.val

theorem sumIdentity_9 {n : ℕ} (c : Fin n → K) (D : Fin n → Derivation ℚ K K) (z : K) :
    (∑ l, c l • D l) z = ∑ l, c l * D l z := by
  simp

theorem derivationEqSum (hD : DualCondition_2) (hE : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {n : ℕ} {t : Fin n → K}
    (ht : IsTranscendenceBasis ℚ t) : ∃ b : Basis (Fin n) K (Derivation ℚ K K),
      (∀ i j, b i (t j) = if i = j then 1 else 0) ∧ ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l := by
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hDt⟩ := hD K ⊥ n t hbot
  have hsum : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • D l := by
    intro d
    refine (sub_eq_zero.1 (hE K ⊥ K (Fin n) t hbot _ (fun z hz => ?_) fun j => ?_))
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hz
      rw [Derivation.sub_apply, sumIdentity_9]
      simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
    · simp [hDt]
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [sumIdentity_9, hDt] using congrArg (fun d : Derivation ℚ K K => d (t i)) hc
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := fun d _ => by
    rw [hsum d]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨Basis.mk hli hspImpl, fun i j => by rw [Basis.mk_apply]; exact hDt i j, fun d => ?_⟩
  simp only [Basis.mk_apply]
  exact hsum d

theorem matrixNeZero_4 {n : ℕ} {t : Fin n → K} (aevalEqPolynomial b : Basis (Fin n) K (Derivation ℚ K K))
    (hbt : ∀ i j, b i (t j) = if i = j then 1 else 0) : (Matrix.of fun l j => aevalEqPolynomial j (t l)).det ≠ 0 := by
  intro h0
  have hmul : (Matrix.of fun l j => aevalEqPolynomial.repr (b l) j) * Matrix.transpose (Matrix.of fun l j => aevalEqPolynomial j (t l)) = 1 := by
    ext l i
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply]
    rw [← hbt l i, ← sumIdentity_9, aevalEqPolynomial.sum_repr]
  have := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

theorem matrixIdentity_259 {n : ℕ} {t : Fin n → K} (aevalEqPolynomial b : Basis (Fin n) K (Derivation ℚ K K))
    (hb : ∀ d : Derivation ℚ K K, d = ∑ l, d (t l) • b l) (u : Fin n → K) :
    (Matrix.of fun i j => aevalEqPolynomial j (u i) / u i).det =
      (Matrix.of fun i j => b j (u i) / u i).det * (Matrix.of fun l j => aevalEqPolynomial j (t l)).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  rw [DFunLike.congr_fun (hb (aevalEqPolynomial j)) (u i), sumIdentity_9, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

end AbcStatementPairCondition

theorem arithmeticEffectiveForm_4 : DualConditionCondition := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := AbcStatementPairCondition.derivationEqSum hD hE (AbcStatementPairCondition.isTranscendenceBasisInProof_2 P T hP)
  have hδ := AbcStatementPairCondition.matrixNeZero_4 P.aevalEqPolynomial b hbt
  set δ := (Matrix.of fun l j => P.aevalEqPolynomial j ((P.x ∘ T) l)).det
  let P' : Pair := { P with aevalEqPolynomial := b }
  have hjacImpl : ∀ u, P.matrixDet u = P'.matrixDet u * δ := fun u => AbcStatementPairCondition.matrixIdentity_259 P.aevalEqPolynomial b hb u
  let 𝒞' : PairForm.UniformlyEncardCondition P' m k fun i => f i / δ ^ m :=
    { measurableSetLeVolume := 𝒞.measurableSetLeVolume, algebraMapIff := 𝒞.algebraMapIff, chartImpl := 𝒞.chartImpl, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [hjacImpl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change PairForm.specIdentity_3 P (𝒞.chartImpl t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chartImpl t) ^ k) = _
        rw [show PairForm.specIdentity_3 P (𝒞.chartImpl t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.chartImpl t) ^ k) =
          PairForm.specIdentity_3 P (𝒞.chartImpl t) (𝒞.s t) * (f i / P.x (𝒞.chartImpl t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end Arithmetic.V.EffectiveForm.HeightBounds

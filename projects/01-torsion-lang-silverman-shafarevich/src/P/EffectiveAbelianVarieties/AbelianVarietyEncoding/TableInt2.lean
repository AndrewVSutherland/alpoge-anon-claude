import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AddSubgroup
import P.EffectiveAbelianVarieties.BoxEnumeration.ExistsOutIsAdmissible
import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.PrimcodableAlgebraicNumbersCondition

namespace ExplicitAbelianVarieties.AbelianVarietyEnumeration

open GaloisIsCommMonObjOfIsProperOfTheory ThetaCharacteristics.K NumberField Module Finset GetDMulHeightTheory AckCondition AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

variable {n : ℕ} {K : snocLast} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (ExplicitConstantsFormImpl n)}

omit [NumberField K] in
theorem normEqLog (int : IsIntegral ℤ (encodableEncode β δ)) : ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem iffEncodableEncode_2 (int : IsIntegral ℤ (encodableEncode β δ)) {g m : ℕ} {c : SpacePtsConditionCondition g k m} (v : c.IsAdmissibleImpl K ν) (nine : 9 ∣ k)
    {A : OverSpecGrpGaloisData K} (d : c.DenMinpolyCondition A) : c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) ∧ c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) ↔
      ∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), ‖E.e (encodableEncode β δ)‖ = 1 → MvPolynomialSubtypeCondition A w := by
  obtain ⟨x, hx⟩ := normEqLog int
  rw [encodableEncode, ← hx]
  exact (and_congr (v.abelianVarietyIff d x) (v.iffCoverInfinitePlace nine (fun B _ _ => goodCovers B) d x)).trans (iffAsIdealMulMemLeft x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem discrLeFinrank : (discr K).natAbs ≤ factorialNatAbs T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, isIntegralInProof_69 table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) := Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a) (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ => (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (normLeM_4 table hM σ i) (normLeM_4 table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card, finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem notGeLeOfDvdMem : ∀ z ∈ K, PrimeAlgebraicNumbersCondition_2 (factorialNatAbs T δ b) z :=
  (numberFieldDiscrDivisibility K _).2 fun _ _ lt q => lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (discrLeFinrank table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encodableEncode β δ))
include δ₀ int

theorem encodableEncodeIdentity (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (hp : factorialNatAbs T δ b < p) :
    ‖ι (encodableEncode β δ)‖ = 1 ∧ ‖ι (2 * encodableEncode β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := normEqLog int
  have x₀ : x ≠ 0 := fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [factorialNatAbs, leftMulMatrixIdentity_4 table, ← Algebra.norm_eq_matrix_det, ← hx, ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (padicAlgClIff.1 o)).not_gt lt
  have one : ‖ι (encodableEncode β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K AlgebraicNumbers) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [encodableEncode, ← hx]
    exact le_antisymm (natAbsIsNonarchimedean (ι.comp (algebraMap K AlgebraicNumbers)) x) (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (natAbsIsNonarchimedean _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by omega))⟩

omit table δ₀ in
theorem outEncodableEncode (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : SpacePtsConditionCondition g k m, c.IsAdmissibleImpl K ν ∧
    c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) ∧ c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) ∧
      ∀ A : OverSpecGrpGaloisData K, c.DenMinpolyCondition A → XIdentityGetCondition (x.subInProof_8 β) A) :
    ∀ x ∈ out, ∃ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ XIdentityGetCondition (x.subInProof_8 β) A := fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, coneInProof_13⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.existsDim
  ⟨A, ⟨dim.trans_le hg, (iffEncodableEncode_2 int valid nine d).1 ⟨two, three⟩⟩, coneInProof_13 A d⟩

theorem existsOut {S : ℕ} (bound : BoundedDegreeImpl (b + n) (factorialNatAbs T δ b) S)
    (hk : (factorialInProof_12 (b + n) S).factorial = k)
    (hH : factorialInProof_22 (b + n) (factorialNatAbs T δ b) S + 2 * denseInProof_2 b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : SpacePtsConditionCondition g k m), c.IsAdmissibleImpl K (factorialNatAbs T δ b) → c.AlgebraicNumbersFixedClassesPadic K (2 * encodableEncode β δ) →
      c.AlgebraicNumbersDistIdentityTable K (3 * encodableEncode β δ) → c.MatrixDerivationCondition H → 2 * denseInProof_2 g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : OverSpecGrpGaloisData K, c.DenMinpolyCondition A → XIdentityGetCondition (x.subInProof_8 β) A)
    (A : OverSpecGrpGaloisData K) (good : AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A) : ∃ x ∈ out, XIdentityGetCondition (x.subInProof_8 β) A := by
  have := bound.classesTable K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, factorialNatAbs]
    omega) (discrLeFinrank table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (encodableEncodeIdentity table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (iffEncodableEncode_2 int valid (hk ▸ factorialDivisibility_3 _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le, q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (mulLeMulPowLePowLeftLe (mul_ne_zero (by decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

theorem existsOutEncodableEncode (E b : ℕ) : ∃ out ∈ partExplicitConstantsForm_2 T E δ b,
    (∀ x ∈ out, ∃ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A ∧ XIdentityGetCondition (x.subInProof_8 β) A) ∧
      (BoundedDegreeImpl (b + n) (factorialNatAbs T δ b) (towerConstFactorial (b + n) (factorialNatAbs T δ b) E) →
        ∀ A : OverSpecGrpGaloisData K, AlgebraicNumbersFixedClassesPadic b (encodableEncode β δ) A → ∃ x ∈ out, XIdentityGetCondition (x.subInProof_8 β) A) := by
  unfold partExplicitConstantsForm_2
  generalize towerConstFactorial (b + n) (factorialNatAbs T δ b) E = S
  exact (existsOutIsAdmissible table δ₀ int (Nat.factorial_ne_zero _) (factorialDivisibility_3 _ S)
    (notGeLeOfDvdMem table) (fun p _ ι l => (encodableEncodeIdentity table δ₀ int p ι l).2) b _).imp fun _ q =>
      ⟨q.1, outEncodableEncode int (factorialDivisibility_3 _ S) q.2.1,
        fun bound => existsOut table δ₀ int bound rfl rfl q.2.2⟩

omit table δ₀ int in
theorem tableInt_4 : NumberFieldBasisCondition_14 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (existsOutEncodableEncode table δ₀ int _ b).imp fun _ q => ⟨q.1, q.2.1, q.2.2 (addSubgroupInProof_18 e C h _ _ _ le_rfl)⟩

end ExplicitAbelianVarieties.AbelianVarietyEnumeration

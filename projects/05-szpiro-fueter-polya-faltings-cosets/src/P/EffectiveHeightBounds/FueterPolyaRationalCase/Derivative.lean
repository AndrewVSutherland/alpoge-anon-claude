module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

namespace PlaceConditionCondition_2

section Gauss

variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) {a b : M}

theorem algebraMapMembership_2 (hb : LeadInlCarrier O b) (q : ℚ) : (q : M) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hb (C q) (by simpa using hq)
    rw [aeval_C, eq_ratCast] at h
    exact (O.valuation_le_one_iff _).1 h.le

theorem bMemO_3 (hb : LeadInlCarrier O b) : b ∈ O :=
  (O.valuation_le_one_iff _).1 (by simpa using (hb X X_ne_zero).le)

omit [CharZero M] in
theorem wMembership_20 {u : M} (hu : O.valuation u = 1) : u⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])

omit [CharZero M] in
variable {O} in
theorem valuationLtOne_26 {x y : M} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hx

def subalgebraInProof_204 (hb : LeadInlCarrier O b) (D : Derivation ℚ M M) : Subalgebra ℚ M where
  carrier := {r | r ∈ O ∧ D r ∈ O}
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  algebraMap_mem' q := by
    refine ⟨?_, ?_⟩
    · simpa using algebraMapMembership_2 O hb q
    · rw [Derivation.map_algebraMap]
      exact zero_mem O

theorem aevalAevalMemSubalgebra (T : Subalgebra ℚ M) (ha : a ∈ T) (hb : b ∈ T) (P : ℚ[X][X]) :
    aevalAeval b a P ∈ T := by
  have h : (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M) = T.val.comp (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩) := by
    apply (aevalAevalEquiv ℚ M).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  rw [h]
  exact (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩ P).2

variable {O}

theorem isSchemeTheoreticallyDominantSpec (ha : O.valuation a < 1) (hb : LeadInlCarrier O b) (D : Derivation ℚ M M) (hDa : D a ∈ O)
    (hDb : D b ∈ O) (P : ℚ[X][X]) : aevalAeval b a P = 0 ∨ ∃ (t : ℕ) (u : M),
      O.valuation u = 1 ∧ D u ∈ O ∧ aevalAeval b a P = a ^ t * u := by
  have haO : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hT : ∀ Q : ℚ[X][X], aevalAeval b a Q ∈ subalgebraInProof_204 O hb D :=
    aevalAevalMemSubalgebra _ (show a ∈ subalgebraInProof_204 O hb D from ⟨haO, hDa⟩)
      (show b ∈ subalgebraInProof_204 O hb D from ⟨bMemO_3 O hb, hDb⟩)
  induction P using Polynomial.recOnHorner with
  | M0 => exact Or.inl (map_zero _)
  | MC p c hp0 hc _ =>
    refine Or.inr ⟨0, _, ?_, (hT _).2, by rw [pow_zero, one_mul]⟩
    have hX : p = X * divX p := by simpa [hp0] using (X_mul_divX_add p).symm
    have hlt : O.valuation (aevalAeval b a p) < 1 := by
      rw [hX, map_mul]
      simpa using valuationLtOne_26 ha (hT (divX p)).1
    rw [map_add, aevalAeval_C, Valuation.map_add_eq_of_lt_right]
    · exact hb c hc
    · rwa [hb c hc]
  | MX p _ ih =>
    rcases ih with h | ⟨t, u, hu, hValuationEqOne, h⟩
    · exact Or.inl (by rw [map_mul, h, zero_mul])
    · exact Or.inr ⟨t + 1, u, hu, hValuationEqOne, by rw [map_mul, h]; simp; ring⟩

theorem powEqAdd_25 (D : Derivation ℚ M M) (ha0 : a ≠ 0) (t : ℕ) {u : M} (hu : u ≠ 0) :
    D (a ^ t * u) / (a ^ t * u) = t * (D a / a) + D u / u := by
  have hpowImpl : ∀ n : ℕ, D (a ^ n) = n * a ^ n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
  rw [Derivation.leibniz, hpowImpl, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem arithmeticMem_2 (ha : O.valuation a < 1) (ha0 : a ≠ 0) (hb : LeadInlCarrier O b) (D : Derivation ℚ M M)
    (hDa : D a / a ∈ O) (hDb : D b ∈ O) : ∀ g ∈ ℚ⟮a, b⟯, D g / g ∈ O := by
  have haO : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hMulMemIdentity_4 : D a ∈ O := by simpa [ha0] using mul_mem hDa haO
  have aevalEqEvalEval : ∀ r ∈ Algebra.adjoin ℚ {a, b}, r = 0 ∨ D r / r ∈ O := by
    intro r hr
    obtain ⟨P, rfl⟩ : ∃ P : ℚ[X][X], aevalAeval b a P = r := by
      have hle : Algebra.adjoin ℚ {a, b} ≤ (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M).range := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        exacts [⟨X, by simp⟩, ⟨C X, by simp⟩]
      exact hle hr
    rcases isSchemeTheoreticallyDominantSpec ha hb D hMulMemIdentity_4 hDb P with h | ⟨t, u, hu, hValuationEqOne, h⟩
    · exact Or.inl h
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [h, powEqAdd_25 D ha0 t hu0, div_eq_mul_inv (D u)]
      exact add_mem (mul_mem (natCast_mem O t) hDa) (mul_mem hValuationEqOne (wMembership_20 O hu))
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  rcases eq_or_ne s 0 with hs0 | hs0
  · simp [hs0]
  have h1 := (aevalEqEvalEval r hr).resolve_left hr0
  have h2 := (aevalEqEvalEval s hs).resolve_left hs0
  have hq : D (r / s) / (r / s) = D r / r - D s / s := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hq]
  exact sub_mem h1 h2

end Gauss

section Jacobian

variable {M : Type} [Field M] [CharZero M] {a b : M}

theorem valueEqZero_851 (D : Derivation ℚ M M) (hDa : D a = 0) (hDb : D b = 0) :
    ∀ g ∈ ℚ⟮a, b⟯, D g = 0 := by
  have aevalEqEvalEval : ∀ r ∈ Algebra.adjoin ℚ {a, b}, D r = 0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [hDa, hDb]
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rw [Derivation.leibniz_div, aevalEqEvalEval r hr, aevalEqEvalEval s hs]
  simp

theorem dEqZero (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) (D : Derivation ℚ M M)
    (hDa : D a = 0) (hDb : D b = 0) (w : M) : D w = 0 := by
  have hint := (halg w).isIntegral
  have hsep : (minpoly ℚ⟮a, b⟯ w).Separable := (minpoly.irreducible hint).separable
  have h0 : (D.compAlgebraMap ℚ⟮a, b⟯).mapCoeffs (minpoly ℚ⟮a, b⟯ w) = 0 := by
    ext i
    simp [valueEqZero_851 D hDa hDb _ (coeff (minpoly ℚ⟮a, b⟯ w) i).2]
  have h := D.apply_aeval_eq w (minpoly ℚ⟮a, b⟯ w)
  rw [minpoly.aeval, map_zero, h0] at h
  simp only [map_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval _ w))

theorem valueNeZero_18 (P : ComputableIrreducibleCondition M) (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) : P.arithmeticEqMvPolynomial a b ≠ 0 := by
  intro hJImpl
  unfold ComputableIrreducibleCondition.arithmeticEqMvPolynomial at hJImpl
  obtain ⟨h1x, submoduleSubfield_55, hMulMemLattice, isUnitInProof_124⟩ := P.dual
  have hE := dEqZero halg (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; linear_combination hJImpl)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
  have hb1 : P.D₁ b = 0 := by simpa [submoduleSubfield_55, isUnitInProof_124] using hE P.y
  have hb2 : P.D₂ b = 0 := by simpa [h1x, hMulMemLattice] using hE P.x
  have hF := dEqZero halg (P.D₂ a • P.D₁ - P.D₁ a • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
    (by simp [hb1, hb2])
  have ha1Impl : P.D₁ a = 0 := by simpa [submoduleSubfield_55, isUnitInProof_124] using hF P.y
  have h := dEqZero halg P.D₁ ha1Impl hb1 P.x
  rw [h1x] at h
  exact one_ne_zero h

def derivationInProof_72 (P : ComputableIrreducibleCondition M) (a b : M) : Derivation ℚ M M :=
  (a / P.arithmeticEqMvPolynomial a b) • (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)

def derivativeInProof_16 (P : ComputableIrreducibleCondition M) (a b : M) : Derivation ℚ M M :=
  (P.arithmeticEqMvPolynomial a b)⁻¹ • (P.D₁ a • P.D₂ - P.D₂ a • P.D₁)

theorem derivationEqMul_2 (P : ComputableIrreducibleCondition M) (w : M) :
    derivationInProof_72 P a b w = a / P.arithmeticEqMvPolynomial a b * (P.D₂ b * P.D₁ w - P.D₁ b * P.D₂ w) := by
  simp [derivationInProof_72]

theorem derivativeEqMul_3 (P : ComputableIrreducibleCondition M) (w : M) :
    derivativeInProof_16 P a b w = (P.arithmeticEqMvPolynomial a b)⁻¹ * (P.D₁ a * P.D₂ w - P.D₂ a * P.D₁ w) := by
  simp [derivativeInProof_16]

theorem mulEqDerivation (P : ComputableIrreducibleCondition M) (ha : a ≠ 0) (hJImpl : P.arithmeticEqMvPolynomial a b ≠ 0) (s t : M) :
    P.arithmeticEqMvPolynomial s t / (s * t) = P.arithmeticEqMvPolynomial a b / a * (derivationInProof_72 P a b s / s * (derivativeInProof_16 P a b t / t) -
      derivativeInProof_16 P a b s / s * (derivationInProof_72 P a b t / t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [derivationEqMul_2, derivationEqMul_2, derivativeEqMul_3, derivativeEqMul_3]
  unfold ComputableIrreducibleCondition.arithmeticEqMvPolynomial at hJImpl ⊢
  field_simp
  ring

end Jacobian

theorem isAlgebraicAlgebraMap_6 {K : Type} [Field K] [CharZero K] {π z : K}
    (h : ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w) (w : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ w := by
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ K := ⟨h⟩
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ (AlgebraicClosure K) := .trans ℚ⟮π, z⟯ K _
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have hmapImpl : ℚ⟮π, z⟯.map φ =
      ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ := by
    rw [adjoin_map, Set.image_pair]
    rfl
  rw [← hmapImpl]
  obtain ⟨p, hp0, hAevalEqPow⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮π, z⟯) w
  let e := equivMap ℚ⟮π, z⟯ φ
  refine ⟨p.map (e : ℚ⟮π, z⟯ →+* ℚ⟮π, z⟯.map φ), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at hAevalEqPow
  convert hAevalEqPow using 2
  ext c
  simp [e, φ, IsScalarTower.algebraMap_apply ℚ⟮π, z⟯ K (AlgebraicClosure K)]

end PlaceConditionCondition_2

open PlaceConditionCondition_2 in
theorem frameInProof_18 : PlaceConditionCondition_2 := by
  intro hLog liftInProof_39 eReal_12 K _ _ P O hfin hdivImpl
  obtain ⟨hO, z, hz⟩ := hdivImpl
  obtain ⟨π, hValueNeZero, primrecSuccPolynomial, hOMembership_9, halg⟩ := eReal_12 K P O z hfin hO hz
  obtain ⟨P', O', hx, hy, hcomap, hD⟩ := liftInProof_39 K P O
  have hle : ∀ w, O'.valuation (algebraMap K _ w) ≤ 1 ↔ O.valuation w ≤ 1 := by
    intro w
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hcomap]
    rfl
  have hequiv : (O'.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {w} => hle w
  have hlt : ∀ w, O'.valuation (algebraMap K _ w) < 1 ↔ O.valuation w < 1 := fun w =>
    Valuation.isEquiv_iff_val_lt_one.1 hequiv
  have heq : ∀ w, O'.valuation (algebraMap K _ w) = 1 ↔ O.valuation w = 1 := fun w =>
    Valuation.isEquiv_iff_val_eq_one.1 hequiv
  have transcendentalAlgebraMap_9 : LeadInlCarrier O' (algebraMap K (AlgebraicClosure K) z) := fun p hp => by
    rw [aeval_algebraMap_apply, heq]
    exact hz p hp
  have hValuationIdentity_73 : O'.valuation (algebraMap K (AlgebraicClosure K) π) < 1 := (hlt π).2 primrecSuccPolynomial
  have hAlgebraMapNeRoot_4 : algebraMap K (AlgebraicClosure K) π ≠ 0 := (_root_.map_ne_zero _).2 hValueNeZero
  have algebraMapSubscheme := isAlgebraicAlgebraMap_6 halg
  have hjacImpl : ∀ u v, P'.arithmeticEqMvPolynomial (algebraMap K _ u) (algebraMap K _ v) = algebraMap K _ (P.arithmeticEqMvPolynomial u v) := by
    intro u v
    simp only [ComputableIrreducibleCondition.arithmeticEqMvPolynomial, (hD _).1, (hD _).2, map_sub, map_mul]
  have hJ' := valueNeZero_18 P' algebraMapSubscheme
  have hJImpl : P.arithmeticEqMvPolynomial π z ≠ 0 := fun h => hJ' (by rw [hjacImpl, h, map_zero])
  refine ⟨π, (O.valuation_le_one_iff _).1 primrecSuccPolynomial.le, z, bMemO_3 O hz, P', O', hx, hy, hcomap, ?_⟩
  rintro φ ⟨n, c, u, v, hc, hφ⟩
  set a := algebraMap K (AlgebraicClosure K) π with ha
  set b := algebraMap K (AlgebraicClosure K) z with hb
  have hA : ∀ g ∈ ℚ⟮a, b⟯, derivationInProof_72 P' a b g / g ∈ O' := by
    refine arithmeticMem_2 hValuationIdentity_73 hAlgebraMapNeRoot_4 transcendentalAlgebraMap_9 _ ?_ ?_
    · rw [derivationEqMul_2, show P'.D₂ b * P'.D₁ a - P'.D₁ b * P'.D₂ a = P'.arithmeticEqMvPolynomial a b by
        unfold ComputableIrreducibleCondition.arithmeticEqMvPolynomial; ring, div_mul_cancel₀ _ hJ', div_self hAlgebraMapNeRoot_4]
      exact one_mem O'
    · rw [derivationEqMul_2, show P'.D₂ b * P'.D₁ b - P'.D₁ b * P'.D₂ b = 0 by ring, mul_zero]
      exact zero_mem O'
  have hB : ∀ g ∈ ℚ⟮a, b⟯, derivativeInProof_16 P' a b g / g ∈ O' := by
    refine arithmeticMem_2 hValuationIdentity_73 hAlgebraMapNeRoot_4 transcendentalAlgebraMap_9 _ ?_ ?_
    · rw [derivativeEqMul_3, show P'.D₁ a * P'.D₂ a - P'.D₂ a * P'.D₁ a = 0 by ring, mul_zero,
        zero_div]
      exact zero_mem O'
    · rw [derivativeEqMul_3, show P'.D₁ a * P'.D₂ b - P'.D₂ a * P'.D₁ b = P'.arithmeticEqMvPolynomial a b by rfl,
        inv_mul_cancel₀ hJ']
      exact one_mem O'
  have h1 : ∀ s, derivationInProof_72 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (algebraMapMembership_2 O' transcendentalAlgebraMap_9) hA s (algebraMapSubscheme s)
  have h2 : ∀ s, derivativeInProof_16 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (algebraMapMembership_2 O' transcendentalAlgebraMap_9) hB s (algebraMapSubscheme s)
  set m := ∑ i, c i * (derivationInProof_72 P' a b (u i) / u i * (derivativeInProof_16 P' a b (v i) / v i) -
    derivativeInProof_16 P' a b (u i) / u i * (derivationInProof_72 P' a b (v i) / v i)) with hm
  have measurableInProof_43 : algebraMap K _ φ = P'.arithmeticEqMvPolynomial a b / a * m := by
    rw [hφ, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulEqDerivation P' hAlgebraMapNeRoot_4 hJ']
    ring
  have algebraMapInProof_147 : O'.valuation m < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ =>
    valuationLtOne_26 (hc i) (sub_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h2 _) (h1 _)))
  have hm' : algebraMap K _ (φ * π / P.arithmeticEqMvPolynomial π z) = m := by
    rw [map_div₀, map_mul, ← hjacImpl, ← ha, ← hb, measurableInProof_43]
    field_simp
  have finsuppSingle_53 : O.valuation (φ * π / P.arithmeticEqMvPolynomial π z) < 1 := (hlt _).1 (hm' ▸ algebraMapInProof_147)
  have hc' := hOMembership_9 _ finsuppSingle_53
  refine ⟨φ / P.arithmeticEqMvPolynomial π z, ?_, (div_mul_cancel₀ φ hJImpl).symm⟩
  rwa [show φ * π / P.arithmeticEqMvPolynomial π z / π = φ / P.arithmeticEqMvPolynomial π z by field_simp] at hc'

end Arithmetic.Deduction.RationalValues

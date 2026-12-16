module
public import P.AbcRelativeForms.MinimalPolynomialModels.MonotoneConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open MvPolynomial IntermediateField
namespace MinpolyDivEqOfIsIntegrallyClosedTheory

variable {s : ℕ}

theorem numberFieldEqZero_2 (X b : ℕ) : DerivationMvPolynomialCondition X b (0 : integralClosureIntermediateField s) := by
  intro χ r hr _
  simp only [map_zero, norm_zero]
  exact pow_nonneg (mul_nonneg (Nat.cast_nonneg X) (by linarith)) b

theorem numberFieldEqOne_2 {X : ℕ} (hX : 1 ≤ X) (b : ℕ) : DerivationMvPolynomialCondition X b (1 : integralClosureIntermediateField s) := by
  intro χ r hr _
  simp only [map_one, norm_one]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  exact one_le_pow₀ (by nlinarith)

theorem sumMemRange_5 (hH : MaxDerivationCondition) {X h : ℕ} (hX : 2 ≤ X) (n : ℕ) (f : ℕ → integralClosureIntermediateField s)
    (hf : ∀ i < n, DerivationMvPolynomialCondition X h (f i)) : DerivationMvPolynomialCondition X (h + n) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simpa using numberFieldEqZero_2 X h
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf n (by omega)
    exact (hH s X _ _ _ 0 hX).1 ((hH s X (h + n) h _ _ hX).2.2.1 h1 h2) (by omega)

theorem powSuccSuccMul (hH : MaxDerivationCondition) {X b : ℕ} (hX : 2 ≤ X) {y : integralClosureIntermediateField s} (hy : DerivationMvPolynomialCondition X b y) (k : ℕ) :
    DerivationMvPolynomialCondition X (k * b) (y ^ k) := by
  induction k with
  | zero => simpa using numberFieldEqOne_2 (s := s) (by omega) 0
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact (hH s X (k * b) b _ _ hX).2.2.2.1 ih hy

theorem minpolyNatDegree_2 (hH : MaxDerivationCondition) {X a b : ℕ} (hX : 2 ≤ X) {Θ : integralClosureIntermediateField s}
    (hΘ : DerivationMvPolynomialCondition X b Θ) (hw : ∀ k, MatrixDerivationCondition X a ((minpoly (mvPolynomialFractionRing_2 s) Θ).coeff k)) (i : ℕ) :
    DerivationMvPolynomialCondition X ((minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree * (a + b + 1)) ((minpolyDiv (mvPolynomialFractionRing_2 s) Θ).coeff i) := by
  have hint : IsIntegral (mvPolynomialFractionRing_2 s) Θ := integralClosure.isIntegral Θ
  have key : ∀ k i, (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree ≤ i + k →
      DerivationMvPolynomialCondition X (k * (a + b + 1)) ((minpolyDiv (mvPolynomialFractionRing_2 s) Θ).coeff i) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (natDegree_minpolyDiv_lt hint) (by omega))]
      exact numberFieldEqZero_2 X _
    | succ k ih =>
      intro i hi
      rw [coeff_minpolyDiv]
      have h1 := (hH s X a a 0 0 hX).2.2.2.2.1 _ (hw (i + 1))
      have h2 := (hH s X (k * (a + b + 1)) b _ _ hX).2.2.2.1 (ih (i + 1) (by omega)) hΘ
      have h3 := (hH s X a (k * (a + b + 1) + b) _ _ hX).2.2.1 h1 h2
      refine (hH s X _ _ _ 0 hX).1 h3 ?_
      rw [add_mul, one_mul]
      generalize k * (a + b + 1) = m
      omega
  exact key _ i (by omega)

theorem minpolyDivIdentity {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (hf : Function.Injective f) (x : S) :
    (minpolyDiv R x).map (f : S →+* T) = minpolyDiv R (f x) := by
  unfold minpolyDiv
  rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_sub_C x), Polynomial.map_map, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, f.comp_algebraMap, minpoly.algHom_eq f hf]
  rfl

theorem xEqDim {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x : L) :
    x = ∑ i : Fin pb.dim, Algebra.trace F L (x * ((minpolyDiv F pb.gen).coeff i /
      Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)))) • pb.gen ^ (i : ℕ) := by
  conv_lhs => rw [← pb.basis.sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerBasis.coe_basis, ← Module.Basis.traceDual_powerBasis_eq, ← Algebra.traceForm_apply]
  congr 1
  conv_lhs => rw [← pb.basis.traceDual_traceDual]
  rw [Module.Basis.traceDual_repr_apply]

abbrev aevalIdentity_4 (Θ : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s := (Θ : algebraicClosureIntegralClosure s)

theorem minpolyDivIdentity_2 (Θ : integralClosureIntermediateField s) (i : ℕ) :
    (((minpolyDiv (mvPolynomialFractionRing_2 s) Θ).coeff i : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      (((minpolyDiv (fractionRingAlgebraicClosure s) (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ))).coeff i : (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯) :
        algebraicClosureIntegralClosure s) := by
  have h1 := congrArg (fun p => Polynomial.coeff p i) (minpolyDivIdentity (integralClosureIntermediateField s).val Subtype.val_injective Θ)
  have h3 := congrArg (fun p => Polynomial.coeff p i)
    (minpolyDivIdentity ((fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯).val Subtype.val_injective (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ)))
  simp only [Polynomial.coeff_map] at h1 h3
  have h2 : minpolyDiv (mvPolynomialFractionRing_2 s) (aevalIdentity_4 Θ) = minpolyDiv (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ) :=
    minpolyDiv_eq_of_isIntegrallyClosed (K := fractionRingAlgebraicClosure s) Θ.2
  exact h1.trans ((congrArg (fun p => Polynomial.coeff p i) h2).trans h3.symm)

theorem polynomialIdentity_131 (Θ : integralClosureIntermediateField s) :
    ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvPolynomialFractionRing_2 s) Θ)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) =
      ((Polynomial.aeval (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ))
        (Polynomial.derivative (minpoly (fractionRingAlgebraicClosure s) (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ)))) :
          (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯) : algebraicClosureIntegralClosure s) := by
  have e1 := Polynomial.aeval_algHom_apply (integralClosureIntermediateField s).val Θ (Polynomial.derivative (minpoly (mvPolynomialFractionRing_2 s) Θ))
  have e2 := Polynomial.aeval_algHom_apply ((fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯).val (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ))
    (Polynomial.derivative (minpoly (fractionRingAlgebraicClosure s) (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ))))
  simp only [Subalgebra.coe_val, IntermediateField.coe_val] at e1 e2
  have m1 : minpoly (mvPolynomialFractionRing_2 s) Θ = minpoly (mvPolynomialFractionRing_2 s) (aevalIdentity_4 Θ) :=
    (minpoly.algHom_eq (integralClosureIntermediateField s).val Subtype.val_injective Θ).symm
  have prodEqMul : minpoly (fractionRingAlgebraicClosure s) (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ)) = minpoly (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ) :=
    (minpoly.algHom_eq ((fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯).val Subtype.val_injective _).symm
  rw [← e1, ← e2, m1, prodEqMul, minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingAlgebraicClosure s) Θ.2,
    Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  rfl

theorem polynomialEqRange_4 {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Algebra.IsSeparable F L] (pb : PowerBasis F L) (x y : L) :
    Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) * y * x = ∑ i ∈ Finset.range pb.dim,
      algebraMap F L (Algebra.trace F L (x * (minpolyDiv F pb.gen).coeff i * y)) * pb.gen ^ i := by
  have h0 : Polynomial.aeval pb.gen (Polynomial.derivative (minpoly F pb.gen)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F pb.gen).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have e : ∀ w c : L, w ≠ 0 → w * y * x * (c / w) = x * c * y := fun w c hw => by
    rw [mul_div_assoc', div_eq_iff hw]
    ring
  refine (xEqDim pb _).trans ?_
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [e _ _ h0, Algebra.smul_def]

theorem isIntegralAevalIdentity (Θ : integralClosureIntermediateField s) : IsIntegral (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ) :=
  (Θ.2 : IsIntegral (mvPolynomialFractionRing_2 s) (aevalIdentity_4 Θ)).tower_top

theorem minpolyIdentity_14 (Θ : integralClosureIntermediateField s) :
    (minpoly (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ)).natDegree = (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree := by
  have int : IsIntegral (mvPolynomialFractionRing_2 s) (aevalIdentity_4 Θ) := Θ.2
  have m : minpoly (mvPolynomialFractionRing_2 s) Θ = minpoly (mvPolynomialFractionRing_2 s) (aevalIdentity_4 Θ) :=
    (minpoly.algHom_eq (integralClosureIntermediateField s).val Subtype.val_injective Θ).symm
  rw [m, minpoly.isIntegrallyClosed_eq_field_fractions' (fractionRingAlgebraicClosure s) int, (minpoly.monic int).natDegree_map]

theorem coeffMemDep_5 {Θ x y : integralClosureIntermediateField s} (hx : (x : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯)
    (hy : (y : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯) (i : ℕ) :
    ((x * (minpolyDiv (mvPolynomialFractionRing_2 s) Θ).coeff i * y : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ := by
  have hb : (((minpolyDiv (mvPolynomialFractionRing_2 s) Θ).coeff i : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ := by
    rw [minpolyDivIdentity_2]
    exact Subtype.mem _
  exact mul_mem (mul_mem hx hb) hy

theorem polynomialEqRange_5 {Θ x y : integralClosureIntermediateField s} (hx : (x : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯)
    (hy : (y : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯) {P : ℕ → mvPolynomialFractionRing_2 s}
    (hP : ∀ i, algebraMap (mvPolynomialFractionRing_2 s) (fractionRingAlgebraicClosure s) (P i) =
      Algebra.trace (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ ⟨_, coeffMemDep_5 hx hy i⟩) :
    Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvPolynomialFractionRing_2 s) Θ)) * y * x =
      ∑ i ∈ Finset.range (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree, derivationInProof_4 (P i) * Θ ^ i := by
  haveI : FiniteDimensional (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ := adjoin.finiteDimensional (isIntegralAevalIdentity Θ)
  have h := polynomialEqRange_4 (adjoin.powerBasis (isIntegralAevalIdentity Θ)) ⟨x, hx⟩ ⟨y, hy⟩
  have e : ∀ i, (⟨x, hx⟩ * (minpolyDiv (fractionRingAlgebraicClosure s) (adjoin.powerBasis (isIntegralAevalIdentity Θ)).gen).coeff i * ⟨y, hy⟩ :
      (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯) = ⟨_, coeffMemDep_5 hx hy i⟩ := fun i =>
    Subtype.ext (congrArg (fun t : algebraicClosureIntegralClosure s => (x : algebraicClosureIntegralClosure s) * t * y) (minpolyDivIdentity_2 Θ i).symm)
  have dim : (adjoin.powerBasis (isIntegralAevalIdentity Θ)).dim = (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree :=
    minpolyIdentity_14 Θ
  rw [Finset.sum_congr rfl fun i _ => by rw [e i, ← hP i], dim] at h
  have h' := congrArg ((fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯).val h
  rw [map_sum] at h'
  refine Subtype.ext ((congrArg (fun t : algebraicClosureIntegralClosure s => t * y * x) (polynomialIdentity_131 Θ)).trans
    (h'.trans (Eq.trans ?_ (map_sum (integralClosureIntermediateField s).val _ _).symm)))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow]
  rfl

theorem aLePow_2 {σ : Type} {X a b : ℕ} {P : MvPolynomial σ ℤ} (hX : 2 ≤ X) (h : MatrixDerivationCondition X a P) (hab : a ≤ b) :
    MatrixDerivationCondition X b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by omega) hab)⟩

def minpolyDivInProof_2 (b : ℕ) : ℕ := b * ((b + 1) * (b * b + b) + b + 1)

def minpolyDivInProof (b : ℕ) : ℕ := 2 * (b * (minpolyDivInProof_2 b + b * b + b) + b)

def factorialInProof_10 (b : ℕ) : ℕ := (b + 1) * (b + minpolyDivInProof_2 b + minpolyDivInProof b + b)

theorem haveIFiniteDimensional_3 (hH : MaxDerivationCondition) (hC : DerivationTotalDegreeCondition) (hM : IntermediateFieldFiniteDimensional_5) {G : ℕ → ℕ}
    (hG : ∀ b, factorialInProof_10 b ≤ G b) : MinpolyNatDegreeCondition_3 G := by
  intro X b s Θ hX hs hΘ hn
  haveI : FiniteDimensional (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ := adjoin.finiteDimensional (isIntegralAevalIdentity Θ)
  have rank : Module.finrank (fractionRingAlgebraicClosure s) (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ ≤ b := by
    rw [adjoin.finrank (isIntegralAevalIdentity Θ), minpolyIdentity_14]
    exact hn
  have mono : ∀ {a c : ℕ} {y : integralClosureIntermediateField s}, DerivationMvPolynomialCondition X a y → a ≤ c → DerivationMvPolynomialCondition X c y := fun h hac => (hH s X _ _ _ 0 hX).1 h hac
  have mul : ∀ {a c : ℕ} {y y' : integralClosureIntermediateField s}, DerivationMvPolynomialCondition X a y → DerivationMvPolynomialCondition X c y' → DerivationMvPolynomialCondition X (a + c) (y * y') :=
    fun h h' => (hH s X _ _ _ _ hX).2.2.2.1 h h'
  have quot : ∀ i, DerivationMvPolynomialCondition X (minpolyDivInProof_2 b) ((minpolyDiv (mvPolynomialFractionRing_2 s) Θ).coeff i) := fun i => by
    refine mono (minpolyNatDegree_2 hH hX hΘ
      (hM X b b s _ Θ (mem_adjoin_simple_self (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ)) hX rank hΘ).1.2 i) ?_
    rw [minpolyDivInProof_2]
    gcongr
  have deriv : DerivationMvPolynomialCondition X (minpolyDivInProof_2 b + b * b + b)
      (Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvPolynomialFractionRing_2 s) Θ))) := by
    rw [← eval_minpolyDiv_self, Polynomial.eval_eq_sum_range'
      ((natDegree_minpolyDiv_lt (integralClosure.isIntegral Θ)).trans_le hn)]
    exact sumMemRange_5 hH hX b _ fun i hi =>
      mul (quot i) (mono (powSuccSuccMul hH hX hΘ i) (Nat.mul_le_mul_right b hi.le))
  have mem : ((Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvPolynomialFractionRing_2 s) Θ)) : integralClosureIntermediateField s) : algebraicClosureIntegralClosure s) ∈
      (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ := by
    rw [polynomialIdentity_131]
    exact Subtype.mem _
  have ne : Polynomial.aeval Θ (Polynomial.derivative (minpoly (mvPolynomialFractionRing_2 s) Θ)) ≠ 0 := fun h0 => by
    have h := polynomialIdentity_131 Θ
    rw [h0] at h
    exact (Algebra.IsSeparable.isSeparable (fractionRingAlgebraicClosure s) (AdjoinSimple.gen (fractionRingAlgebraicClosure s) (aevalIdentity_4 Θ))).aeval_derivative_ne_zero
      (minpoly.aeval _ _) (Subtype.ext h.symm)
  obtain ⟨ν, y', hy', hν, realInProof_32, derivationInProof_137, isSymmInProof_35⟩ := (hM X _ b s _ _ mem hX rank deriv).2.2.2
  have expand : ∀ (x : integralClosureIntermediateField s) (h : ℕ), (x : algebraicClosureIntegralClosure s) ∈ (fractionRingAlgebraicClosure s)⟮aevalIdentity_4 Θ⟯ → DerivationMvPolynomialCondition X h x →
      ∃ e : Polynomial (mvPolynomialFractionRing_2 s), NatDegreeCoeffCondition X ((b + 1) * (h + minpolyDivInProof_2 b + minpolyDivInProof b + b)) e ∧
        derivationInProof_4 ν * x = Polynomial.aeval Θ e := fun x h hx mvPolynomialBound_2 => by
    choose P hP placeValuationIdentity using fun i =>
      (hM X _ b s _ _ (coeffMemDep_5 hx hy' i) hX rank (mul (mul mvPolynomialBound_2 (quot i)) isSymmInProof_35)).2.2.1
    have coeff : ∀ k, (∑ i ∈ Finset.range (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree,
        Polynomial.C (P i) * Polynomial.X ^ i).coeff k = if k < (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree then P k else 0 :=
      fun k => by
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hb : b ≤ (b + 1) * (h + minpolyDivInProof_2 b + minpolyDivInProof b + b) :=
      (Nat.le_add_left b _).trans (Nat.le_mul_of_pos_left _ b.succ_pos)
    refine ⟨∑ i ∈ Finset.range (minpoly (mvPolynomialFractionRing_2 s) Θ).natDegree, Polynomial.C (P i) * Polynomial.X ^ i,
      ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_, fun k => ?_⟩, ?_⟩
    · rw [coeff, if_neg (not_lt.2 ((hn.trans hb).trans hk.le))]
    · rw [coeff]
      split_ifs
      · refine aLePow_2 hX (hC X _ s (P k) hX (placeValuationIdentity k)).2.2 ?_
        rw [add_one_mul, add_comm]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
      · exact ⟨by simp, by simp [supportCoeff]⟩
    · rw [hν, polynomialEqRange_5 hx hy' hP]
      simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  refine ⟨ν, realInProof_32 ne, aLePow_2 hX (hC X _ s ν hX derivationInProof_137).2.2 (le_trans ?_ (hG b)), ?_, fun y hy subIsSymm => ?_⟩
  · change minpolyDivInProof b + s * minpolyDivInProof b ≤ _
    rw [factorialInProof_10, ← one_add_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨e, -, he⟩ := expand y' _ hy' isSymmInProof_35
    refine ⟨e, ?_⟩
    rw [← he, map_pow]
    linear_combination (-derivationInProof_4 ν) * hν
  · obtain ⟨e, starIdentity_2, he⟩ := expand y b hy subIsSymm
    exact ⟨e, ⟨starIdentity_2.1.trans (hG b), fun k => aLePow_2 hX (starIdentity_2.2 k) (hG b)⟩, he⟩

end MinpolyDivEqOfIsIntegrallyClosedTheory

theorem factorialInProof_176 : MonotoneConditionCondition_15 := fun hH _ hC hM =>
  ⟨MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10, fun _ _ hG => MinpolyDivEqOfIsIntegrallyClosedTheory.haveIFiniteDimensional_3 hH hC hM hG⟩

end Arithmetic.WittVectorMethod.NumberFieldSide

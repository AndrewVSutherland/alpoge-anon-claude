import P.ArithmeticMiyaokaYau.SearchProcedure.Transfer2
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace MkRatCardinalMkAdjoinLeTheory
open MvPolynomial V.SchemeSetting SearchHeights

theorem mvPolynomialAeval_45 (E : List SearchProcedure) (x x' : ℕ → ℂ) (h : ReadCondition x x') (hs : ArithmeticSearchHeightsCondition E x) : ArithmeticSearchHeightsCondition E x' := by
  obtain ⟨y, hy⟩ := hs
  let f : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x).toRingHom
  let f' : MvPolynomial ℕ ℤ →+* ℂ := (aeval (R := ℤ) x').toRingHom
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ₁ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ := RingHom.kerLift f
  have hφ₁ : Function.Injective φ₁ := RingHom.kerLift_injective f
  let φ₂ : MvPolynomial ℕ ℤ ⧸ RingHom.ker f →+* ℂ :=
    Ideal.Quotient.lift (RingHom.ker f) f' fun a ha => (h a).mp ha
  have hφ₂ : Function.Injective φ₂ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mpr hd)
  let ι₁ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₁
  let ι₂ : FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) →+* ℂ := IsFractionRing.lift hφ₂
  let a : ℕ → FractionRing (MvPolynomial ℕ ℤ ⧸ RingHom.ker f) := fun j =>
    algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker f) (X j))
  have e₁ : ∀ j, ι₁ (a j) = x j := fun j => by
    simp only [ι₁, a, IsFractionRing.lift_algebraMap, φ₁, RingHom.kerLift_mk, f]; simp
  have e₂ : ∀ j, ι₂ (a j) = x' j := fun j => by
    simp only [ι₂, a, IsFractionRing.lift_algebraMap, φ₂, Ideal.Quotient.lift_mk, f']; simp
  obtain ⟨y', hy', -⟩ := transfer ι₁ ι₂ a E y (by simpa only [e₁, spanIdentity_36] using hy)
  exact ⟨y', by simpa only [e₂, spanIdentity_36] using hy'⟩

theorem isAlgebraicIdentity_5 (E : List SearchProcedure) (x : ℕ → ℂ) (hs : ArithmeticSearchHeightsCondition E x) : ∃ y, (∀ c ∈ E, c.val (normLeBoundedContinuousFunction x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i) := by
  obtain ⟨y, hy⟩ := hs
  let a : ℕ → IntermediateField.adjoin ℚ (Set.range x) := fun j =>
    ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩
  have e : ∀ j, algebraMap (IntermediateField.adjoin ℚ (Set.range x)) ℂ (a j) = x j := fun _ => rfl
  obtain ⟨y', hy', halg⟩ := transfer (algebraMap _ ℂ) (algebraMap _ ℂ) a E y
    (by simpa only [e, spanIdentity_36] using hy)
  refine ⟨y', by simpa only [e, spanIdentity_36] using hy', fun i => ?_⟩
  obtain ⟨p, hp, hp0⟩ := halg i
  exact ⟨p, hp, by rwa [Polynomial.aeval_def]⟩

def mvPolynomialPolynomial_2 : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

def aevalIdentity_20 (p : MvPolynomial ℕ ℤ) : Polynomial (MvPolynomial ℕ ℤ) := optionEquivLeft ℤ ℕ (rename mvPolynomialPolynomial_2 p)

theorem aevalIdentityEqAeval {S : Type} [CommRing S] (t : S) (x : ℕ → S) (p : MvPolynomial ℕ ℤ) :
    (aevalIdentity_20 p).eval₂ (aeval (R := ℤ) x).toRingHom t = aeval (logGtRec t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aevalIdentity_20, rename_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [aevalIdentity_20] at *; rw [map_add, map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p n hp =>
    simp only [aevalIdentity_20] at *
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp, map_mul, rename_X]
    cases n with
    | zero => simp [mvPolynomialPolynomial_2, optionEquivLeft_X_none, logGtRec]
    | succ n => simp [mvPolynomialPolynomial_2, optionEquivLeft_X_some, logGtRec]

def pts (x : ℕ → ℂ) (j : ℕ) : IntermediateField.adjoin ℚ (Set.range x) :=
  ⟨x j, IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩⟩

theorem aevalIdentity_885 (x : ℕ → ℂ) (r : MvPolynomial ℕ ℤ) : ((aeval (pts x) r : IntermediateField.adjoin ℚ (Set.range x)) : ℂ) = aeval x r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p n hp => simp only [map_mul, IntermediateField.coe_mul, hp, aeval_X, pts]

theorem polynomialAeval_8 (x : ℕ → ℂ) (t : ℂ) (p : MvPolynomial ℕ ℤ) :
    Polynomial.aeval t ((aevalIdentity_20 p).map (aeval (R := ℤ) (pts x)).toRingHom) = aeval (logGtRec t x) p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← aevalIdentityEqAeval]
  congr 1
  ext r <;> simp [pts]

theorem valuationEqOne_38 (x : ℕ → ℂ) (t : ℂ) (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (p : MvPolynomial ℕ ℤ) : aeval (logGtRec t x) p = 0 ↔ ∀ k, aeval x ((aevalIdentity_20 p).coeff k) = 0 := by
  rw [← polynomialAeval_8]
  constructor
  · intro h k
    have h0 := transcendental_iff.mp ht _ h
    have h1 := congrArg (fun q => ((q.coeff k : IntermediateField.adjoin ℚ (Set.range x)) : ℂ)) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalIdentity_885,
      ZeroMemClass.coe_zero] at h1
    exact h1
  · intro h
    have h0 : (aevalIdentity_20 p).map (aeval (R := ℤ) (pts x)).toRingHom = 0 := by
      refine Polynomial.ext fun k => ?_
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalIdentity_885, ZeroMemClass.coe_zero]
      exact h k
    rw [h0, map_zero]

theorem readCondition_10 (x x' : ℕ → ℂ) (t t' : ℂ) (h : ReadCondition x x')
    (ht : Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t)
    (ht' : Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t') : ReadCondition (logGtRec t x) (logGtRec t' x') := by
  intro p
  rw [valuationEqOne_38 x t ht, valuationEqOne_38 x' t' ht']
  exact forall_congr' fun k => h _

end MkRatCardinalMkAdjoinLeTheory
end Arithmetic.EffectiveFormImpl

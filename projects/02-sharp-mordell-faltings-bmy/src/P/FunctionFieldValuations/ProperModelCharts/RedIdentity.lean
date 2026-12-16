import P.SmallPlaneModels.DifferentialsAndResidues.EtaleCoordinates

namespace Arithmetic.FunctionFieldValuations
open IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem genMembership {R : Subring K} {s : Set L} {x : L} (h : x ∈ s) : x ∈ gen R s := Subring.subset_closure (.inr h)

theorem algebraMapMemGen {R : Subring K} {s : Set L} {a : K} (h : a ∈ R) : algebraMap K L a ∈ gen R s :=
  Subring.subset_closure (.inl ⟨a, h, rfl⟩)

theorem genBound {R : Subring K} {s : Set L} {C : Subring L} : gen R s ≤ C ↔ (∀ a ∈ R, algebraMap K L a ∈ C) ∧ s ⊆ C := by
  simp [gen, Subring.closure_le, Set.subset_def, or_imp, forall_and]

theorem genBound_2 {R R' : Subring K} {s s' : Set L} (h : R ≤ R') (h' : s ⊆ s') : gen R s ≤ gen R' s' :=
  genBound.2 ⟨fun _ a => algebraMapMemGen (h a), fun _ a => genMembership (h' a)⟩

theorem subringIffIsIntegral {R : Subring K} {φ x : L} : x ∈ subringInProof_23 R φ ↔ IsIntegral (gen R {φ}) x := Iff.rfl

theorem algebraMapIdentity_57 {R : Subring K} {s : Set L} (a : R) :
    ((algebraMap R (gen R s) a : gen R s) : L) = algebraMap K L a := rfl

namespace OrderEmbOfFinCondition
variable {W : ValuationSubring K} (V : OrderEmbOfFinCondition L W) {x y : L}

theorem polynomialIdentityEqResidue_3 (h : x ∈ V.V) : V.polynomialIdentity x = residue V.V ⟨x, h⟩ := dite_eq_left h

theorem polynomialIdentityEqZero_3 (h : x ∉ V.V) : V.polynomialIdentity x = 0 := dite_eq_right h

theorem polynomialIdentityEqResidue_4 (a : V.V) : V.polynomialIdentity a = residue V.V a := V.polynomialIdentityEqResidue_3 a.2

theorem polynomialIdentityEqZero : V.polynomialIdentity 0 = 0 := (V.polynomialIdentityEqResidue_4 0).trans (map_zero _)

theorem redEqOne : V.polynomialIdentity 1 = 1 := (V.polynomialIdentityEqResidue_4 1).trans (map_one _)

theorem polynomialIdentityIdentity_2 (h : x ∈ V.V) (h' : y ∈ V.V) : V.polynomialIdentity (x + y) = V.polynomialIdentity x + V.polynomialIdentity y := by
  rw [V.polynomialIdentityEqResidue_3 h, V.polynomialIdentityEqResidue_3 h', ← map_add]; exact V.polynomialIdentityEqResidue_4 (⟨x, h⟩ + ⟨y, h'⟩)

theorem redIdentity (h : x ∈ V.V) (h' : y ∈ V.V) : V.polynomialIdentity (x - y) = V.polynomialIdentity x - V.polynomialIdentity y := by
  rw [V.polynomialIdentityEqResidue_3 h, V.polynomialIdentityEqResidue_3 h', ← map_sub]; exact V.polynomialIdentityEqResidue_4 (⟨x, h⟩ - ⟨y, h'⟩)

theorem polynomialIdentityIdentity (h : x ∈ V.V) (h' : y ∈ V.V) : V.polynomialIdentity (x * y) = V.polynomialIdentity x * V.polynomialIdentity y := by
  rw [V.polynomialIdentityEqResidue_3 h, V.polynomialIdentityEqResidue_3 h', ← map_mul]; exact V.polynomialIdentityEqResidue_4 (⟨x, h⟩ * ⟨y, h'⟩)

theorem redIdentity_4 (h : x ∈ V.V) (n : ℕ) : V.polynomialIdentity (x ^ n) = V.polynomialIdentity x ^ n := by
  rw [V.polynomialIdentityEqResidue_3 h, ← map_pow]; exact V.polynomialIdentityEqResidue_4 (⟨x, h⟩ ^ n)

theorem polynomialIdentityEqAlgebraMap (a : W) : V.polynomialIdentity (algebraMap K L a) = algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier (residue W a) :=
  V.polynomialIdentityEqResidue_4 (V.mvPolynomialIdentity_12 a)

theorem aevalAevalEqZero (h : x ∈ V.V) : V.polynomialIdentity x = 0 ↔ V.V.valuation x < 1 := by
  rw [V.polynomialIdentityEqResidue_3 h, residue_eq_zero_iff, V.V.valuation_lt_one_iff]

theorem polynomialIdentityIffValuation_2 : V.polynomialIdentity x ≠ 0 ↔ V.V.valuation x = 1 := by
  by_cases h : x ∈ V.V
  · rw [Ne, V.aevalAevalEqZero h, not_lt, ((V.V.valuation_le_one_iff x).2 h).ge_iff_eq]
  · exact iff_of_false (fun e => e (V.polynomialIdentityEqZero_3 h)) fun e => h ((V.V.valuation_le_one_iff x).1 e.le)

theorem yIdentity_7 (z : V.AlgebraicClosureMvPolynomialCarrier) : ∃ x ∈ V.V, V.polynomialIdentity x = z := by
  obtain ⟨a, rfl⟩ := residue_surjective z
  exact ⟨a, a.2, V.polynomialIdentityEqResidue_4 a⟩

theorem redIdentity_2 (h : V.V.valuation x = 1) : V.polynomialIdentity x⁻¹ = (V.polynomialIdentity x)⁻¹ := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← V.polynomialIdentityIdentity ((V.V.valuation_le_one_iff _).1 (by simp [h])) ((V.V.valuation_le_one_iff _).1 h.le),
    inv_mul_cancel₀ x0, redEqOne]

theorem redIdentity_3 (h : x ∈ V.V) (h' : V.V.valuation y = 1) : V.polynomialIdentity (x / y) = V.polynomialIdentity x / V.polynomialIdentity y := by
  rw [div_eq_mul_inv, V.polynomialIdentityIdentity h ((V.V.valuation_le_one_iff _).1 (by simp [h'])), V.redIdentity_2 h', div_eq_mul_inv]

end OrderEmbOfFinCondition
end Arithmetic.FunctionFieldValuations

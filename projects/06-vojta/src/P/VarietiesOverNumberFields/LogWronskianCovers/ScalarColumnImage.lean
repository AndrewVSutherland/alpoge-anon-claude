module
public import P.VarietiesOverNumberFields.LogWronskianCovers.Model
public import P.VarietiesOverNumberFields.LogWronskianCovers.MidLast

@[expose] public section

noncomputable section
namespace Arithmetic.V.PairForm.SuccCastSuccSuccLastTheory
open MvPolynomial Module AbcStatement

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

variable (K) in
def aevalEqZero_4 : ℕ → K
  | 0 => 1
  | k + 1 => if h : k < finrank ℚ K then finBasis ℚ K ⟨k, h⟩ else 1

theorem valueNeZero_352 (k : ℕ) : aevalEqZero_4 K k ≠ 0 := by
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    simp only [aevalEqZero_4]
    split_ifs
    · exact (finBasis ℚ K).ne_zero _
    · exact one_ne_zero

variable (K n) in
def top : ℕ := finrank ℚ K * (n + 2) + (n + 1)

def scalarColumnImage (n b : ℕ) : Fin (n + 2) := ⟨b % (n + 2), Nat.mod_lt _ (by omega)⟩

theorem scalarColumnImageEqJ (j : Fin (n + 2)) (k : ℕ) : scalarColumnImage n (k * (n + 2) + j) = j :=
  Fin.ext (show (k * (n + 2) + (j : ℕ)) % (n + 2) = j by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])

theorem addEqK_2 (j : Fin (n + 2)) (k : ℕ) : (k * (n + 2) + j) / (n + 2) = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt, Nat.zero_add]

theorem addLtTop {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : k * (n + 2) + j < top K n + 1 :=
  calc k * (n + 2) + j < k * (n + 2) + (n + 2) := Nat.add_lt_add_left j.isLt _
    _ ≤ finrank ℚ K * (n + 2) + (n + 2) := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
    _ = top K n + 1 := by unfold top; ring

section Field

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def gen (b : ℕ) : fractionRing_4 F := valuationSubringInProof_18 F (aevalEqZero_4 K (b / (n + 2))) * existsDifferentiableOnMetric F (scalarColumnImage n b)

theorem genEqValuationSubring (j : Fin (n + 2)) (k : ℕ) : gen F (k * (n + 2) + j) = valuationSubringInProof_18 F (aevalEqZero_4 K k) * existsDifferentiableOnMetric F j := by
  rw [gen, addEqK_2, scalarColumnImageEqJ]

def detIdentity_2 : Subfield (fractionRing_4 F) := Subfield.closure (Set.range fun b : Fin (top K n + 1) => gen F b)

instance : CharZero (detIdentity_2 F) := (detIdentity_2 F).subtype.charZero

theorem evalNeZero_2 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) : valuationSubringInProof_18 F (aevalEqZero_4 K k) * existsDifferentiableOnMetric F j ∈ detIdentity_2 F := by
  rw [← genEqValuationSubring]
  exact Subfield.subset_closure ⟨⟨_, addLtTop hk j⟩, rfl⟩

theorem detIdentityMembership_3 (i : Fin (n + 2)) : existsDifferentiableOnMetric F i ∈ detIdentity_2 F := by
  simpa [aevalEqZero_4] using evalNeZero_2 F (Nat.zero_le _) i

theorem valuationSubringMemDetIdentity (hc : ∀ i, idealInclusion F i ≠ 0) (c : K) : valuationSubringInProof_18 F c ∈ detIdentity_2 F := by
  have hb : ∀ k : Fin (finrank ℚ K), valuationSubringInProof_18 F (finBasis ℚ K k) ∈ detIdentity_2 F := fun k => by
    have h := evalNeZero_2 F (Nat.succ_le_of_lt k.isLt) 0
    simpa [aevalEqZero_4, k.isLt, existsDifferentiableOnMetric, div_self (hc 0)] using h
  rw [← (finBasis ℚ K).sum_repr c, map_sum]
  refine sum_mem fun k _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb k)

def logDetEqMax (i : Fin (n + 2)) : detIdentity_2 F := ⟨existsDifferentiableOnMetric F i, detIdentityMembership_3 F i⟩

def detIdentity_29 (hc : ∀ i, idealInclusion F i ≠ 0) : K →+* detIdentity_2 F := (valuationSubringInProof_18 F).codRestrict (detIdentity_2 F) (valuationSubringMemDetIdentity F hc)

def singleInProof (b : Fin (top K n + 1)) : detIdentity_2 F := ⟨gen F b, Subfield.subset_closure ⟨b, rfl⟩⟩

variable (hc : ∀ i, idealInclusion F i ≠ 0)
include hc

theorem singleEqDetIdentity (b : Fin (top K n + 1)) : singleInProof F b = detIdentity_29 F hc (aevalEqZero_4 K (b / (n + 2))) * logDetEqMax F (scalarColumnImage n b) := rfl

theorem singleEqDetIdentity_2 {k : ℕ} (hk : k ≤ finrank ℚ K) (j : Fin (n + 2)) :
    singleInProof F ⟨k * (n + 2) + j, addLtTop hk j⟩ = detIdentity_29 F hc (aevalEqZero_4 K k) * logDetEqMax F j :=
  Subtype.ext (genEqValuationSubring F j k)

theorem mvPolynomialInProof_590 : logDetEqMax F 0 = 1 := Subtype.ext (div_self (hc 0))

theorem valueNeZero_567 (i : Fin (n + 2)) : logDetEqMax F i ≠ 0 := fun h =>
  div_ne_zero (hc i) (hc 0) (congrArg Subtype.val h)

theorem singleEqOne_5 : singleInProof F 0 = 1 := by
  have h := singleEqDetIdentity_2 F hc (Nat.zero_le (finrank ℚ K)) 0
  simp only [zero_mul, Fin.val_zero, add_zero, mvPolynomialInProof_590 F hc, mul_one] at h
  rw [show (0 : Fin (top K n + 1)) = ⟨0, _⟩ from rfl, h]
  simp [aevalEqZero_4]

theorem singleNeZero_2 (b : Fin (top K n + 1)) : singleInProof F b ≠ 0 := by
  rw [singleEqDetIdentity F hc]
  exact mul_ne_zero ((map_ne_zero _).2 (valueNeZero_352 _)) (valueNeZero_567 F hc _)

omit hc in
theorem subfieldEqTop_7 : Subfield.closure (Set.range (singleInProof F)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have hy : (y : fractionRing_4 F) ∈ (Subfield.closure (Set.range (singleInProof F))).map (detIdentity_2 F).subtype := by
    rw [RingHom.map_field_closure, ← Set.range_comp]
    exact y.2
  obtain ⟨y', hy', h⟩ := Subfield.mem_map.1 hy
  rwa [show y' = y from Subtype.ext h] at hy'

theorem detIdentityMemAdjoin (b : Fin (top K n + 1)) (c : K) :
    detIdentity_29 F hc c ∈ Algebra.adjoin ℚ (Set.range fun i => singleInProof F i / singleInProof F b) := by
  have hγ : aevalEqZero_4 K (b / (n + 2)) ≠ 0 := valueNeZero_352 _
  have hmem : ∀ k : Fin (finrank ℚ K), detIdentity_29 F hc (finBasis ℚ K k) / detIdentity_29 F hc (aevalEqZero_4 K (b / (n + 2))) ∈
      Algebra.adjoin ℚ (Set.range fun i => singleInProof F i / singleInProof F b) := fun k => by
    refine Algebra.subset_adjoin ⟨⟨_, addLtTop (k := (k : ℕ) + 1) (Nat.succ_le_of_lt k.isLt) (scalarColumnImage n b)⟩, ?_⟩
    simp only
    rw [singleEqDetIdentity_2 F hc (Nat.succ_le_of_lt k.isLt), singleEqDetIdentity F hc b, mul_div_mul_right _ _ (valueNeZero_567 F hc _)]
    simp [aevalEqZero_4, k.isLt]
  have key : detIdentity_29 F hc c = ∑ k, (finBasis ℚ K).repr (c * aevalEqZero_4 K (b / (n + 2))) k •
      (detIdentity_29 F hc (finBasis ℚ K k) / detIdentity_29 F hc (aevalEqZero_4 K (b / (n + 2)))) := by
    rw [show ∑ k, (finBasis ℚ K).repr (c * aevalEqZero_4 K (b / (n + 2))) k •
        (detIdentity_29 F hc (finBasis ℚ K k) / detIdentity_29 F hc (aevalEqZero_4 K (b / (n + 2)))) =
        detIdentity_29 F hc (∑ k, (finBasis ℚ K).repr (c * aevalEqZero_4 K (b / (n + 2))) k • finBasis ℚ K k) /
          detIdentity_29 F hc (aevalEqZero_4 K (b / (n + 2))) by
      rw [map_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [map_rat_smul, smul_div_assoc],
      (finBasis ℚ K).sum_repr, map_mul, mul_div_assoc, div_self ((map_ne_zero _).2 hγ), mul_one]
  rw [key]
  exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hmem k) _

theorem evalIdentity_301 (p : MvPolynomial (Fin (n + 2)) K) :
    ((eval₂ (detIdentity_29 F hc) (logDetEqMax F) p : detIdentity_2 F) : fractionRing_4 F) = eval₂ (valuationSubringInProof_18 F) (existsDifferentiableOnMetric F) p := by
  rw [show ((eval₂ (detIdentity_29 F hc) (logDetEqMax F) p : detIdentity_2 F) : fractionRing_4 F) = (detIdentity_2 F).subtype (eval₂ (detIdentity_29 F hc) (logDetEqMax F) p) from rfl,
    eval₂_comp_left]
  congr 1

theorem evalIff_51 {d : ℕ} {p : MvPolynomial (Fin (n + 2)) K} (hp : p.IsHomogeneous d) :
    eval₂ (detIdentity_29 F hc) (logDetEqMax F) p = 0 ↔ F ∣ p := by
  rw [← evalIff_33 F (hc 0) hp, ← evalIdentity_301 F hc, ZeroMemClass.coe_eq_zero]

theorem injectiveEval_4 (hl : pderiv (Fin.last _) F ≠ 0) :
    Function.Injective (eval₂Hom (detIdentity_29 F hc) (logDetEqMax F ∘ mid)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : eval₂ (detIdentity_29 F hc) (logDetEqMax F) (evalDistinct_2 p) = 0 := by
    rw [evalDistinctEqEval _ _ (mvPolynomialInProof_590 F hc)]
    exact hp
  have h2 := qEqZero_14 hl (lastNotMemEvalDistinct p)
    ((evalIff_51 F hc (evalDistinctIsHomogeneous p)).1 h1)
  rw [← aevalEqAlgebraMap_5 p, h2, map_zero]

theorem polynomialEqZero_20 {N : ℕ} (hF : F.IsHomogeneous N) :
    Polynomial.eval₂ (eval₂Hom (detIdentity_29 F hc) (logDetEqMax F ∘ mid)) (logDetEqMax F (Fin.last _)) (aeval (polynomialMvPolynomial_57 K n) F) = 0 := by
  rw [polynomialEval_10]
  have h1 : (eval₂Hom (detIdentity_29 F hc) (logDetEqMax F ∘ mid)).comp C = detIdentity_29 F hc := RingHom.ext fun c => by simp
  have h2 : (Fin.cons 1 (Fin.snoc (fun j => eval₂Hom (detIdentity_29 F hc) (logDetEqMax F ∘ mid) (X j)) (logDetEqMax F (Fin.last _))) :
      Fin (n + 2) → detIdentity_2 F) = logDetEqMax F := by
    conv_rhs => rw [← hIdentity_5 (logDetEqMax F)]
    simp [mvPolynomialInProof_590 F hc, mid]
  rw [h1, h2]
  exact (evalIff_51 F hc hF).2 dvd_rfl

end Field

theorem intermediateFieldEqTop_43 {E : Type} [Field E] {_ : Algebra ℚ E} {s : Set E}
    (h : Subfield.closure s = ⊤) : IntermediateField.adjoin ℚ s = ⊤ :=
  eq_top_iff.2 fun y _ => (Subfield.closure_le (t := (IntermediateField.adjoin ℚ s).toSubfield)).2
    (IntermediateField.subset_adjoin ℚ s) (h ▸ Subfield.mem_top y)

section IntermediateFieldAlgebraicCondition

variable (F : MvPolynomial (Fin (n + 2)) K) [(Ideal.span {F}).IsPrime]

def DetIdentityCarrier : Type := detIdentity_2 F

instance : Field (DetIdentityCarrier F) := inferInstanceAs (Field (detIdentity_2 F))

instance : CharZero (DetIdentityCarrier F) := inferInstanceAs (CharZero (detIdentity_2 F))

def valuationSubringValuation (i : Fin (n + 2)) : DetIdentityCarrier F := logDetEqMax F i

def singleInProof_6 (b : Fin (top K n + 1)) : DetIdentityCarrier F := singleInProof F b

def detIdentity_30 (hc : ∀ i, idealInclusion F i ≠ 0) : K →+* DetIdentityCarrier F := detIdentity_29 F hc

theorem subfieldEqTop_8 : Subfield.closure (Set.range (singleInProof_6 F)) = ⊤ := subfieldEqTop_7 F

theorem sumIdentity_9 {ι : Type} [Fintype ι] (g : ι → DetIdentityCarrier F) (D : ι → Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F))
    (y : DetIdentityCarrier F) : (∑ j, g j • D j) y = ∑ j, g j * D j y := by
  rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, g j • D j), map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, smul_eq_mul]

variable (hc : ∀ i, idealInclusion F i ≠ 0)
include hc

theorem oneIdentity_282 : valuationSubringValuation F 0 = 1 := mvPolynomialInProof_590 F hc

theorem detIdentityIdentity_29 (b : Fin (top K n + 1)) : singleInProof_6 F b = detIdentity_30 F hc (aevalEqZero_4 K (b / (n + 2))) * valuationSubringValuation F (scalarColumnImage n b) := rfl

theorem detIdentityEqZero_4 (d : Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F)) (c : K) : d (detIdentity_30 F hc c) = 0 := by
  have hy : IsIntegral ℚ (detIdentity_30 F hc c) := (Algebra.IsIntegral.isIntegral c).map (detIdentity_30 F hc).toRatAlgHom
  have hsep : (minpoly ℚ (detIdentity_30 F hc c)).Separable := (minpoly.irreducible hy).separable
  have h0 := d.map_aeval (minpoly ℚ (detIdentity_30 F hc c)) (detIdentity_30 F hc c)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ _))

theorem matrixIdentity_42 {N : ℕ} (hF : F.IsHomogeneous N) (hF0 : F ≠ 0) (hl : pderiv (Fin.last _) F ≠ 0) :
    ∃ aevalEqPolynomial : Basis (Fin n) (DetIdentityCarrier F) (Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F)),
      ∀ i j : Fin n, aevalEqPolynomial j (valuationSubringValuation F (mid i)) = if i = j then 1 else 0 := by
  letI : Algebra K (DetIdentityCarrier F) := (detIdentity_30 F hc).toAlgebra
  letI : Algebra (MvPolynomial (Fin n) K) (DetIdentityCarrier F) := (eval₂Hom (detIdentity_30 F hc) (valuationSubringValuation F ∘ mid)).toAlgebra
  have hmapImpl : ∀ p, algebraMap (MvPolynomial (Fin n) K) (DetIdentityCarrier F) p = eval₂ (detIdentity_30 F hc) (valuationSubringValuation F ∘ mid) p :=
    fun _ => rfl
  haveI : IsScalarTower K (MvPolynomial (Fin n) K) (DetIdentityCarrier F) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hmapImpl, MvPolynomial.algebraMap_eq, eval₂_C]
    rfl
  haveI : IsScalarTower ℚ K (DetIdentityCarrier F) := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (DetIdentityCarrier F)), eq_ratCast (algebraMap ℚ K), RingHom.algebraMap_toAlgebra,
      map_ratCast]
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (DetIdentityCarrier F)) := injectiveEval_4 F hc hl
  haveI : FaithfulSMul (MvPolynomial (Fin n) K) (DetIdentityCarrier F) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  letI : Algebra (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F) := FractionRing.liftAlgebra _ _
  haveI : IsScalarTower (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F) :=
    FractionRing.isScalarTower_liftAlgebra _ _
  haveI : CharZero (FractionRing (MvPolynomial (Fin n) K)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F)).charZero
  have hQ : ∀ p, algebraMap (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) p) = eval₂ (detIdentity_30 F hc) (valuationSubringValuation F ∘ mid) p := fun p =>
    (IsScalarTower.algebraMap_apply _ (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F) p).symm
  have hι : ∀ c, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (detIdentity_30 F hc c) := fun c => by
    rw [show detIdentity_30 F hc c = algebraMap (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F)
      (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (C c)) by rw [hQ, eval₂_C]]
    exact isIntegral_algebraMap
  have hz : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin n) K)) (valuationSubringValuation F i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [oneIdentity_282 F hc]
      exact isIntegral_one
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last]
        have halg : IsAlgebraic (MvPolynomial (Fin n) K) (valuationSubringValuation F (Fin.last _)) :=
          ⟨_, aevalNeZero_39 hF hF0, by rw [Polynomial.aeval_def]; exact polynomialEqZero_20 F hc hF⟩
        exact (halg.extendScalars (IsFractionRing.injective _ _)).isIntegral
      · rw [Fin.succ_castSucc, show valuationSubringValuation F j.succ.castSucc = algebraMap (FractionRing (MvPolynomial (Fin n) K))
          (DetIdentityCarrier F) (algebraMap _ (FractionRing (MvPolynomial (Fin n) K)) (X j)) by rw [hQ, eval₂_X]; rfl]
        exact isIntegral_algebraMap
  haveI : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F) := ⟨fun y => by
    have hS : ∀ x ∈ Set.range (singleInProof_6 F), IsIntegral (FractionRing (MvPolynomial (Fin n) K)) x := by
      rintro _ ⟨b, rfl⟩
      rw [detIdentityIdentity_29 F hc]
      exact (hι _).mul (hz _)
    have hy : y ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K)) (Set.range (singleInProof_6 F)) :=
      (Subfield.closure_le (t := (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin n) K))
        (Set.range (singleInProof_6 F))).toSubfield)).2 (IntermediateField.subset_adjoin _ _)
        (subfieldEqTop_8 F ▸ Subfield.mem_top y)
    exact ((IntermediateField.isAlgebraic_adjoin hS).isAlgebraic ⟨y, hy⟩).algHom (IntermediateField.val _)⟩
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)
  haveI : Algebra.FormallyEtale (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin n) K) (DetIdentityCarrier F) :=
    Algebra.FormallyEtale.comp (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (DetIdentityCarrier F)
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale K (MvPolynomial (Fin n) K) (DetIdentityCarrier F)
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis K (Fin n))
  have hbT : ∀ j, b j = KaehlerDifferential.D K (DetIdentityCarrier F) (valuationSubringValuation F (mid j)) := fun j => by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, hmapImpl,
      eval₂_X]
    rfl
  let D : Fin n → Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F) := fun i =>
    Derivation.restrictScalars ℚ ((b.coord i).compDer (KaehlerDifferential.D K (DetIdentityCarrier F)))
  have hD : ∀ i j, D j (valuationSubringValuation F (mid i)) = if i = j then 1 else 0 := fun i j => by
    change b.coord j (KaehlerDifferential.D K (DetIdentityCarrier F) (valuationSubringValuation F (mid i))) = _
    rw [← hbT, b.coord_apply, b.repr_self, Finsupp.single_apply]
  have hli : LinearIndependent (DetIdentityCarrier F) D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun d : Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F) => d (valuationSubringValuation F (mid i))) hg
    simpa [sumIdentity_9, hD] using h
  have hspImpl : ⊤ ≤ Submodule.span (DetIdentityCarrier F) (Set.range D) := by
    intro d _
    have hd' : ∀ i, (d - ∑ j, d (valuationSubringValuation F (mid j)) • D j) (valuationSubringValuation F (mid i)) = 0 := fun i => by
      simp [sumIdentity_9, hD]
    let d' : Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F) := d - ∑ j, d (valuationSubringValuation F (mid j)) • D j
    let addSubmonoidInProof_2 : Derivation K (DetIdentityCarrier F) (DetIdentityCarrier F) := Derivation.mk'
      { toFun := d'
        map_add' := fun a a' => map_add d' a a'
        map_smul' := fun c y => by
          change d' (algebraMap K (DetIdentityCarrier F) c * y) = algebraMap K (DetIdentityCarrier F) c * d' y
          rw [Derivation.leibniz, RingHom.algebraMap_toAlgebra, detIdentityEqZero_4 F hc, smul_zero, add_zero,
            smul_eq_mul] }
      (fun a a' => d'.leibniz a a')
    have hK : addSubmonoidInProof_2.liftKaehlerDifferential = 0 := b.ext fun j => by
      rw [hbT, Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply]
      exact hd' j
    have h0 : d - ∑ j, d (valuationSubringValuation F (mid j)) • D j = 0 := Derivation.ext fun y => by
      have h := LinearMap.congr_fun hK (KaehlerDifferential.D K (DetIdentityCarrier F) y)
      rw [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
      exact h
    rw [sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Basis.mk hli hspImpl, fun i j => by rw [Basis.mk_apply]; exact hD i j⟩

def evalEqZero (aevalEqPolynomial : Basis (Fin n) (DetIdentityCarrier F) (Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F))) : Pair where
  K := DetIdentityCarrier F
  M := top K n
  x := singleInProof_6 F
  x_zero := singleEqOne_5 F hc
  x_ne := singleNeZero_2 F hc
  hIntermediateFieldEqTop := intermediateFieldEqTop_43 (subfieldEqTop_8 F)
  n := n
  aevalEqPolynomial := aevalEqPolynomial
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

def cardIdentity (aevalEqPolynomial : Basis (Fin n) (DetIdentityCarrier F) (Derivation ℚ (DetIdentityCarrier F) (DetIdentityCarrier F)))
    (hderImpl : ∀ i j : Fin n, aevalEqPolynomial j (valuationSubringValuation F (mid i)) = if i = j then 1 else 0) : ModelInProof (evalEqZero F hc aevalEqPolynomial) F where
  ι := detIdentity_30 F hc
  z := valuationSubringValuation F
  z_zero := oneIdentity_282 F hc
  e := fun b => scalarColumnImage n b
  γ := fun b => aevalEqZero_4 K (b / (n + 2))
  aevalIffSumAlgEquiv := Fin.ext (by simp [scalarColumnImage])
  inlEqValueNonpos_2 := detIdentityIdentity_29 F hc
  gEqInl := fun i => ⟨⟨i, (by simpa using addLtTop (K := K) (n := n) (Nat.zero_le _) i : (i : ℕ) < top K n + 1)⟩,
    Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩
  algebraMapMembership := fun b c => detIdentityMemAdjoin F hc b c
  empty := fun _ => rfl
  specIdentity := fun _ _ hp => evalIff_51 F hc hp
  dual := hderImpl

end IntermediateFieldAlgebraicCondition

end Arithmetic.V.PairForm.SuccCastSuccSuccLastTheory

namespace Arithmetic.V.PairForm
open SuccCastSuccSuccLastTheory MvPolynomial

theorem haveIIdeal : NumberFieldMvPolynomialCondition_103 := by
  intro K _ _ n N F hN hF hP hl
  haveI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).2 hP
  have hc : ∀ i, idealInclusion F i ≠ 0 := idealInclusionNeZero F hN hF hP.ne_zero
  obtain ⟨aevalEqPolynomial, hderImpl⟩ := matrixIdentity_42 F hc hF hP.ne_zero hl
  refine ⟨evalEqZero F hc aevalEqPolynomial, rfl, ?_⟩
  have hcast : ∀ h : n + 2 = n + 2, rename (Fin.cast h) F = F := fun h => by
    rw [show (Fin.cast h : Fin (n + 2) → Fin (n + 2)) = id from funext fun i => Fin.ext rfl, rename_id]
    rfl
  show Nonempty (ModelInProof (evalEqZero F hc aevalEqPolynomial) (rename (Fin.cast (rfl : n + 2 = n + 2)) F))
  rw [hcast]
  exact ⟨cardIdentity F hc aevalEqPolynomial hderImpl⟩

end Arithmetic.V.PairForm

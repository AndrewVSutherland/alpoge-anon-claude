import Mathlib
import P.IntegralShimuraModels.IntegralLieConnections.RowMat
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace PureShimura.IntegralLieConnections
open Matrix Filter Topology Complex
open GaloisActionOnPoints (HasDerivAtCondition AnalyticAtCondition_2)
open AutomorphicForms.P (subalgebraInProof_6 powGtMem pullIff continuousOnGtFderiv arithmeticActionMembership_2 arithmeticActionMembership mvPolynomialEqSum)

namespace SubmonoidConditionCondition

structure filterInProof_5 : Prop where
  it : GaloisActionOnPoints.DifferentiableAnalyticOnNhdCondition
  mvPolynomialEqEval_2 : GaloisActionOnPoints.ModelHeightCondition
  ofRealIdentity : GaloisActionOnPoints.ToRCondition
  cn : AutomorphicForms.BasisAevalIdentityCondition
  psImpl : AutomorphicForms.submoduleInProof_10

variable (D : Dt)
def submoduleInProof_2 : (MatrixMvPolynomialCondition D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) where
  toFun f y := f y.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
@[irreducible] def R : Subalgebra ℂ (D.X → ℂ) := (subalgebraInProof_6 D).map (submoduleInProof_2 D)
theorem coeffIff_2 {F : D.X → ℂ} : F ∈ R D ↔ ∃ f ∈ subalgebraInProof_6 D, submoduleInProof_2 D f = F := by unfold R; exact Subalgebra.mem_map
def evalIdentity_62 (p : D.X) : R D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (R D).val
variable {D}
theorem evalIdentityIdentity_29 (p : D.X) (F : R D) : evalIdentity_62 D p F = F.1 p := rfl
def lift (F : R D) : MatrixMvPolynomialCondition D.n ℝ → ℂ := ((coeffIff_2 D).1 F.2).choose
theorem liftKaehlerDifferentialMemIdeal (F : R D) : lift F ∈ D.castGtDet := ((coeffIff_2 D).1 F.2).choose_spec.1
theorem polynomialIdentity_16 (F : R D) (p : D.X) : lift F p.1 = F.1 p := congrFun ((coeffIff_2 D).1 F.2).choose_spec.2 p
def mk (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (m : f ∈ D.castGtDet) : R D := ⟨submoduleInProof_2 D f, (coeffIff_2 D).2 ⟨f, m, rfl⟩⟩
theorem subtypeEqInProof_7 (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) (m : f ∈ D.castGtDet) (p : D.X) : (mk f m).1 p = f p.1 := rfl
theorem pEqQ {F G : R D} (h : ∀ p : D.X, F.1 p = G.1 p) : F = G := Subtype.ext (funext h)

theorem differentiableAtGtTop (h : filterInProof_5) {F : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : F ∈ D.castGtDet) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : AnalyticAtCondition_2 D F y :=
  (h.it D F).1.1 m.1 y hy
theorem isPreconnectedConnectedComponentIn (h : filterInProof_5) {F G : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : F ∈ D.castGtDet) (m' : G ∈ D.castGtDet) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X)
    (e : F =ᶠ[𝓝[D.X] y] G) : ∀ x ∈ D.X, F x = G x :=
  (h.it D F).2.2 G _ (fun _ h' => ⟨h', self_mem_nhdsWithin⟩) isPreconnected_connectedComponentIn
    (fun _ h' => ⟨differentiableAtGtTop h m h', differentiableAtGtTop h m' h'⟩) y hy e
theorem zeroMembership : (0 : MatrixMvPolynomialCondition D.n ℝ → ℂ) ∈ D.castGtDet := (subalgebraInProof_6 D).zero_mem

theorem addIdentity_858 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    (a + b) * (g * g') = f * g' + f' * g := by rw [← e, ← e']; ring
theorem mulIdentity_1442 {K : Type} [CommRing K] (a b g g' f f' : K) (e : a * g = f) (e' : b * g' = f') :
    a * b * (g * g') = f * f' := by rw [← e, ← e']; ring
theorem dfEqPow {K : Type} [Field K] {f g f' g' differentiableOnGtEval dg df' kLeFinrank : K} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (c : f' * g = f * g') (supportEqUpdate : f' * dg + g * df' = f * kLeFinrank + g' * differentiableOnGtEval) :
    (df' * g' - f' * kLeFinrank) / g' ^ 2 = (differentiableOnGtEval * g - f * dg) / g ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 hg') (pow_ne_zero 2 hg)]
  linear_combination (g * g') * supportEqUpdate - (dg * g' + kLeFinrank * g) * c
theorem dfIdentity {K : Type} [Field K] {f g f' g' differentiableOnGtEval dg df' kLeFinrank : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * kLeFinrank + g' * differentiableOnGtEval + (f' * dg + g * df')) * (g * g') - (f * g' + f' * g) * (g * kLeFinrank + g' * dg)) / (g * g') ^ 2 =
      (differentiableOnGtEval * g - f * dg) / g ^ 2 + (df' * g' - f' * kLeFinrank) / g' ^ 2 := by
  field_simp; ring
theorem dfIdentity_2 {K : Type} [Field K] {f g f' g' differentiableOnGtEval dg df' kLeFinrank : K} (hg : g ≠ 0) (hg' : g' ≠ 0) :
    ((f * df' + f' * differentiableOnGtEval) * (g * g') - (f * f') * (g * kLeFinrank + g' * dg)) / (g * g') ^ 2 =
      f / g * ((df' * g' - f' * kLeFinrank) / g' ^ 2) + f' / g' * ((differentiableOnGtEval * g - f * dg) / g ^ 2) := by
  field_simp; ring
theorem powIdentity_38 {L : Type} [Field L] (k f g differentiableOnGtEval dg : L) :
    (k * differentiableOnGtEval * g - k * f * dg) / g ^ 2 = k * ((differentiableOnGtEval * g - f * dg) / g ^ 2) := by ring
theorem x1Identity {K : Type} [Field K] {a g x1 x2Impl hDegIdentityNode mEqZero mulIdentityCardGtGt evalLeMul_2 : K} (hg : g ≠ 0)
    (e1 : a * hDegIdentityNode + g * x1 = mulIdentityCardGtGt) (e2 : a * mEqZero + g * x2Impl = evalLeMul_2) (h1 : hDegIdentityNode = mEqZero) (h2 : mulIdentityCardGtGt = evalLeMul_2) : x1 = x2Impl := by
  subst h1 h2; exact mul_left_cancel₀ hg (by linear_combination e1 - e2)

theorem mvPolynomialEqAdjoin (h : filterInProof_5) : IsDomain (R D) := by
  have : Nonempty D.X := ⟨⟨_, mvPolynomialEqSum⟩⟩
  have : NoZeroDivisors (R D) := ⟨fun {F G} e => by
    have e' : ∀ x ∈ D.X, lift F x * lift G x = 0 := fun x hx => by
      rw [polynomialIdentity_16 F ⟨x, hx⟩, polynomialIdentity_16 G ⟨x, hx⟩]; exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
    have ev : (fun x => lift F x * lift G x) =ᶠ[𝓝[D.X] D.y₀] 0 := eventually_nhdsWithin_of_forall e'
    rcases (h.it D (lift F)).2.1 _ mvPolynomialEqSum (differentiableAtGtTop h (liftKaehlerDifferentialMemIdeal F) mvPolynomialEqSum) |>.2.2 _ (differentiableAtGtTop h (liftKaehlerDifferentialMemIdeal G) mvPolynomialEqSum) ev with a | a
    · left; exact pEqQ fun p => (polynomialIdentity_16 F p).symm.trans (isPreconnectedConnectedComponentIn h (liftKaehlerDifferentialMemIdeal F) zeroMembership mvPolynomialEqSum a _ p.2)
    · right; exact pEqQ fun p => (polynomialIdentity_16 G p).symm.trans (isPreconnectedConnectedComponentIn h (liftKaehlerDifferentialMemIdeal G) zeroMembership mvPolynomialEqSum a _ p.2)⟩
  exact NoZeroDivisors.to_isDomain _

section
variable [IsDomain (R D)]
variable (D) in
def M : Type := FractionRing (R D)
set_option maxHeartbeats 1000000 in
instance : Field (M D) := inferInstanceAs (Field (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra (R D) (M D) := inferInstanceAs (Algebra (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : Algebra ℂ (M D) := inferInstanceAs (Algebra ℂ (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsScalarTower ℂ (R D) (M D) := inferInstanceAs (IsScalarTower ℂ (R D) (FractionRing (R D)))
set_option maxHeartbeats 1000000 in
instance : IsFractionRing (R D) (M D) := inferInstanceAs (IsFractionRing (R D) (FractionRing (R D)))
abbrev ι : R D →+* M D := algebraMap (R D) (M D)
theorem injectiveInProof_4 : Function.Injective (ι (D := D)) := IsFractionRing.injective (R D) (M D)
theorem valueNeZero_63 {G : R D} (g : G ≠ 0) : ι G ≠ 0 := fun e => g (injectiveInProof_4 (e.trans (map_zero _).symm))
theorem algebraMapIdentity_485 (c : ℂ) : ι (algebraMap ℂ (R D) c) = algebraMap ℂ (M D) c := (IsScalarTower.algebraMap_apply ℂ (R D) (M D) c).symm

def InlCondition (y : MatrixMvPolynomialCondition D.n ℝ) (a : M D) (F G : R D) : Prop := ∃ hy : y ∈ D.X, evalIdentity_62 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F
open Classical in
def val (y : MatrixMvPolynomialCondition D.n ℝ) (a : M D) : ℂ :=
  if h : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, evalIdentity_62 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧ z * evalIdentity_62 D ⟨y, hy⟩ G = evalIdentity_62 D ⟨y, hy⟩ F
  then h.choose else 0

theorem mvPolynomialGtBit {a : M D} {F G F' G' : R D} (e : a * ι G = ι F) (e' : a * ι G' = ι F') : F * G' = F' * G :=
  injectiveInProof_4 (by rw [map_mul, map_mul, ← e, ← e']; exact mul_right_comm _ _ _)

theorem algebraMapInProof_2 {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G) :
    val y a * evalIdentity_62 D ⟨y, r.1⟩ G = evalIdentity_62 D ⟨y, r.1⟩ F := by
  obtain ⟨hy, g, e⟩ := r
  have ex : ∃ z : ℂ, ∃ F G, ∃ hy : y ∈ D.X, evalIdentity_62 D ⟨y, hy⟩ G ≠ 0 ∧ a * ι G = ι F ∧
      z * evalIdentity_62 D ⟨y, hy⟩ G = evalIdentity_62 D ⟨y, hy⟩ F :=
    ⟨evalIdentity_62 D ⟨y, hy⟩ F / evalIdentity_62 D ⟨y, hy⟩ G, F, G, hy, g, e, div_mul_cancel₀ _ g⟩
  have hvImpl : val y a = ex.choose := by unfold val; exact dif_pos ex
  obtain ⟨F', G', hy', g', e', z⟩ := ex.choose_spec
  rw [hvImpl]
  have c := congrArg (evalIdentity_62 D ⟨y, hy⟩) (mvPolynomialGtBit e e')
  simp only [map_mul] at c
  apply mul_right_cancel₀ g'
  rw [mul_right_comm, z, c]

theorem aevalEqC {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G) :
    val y a = evalIdentity_62 D ⟨y, r.1⟩ F / evalIdentity_62 D ⟨y, r.1⟩ G := eq_div_of_mul_eq r.2.1 (algebraMapInProof_2 r)

theorem gNeMul_2 (a : M D) : ∃ F G : R D, G ≠ 0 ∧ a * ι G = ι F := by
  obtain ⟨⟨F, G⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (R D)) a
  exact ⟨F, G, nonZeroDivisors.ne_zero G.2, e⟩

theorem repEqOne {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : InlCondition y (1 : M D) 1 1 := ⟨hy, by simp, by simp⟩
theorem repIdentity {y : MatrixMvPolynomialCondition D.n ℝ} {a b : M D} {F G F' G' : R D} (r : InlCondition y a F G) (r' : InlCondition y b F' G') :
    InlCondition y (a * b) (F * F') (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_mul]; exact mulIdentity_1442 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem repIdentity_2 {y : MatrixMvPolynomialCondition D.n ℝ} {a b : M D} {F G F' G' : R D} (r : InlCondition y a F G) (r' : InlCondition y b F' G') :
    InlCondition y (a + b) (F * G' + F' * G) (G * G') :=
  ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r'.2.1, by
    rw [map_mul, map_add, map_mul, map_mul]; exact addIdentity_858 _ _ _ _ _ _ r.2.2 r'.2.2⟩
theorem inlConditionAlgebraMap_3 {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (c : ℂ) : InlCondition y (algebraMap ℂ (M D) c) (algebraMap ℂ (R D) c) 1 :=
  ⟨hy, by simp, by rw [map_one, mul_one, algebraMapIdentity_485]⟩
theorem inlCondition_39 {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (F : R D) : InlCondition y (ι F) F 1 := ⟨hy, by simp, by simp⟩

variable (D) in
def idealMvPowerSeries (y : MatrixMvPolynomialCondition D.n ℝ) : Subalgebra ℂ (M D) where
  carrier := {a | y ∈ D.X → ∃ F G, InlCondition y a F G}
  mul_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, repIdentity r r'⟩
  add_mem' := fun {a b} ha hb hy => by
    obtain ⟨F, G, r⟩ := ha hy; obtain ⟨F', G', r'⟩ := hb hy; exact ⟨_, _, repIdentity_2 r r'⟩
  algebraMap_mem' := fun c hy => ⟨_, _, inlConditionAlgebraMap_3 hy c⟩

theorem genMembership_2 {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G) : a ∈ idealMvPowerSeries D y := fun _ => ⟨F, G, r⟩

def ε {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : idealMvPowerSeries D y →ₐ[ℂ] ℂ where
  toFun a := val y a
  map_one' := by
    have := algebraMapInProof_2 (repEqOne (D := D) hy); simpa using this
  map_mul' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := algebraMapInProof_2 (repIdentity r r'); have e1 := algebraMapInProof_2 r; have e2 := algebraMapInProof_2 r'
    simp only [map_mul] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 * b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  map_zero' := by
    have := algebraMapInProof_2 (y := y) (a := (0 : M D)) (F := 0) (G := 1) ⟨hy, by simp, by simp⟩; simpa using this
  map_add' a b := by
    obtain ⟨F, G, r⟩ := a.2 hy; obtain ⟨F', G', r'⟩ := b.2 hy
    have e := algebraMapInProof_2 (repIdentity_2 r r'); have e1 := algebraMapInProof_2 r; have e2 := algebraMapInProof_2 r'
    simp only [map_mul, map_add] at e
    apply mul_right_cancel₀ (mul_ne_zero r.2.1 r'.2.1)
    change val y (a.1 + b.1) * _ = _
    rw [e, ← e1, ← e2]; ring
  commutes' c := by
    have := algebraMapInProof_2 (inlConditionAlgebraMap_3 (D := D) hy c); simpa using this
end

section
variable [IsDomain (R D)]
theorem algebraMapIdentity_81 (c : ℂ) (F : R D) : ι (c • F) = algebraMap ℂ (M D) c * ι F := by
  rw [Algebra.smul_def, map_mul, algebraMapIdentity_485]

def natInProof (d : Derivation ℂ (R D) (R D)) (F G : R D) : M D := (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2

theorem natIdentity (d : Derivation ℂ (R D) (R D)) {a : M D} {F G F' G' : R D} (g : G ≠ 0) (g' : G' ≠ 0)
    (e : a * ι G = ι F) (e' : a * ι G' = ι F') : natInProof d F' G' = natInProof d F G := by
  have c0 := mvPolynomialGtBit e' e
  have c : ι F' * ι G = ι F * ι G' := by rw [← map_mul, ← map_mul, c0]
  have l : F' * d G + G * d F' = F * d G' + G' * d F :=
    (d.leibniz F' G).symm.trans ((congrArg d c0).trans (d.leibniz F G'))
  have supportEqUpdate : ι F' * ι (d G) + ι G * ι (d F') = ι F * ι (d G') + ι G' * ι (d F) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, l]
  exact dfEqPow (valueNeZero_63 g) (valueNeZero_63 g') c supportEqUpdate

def ext (d : Derivation ℂ (R D) (R D)) (a : M D) : M D :=
  natInProof d (gNeMul_2 a).choose (gNeMul_2 a).choose_spec.choose

theorem extendIff (d : Derivation ℂ (R D) (R D)) {a : M D} {F G : R D} (g : G ≠ 0) (e : a * ι G = ι F) :
    ext d a = (ι (d F) * ι G - ι F * ι (d G)) / ι G ^ 2 :=
  natIdentity d g (gNeMul_2 a).choose_spec.choose_spec.1 e (gNeMul_2 a).choose_spec.choose_spec.2

theorem isFractionRingRingEquivOfRingEquivEq (d : Derivation ℂ (R D) (R D)) (F : R D) : ext d (ι F) = ι (d F) := by
  rw [extendIff d (a := ι F) (F := F) (G := 1) one_ne_zero (by rw [map_one, mul_one]), Derivation.map_one_eq_zero]
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero, one_pow, div_one]

def matrixInProof_35 (d : Derivation ℂ (R D) (R D)) : Derivation ℂ (M D) (M D) :=
  Derivation.mk'
    { toFun := ext d
      map_add' := fun a b => by
        obtain ⟨F, G, g, e⟩ := gNeMul_2 a; obtain ⟨F', G', g', e'⟩ := gNeMul_2 b
        have r : (a + b) * ι (G * G') = ι (F * G' + F' * G) := by
          rw [map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring
        rw [extendIff d (mul_ne_zero g g') r, extendIff d g e, extendIff d g' e']
        simp only [map_add, Derivation.leibniz, smul_eq_mul, map_mul]
        exact dfIdentity (valueNeZero_63 g) (valueNeZero_63 g')
      map_smul' := fun c a => by
        obtain ⟨F, G, g, e⟩ := gNeMul_2 a
        have r : (c • a) * ι G = ι (c • F) := by rw [algebraMapIdentity_81, smul_mul_assoc, e, Algebra.smul_def]
        rw [extendIff d g r, extendIff d g e, d.map_smul, algebraMapIdentity_81, algebraMapIdentity_81, RingHom.id_apply, Algebra.smul_def]
        exact powIdentity_38 _ _ _ _ _ }
    fun a b => by
      obtain ⟨F, G, g, e⟩ := gNeMul_2 a; obtain ⟨F', G', g', e'⟩ := gNeMul_2 b
      have r : a * b * ι (G * G') = ι (F * F') := by
        rw [map_mul, map_mul, ← e, ← e']; ring
      change ext d (a * b) = a * ext d b + b * ext d a
      rw [extendIff d (mul_ne_zero g g') r, extendIff d g e, extendIff d g' e']
      have singleIdentity : a = ι F / ι G := eq_div_of_mul_eq (valueNeZero_63 g) e
      have evalIdentity : b = ι F' / ι G' := eq_div_of_mul_eq (valueNeZero_63 g') e'
      rw [singleIdentity, evalIdentity]
      simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add]
      exact dfIdentity_2 (valueNeZero_63 g) (valueNeZero_63 g')

theorem matrixIdentity_955 (d : Derivation ℂ (R D) (R D)) (F : R D) : matrixInProof_35 d (ι F) = ι (d F) := isFractionRingRingEquivOfRingEquivEq d F

theorem d1EqD2 {d1 d2 : Derivation ℂ (M D) (M D)} (h : ∀ F : R D, d1 (ι F) = d2 (ι F)) : d1 = d2 := by
  ext a
  obtain ⟨F, G, g, e⟩ := gNeMul_2 a
  have e1 := congrArg d1 e; have e2 := congrArg d2 e
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at e1 e2
  exact x1Identity (valueNeZero_63 g) e1 e2 (h G) (h F)
end

section
variable (K : HasDerivAtCondition D)
def W (x : MatrixMvPolynomialCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Fin K.N → ℂ := K.A *ᵥ (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ x)
def tendstoGtCoeff (f : MatrixMvPolynomialCondition D.n ℝ → ℂ) : (Fin K.N → ℂ) → ℂ := fun u => f (K.pt u)
variable {K}
theorem bijDifferentiableAtMem {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : K.cd y ∈ K.Ω := (K.bij.2 y hy).1
theorem bijDifferentiableAtEq {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : tendstoGtCoeff K f (K.cd y) = f y :=
  congrArg f (K.bij.2 y hy).2.1
theorem differentiableAtInProof_8 {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : f ∈ D.castGtDet) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    DifferentiableAt ℂ (tendstoGtCoeff K f) (K.cd y) :=
  ((pullIff K.toMatrixIsOpenConvexIsConnectedData).1 m.1 _ (bijDifferentiableAtMem hy)).differentiableAt (K.op.1.mem_nhds (bijDifferentiableAtMem hy))
theorem filterMemOfSupersetEq {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    tendstoGtCoeff K f =ᶠ[𝓝 (K.cd y)] tendstoGtCoeff K g :=
  Filter.mem_of_superset (K.op.1.mem_nhds (bijDifferentiableAtMem hy)) fun u hu => e _ (K.bij.1 u hu).1
theorem fderivIdentity_17 {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : f ∈ D.castGtDet) (x : MatrixMvPolynomialCondition D.n ℂ) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    K.derivationMvPolynomial 0 x f y = fderiv ℂ (tendstoGtCoeff K f) (K.cd y) (W K x y) := by
  have hd := (differentiableAtInProof_8 (K := K) m hy).hasFDerivAt
  have e : (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) = tendstoGtCoeff K f ∘ Prod.snd := by
    funext p; simp [tendstoGtCoeff]
  show fderiv ℂ (fun p : ℂ × (Fin K.N → ℂ) => p.1 ^ 0 * f (K.pt p.2)) (1, K.cd y) (K.V (0, x) (1, K.cd y)) = _
  rw [e, (HasFDerivAt.comp (1, K.cd y) hd hasFDerivAt_snd).fderiv]
  rfl

variable (K) in
def inrGt (h : filterInProof_5) (x : MatrixMvPolynomialCondition D.n ℂ) (F : R D) : R D :=
  mk (K.derivationMvPolynomial 0 x (lift F)) ((h.mvPolynomialEqEval_2 D K).2.2.2.1 0 x _ (liftKaehlerDifferentialMemIdeal F))

theorem inrGtEqFderiv (h : filterInProof_5) (x : MatrixMvPolynomialCondition D.n ℂ) (F : R D) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : f ∈ D.castGtDet)
    (e : ∀ p : D.X, f p.1 = F.1 p) (p : D.X) :
    (inrGt K h x F).1 p = fderiv ℂ (tendstoGtCoeff K f) (K.cd p.1) (W K x p.1) := by
  show K.derivationMvPolynomial 0 x (lift F) p.1 = _
  rw [fderivIdentity_17 (liftKaehlerDifferentialMemIdeal F) x p.2, (filterMemOfSupersetEq (K := K) (fun y hy => (polynomialIdentity_16 F ⟨y, hy⟩).trans (e ⟨y, hy⟩).symm) p.2).fderiv_eq]

variable (K) in
def derivationInProof_6 (h : filterInProof_5) (x : MatrixMvPolynomialCondition D.n ℂ) : Derivation ℂ (R D) (R D) :=
  Derivation.mk'
    { toFun := inrGt K h x
      map_add' := fun F G => pEqQ fun p => by
        have m : lift F + lift G ∈ D.castGtDet := (subalgebraInProof_6 D).add_mem (liftKaehlerDifferentialMemIdeal F) (liftKaehlerDifferentialMemIdeal G)
        rw [inrGtEqFderiv h x (F + G) m (fun q => show lift F q.1 + lift G q.1 = F.1 q + G.1 q by rw [polynomialIdentity_16, polynomialIdentity_16]) p]
        change _ = (inrGt K h x F).1 p + (inrGt K h x G).1 p
        rw [inrGtEqFderiv h x F (liftKaehlerDifferentialMemIdeal F) (polynomialIdentity_16 F) p, inrGtEqFderiv h x G (liftKaehlerDifferentialMemIdeal G) (polynomialIdentity_16 G) p]
        show fderiv ℂ (tendstoGtCoeff K (lift F) + tendstoGtCoeff K (lift G)) _ _ = _
        rw [((differentiableAtInProof_8 (liftKaehlerDifferentialMemIdeal F) p.2).hasFDerivAt.add (differentiableAtInProof_8 (liftKaehlerDifferentialMemIdeal G) p.2).hasFDerivAt).fderiv]; rfl
      map_smul' := fun c F => pEqQ fun p => by
        have m : c • lift F ∈ D.castGtDet := (subalgebraInProof_6 D).smul_mem (liftKaehlerDifferentialMemIdeal F) c
        rw [inrGtEqFderiv h x (c • F) m (fun q => show c • lift F q.1 = c • F.1 q by rw [polynomialIdentity_16]) p]
        change _ = c * (inrGt K h x F).1 p
        rw [inrGtEqFderiv h x F (liftKaehlerDifferentialMemIdeal F) (polynomialIdentity_16 F) p]
        show fderiv ℂ (c • tendstoGtCoeff K (lift F)) _ _ = _
        rw [((differentiableAtInProof_8 (liftKaehlerDifferentialMemIdeal F) p.2).hasFDerivAt.const_smul c).fderiv]; rfl }
    fun F G => pEqQ fun p => by
      have m : lift F * lift G ∈ D.castGtDet := (subalgebraInProof_6 D).mul_mem (liftKaehlerDifferentialMemIdeal F) (liftKaehlerDifferentialMemIdeal G)
      change (inrGt K h x (F * G)).1 p = F.1 p * (inrGt K h x G).1 p + G.1 p * (inrGt K h x F).1 p
      rw [inrGtEqFderiv h x (F * G) m (fun q => show lift F q.1 * lift G q.1 = F.1 q * G.1 q by rw [polynomialIdentity_16, polynomialIdentity_16]) p,
        inrGtEqFderiv h x F (liftKaehlerDifferentialMemIdeal F) (polynomialIdentity_16 F) p, inrGtEqFderiv h x G (liftKaehlerDifferentialMemIdeal G) (polynomialIdentity_16 G) p]
      show fderiv ℂ (tendstoGtCoeff K (lift F) * tendstoGtCoeff K (lift G)) _ _ = _
      rw [((differentiableAtInProof_8 (liftKaehlerDifferentialMemIdeal F) p.2).hasFDerivAt.mul (differentiableAtInProof_8 (liftKaehlerDifferentialMemIdeal G) p.2).hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, bijDifferentiableAtEq p.2, polynomialIdentity_16]
end

section
variable [IsDomain (R D)] (K : HasDerivAtCondition D) (h : filterInProof_5)
theorem derivationEqFderiv (x : MatrixMvPolynomialCondition D.n ℂ) (F : R D) (p : D.X) :
    (derivationInProof_6 K h x F).1 p = fderiv ℂ (tendstoGtCoeff K (lift F)) (K.cd p.1) (W K x p.1) := inrGtEqFderiv h x F (liftKaehlerDifferentialMemIdeal F) (polynomialIdentity_16 F) p
theorem addIdentity_1150 (x z : MatrixMvPolynomialCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : W K (x + z) y = W K x y + W K z y := by simp only [W, mulVec_add]
theorem mulVecSmulEq (c : ℂ) (x : MatrixMvPolynomialCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : W K (c • x) y = c • W K x y := by simp only [W, mulVec_smul]

def submonoidEndRes : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Derivation ℂ (M D) (M D) where
  toFun x := matrixInProof_35 (derivationInProof_6 K h x)
  map_add' x z := d1EqD2 fun F => by
    rw [Derivation.add_apply, matrixIdentity_955, matrixIdentity_955, matrixIdentity_955, ← map_add]
    congr 1
    exact pEqQ fun p => by
      change (derivationInProof_6 K h (x + z) F).1 p = (derivationInProof_6 K h x F).1 p + (derivationInProof_6 K h z F).1 p
      rw [derivationEqFderiv, derivationEqFderiv, derivationEqFderiv, addIdentity_1150, map_add]
  map_smul' c x := d1EqD2 fun F => by
    rw [Derivation.smul_apply, matrixIdentity_955, matrixIdentity_955, RingHom.id_apply, Algebra.smul_def (A := M D), ← algebraMapIdentity_81]
    congr 1
    exact pEqQ fun p => by
      change (derivationInProof_6 K h (c • x) F).1 p = c * (derivationInProof_6 K h x F).1 p
      rw [derivationEqFderiv, derivationEqFderiv, mulVecSmulEq, map_smul, smul_eq_mul]
theorem derivationIdentity_70 (x : MatrixMvPolynomialCondition D.n ℂ) (F : R D) : submonoidEndRes K h x (ι F) = ι (derivationInProof_6 K h x F) := matrixIdentity_955 _ F

theorem isBoundedIffForallNormLeMem (q : Fin K.N) : (fun y => K.cd y q) ∈ D.castGtDet := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 K.op.2.2.1
  refine ⟨⟨fun z => (K.A *ᵥ z) q, ?_, fun y hy => ?_⟩, C, 0, fun y hy => ?_⟩
  · show DifferentiableOn ℂ (fun z : Fin D.n → ℂ => ∑ j, K.A q j * z j) _
    fun_prop
  · show K.cd y q = (K.A *ᵥ D.co D.y₀ y) q
    rw [← (K.bij.2 y hy).2.2, mulVec_mulVec, K.differentiableOnIdentity.1, one_mulVec]
  · simpa using (norm_le_pi_norm (K.cd y) q).trans (hC _ (bijDifferentiableAtMem hy))
def dfInProof (q : Fin K.N) : R D := mk _ (isBoundedIffForallNormLeMem K q)
end

section
variable [IsDomain (R D)] {K : HasDerivAtCondition D} (h : filterInProof_5)
theorem powEqU_4 {L : Type} [Field L] {u g : L} (hg : g ≠ 0) : u / g ^ 2 * (g * g) = u := by
  rw [← sq]; exact div_mul_cancel₀ u (pow_ne_zero 2 hg)
theorem qNeZero {y : MatrixMvPolynomialCondition D.n ℝ} {hy : y ∈ D.X} {G : R D} (g : evalIdentity_62 D ⟨y, hy⟩ G ≠ 0) : G ≠ 0 := by
  rintro rfl; exact g (map_zero _)

theorem genMembershipInlConditionMem {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (q : Fin K.N) : ι (dfInProof K q) ∈ idealMvPowerSeries D y ∧ val y (ι (dfInProof K q)) = K.cd y q := by
  refine ⟨genMembership_2 (inlCondition_39 hy _), ?_⟩
  rw [aevalEqC (inlCondition_39 hy _), map_one, div_one]; rfl

theorem bNeMul_2 {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (a : M D) : ∃ b ∈ idealMvPowerSeries D y, b ≠ 0 ∧ b * a ∈ idealMvPowerSeries D y := by
  obtain ⟨F, G, g, e⟩ := gNeMul_2 a
  exact ⟨ι G, genMembership_2 (inlCondition_39 hy G), valueNeZero_63 g, by rw [mul_comm, e]; exact genMembership_2 (inlCondition_39 hy F)⟩

theorem fderivIdentityMulNonsingInv_2 {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G) (n : val y a ≠ 0) : a⁻¹ ∈ idealMvPowerSeries D y := by
  rw [aevalEqC r] at n
  have pairIdentity : evalIdentity_62 D ⟨y, r.1⟩ F ≠ 0 := left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at n)
  have a0 : a ≠ 0 := by
    rintro rfl
    have := r.2.2
    rw [zero_mul] at this
    exact qNeZero pairIdentity (injectiveInProof_4 (this.symm.trans (map_zero _).symm))
  exact genMembership_2 ⟨r.1, pairIdentity, (congrArg (a⁻¹ * ·) r.2.2).symm.trans (inv_mul_cancel_left₀ a0 _)⟩

theorem inlConditionDerivation (x : MatrixMvPolynomialCondition D.n ℂ) {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G) :
    InlCondition y (submonoidEndRes K h x a) (derivationInProof_6 K h x F * G - F * derivationInProof_6 K h x G) (G * G) := by
  refine ⟨r.1, by rw [map_mul]; exact mul_ne_zero r.2.1 r.2.1, ?_⟩
  change ext (derivationInProof_6 K h x) a * ι (G * G) = _
  rw [extendIff _ (qNeZero r.2.1) r.2.2, map_mul, map_sub, map_mul, map_mul]
  exact powEqU_4 (valueNeZero_63 (qNeZero r.2.1))

theorem mvPolynomialIdentity_38 (K : HasDerivAtCondition D) {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ hx : x ∈ D.X, InlCondition x a F G ∧ val x a = lift F x / lift G x := by
  have c := (continuousOnGtFderiv K.toMatrixIsOpenConvexIsConnectedData (liftKaehlerDifferentialMemIdeal G).1 y r.1).eventually_ne (by rw [polynomialIdentity_16 G ⟨y, r.1⟩]; exact r.2.1)
  filter_upwards [c, self_mem_nhdsWithin] with x hx m
  have submatrixInProof : InlCondition x a F G := ⟨m, by rw [evalIdentityIdentity_29, ← polynomialIdentity_16 G ⟨x, m⟩]; exact hx, r.2.2⟩
  exact ⟨m, submatrixInProof, by rw [aevalEqC submatrixInProof, evalIdentityIdentity_29, evalIdentityIdentity_29, ← polynomialIdentity_16 F ⟨x, m⟩, ← polynomialIdentity_16 G ⟨x, m⟩]⟩

theorem selfOfNhdsWithinPolynomialIdentity (h : filterInProof_5) (K : HasDerivAtCondition D) {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G) : AnalyticAtCondition_2 D (val · a) y := by
  obtain ⟨φ, analyticAtGtPolynomial, ev⟩ := differentiableAtGtTop h (liftKaehlerDifferentialMemIdeal F) r.1
  obtain ⟨ψ, hAnalyticAtEqSubmonoid, evalEqZero_5⟩ := differentiableAtGtTop h (liftKaehlerDifferentialMemIdeal G) r.1
  have g0Impl : ψ (D.co D.y₀ y) ≠ 0 := by
    rw [← evalEqZero_5.self_of_nhdsWithin r.1, polynomialIdentity_16 G ⟨y, r.1⟩]; exact r.2.1
  refine ⟨fun z => φ z / ψ z, analyticAtGtPolynomial.div hAnalyticAtEqSubmonoid g0Impl, ?_⟩
  filter_upwards [mvPolynomialIdentity_38 K r, ev, evalEqZero_5] with x ⟨_, _, e⟩ e1 e2
  rw [e, e1, e2]

theorem valueEqZero_83 (h : filterInProof_5) (K : HasDerivAtCondition D) {y : MatrixMvPolynomialCondition D.n ℝ} {a : M D} {F G : R D} (r : InlCondition y a F G)
    (z : (val · a) =ᶠ[𝓝[D.X] y] 0) : a = 0 := by
  have e : lift F =ᶠ[𝓝[D.X] y] 0 := by
    filter_upwards [mvPolynomialIdentity_38 K r, z] with x ⟨m, submatrixInProof, e⟩ e'
    have g := submatrixInProof.2.1
    rw [evalIdentityIdentity_29, ← polynomialIdentity_16 G ⟨x, m⟩] at g
    rw [e'] at e
    exact (div_eq_zero_iff.1 e.symm).resolve_right g
  have subfieldInProof_4 : F = 0 := pEqQ fun p => (polynomialIdentity_16 F p).symm.trans (isPreconnectedConnectedComponentIn h (liftKaehlerDifferentialMemIdeal F) zeroMembership r.1 e _ p.2)
  have := r.2.2
  rw [subfieldInProof_4, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (valueNeZero_63 (qNeZero r.2.1))
end

section
variable [IsDomain (R D)]
theorem mulIdentity_855 (f g : MatrixMvPolynomialCondition D.n ℝ → ℂ) (memSupportIffCoeffSum : f ∈ D.castGtDet) (lamBinEntropy : g ∈ D.castGtDet) :
    ∃ a : M D, ∀ y ∈ D.X, g y ≠ 0 → a ∈ idealMvPowerSeries D y ∧ val y a * g y = f y := by
  by_cases g0Impl : mk g lamBinEntropy = 0
  · refine ⟨0, fun y hy n => absurd ?_ n⟩
    have := congrArg (fun F : R D => F.1 ⟨y, hy⟩) g0Impl
    exact this
  · refine ⟨ι (mk f memSupportIffCoeffSum) / ι (mk g lamBinEntropy), fun y hy n => ?_⟩
    have r : InlCondition y (ι (mk f memSupportIffCoeffSum) / ι (mk g lamBinEntropy)) (mk f memSupportIffCoeffSum) (mk g lamBinEntropy) := ⟨hy, n, div_mul_cancel₀ _ (valueNeZero_63 g0Impl)⟩
    exact ⟨genMembership_2 r, algebraMapInProof_2 r⟩
end

section
variable {K : HasDerivAtCondition D}
theorem fderivIdentityFderivEqEq {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (memSupportIffCoeffSum : f ∈ D.castGtDet) (lamBinEntropy : g ∈ D.castGtDet) (e : ∀ x ∈ D.X, f x = g x)
    (x : MatrixMvPolynomialCondition D.n ℂ) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : K.derivationMvPolynomial 0 x f y = K.derivationMvPolynomial 0 x g y := by
  rw [fderivIdentity_17 memSupportIffCoeffSum x hy, fderivIdentity_17 lamBinEntropy x hy, (filterMemOfSupersetEq e hy).fderiv_eq]

theorem subIdentity_222 (h : filterInProof_5) {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (m : f ∈ D.castGtDet) (x z : MatrixMvPolynomialCondition D.n ℂ) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) :
    K.derivationMvPolynomial 0 x (K.derivationMvPolynomial 0 z f) y - K.derivationMvPolynomial 0 z (K.derivationMvPolynomial 0 x f) y = -K.derivationMvPolynomial 0 (ad D.L ℂ x *ᵥ z) f y := by
  obtain ⟨-, hs⟩ := (h.mvPolynomialEqEval_2 D K).2.2.2.2 y hy
  obtain ⟨analyticAtGtPolynomial, ev⟩ := (hs 1).2 0 f
  have H := differentiableAtGtTop h m hy
  have a := (analyticAtGtPolynomial one_ne_zero).1 H
  have e1 := ev H (0, z); have e2 := ev H (0, x)
  have colIdentity := (h.mvPolynomialEqEval_2 D K).2.2.1 (0, x) (0, z) (1, K.cd y) (K.hat 0 f) a
  dsimp only at e1 e2 colIdentity
  simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add] at e1 e2
  have k1Impl : GaloisActionOnPoints.natDegreeBound K.V (0, x) (GaloisActionOnPoints.natDegreeBound K.V (0, z) (K.hat 0 f)) (1, K.cd y) =
      GaloisActionOnPoints.natDegreeBound K.V (0, x) (K.hat 0 (K.derivationMvPolynomial 0 z f)) (1, K.cd y) := by
    show fderiv ℂ (GaloisActionOnPoints.natDegreeBound K.V (0, z) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.derivationMvPolynomial 0 z f)) _ _
    rw [e1.fderiv_eq]
  have k2Impl : GaloisActionOnPoints.natDegreeBound K.V (0, z) (GaloisActionOnPoints.natDegreeBound K.V (0, x) (K.hat 0 f)) (1, K.cd y) =
      GaloisActionOnPoints.natDegreeBound K.V (0, z) (K.hat 0 (K.derivationMvPolynomial 0 x f)) (1, K.cd y) := by
    show fderiv ℂ (GaloisActionOnPoints.natDegreeBound K.V (0, x) (K.hat 0 f)) _ _ = fderiv ℂ (K.hat 0 (K.derivationMvPolynomial 0 x f)) _ _
    rw [e2.fderiv_eq]
  rw [k1Impl, k2Impl] at colIdentity
  exact colIdentity

variable [IsDomain (R D)]
theorem derivationIdentity_119 (h : filterInProof_5) (x z : MatrixMvPolynomialCondition D.n ℂ) (F : R D) :
    derivationInProof_6 K h x (derivationInProof_6 K h z F) - derivationInProof_6 K h z (derivationInProof_6 K h x F) = -derivationInProof_6 K h (ad D.L ℂ x *ᵥ z) F := pEqQ fun p => by
  have idealMvPolynomial : K.derivationMvPolynomial 0 z (lift F) ∈ D.castGtDet := (h.mvPolynomialEqEval_2 D K).2.2.2.1 0 z _ (liftKaehlerDifferentialMemIdeal F)
  have valuationBound : K.derivationMvPolynomial 0 x (lift F) ∈ D.castGtDet := (h.mvPolynomialEqEval_2 D K).2.2.2.1 0 x _ (liftKaehlerDifferentialMemIdeal F)
  change K.derivationMvPolynomial 0 x (lift (derivationInProof_6 K h z F)) p.1 - K.derivationMvPolynomial 0 z (lift (derivationInProof_6 K h x F)) p.1 = -K.derivationMvPolynomial 0 (ad D.L ℂ x *ᵥ z) (lift F) p.1
  rw [fderivIdentityFderivEqEq (liftKaehlerDifferentialMemIdeal _) idealMvPolynomial (fun q hq => polynomialIdentity_16 (derivationInProof_6 K h z F) ⟨q, hq⟩) x p.2,
    fderivIdentityFderivEqEq (liftKaehlerDifferentialMemIdeal _) valuationBound (fun q hq => polynomialIdentity_16 (derivationInProof_6 K h x F) ⟨q, hq⟩) z p.2]
  exact subIdentity_222 h (liftKaehlerDifferentialMemIdeal F) x z p.2

theorem subIdentity_126 (h : filterInProof_5) (x z : MatrixMvPolynomialCondition D.n ℂ) (a : M D) :
    submonoidEndRes K h x (submonoidEndRes K h z a) - submonoidEndRes K h z (submonoidEndRes K h x a) = -submonoidEndRes K h (ad D.L ℂ x *ᵥ z) a := by
  have : ⁅submonoidEndRes K h x, submonoidEndRes K h z⁆ = -submonoidEndRes K h (ad D.L ℂ x *ᵥ z) := d1EqD2 fun F => by
    rw [Derivation.commutator_apply, derivationIdentity_70, derivationIdentity_70, derivationIdentity_70, derivationIdentity_70, Derivation.neg_apply, derivationIdentity_70, ← map_sub, ← map_neg, derivationIdentity_119]
  have := congrArg (· a) this
  simpa only [Derivation.commutator_apply, Derivation.neg_apply] using this
end
end SubmonoidConditionCondition
end PureShimura.IntegralLieConnections

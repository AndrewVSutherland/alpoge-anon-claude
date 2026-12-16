import P.ArithmeticMiyaokaYau.FunctionDegrees.ArithmeticEffectiveFormCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace IdVarTheory
open MvPolynomial FunctionFieldCurves
open scoped Classical

abbrev B := Bool × ℕ × ℕ

def comapDistinct_3 (Γ : EtaleCoordinates) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.comapDistinct W) (Γ.comapDistinct W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, lamInProof.lamInProof_14 lamInProof.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem pullComapDistinctGt {Γ : EtaleCoordinates} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : ComapDistinctCondition Γ W' a)
    (f : ∀ π, W π → W' π) : ComapDistinctCondition Γ W fun π x w => a π x (f π w) := SubmoduleAckBoundCondition.pull h (comapDistinct_3 Γ f)

theorem submoduleGt_104 (hD : PureEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : submoduleInProof_43 (Γ.ackBound W) fun π x => R π x.1 x.2) : submoduleInProof_43 Γ fun π x => ∀ a, R π x a :=
  hD.encodeInProof_3 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.ackBound W)) ha

theorem submoduleGt_35 (hD : PureEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : submoduleInProof_43 (Γ.ackBound W) fun π x => R π x.1 x.2) : submoduleInProof_43 Γ fun π x => ∃ a, R π x a :=
  hD.encodeInProof_4 fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.ackBound W)) ha

abbrev SubmoduleCondition_6 (Γ : EtaleCoordinates) (p : ∀ π, Γ.X π → MvPolynomial (Fin 2) ℂ) : Prop :=
  SubmoduleAckBoundCondition (Γ.ackBound fun _ => Fin 2) fun π x => eval x.2 (p π x.1)

section
variable {Γ : EtaleCoordinates}

theorem submoduleConditionGt_7 (hD : PureEtaleCoordinatesSubmoduleData) (hP : MvPolynomialDegreeOfCoeffParData) {D : Γ.P → ℕ} (explicitBounds_8 : lamInProof D) {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (hy : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y) : SubmoduleCondition_6 Γ fun π x => mNePolynomial (D π) (y π x) :=
  hP.matrixGtCoeff (Γ := Γ.ackBound fun _ => Fin 2) explicitBounds_8 (ComapDistinctCondition.pull hy (Hom.ackBound_11 Γ _)) (hD.var _)

theorem submoduleConditionGt_6 (hD : PureEtaleCoordinatesSubmoduleData) (hP : MvPolynomialDegreeOfCoeffParData) {D : Γ.P → ℕ} (explicitBounds_8 : lamInProof D) {y : ∀ π, Γ.X π → B → ℂ}
    (hy : ComapDistinctCondition Γ (fun _ => B) y) (b : Bool) : SubmoduleCondition_6 Γ fun π x => mNePolynomial (D π) fun m => y π x (b, m) :=
  submoduleConditionGt_7 hD hP explicitBounds_8 (pullComapDistinctGt hy fun _ m => (b, m))

theorem submoduleConditionGtMul_2 (hT : GraphEtaleCoordinatesSubmoduleData) {p q} (hp : SubmoduleCondition_6 Γ p) (hq : SubmoduleCondition_6 Γ q) : SubmoduleCondition_6 Γ fun π x => p π x * q π x :=
  SubmoduleAckBoundCondition.congr (hT.mul hp hq) fun _ _ => map_mul _ _ _

theorem mapB_2 (hT : GraphEtaleCoordinatesSubmoduleData) {p q} (hp : SubmoduleCondition_6 Γ p) (hq : SubmoduleCondition_6 Γ q) : SubmoduleCondition_6 Γ fun π x => p π x + q π x :=
  SubmoduleAckBoundCondition.congr (hT.add hp hq) fun _ _ => map_add _ _ _

theorem submoduleConditionGtSub (hT : GraphEtaleCoordinatesSubmoduleData) {p q} (hp : SubmoduleCondition_6 Γ p) (hq : SubmoduleCondition_6 Γ q) : SubmoduleCondition_6 Γ fun π x => p π x - q π x :=
  SubmoduleAckBoundCondition.congr (hT.sub hp hq) fun _ _ => map_sub _ _ _

theorem submoduleConditionGtMvPolynomial {a : ∀ π, Γ.X π → ℂ} (ha : SubmoduleAckBoundCondition Γ a) : SubmoduleCondition_6 Γ fun π x => MvPolynomial.C (a π x) :=
  SubmoduleAckBoundCondition.congr (SubmoduleAckBoundCondition.pull ha (Hom.ackBound_11 Γ _)) fun _ _ => eval_C _

theorem submoduleEqZero_15 (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hP : MvPolynomialDegreeOfCoeffParData) {C : ∀ π, Γ.X π → FieldAlgTopParData} (hC : submonoidEnd Γ C) {p}
    (hp : SubmoduleCondition_6 Γ p) : submoduleInProof_43 Γ fun π x => aeval (C π x).z (p π x) = 0 :=
  submoduleInProof_43.congr (submoduleGt_104 hD (R := fun π x a => (C π x).subringInProof_3 a → eval a (p π x) = 0) (hD.imp hC.2 (hT.eq hp hT.zero)))
    fun π x => hP.null _ _

theorem mulIff_44 {K : Type} [Field K] (a b c d : K) : a / b = c / d ↔ (b = 0 ∧ d = 0) ∨
    (b = 0 ∧ d ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ d = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ d ≠ 0 ∧ a * d - c * b = 0) := by
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne d 0 with hd | hd
  · simp [hb, hd]
  · simp [hb, hd, eq_comm (a := (0 : K)), div_eq_zero_iff]
  · simp [hb, hd, div_eq_zero_iff]
  · simp [hb, hd, div_eq_div_iff hb hd, sub_eq_zero]

theorem submoduleEqAeval_4 (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hP : MvPolynomialDegreeOfCoeffParData) {C : ∀ π, Γ.X π → FieldAlgTopParData} (hC : submonoidEnd Γ C)
    {p q p' q'} (hp : SubmoduleCondition_6 Γ p) (hq : SubmoduleCondition_6 Γ q) (hp' : SubmoduleCondition_6 Γ p') (hq' : SubmoduleCondition_6 Γ q') :
    submoduleInProof_43 Γ fun π x => aeval (C π x).z (p π x) / aeval (C π x).z (q π x) =
      aeval (C π x).z (p' π x) / aeval (C π x).z (q' π x) := by
  have Z := fun {r} (hr : SubmoduleCondition_6 Γ r) => submoduleEqZero_15 hD hT hP hC hr
  refine submoduleInProof_43.congr (hD.or (hD.and (Z hq) (Z hq')) (hD.or (hD.and (Z hq) (hD.and (hD.not (Z hq')) (Z hp')))
    (hD.or (hD.and (hD.not (Z hq)) (hD.and (Z hq') (Z hp)))
      (hD.and (hD.not (Z hq)) (hD.and (hD.not (Z hq')) (Z (submoduleConditionGtSub hT (submoduleConditionGtMul_2 hT hp hq') (submoduleConditionGtMul_2 hT hp' hq))))))))
    fun π x => ?_
  rw [mulIff_44]
  simp only [map_sub, map_mul, ne_eq]

theorem submoduleIdentity_95 (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hP : MvPolynomialDegreeOfCoeffParData) {C : ∀ π, Γ.X π → FieldAlgTopParData} (hC : submonoidEnd Γ C)
    {D D' : Γ.P → ℕ} (explicitBounds_8 : lamInProof D) (lamInProof_110 : lamInProof D') {y y' : ∀ π, Γ.X π → B → ℂ} (hy : ComapDistinctCondition Γ (fun _ => B) y)
    (hy' : ComapDistinctCondition Γ (fun _ => B) y') : submoduleInProof_43 Γ fun π x => (C π x).analyticAtIdentity (D π) (y π x) = (C π x).analyticAtIdentity (D' π) (y' π x) :=
  submoduleEqAeval_4 hD hT hP hC (submoduleConditionGt_6 hD hP explicitBounds_8 hy true) (submoduleConditionGt_6 hD hP explicitBounds_8 hy false) (submoduleConditionGt_6 hD hP lamInProof_110 hy' true)
    (submoduleConditionGt_6 hD hP lamInProof_110 hy' false)

theorem submoduleIdentity_101 (hD : PureEtaleCoordinatesSubmoduleData) {C : ∀ π, Γ.X π → FieldAlgTopParData} {φ : ∀ π x, (C π x).K} (h : LamToNatCondition Γ C φ) {D : Γ.P → ℕ}
    (explicitBounds_8 : lamInProof D) {y : ∀ π, Γ.X π → B → ℂ} (hy : ComapDistinctCondition Γ (fun _ => B) y) :
    submoduleInProof_43 Γ fun π x => φ π x = (C π x).analyticAtIdentity (D π) (y π x) :=
  hD.subst (R := fun π x v => φ π x = (C π x).analyticAtIdentity (D π) v) (h.2.pull (((Hom.reflImpl Γ).computableGtToNat explicitBounds_8).ackBound _)) hy

end

theorem valueEqZero_1440 (D : ℕ) : mNePolynomial D (fun _ => 0) = 0 := by simp [mNePolynomial]

theorem fEqAeval (hR : InlCondition) (hP : MvPolynomialDegreeOfCoeffParData) (C : FieldAlgTopParData) (n : ℕ) (hn : C.TotalDegreeTopCondition n) (f : C.K) (D : ℕ)
    (hD : toNatInProof ℂ f + (n + 1) ^ 2 ≤ D) : ∃ y, f = C.analyticAtIdentity D y ∧ aeval C.z (mNePolynomial D fun m => y (false, m)) ≠ 0 := by
  by_cases hf : f = 0
  · refine ⟨fun q : B => if q.1 then 0 else (1 : MvPolynomial (Fin 2) ℂ).coeff
      (Finsupp.equivFunOnFinite.symm ![q.2.1, q.2.2]), ?_⟩
    have h1 : mNePolynomial D (fun m => (1 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = 1 :=
      hP.gEqInl 1 D fun j => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _
    simp only [Bool.false_eq_true, ite_false, ite_true, FieldAlgTopParData.analyticAtIdentity, h1, valueEqZero_1440, map_zero, map_one, zero_div, hf]
    exact ⟨trivial, one_ne_zero⟩
  · obtain ⟨y, hy⟩ := (hR C n hn).2 f D hD
    refine ⟨y, hy, fun h0 => hf ?_⟩
    rw [hy, FieldAlgTopParData.analyticAtIdentity, h0, div_zero]

end IdVarTheory
end Arithmetic.EffectiveFormImpl


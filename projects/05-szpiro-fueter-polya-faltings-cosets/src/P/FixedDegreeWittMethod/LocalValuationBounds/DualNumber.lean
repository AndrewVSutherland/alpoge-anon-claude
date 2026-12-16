module
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticSubmoduleMatrixCondition
public import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
namespace ArithmeticSubmoduleMatrixCondition_24
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core

theorem mvPolynomialEqEvalEval_2 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (polynomialAlgebraicNumbers c (X : ι → MvPolynomial ι ℤ) F) = polynomialAlgebraicNumbers c x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [polynomialAlgebraicNumbers]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F v hF =>
    rw [map_mul, map_mul, map_mul, hF]
    rcases v with g | l <;> simp [polynomialAlgebraicNumbers]

theorem existsSubmoduleDepSubfield (hG : IntermediateFieldAdjoinCondition_8) (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (hn : 0 < n)
    (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (K : ℝ)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) Ω] [CharP Ω p]
      (x : Pt p (σ ⊕ ν) Ω), (aeval x D).coeff 0 ≠ 0 →
      ∃ R ∈ submoduleDep p (fun _ : ζ => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 K, ∃ y : Pt p ζ Ω,
        (∀ w, aeval x D * y w = aeval x (b w)) ∧
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev _ _ y R) :
    ∃ R ∈ submoduleDep p (fun _ : ζ => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 K, SubfieldIsUnitCondition p n D b i Q₀ R := by
  classical
  let A := idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : σ ⊕ ν => n
  let Ω := AlgebraicClosure (FractionRing A)
  let j : A →ₐ[ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p] Ω :=
    (IsScalarTower.toAlgHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) (FractionRing A) Ω).comp
      (IsScalarTower.toAlgHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) A (FractionRing A))
  have hj : Function.Injective j := fun a b hab =>
    IsFractionRing.injective A (FractionRing A) ((algebraMap (FractionRing A) Ω).injective hab)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) Ω).injective p
  by_cases hD : (aeval (Pt.map j.toRingHom (aevalIdentity p _ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))) D).coeff 0 = 0
  · exact ⟨0, zero_mem _, hG p n D b i Q₀ 0 Ω j 0 hn hj (Or.inl hD)⟩
  · obtain ⟨R, hR, y, hy, hq⟩ := h Ω _ hD
    exact ⟨R, hR, hG p n D b i Q₀ R Ω j y hn hj (Or.inr ⟨hy, hq⟩)⟩


theorem mvPolynomialIdentity_32 {p : ℕ} [Fact p.Prime] {K ι κ : Type} [CommRing K] {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ} {S : Type}
    [CommRing S] [Algebra K S] (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) (z : Pt p ι S) (Q : idealMvPowerSeries K naturalInProof_37) :
    ev K dep z (rename (SigDepTheory.elimInrDep_2 φ h) Q) = ev K naturalInProof_37 (fun k => z (φ k)) Q := by
  rw [ev, ev, aeval_rename]
  rfl

abbrev LeadCarrier (σ φ : Type) (M : Option φ → ℕ) : Type := (Σ f : Option φ, Fin (M f)) ⊕ (σ ⊕ Unit)

section Data
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)

def unitsAlgebraMap : γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) := .inr (.inr (.inr (.inl ())))

def mvPolynomialInProof_373 : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ := ∏ f, D' f ^ (N f + 1)

def valuationEqSubring : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ := X unitsAlgebraMap * mvPolynomialInProof_373 D' N

open Classical in
def polynomialMvPolynomial_4 (f : Option φ) : LeadCarrier σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ :=
  Sum.elim (fun s => if s.1 = f then X unitsAlgebraMap * b' s.1 s.2 * D' s.1 * ∏ f' ∈ Finset.univ.erase s.1, D' f' ^ (N f' + 1) else 0)
    fun _ => 0

def dualNumber_2 : LeadCarrier σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun l => valuationEqSubring D' N * X (.inr (.inl l))) fun _ => mvPolynomialInProof_373 D' N)

end Data

section SubgroupCoreConditionCondition
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (c : γ → ℤ)

theorem inrIdentity_32 {S : Type} [CommRing S] (x : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → S) :
    polynomialAlgebraicNumbers c x (valuationEqSubring D' N) = x (.inr (.inr (.inl ()))) * ∏ f, polynomialAlgebraicNumbers c x (D' f) ^ (N f + 1) := by
  simp only [valuationEqSubring, mvPolynomialInProof_373, unitsAlgebraMap, polynomialAlgebraicNumbers, map_mul, map_prod, map_pow, eval₂Hom_X', Sum.elim_inr]

theorem inrNeCoeff {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] [IsDomain Ω] (x : Pt p (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) Ω)
    (h : (polynomialAlgebraicNumbers c x (valuationEqSubring D' N)).coeff 0 ≠ 0) :
    (x (.inr (.inr (.inl ())))).coeff 0 ≠ 0 ∧ ∀ f, (polynomialAlgebraicNumbers c x (D' f)).coeff 0 ≠ 0 := by
  have key : ∀ a : WittVector p Ω, a.coeff 0 = WittVector.constantCoeff a := fun _ => rfl
  rw [inrIdentity_32, key, map_mul, map_prod] at h
  refine ⟨by rw [key]; exact left_ne_zero_of_mul h, fun f => ?_⟩
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) f (Finset.mem_univ f)
  rw [map_pow] at h2
  rw [key]
  exact ne_zero_pow (Nat.succ_ne_zero _) h2

theorem inrGt_12 (hG : IntermediateFieldAdjoinCondition_8) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) (f : Option φ)
    (Q₀ : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (K : ℝ)
    (hprime : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) Ω] [CharP Ω p]
      (x : Pt p (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) Ω) (r : Pt p (Fin (M f)) Ω),
      (polynomialAlgebraicNumbers c x (D' f)).coeff 0 ≠ 0 → (∀ a, polynomialAlgebraicNumbers c x (D' f) ^ N f * r a = polynomialAlgebraicNumbers c x (b' f a)) →
      ∃ R' ∈ submoduleDep p (fun _ : Fin (M f) => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 K,
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (evalEqUniv f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R') :
    ∃ R ∈ submoduleDep p (fun _ : LeadCarrier σ φ M => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 K,
      SubfieldIsUnitCondition p n (polynomialAlgebraicNumbers c X (valuationEqSubring D' N)) (fun w => polynomialAlgebraicNumbers c X (polynomialMvPolynomial_4 D' N M b' f w)) (.inr (.inr (f, .inr (.inr 1)))) Q₀ R := by
  classical
  refine existsSubmoduleDepSubfield hG p n hn _ _ _ Q₀ K ?_
  intro Ω _ _ _ _ x hx
  rw [mvPolynomialEqEvalEval_2] at hx
  obtain ⟨-, hd⟩ := inrNeCoeff D' N c x hx
  have hu : ∀ g, IsUnit (polynomialAlgebraicNumbers c x (D' g)) := fun g => WittVector.isUnit_of_coeff_zero_ne_zero _ (hd g)
  let r : ∀ g, Fin (M g) → WittVector p Ω := fun g a => Ring.inverse (polynomialAlgebraicNumbers c x (D' g)) ^ N g * polynomialAlgebraicNumbers c x (b' g a)
  have hr : ∀ g a, polynomialAlgebraicNumbers c x (D' g) ^ N g * r g a = polynomialAlgebraicNumbers c x (b' g a) := fun g a => by
    simp only [r]
    rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hu g), one_pow, one_mul]
  obtain ⟨R', hR', hq⟩ := hprime Ω x (r f) (hd f) (hr f)
  refine ⟨rename (SigDepTheory.elimInrDep_2 (fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : LeadCarrier σ φ M)) fun _ => rfl) R',
    SigDepTheory.renameMemSubmoduleDep (φ := fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : LeadCarrier σ φ M)) (fun _ => rfl) hR', Sum.elim (fun s => if s.1 = f then r s.1 s.2 else 0) 0, ?_, ?_⟩
  · rintro (⟨g, a⟩ | w)
    · simp only [mvPolynomialEqEvalEval_2, polynomialMvPolynomial_4, Sum.elim_inl]
      split_ifs with hg
      · subst hg
        rw [map_mul, map_mul, map_mul, map_prod, inrIdentity_32, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
        have h1 := hr g a
        simp only [polynomialAlgebraicNumbers] at h1
        simp only [polynomialAlgebraicNumbers, eval₂Hom_X', unitsAlgebraMap, Sum.elim_inr, map_pow]
        rw [← h1]
        ring
      · simp
    · simp [polynomialMvPolynomial_4]
  · rw [mvPolynomialIdentity_32, hq]
    have e : (fun a => (Sum.elim (fun s : Σ g, Fin (M g) => if s.1 = f then r s.1 s.2 else 0) 0
        (Sum.inl ⟨f, a⟩ : LeadCarrier σ φ M) : WittVector p Ω)) = r f := by
      funext a
      simp
    rw [e]
    rfl

theorem dualNumberGt (hG : IntermediateFieldAdjoinCondition_8) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (Q₀ : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (k : ℝ) (hQ : Q₀ ∈ submoduleDep p _ (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 k) :
    ∃ R ∈ submoduleDep p (fun _ : LeadCarrier σ φ M => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (k + 1),
      SubfieldIsUnitCondition p n (polynomialAlgebraicNumbers c X (valuationEqSubring D' N)) (fun w => polynomialAlgebraicNumbers c X (dualNumber_2 D' N M w)) (.inr (.inl ())) Q₀ R := by
  classical
  refine existsSubmoduleDepSubfield hG p n hn _ _ _ Q₀ (k + 1) ?_
  intro Ω _ _ _ _ x hx
  rw [mvPolynomialEqEvalEval_2] at hx
  obtain ⟨hu0, -⟩ := inrNeCoeff D' N c x hx
  have hu := WittVector.isUnit_of_coeff_zero_ne_zero _ hu0
  let v : elimInr fun _ : LeadCarrier σ φ M => n := ⟨(Sum.inr (Sum.inr ()), 0), hn⟩
  refine ⟨rename (SigDepTheory.elimInrDep_2 (fun l : σ => (Sum.inr (Sum.inl l) : LeadCarrier σ φ M)) fun _ => rfl) Q₀ *
    X v ^ p ^ (n - 1), ?_,
    Sum.elim 0 (Sum.elim (fun l => x (.inl l)) fun _ => Ring.inverse (x (.inr (.inr (.inl ()))))), ?_, ?_⟩
  · have e : ((p ^ (n - 1) : ℕ) : ℝ) * ((1 : LeadCarrier σ φ M → ℝ) v.1.1 * natDegreeBound p v) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simp only [natDegreeBound, v, Pi.one_apply, one_mul, Nat.cast_pow]
      field_simp
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : rename (SigDepTheory.elimInrDep_2 (fun l : σ => (Sum.inr (Sum.inl l) : LeadCarrier σ φ M)) fun _ => rfl) Q₀ ∈
        submoduleDep p (fun _ : LeadCarrier σ φ M => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 k :=
      SigDepTheory.renameMemSubmoduleDep (φ := fun l : σ => (Sum.inr (Sum.inl l) : LeadCarrier σ φ M)) (fun _ => rfl) hQ
    have h2 : (X v ^ p ^ (n - 1) : idealMvPowerSeries (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) fun _ : LeadCarrier σ φ M => n) ∈
        submoduleDep p (fun _ : LeadCarrier σ φ M => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (((p ^ (n - 1) : ℕ) : ℝ) * ((1 : LeadCarrier σ φ M → ℝ) v.1.1 * natDegreeBound p v)) :=
      SigDepTheory.qMemSubmoduleDep (SigDepTheory.depMemSubmoduleDep_2 v (p ^ (n - 1)))
    have h := mulMemDep h1 h2
    rwa [e] at h
  · rintro (s | l | w)
    · simp [dualNumber_2]
    · simp only [dualNumber_2, Sum.elim_inr, Sum.elim_inl, mvPolynomialEqEvalEval_2, map_mul]
      simp [polynomialAlgebraicNumbers]
    · simp only [dualNumber_2, Sum.elim_inr]
      rw [mvPolynomialEqEvalEval_2, mvPolynomialEqEvalEval_2, inrIdentity_32, mvPolynomialInProof_373, map_prod]
      simp only [map_pow]
      rw [mul_comm (x _), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · have hinv : (x (.inr (.inr (.inl ())))).coeff 0 * (Ring.inverse (x (.inr (.inr (.inl ()))))).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.mul_inverse_cancel _ hu, WittVector.one_coeff_zero]
    rw [map_mul, map_pow, mvPolynomialIdentity_32, depEqCoeff]
    simp only [v, Sum.elim_inr, Sum.elim_inl]
    rw [← mul_assoc, mul_comm (_ ^ _), mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end SubgroupCoreConditionCondition

section CharZeroIntermediateFieldCondition_23
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (c : γ → ℤ)
  (t : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ)

open Classical in
theorem inlEqPow_3 (hu : t (.inr (.inr (.inl ()))) = 1) (hD : ∀ f, polynomialAlgebraicNumbers c t (D' f) ≠ 0) (f : Option φ)
    (s : Σ g, Fin (M g)) : polynomialAlgebraicNumbers c t (polynomialMvPolynomial_4 D' N M b' f (.inl s)) / polynomialAlgebraicNumbers c t (valuationEqSubring D' N) =
      if s.1 = f then polynomialAlgebraicNumbers c t (b' s.1 s.2) / polynomialAlgebraicNumbers c t (D' s.1) ^ N s.1 else 0 := by
  classical
  simp only [polynomialMvPolynomial_4, Sum.elim_inl]
  split_ifs with h
  · rw [inrIdentity_32, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
    simp only [map_mul, map_prod, map_pow, polynomialAlgebraicNumbers, eval₂Hom_X', unitsAlgebraMap, Sum.elim_inr, hu]
    have h1 : ∏ f' ∈ Finset.univ.erase s.1, (eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun g => (c g : ℚ)) t)) (D' f') ^ (N f' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' _ => pow_ne_zero _ (hD f')
    have h2 := hD s.1
    simp only [polynomialAlgebraicNumbers] at h2
    field_simp
    ring
  · simp

theorem dualNumberEqInl_2 (hd : polynomialAlgebraicNumbers c t (valuationEqSubring D' N) ≠ 0) (l : σ) :
    polynomialAlgebraicNumbers c t (dualNumber_2 D' N M (.inr (.inl l))) / polynomialAlgebraicNumbers c t (valuationEqSubring D' N) = t (.inl l) := by
  simp only [dualNumber_2, Sum.elim_inr, Sum.elim_inl, map_mul]
  rw [mul_div_right_comm, div_self hd, one_mul]
  simp [polynomialAlgebraicNumbers]

theorem dualNumberEqOne (hu : t (.inr (.inr (.inl ()))) = 1) (hd : polynomialAlgebraicNumbers c t (valuationEqSubring D' N) ≠ 0) :
    polynomialAlgebraicNumbers c t (dualNumber_2 D' N M (.inr (.inr ()))) / polynomialAlgebraicNumbers c t (valuationEqSubring D' N) = 1 := by
  have e : polynomialAlgebraicNumbers c t (valuationEqSubring D' N) = polynomialAlgebraicNumbers c t (mvPolynomialInProof_373 D' N) := by
    rw [valuationEqSubring, map_mul]
    simp [polynomialAlgebraicNumbers, unitsAlgebraMap, hu]
  simp only [dualNumber_2, Sum.elim_inr]
  rw [e] at hd ⊢
  exact div_self hd

end CharZeroIntermediateFieldCondition_23

theorem depBound {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Q : idealMvPowerSeries K dep} (h : Q ∈ submoduleDep p dep K ω a) : Q ∈ submoduleDep p dep K ω b :=
  fun _ hm => le_trans (h hm) hab

theorem arithmeticInProof_80 {ι : Type} {k k' Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hk : k ≤ k') (h : CharZeroCondition k Q J F) :
    CharZeroCondition k' Q J F := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.trans hk, h2⟩

theorem aLeExp_3 {a J Q : ℝ} (hQ : 0 < Q) (h : Q * Real.log (max 1 a) ≤ J) : a ≤ Real.exp (J / Q) := by
  have h1 : Real.log (max 1 a) ≤ J / Q := by rw [le_div_iff₀ hQ]; linarith
  calc a ≤ max 1 a := le_max_right _ _
    _ = Real.exp (Real.log (max 1 a)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 h1

end ArithmeticSubmoduleMatrixCondition_24

open ArithmeticSubmoduleMatrixCondition_24 ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.Core in
theorem infinitePlaceMvPolynomial : ArithmeticSubmoduleMatrixCondition_24 := by
  classical
  intro mvPolynomialInProof_1030 ihxInProof onePointData haveILimUnder leMaxRight iffInProof_2 overInProof_24 δ n hn
  obtain ⟨isAdicCompleteIdeal_2, hCNotMemAdjoin⟩ := ihxInProof δ n
  refine ⟨δ * (δ + 1) ^ 4 * (isAdicCompleteIdeal_2 + 1), ?_⟩
  intro γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinitePlaceInProof k hk hWEqPolynomial clsInProof_13
  have hC : ∀ f : Option φ, ∃ (D' : MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ) (M N : ℕ)
      (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ), IsDomainIsUnitCondition (mvPolynomialInProof_151 𝒜 δ f) (isAdicCompleteIdeal_2 * infinitePlaceInProof) (k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k) D' N b :=
    fun f => mvPolynomialInProof_1030 _ _ _ (mvPolynomialInProof_151 𝒜 δ f) _ _ (𝒜.monic.1.map _) fun i => (𝒜.monic.2 _ i).map _
  choose D' M N b' hcert using hC
  have hk₂ : 0 < k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k := Nat.succ_pos _
  have hSubIdentity_3 := fun g : φ => onePointData γ σ ν η ζ φ 𝒜 δ k (isAdicCompleteIdeal_2 * infinitePlaceInProof) (k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k) (M (some g)) (N (some g)) g
    (D' (some g)) (b' (some g)) hk₂ (hcert (some g))
  choose iooCarrier hF using hSubIdentity_3
  obtain ⟨equivRefl, hI⟩ := haveILimUnder γ σ ν η ζ φ 𝒜 δ k (isAdicCompleteIdeal_2 * infinitePlaceInProof) (k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k) (M none) (N none) (D' none) (b' none) hk₂
    (hcert none)
  let mvPolynomialInProof_1039 : Option (Option φ) → LeadCarrier σ φ M → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ := fun o =>
    o.elim (polynomialMvPolynomial_4 D' N M b' none) fun o' => o'.elim (dualNumber_2 D' N M) fun g => polynomialMvPolynomial_4 D' N M b' (some g)
  let optionInProof_3 : Option (Option φ) → ArithmeticSubmoduleMatrixCarrier ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  let mvPolynomialInProof_393 : Option (Option (Option φ) × LeadCarrier σ φ M) → MvPolynomial (γ ⊕ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ)) ℤ := fun o =>
    o.elim (valuationEqSubring D' N) fun w => mvPolynomialInProof_1039 w.1 w.2
  choose codRestrictDual hS using fun i => iffInProof_2 γ (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) (mvPolynomialInProof_393 i)
  set k' := 2 * k + 2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 + ∑ g, iooCarrier g + equivRefl + ∑ i, codRestrictDual i with hk'
  have hInstFintypeNeZero : ∀ g, iooCarrier g ≤ k' := fun g => by
    have := Finset.single_le_sum (f := iooCarrier) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g); omega
  have hkS : ∀ i, codRestrictDual i ≤ k' := fun i => by
    have := Finset.single_le_sum (f := codRestrictDual) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  obtain ⟨κ, hκ⟩ := overInProof_24 σ (ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) (LeadCarrier σ φ M) (Option φ) n k' hn (by omega)
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₀', Q', isIntegralInProof_181⟩ := hκ m
  choose hSInProof_6 IntermediateFieldCondition hS' using fun i => hS i Q'
  refine ⟨J₀' + 2 * k + 2 * Q' * equivRefl + 1 + ∑ i, hSInProof_6 i, 2 * Q' * equivRefl + 1 + ∑ i, IntermediateFieldCondition i, ?_⟩
  intro J c t aInProof_2 hJImpl hc reflInProof_11 intermediateFieldAdjoin_53 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ hMem_20 hWs clsInProof_14 hValuePos_4 hbv hPs hAevalIdentity_9 clsInProof_18 hyv hzvImpl
    hSphereMembership hform
  set SubgroupSubgroupOfCarrier : ℝ := ((2 * Q' * equivRefl + 1 + ∑ i, IntermediateFieldCondition i : ℕ) : ℝ) with equivRefl_14
  have hJ' := hJImpl
  push_cast at hJ'
  have hsJImpl : 0 ≤ ∑ i, (hSInProof_6 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hSMemQ : 0 ≤ ∑ i, (IntermediateFieldCondition i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hDerivativeDistinct : (0 : ℝ) ≤ Q' * equivRefl := by positivity
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have hJ0Impl : 0 ≤ J := by linarith
  have hQ1Impl : 1 ≤ SubgroupSubgroupOfCarrier := by rw [equivRefl_14]; push_cast; linarith
  have hQPos : 0 < SubgroupSubgroupOfCarrier := by linarith
  have hlpImpl : ∀ z : ℤ, 0 ≤ intLogHeight z := fun z => Real.log_nonneg (le_max_left _ _)
  have hcJ : ∀ g, intLogHeight (c g) ≤ J := fun g => le_trans (le_mul_of_one_le_left (hlpImpl _) hQ1Impl) (hc g)
  have hAddLeS : ∀ i, (IntermediateFieldCondition i : ℝ) ≤ SubgroupSubgroupOfCarrier := fun i => by
    rw [equivRefl_14]
    exact_mod_cast (by have := Finset.single_le_sum (f := IntermediateFieldCondition) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega)
  have hJSubsetIci : ∀ i, (hSInProof_6 i : ℝ) ≤ J := fun i => by
    have := Finset.single_le_sum (f := fun i => (hSInProof_6 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have hcSImpl : ∀ i g, (IntermediateFieldCondition i : ℝ) * intLogHeight (c g) ≤ J := fun i g => (mul_le_mul_of_nonneg_right (hAddLeS i) (hlpImpl _)).trans (hc g)
  have hEvalGtElim : AlgNumberFieldDegPadicValNatData 𝒜 δ k J c t L ϑ := ⟨⟨hWEqPolynomial, clsInProof_13⟩, ⟨hJ1, hcJ, intermediateFieldAdjoin_53⟩, ⟨reflInProof_11, hD0, hsep⟩, ⟨hMem_20, hWs, clsInProof_14, hValuePos_4⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w hEvalGtElim
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      hAevalIdentity_9) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact clsInProof_18 q hq')
  choose SubmoduleCondition_22 hLogHeightIdentity_2 hYne hValuationIdentityIdentity_7 hAlgebraMapEqBy_12 using hY
  set h := J / SubgroupSubgroupOfCarrier with hh
  have listHeightLog : 0 ≤ h := div_nonneg hJ0Impl hQPos.le
  obtain ⟨DepMatrixCarrier, hCls_8, hCls_7, hCls_5, hCls_6⟩ := hI J c t L ϑ τ h hEvalGtElim listHeightLog (fun i => aLeExp_3 hQPos (hyv i))
    (fun i => aLeExp_3 hQPos (hzvImpl i))
  let t' : σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim DepMatrixCarrier SubmoduleCondition_22 s.2))
  have hOrderIdentity : t' ∘ toLexIdentity = t := by funext l; rcases l with l | l <;> rfl
  have hPowEqBy_92 : ∀ f, polynomialAlgebraicNumbers c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (hCls_6 t' hOrderIdentity fun _ => rfl).1
    | some g => exact (hAlgebraMapEqBy_12 g t' hOrderIdentity fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) ≠ 0 := by
    rw [inrIdentity_32, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (hPowEqBy_92 f)
  have hWpos : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at hValuePos_4
      simp [subInProof_4] at hValuePos_4
    · exact h0
  have hkkImpl : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine isIntegralInProof_181 J t' (polynomialAlgebraicNumbers c X (valuationEqSubring D' N)) (fun o w => polynomialAlgebraicNumbers c X (mvPolynomialInProof_1039 o w)) optionInProof_3
    (fun q => if q ∈ Ps then some (cls q) else none) aInProof_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (intermediateFieldAdjoin_53 (.inl l)).trans (mul_le_mul_of_nonneg_right hkkImpl hJ0Impl)
    · exact (intermediateFieldAdjoin_53 (.inr l)).trans (mul_le_mul_of_nonneg_right hkkImpl hJ0Impl)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (hCls_8 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : equivRefl ≤ k')) hJ0Impl)
    · exact (hLogHeightIdentity_2 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hInstFintypeNeZero g) hJ0Impl)
  · exact arithmeticInProof_80 (hkS none) (hS' none J c (hJSubsetIci _) (hcSImpl _))
  · intro o w'
    exact arithmeticInProof_80 (hkS (some (o, w'))) (hS' (some (o, w')) J c (hJSubsetIci _) (hcSImpl _))
  · rw [mvPolynomialEqEvalEval_2]
    exact hden
  · rintro (_ | _ | g)
    · exact hCls_7
    · exact one_ne_zero
    · exact hYne g
  · intro q w'
    rw [mvPolynomialEqEvalEval_2, mvPolynomialEqEvalEval_2]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' (polynomialMvPolynomial_4 D' N M b' (some (cls q)) (.inl s)) / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N))
        rw [inlEqPow_3 D' N M b' c t' hu hPowEqBy_92]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hAlgebraMapEqBy_12 (cls q) t' hOrderIdentity fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' (dualNumber_2 D' N M (.inr (.inl l))) / _)
        rw [dualNumberEqInl_2 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (polynomialAlgebraicNumbers c t' (dualNumber_2 D' N M (.inr (.inr ()))) / _)
        rw [dualNumberEqOne D' N M c t' hu hden]
        simp
  · have hEquivReflIdentity : 2 * ((Q' : ℝ) * equivRefl) ≤ SubgroupSubgroupOfCarrier := by rw [equivRefl_14]; push_cast; linarith
    have e2 : h * SubgroupSubgroupOfCarrier = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (equivRefl * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left hEquivReflIdentity listHeightLog]
    intro w'
    rw [mvPolynomialEqEvalEval_2, mvPolynomialEqEvalEval_2]
    have hbound : |((polynomialAlgebraicNumbers c t' (mvPolynomialInProof_1039 none w') / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)| ≤ Real.exp (equivRefl * (h + 1)) := by
      rcases w' with s | l
      · show |((polynomialAlgebraicNumbers c t' (polynomialMvPolynomial_4 D' N M b' none (.inl   s)) / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)| ≤ _
        rw [inlEqPow_3 D' N M b' c t' hu hPowEqBy_92]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (hCls_6 t' hOrderIdentity fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((polynomialAlgebraicNumbers c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((polynomialAlgebraicNumbers c t' (mvPolynomialInProof_1039 none w')      / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)| ≤ Real.exp (equivRefl * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((polynomialAlgebraicNumbers c t'          (mvPolynomialInProof_1039 none w') / polynomialAlgebraicNumbers c t' (valuationEqSubring D' N) : ℚ) : ℝ)|)
        ≤ Q' * (equivRefl * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (equivRefl * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (optionInProof_3 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (SubmoduleCondition_22 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have htermImpl : ∀ q ∈ Ps, (pMemIdeal (w q) q (𝒜.toSubmoduleAlg c t ϑ (cls q)) - 1 -
        if 𝒜.multiplicityLeMul (cls q) then ((δ * (δ + 1) ^ 4 * (isAdicCompleteIdeal_2 + 1) : ℕ) : ℝ) * (infinitePlaceInProof + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (SubmoduleCondition_22 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := hValuationIdentityIdentity_7 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (ofRealIdentity_2 δ (𝒜.multiplicityLeMul (cls q)) : ℝ) * (((isAdicCompleteIdeal_2 * infinitePlaceInProof : ℕ) : ℝ) + 1) ≤
          if 𝒜.multiplicityLeMul (cls q) then ((δ * (δ + 1) ^ 4 * (isAdicCompleteIdeal_2 + 1) : ℕ) : ℝ) * (infinitePlaceInProof + 1) else 0 := by
        unfold ofRealIdentity_2
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ isAdicCompleteIdeal_2 := Nat.cast_nonneg _
          have hValueNonneg_22 : (0 : ℝ) ≤ infinitePlaceInProof := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd hValueNonneg_22]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum htermImpl
    have hInfEqNormPosIff : 0 < ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have hLamIdentity : 0 < |(DepMatrixCarrier (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast hCls_7)
    have differentiableOnEqExp : Real.log |(DepMatrixCarrier (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero hInfEqNormPosIff.ne']
      exact Real.log_le_log hLamIdentity hCls_5
    have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
    have hk2Impl : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have hJLeLog : 2 * (k : ℝ) ≤ J := by linarith
    have hdivImpl : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left hJ0Impl (by positivity) hk2Impl
    have hExpBound_9 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((DepMatrixCarrier (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right hkkImpl hJ0Impl)
  · intro p _ hp hPDvdM
    obtain ⟨Q₀, R, hAevalGtElim, realInProof_53, hR⟩ := hform p (by omega) hPDvdM
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) Ω] [CharP Ω p]
        (x : Pt p (σ ⊕ ArithmeticSubmoduleMatrixCarrier ν ζ φ δ) Ω) (r : Pt p (Fin (M f)) Ω), (polynomialAlgebraicNumbers c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, polynomialAlgebraicNumbers c x (D' f) ^ N f * r a = polynomialAlgebraicNumbers c x (b' f a)) →
        ∃ R' ∈ submoduleDep p (fun _ : Fin (M f) => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 ((2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (evalEqUniv f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => hCNotMemAdjoin γ σ ν η ζ φ 𝒜 infinitePlaceInProof k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn hWpos (fun i => clsInProof_13 _ i) (hcert f) reflInProof_11 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have hAevalIdentity_7 : ∀ o : Option (Option φ), ∃ R' ∈ submoduleDep p (fun _ : LeadCarrier σ φ M => n) (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p) 1 (k' : ℝ),
        SubfieldIsUnitCondition p n (polynomialAlgebraicNumbers c X (valuationEqSubring D' N)) (fun w => polynomialAlgebraicNumbers c X (mvPolynomialInProof_1039 o w)) (optionInProof_3 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := inrGt_12 D' N M b' c leMaxRight n hn none Q₀ _ (hprime none)
        exact ⟨R', depBound hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := dualNumberGt D' N M c leMaxRight n hn Q₀ k realInProof_53
        exact ⟨R', depBound hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := inrGt_12 D' N M b' c leMaxRight n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', depBound hK1 h1, h2⟩
    choose clsInProof_19 clsInProof_17 using hAevalIdentity_7
    exact ⟨Q₀, clsInProof_19, hAevalGtElim, depBound hkkImpl realInProof_53, clsInProof_17⟩

end Arithmetic.WittVectorMethod.Loc

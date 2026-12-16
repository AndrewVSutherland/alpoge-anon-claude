module
public import P.EffectiveHeightBounds.PrimrecPolynomials.ComputableComputableCondition
public import P.EffectiveHeightBounds.PrimrecPolynomials.IsPoint
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver
public import P.EffectiveHeightBounds.PrimrecPolynomials.Coeff
public import P.EffectiveHeightBounds.PrimrecPolynomials.FinsetSumDerivationApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic Arithmetic.AbelianHeights.LeibnizPowGhostComponentTheory

section ValuationSubringSurjectiveCondition

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : DependentEqnMvPolynomialDependent ι)

private def coeffInProof_19 (i : V.dependent) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) :=
  rangeFactorial_11 p (derivationSubfield p V i) (mvPolynomialSubfield_5 p V.Δ) ((V.evalEqZero_4 p i).coeff 0) F

private def foldrCoeff (L : List V.dependent) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2) :=
  L.foldr (coeffInProof_19 p V) F

private def degreeBoundImpl : ℕ :=
  ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) + V.Δ.totalDegree +
    (Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (mvPolynomialInProof_315 V li.1 li.2).totalDegree

private theorem eqnLeDegreeBound (i : V.dependent) : (V.eqn i).totalDegree ≤ degreeBoundImpl V := by
  have := Finset.le_sup (f := fun i : V.dependent => (V.eqn i).totalDegree) (Finset.mem_univ i)
  unfold degreeBoundImpl
  omega

private theorem totalDegreeLeDegreeBound_2 : V.Δ.totalDegree ≤ degreeBoundImpl V := by
  unfold degreeBoundImpl
  omega

private theorem totalDegreeLeDegreeBound (l i : V.dependent) :
    (mvPolynomialInProof_315 V l i).totalDegree ≤ degreeBoundImpl V := by
  have := Finset.le_sup (f := fun li : V.dependent × V.dependent =>
    (mvPolynomialInProof_315 V li.1 li.2).totalDegree) (Finset.mem_univ (l, i))
  unfold degreeBoundImpl
  simp only at this
  omega

omit [DecidableEq ι] in
private theorem qMemDep_6 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω γ ≤ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem powEqZero_10 (i : V.dependent) (s : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    derivationSubfield p V i (s ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

private theorem degreeBoundMembership {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) :
    (∀ a x, x ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω a →
      derivationSubfield p V i x ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω
        (a + (degreeBoundImpl V : ℝ) / p)) ∧
    mvPolynomialSubfield_5 p V.Δ ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω ((degreeBoundImpl V : ℝ) / p) ∧
    (V.evalEqZero_4 p i).coeff 0 ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω
      ((degreeBoundImpl V : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun a x hx => derivationSubfieldMemSubmoduleDep p V hω i
    (fun l => totalDegreeLeDegreeBound V l i) hx, ?_, ?_⟩
  · exact qMemDep_6 p
      (div_le_div_of_nonneg_right (by exact_mod_cast totalDegreeLeDegreeBound_2 V) hp.le)
      (submoduleDepMembership_6 p hω V.Δ)
  · rw [coeffEqMvPolynomial_3]
    exact qMemDep_6 p
      (div_le_div_of_nonneg_right (by exact_mod_cast eqnLeDegreeBound V i) hp.le)
      (submoduleDepMembership_6 p hω (V.eqn i))

private theorem coeffLeCard (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) = ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
    ring
  have e2 : ((p - 1 : ℕ) : ℝ) * (D / p + D / p) = ((p - 1 : ℕ) : ℝ) / p * (2 * D) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

private theorem coeffMemDegreeBound {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent)
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω d) :
    coeffInProof_19 p V i F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω (d + 4 * degreeBoundImpl V) := by
  obtain ⟨hE, hδ, hρ⟩ := degreeBoundMembership p V hω i
  have hD : (0 : ℝ) ≤ (degreeBoundImpl V : ℝ) / p := by positivity
  exact qMemDep_6 p (coeffLeCard p d _ (Nat.cast_nonneg _)).1
    (rangeFactorialMemAdd (p := p) (E := derivationSubfield p V i) (δ₀ := mvPolynomialSubfield_5 p V.Δ)
      (ρ := (V.evalEqZero_4 p i).coeff 0) (filterPadicAlgCl := fun γ => submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω γ)
      (fun _ _ _ _ hx hy => mulMemDep hx hy) (fun _ _ h => qMemDep_6 p h) hD hD hD hδ hρ hE hF)

private theorem foldrCoeffMemDegreeBound {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (L : List V.dependent)
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω d) :
    foldrCoeff p V L F ∈
      submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω (d + L.length * (4 * degreeBoundImpl V)) := by
  induction L with
  | nil => simpa [foldrCoeff] using hF
  | cons i L ih =>
    refine qMemDep_6 p (le_of_eq ?_) (coeffMemDegreeBound p V hω i ih)
    simp only [List.length_cons]
    push_cast
    ring

private theorem foldrCoeffIdentity (L : List V.dependent) (F G : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    foldrCoeff p V L (F + G) = foldrCoeff p V L F + foldrCoeff p V L G := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [foldrCoeff, List.foldr_cons] at ih ⊢
    rw [ih]
    exact rangeFactorialIdentity_3 _ _ _ _ _ _

private theorem foldrCoeffIdentity_2 (L : List V.dependent) {s : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hs : ∀ i, derivationSubfield p V i s = 0) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    foldrCoeff p V L (s * F) = s * foldrCoeff p V L F := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [foldrCoeff, List.foldr_cons] at ih ⊢
    rw [ih]
    exact rangeFactorialIdentity_2 _ _ _ _ (hs i) _

private theorem foldrCoeffEqEval (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0)
    (L : List V.dependent) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) (foldrCoeff p V L F) =
      (eval z V.Δ : ResidueGeometry.PrimeFieldClosure p) ^ (2 * (p - 1) * L.length) *
        ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) F := by
  induction L with
  | nil => simp [foldrCoeff]
  | cons i L ih =>
    simp only [foldrCoeff, List.foldr_cons] at ih ⊢
    rw [coeffInProof_19, rangeFactorialEqPow p _ _ _ (Fact.out : p.Prime).pos, ih, subfieldEqEval]
    · rw [List.length_cons]
      ring
    · rw [coeffEqMvPolynomial_3, subfieldEqEval, hz, Int.cast_zero]

private def DependentCondition_2 (L : List V.dependent) (d : ℝ) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) :
    Prop :=
  ∃ A B C : V.dependent → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2),
    (∀ i, A i ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 d ∧
      B i ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 d ∧
        C i ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 d) ∧
    (∀ i ∈ L, A i = 0) ∧
    F = ∑ i, ((V.evalEqZero_4 p i).coeff 0 * A i +
      ((V.evalEqZero_4 p i).coeff 1 * B i + (V.evalEqZero_4 p i).coeff 0 ^ p * C i))

private theorem coeffEqZero_23 (i : V.dependent) : coeffInProof_19 p V i 0 = 0 := by
  unfold coeffInProof_19
  simpa using rangeFactorialIdentity_2 p (derivationSubfield p V i) (mvPolynomialSubfield_5 p V.Δ)
    ((V.evalEqZero_4 p i).coeff 0) (s := 0) (map_zero _) 0

private theorem dependentConditionDegreeBound_2 (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} (h : DependentCondition_2 p V L d F) :
    DependentCondition_2 p V (i :: L) (d + 4 * degreeBoundImpl V) (coeffInProof_19 p V i F) := by
  obtain ⟨A, B, C, hdegImpl, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := degreeBoundMembership p V h1 i
  have hD : (0 : ℝ) ≤ (degreeBoundImpl V : ℝ) / p := by positivity
  have existsSmall := coeffLeCard p d _ (Nat.cast_nonneg (degreeBoundImpl V))
  have hmul : ∀ a b x y, x ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 a →
      y ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 b →
        x * y ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (a + b) := fun _ _ _ _ hx hy => mulMemDep hx hy
  have hEqInProof_46 : derivationSubfield p V i ((V.evalEqZero_4 p i).coeff 0) = mvPolynomialSubfield_5 p V.Δ := by
    simp [derivationSubfieldIdentity]
  have hCoeffIdentity_24 : derivationSubfield p V i ((V.evalEqZero_4 p i).coeff 1) =
      -((V.evalEqZero_4 p i).coeff 0 ^ (p - 1) * mvPolynomialSubfield_5 p V.Δ) := by
    simp [derivationSubfieldEqCoeff]
  obtain ⟨Y, hY, hYEqInl⟩ := rangeFactorialIdentity (p := p) (E := derivationSubfield p V i)
    (δ₀ := mvPolynomialSubfield_5 p V.Δ) (ρ := (V.evalEqZero_4 p i).coeff 0) (ρ₁ := (V.evalEqZero_4 p i).coeff 1)
    (filterPadicAlgCl := fun γ => submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 γ) hEqInProof_46 hCoeffIdentity_24
    hmul (fun _ _ h => qMemDep_6 p h) hD hD hD hδ hρ hE (hdegImpl i).2.1
  obtain ⟨Z, hZImpl⟩ : ∃ Z : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2), Z = -((((p - 1).factorial :
      ResidueGeometry.PrimeFieldClosure p)⁻¹) •
    ((-1) ^ p * coeffImpl (derivationSubfield p V i) (mvPolynomialSubfield_5 p V.Δ) (p - 1) (A i))) := ⟨_, rfl⟩
  have hZmem : Z ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (d + 4 * degreeBoundImpl V) := by
    have hc := coeffMemMvPolynomial (E := derivationSubfield p V i) (δ₀ := mvPolynomialSubfield_5 p V.Δ)
      (filterPadicAlgCl := fun γ => submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 γ) hmul
      (fun _ _ h => qMemDep_6 p h) hδ hE (hdegImpl i).1 (p - 1)
    have hc' := qMemDep_6 p existsSmall.2 hc
    rw [hZImpl]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rcases neg_one_pow_eq_or (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)) p with h | h <;> rw [h]
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact Submodule.neg_mem _ hc'
  refine ⟨fun j => if j = i then 0 else coeffInProof_19 p V i (A j), fun j => coeffInProof_19 p V i (B j),
    fun j => coeffInProof_19 p V i (C j) + if j = i then Z + Y else 0, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact coeffMemDegreeBound p V h1 i (hdegImpl j).1
  · exact coeffMemDegreeBound p V h1 i (hdegImpl j).2.1
  · refine Submodule.add_mem _ (coeffMemDegreeBound p V h1 i (hdegImpl j).2.2) ?_
    split_ifs
    · exact Submodule.add_mem _ hZmem (qMemDep_6 p existsSmall.1 hY)
    · exact Submodule.zero_mem _
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · simp only [hL j hj, ite_eq_left_iff]
      intro _
      exact coeffEqZero_23 p V i
  · unfold coeffInProof_19
    rw [rangeFactorialIdentity_4]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rangeFactorialIdentity_3, rangeFactorialIdentity_3, rangeFactorialIdentity_2 _ _ _ _ (powEqZero_10 p V i _)]
    by_cases hji : j = i
    · subst hji
      rw [rangeFactorialEqFactorial p _ _ _ (Fact.out : p.Prime) hEqInProof_46, hYEqInl]
      simp only [↓reduceIte]
      rw [← hZImpl]
      ring
    · have h0 : derivationSubfield p V i ((V.evalEqZero_4 p j).coeff 0) = 0 := by
        simp [derivationSubfieldIdentity, Ne.symm hji]
      have h1Impl : derivationSubfield p V i ((V.evalEqZero_4 p j).coeff 1) = 0 := by
        simp [derivationSubfieldEqCoeff, Ne.symm hji]
      rw [rangeFactorialIdentity_2 _ _ _ _ h0, rangeFactorialIdentity_2 _ _ _ _ h1Impl]
      simp only [hji, ↓reduceIte, add_zero]

private theorem dependentConditionDegreeBound (L L' : List V.dependent) {d : ℝ}
    {F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2)} (h : DependentCondition_2 p V L' d F) :
    DependentCondition_2 p V (L ++ L') (d + L.length * (4 * degreeBoundImpl V)) (foldrCoeff p V L F) := by
  induction L with
  | nil => simpa [foldrCoeff] using h
  | cons i L ih =>
    have := dependentConditionDegreeBound_2 p V i ih
    simp only [foldrCoeff, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (degreeBoundImpl V : ℝ)) =
      d + L.length * (4 * degreeBoundImpl V) + 4 * degreeBoundImpl V by push_cast; ring]
    exact this

end ValuationSubringSurjectiveCondition

private theorem depMembership_4 {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω 1 := by
  classical
  rw [depIdentity_4]
  simpa using depthMemSubmoduleDep p hω u 1

private theorem coeffMembership_7 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (V : DependentEqnMvPolynomialDependent ι) {k' : ℕ} (hk : 1 ≤ k') (i : V.dependent) :
    (V.evalEqZero_4 p i).coeff 1 ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) 2 k' (V.evalEqZero_4 p) ∧
      (V.evalEqZero_4 p i).coeff 0 ^ p ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) 2 k' (V.evalEqZero_4 p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hMinpolyIdentity_2 : asIdealEqP p 1 (Finsupp.single (depthInProof_5 i) 1) = 1 := by
    simp [asIdealEqP, Finsupp.weight_single, depthEqOne]
  have hDegreeOfIdentity : asIdealEqP p 1 (Finsupp.single (depthInProof_2 i) p) = 1 := by
    simp [asIdealEqP, Finsupp.weight_single, elimInrEqPow_2, hp0]
  have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
  refine ⟨Submodule.mem_map.2 ⟨X (depthInProof_5 i), Submodule.mem_inf.2 ⟨depIffSupport_3.2 ?_, depIffSupport.2 ?_⟩, ?_⟩,
    Submodule.mem_map.2 ⟨X (depthInProof_2 i) ^ p, Submodule.mem_inf.2 ⟨depIffSupport_3.2 ?_, depIffSupport.2 ?_⟩, ?_⟩⟩
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, hMinpolyIdentity_2]
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, hMinpolyIdentity_2]
    exact hk'
  · change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : V.dependent => 2) (V.evalEqZero_4 p) (X (depthInProof_5 i)) = _
    unfold ev
    rw [aeval_X]
    rfl
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, hDegreeOfIdentity]
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, hDegreeOfIdentity]
    exact hk'
  · change ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : V.dependent => 2) (V.evalEqZero_4 p)
      (X (depthInProof_2 i) ^ p) = _
    unfold ev
    rw [map_pow, aeval_X]
    rfl

private theorem valueNeZero_323 {ι : Type} [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)
    (k T k₁ a p : ℕ) [Fact p.Prime] (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (u : ι) (γ : ℝ)
    (P R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
    (B : V.dependent → Fin 2 → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => 2))
    (coneInProof_46 : P ∈ submoduleDep p _ _ 1 k) (aevalCoeff_5 : R ∈ submoduleDep p _ _ 1 k) (hPMemSubmoduleDep : P ∈ submoduleDep p _ _ τ γ)
    (hB : ∀ i j, B i j ∈ submoduleDep p _ _ 1 k₁)
    (hrel : V.subfieldInProof_11 p ^ T * (P - grpOver p _ _ (X u) * R) =
      ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j)
    (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0) (integerInProof_26 : ¬ (p : ℤ) ∣ eval z V.Δ)
    (hPz : ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P ≠ 0) :
    ∃ P' ∈ null p (ResidueGeometry.PrimeFieldClosure p) 2 (T * degreeBoundImpl V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * degreeBoundImpl V) + 1) (V.evalEqZero_4 p) τ
        (fun _ => a * γ +
          ((T * degreeBoundImpl V + Fintype.card V.dependent * (4 * degreeBoundImpl V) : ℕ) : ℝ))
        (fun _ (_ : Unit) => grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a) 1,
      ev (ResidueGeometry.PrimeFieldClosure p) _ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) z) P' ≠ 0 := by
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨L, hLdef⟩ : ∃ L : List V.dependent, L = (Finset.univ : Finset V.dependent).toList :=
    ⟨_, rfl⟩
  have hCardIdentity_62 : (L.length : ℝ) = Fintype.card V.dependent := by
    rw [hLdef, Finset.length_toList]
    rfl
  have boundedDegree_143 : ∀ {ω : ι → ℝ}, (∀ l, 0 ≤ ω l ∧ ω l ≤ 1) →
      V.subfieldInProof_11 p ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) ω (degreeBoundImpl V) := by
    intro ω hω
    rw [subfieldEqMvPolynomial]
    refine qMemDep_6 p ?_ (powMemDep (submoduleDepMembership_6 p hω V.Δ) p)
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree := by field_simp
    rw [e]
    exact_mod_cast totalDegreeLeDegreeBound_2 V
  have hkill : ∀ i, derivationSubfield p V i (grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a) = 0 := by
    intro i
    rw [depIdentity_4, ← pow_mul, mul_comm, pow_mul]
    exact powEqZero_10 p V i _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.range a,
      P ^ m * (grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) * R) ^ (a - 1 - m) := ⟨_, rfl⟩
  have hdecompImpl : V.subfieldInProof_11 p ^ T * P ^ a =
      grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a * (V.subfieldInProof_11 p ^ T * R ^ a) +
        S * ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j := by
    have hg := geom_sum₂_mul P (grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) * R) a
    rw [← hS] at hg
    rw [← hrel]
    linear_combination (-(V.subfieldInProof_11 p ^ T)) * hg
  have hSubmoduleDepEqBy_9 : S ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (a * (k + 1)) := by
    rw [hS]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m < a := Finset.mem_range.1 hm
    have hP1 : P ∈ submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (k + 1) :=
      qMemDep_6 p (by linarith) coneInProof_46
    have hxR : grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) * R ∈
        submoduleDep p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (k + 1) :=
      qMemDep_6 p (by linarith) (mulMemDep (depMembership_4 p h1 u) aevalCoeff_5)
    refine qMemDep_6 p ?_ (mulMemDep (powMemDep hP1 m) (powMemDep hxR (a - 1 - m)))
    have hsum : ((m : ℕ) : ℝ) + ((a - 1 - m : ℕ) : ℝ) ≤ a := by
      exact_mod_cast (by omega : m + (a - 1 - m) ≤ a)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hk]
  have hstart : DependentCondition_2 p V [] (a * (k + 1) + k₁) (S * ∑ i, ∑ j, B i j * (V.evalEqZero_4 p i).coeff j) := by
    refine ⟨fun i => S * B i 0, fun i => S * B i 1, fun _ => 0,
      fun i => ⟨mulMemDep hSubmoduleDepEqBy_9 (hB i 0), mulMemDep hSubmoduleDepEqBy_9 (hB i 1), Submodule.zero_mem _⟩,
      fun i hi => by simp at hi, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [e0, e1]
    ring
  obtain ⟨A', B', C', hdegImpl, hA0Impl, hfin⟩ := dependentConditionDegreeBound p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => hA0Impl i (by simp [hLdef])
  have hFoldrCoeffIdentity : foldrCoeff p V L (V.subfieldInProof_11 p ^ T * P ^ a) =
      grpOver p (fun _ : ι => 2) (ResidueGeometry.PrimeFieldClosure p) (X u) ^ a * foldrCoeff p V L (V.subfieldInProof_11 p ^ T * R ^ a) +
        ∑ i, ((V.evalEqZero_4 p i).coeff 1 * B' i + (V.evalEqZero_4 p i).coeff 0 ^ p * C' i) := by
    rw [hdecompImpl, foldrCoeffIdentity, foldrCoeffIdentity_2 p V L hkill, hfin]
    simp [hA]
  have hk : 1 ≤ T * degreeBoundImpl V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * degreeBoundImpl V) + 1 := by omega
  have hbound : ∀ x : ℝ, x ≤ a * (k + 1) + k₁ + T * degreeBoundImpl V →
      x + L.length * (4 * degreeBoundImpl V) ≤ ((T * degreeBoundImpl V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * degreeBoundImpl V) + 1 : ℕ) : ℝ) := by
    intro x hx
    rw [hCardIdentity_62]
    push_cast
    linarith
  have hak : (a : ℝ) * k ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hRangeEqBy : (0 : ℝ) ≤ T * degreeBoundImpl V := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  have hCastRingHomEqTotalDegree := foldrCoeffMemDegreeBound p V h1 L (mulMemDep (powMemDep (boundedDegree_143 h1) T) (powMemDep coneInProof_46 a))
  have hMinpolyIdentity_8 := foldrCoeffMemDegreeBound p V h1 L (mulMemDep (powMemDep (boundedDegree_143 h1) T) (powMemDep aevalCoeff_5 a))
  have hwt := foldrCoeffMemDegreeBound p V hτ L (mulMemDep (powMemDep (boundedDegree_143 hτ) T) (powMemDep hPMemSubmoduleDep a))
  refine ⟨foldrCoeff p V L (V.subfieldInProof_11 p ^ T * P ^ a), ?_, ?_⟩
  · refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
      ⟨qMemDep_6 p (hbound _ (by linarith)) hCastRingHomEqTotalDegree, qMemDep_6 p (le_of_eq ?_) hwt⟩,
      Submodule.mem_iInf _ |>.2 fun _ => ?_⟩)
    · rw [hCardIdentity_62]
      push_cast
      ring
    · rw [hFoldrCoeffIdentity]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (qMemDep_6 p (hbound _ (by linarith)) hMinpolyIdentity_8)) (Submodule.sum_mem _ fun i _ => ?_)
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coeffMembership_7 p V hk i).1))
        (qMemDep_6 p (hbound _ (by linarith)) (hdegImpl i).2.1))
        (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coeffMembership_7 p V hk i).2))
        (qMemDep_6 p (hbound _ (by linarith)) (hdegImpl i).2.2))
  · rw [foldrCoeffEqEval p V z hz, map_mul, map_pow, map_pow, subfieldEqMvPolynomial, map_pow, subfieldEqEval]
    have hValueNonneg_26 : (eval z V.Δ : ResidueGeometry.PrimeFieldClosure p) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff (ResidueGeometry.PrimeFieldClosure p) p]
      exact integerInProof_26
    exact mul_ne_zero (pow_ne_zero _ hValueNonneg_26)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hValueNonneg_26)) (pow_ne_zero _ hPz))


private theorem pderivEqZero {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

private theorem detLeCard_2 {n σ : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * d := by simp

private def arithmeticAbelianHeights_308 (N : ℕ) : ℕ := 3 * N + N * N

private def arithmeticAbelianHeights_304 (N : ℕ) : ℕ := N * arithmeticAbelianHeights_308 N + N * (4 * arithmeticAbelianHeights_308 N)

private def arithmeticAbelianHeights_315 (N a : ℕ) : ℕ := a * (N + 1) + (arithmeticAbelianHeights_304 N + N + 1)

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : DependentEqnMvPolynomialDependent ι)

private theorem cardLeN_5 {N : ℕ} (hV : V.CardEqnCondition N) :
    Fintype.card V.dependent ≤ N := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans hV.1

private theorem totalDegreeLeAdd_13 {N : ℕ} (hV : V.CardEqnCondition N) (hΔ : V.Δ ≠ 0)
    (l i : V.dependent) : (mvPolynomialInProof_315 V l i).totalDegree ≤ N + N * N := by
  have hc : V.Δ = (matrixDependent V).det * mvPolynomialInProof_378 V := Classical.choose_spec V.hMatrixDivisibility
  have hdetImpl : (matrixDependent V).det ≠ 0 := fun h => hΔ (by rw [hc, h, zero_mul])
  have hValuedStrictBound : mvPolynomialInProof_378 V ≠ 0 := fun h => hΔ (by rw [hc, h, mul_zero])
  have h1 : (mvPolynomialInProof_378 V).totalDegree ≤ N := by
    have e := totalDegree_mul_of_isDomain hdetImpl hValuedStrictBound
    rw [← hc] at e
    have := hV.2.2.1
    omega
  have h2 : ((matrixDependent V).adjugate l i).totalDegree ≤ N * N := by
    rw [Matrix.adjugate_apply]
    refine (detLeCard_2 _ (d := N) fun r c => ?_).trans
      (Nat.mul_le_mul_right N (cardLeN_5 V hV))
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (pderivEqZero _ _).trans (hV.2.1 r).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem logBound_168 {N : ℕ} (hV : V.CardEqnCondition N) (hΔ : V.Δ ≠ 0) :
    degreeBoundImpl V ≤ arithmeticAbelianHeights_308 N := by
  have h1 : ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) ≤ N :=
    Finset.sup_le fun i _ => (hV.2.1 i).1
  have h3 : ((Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (mvPolynomialInProof_315 V li.1 li.2).totalDegree) ≤ N + N * N :=
    Finset.sup_le fun li _ => totalDegreeLeAdd_13 V hV hΔ li.1 li.2
  have h2 := hV.2.2.1
  unfold degreeBoundImpl arithmeticAbelianHeights_308
  omega

end Size

private theorem nullBound (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hle : ∀ {ω : ι → ℝ} {c c' : ℝ}, c ≤ c' →
        submoduleDep p (fun _ : ι => n) K ω c ≤ submoduleDep p (fun _ : ι => n) K ω c' :=
      fun h _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h
    have hk' : submoduleDep p (fun _ : ι => n) K 1 k ≤ submoduleDep p (fun _ : ι => n) K 1 k' :=
      hle (by exact_mod_cast hk)
    have h0 : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := by
      unfold submoduleInProof_15
      exact Submodule.map_mono (inf_le_inf_left _
        fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans (by exact_mod_cast hk))
    have ih := nullBound p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (hle (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem primrecInProof_70 : Primrec arithmeticAbelianHeights_308 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.nat_mul.comp Primrec.id Primrec.id)

private theorem primrecInProof_83 : Primrec arithmeticAbelianHeights_304 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id primrecInProof_70)
    (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 4) primrecInProof_70))

private theorem primrecInProof_55 : Primrec₂ arithmeticAbelianHeights_315 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_add.comp (primrecInProof_83.comp Primrec.fst) Primrec.fst))

theorem computableCondition_82 : ComputableCondition_107 := by
  refine ⟨arithmeticAbelianHeights_304, fun _ => 0, arithmeticAbelianHeights_315, primrecInProof_83.to_comp, Computable.const 0,
    primrecInProof_55.to_comp, ?_⟩
  intro ι _ _ V N k T k₁ hV hk hT hk₁ a _ p _ _ τ hτ u γ P R B coneInProof_46 aevalCoeff_5 hPMemSubmoduleDep hB hrel z hz integerInProof_26 hPz
  have hΔ : V.Δ ≠ 0 := fun h => integerInProof_26 (by simp [h])
  have hD := logBound_168 V hV hΔ
  have hcard := cardLeN_5 V hV
  have h1 := Nat.mul_le_mul hT hD
  have h2 := Nat.mul_le_mul hcard (Nat.mul_le_mul_left 4 hD)
  have h3 := Nat.mul_le_mul_left a (Nat.add_le_add_right hk 1)
  obtain ⟨P', hP', hNeInProof⟩ :=
    valueNeZero_323 V k T k₁ a p τ hτ u γ P R B coneInProof_46 aevalCoeff_5 hPMemSubmoduleDep hB hrel z hz integerInProof_26 hPz
  refine ⟨P', nullBound p (ResidueGeometry.PrimeFieldClosure p) 2 ?_ (V.evalEqZero_4 p) τ ?_ _ 1 hP', hNeInProof⟩
  · unfold arithmeticAbelianHeights_315 arithmeticAbelianHeights_304
    omega
  · intro _
    have hC : T * degreeBoundImpl V + Fintype.card V.dependent * (4 * degreeBoundImpl V) ≤
        arithmeticAbelianHeights_304 N := by
      unfold arithmeticAbelianHeights_304
      omega
    have hC' : ((T * degreeBoundImpl V + Fintype.card V.dependent * (4 * degreeBoundImpl V) : ℕ) : ℝ) ≤
        arithmeticAbelianHeights_304 N := by exact_mod_cast hC
    linarith

end Arithmetic.AbelianHeights

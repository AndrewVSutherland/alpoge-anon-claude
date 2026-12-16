import Mathlib
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm2
import P.SiegelSubdomainBounds.SiegelReductionTheory.CoefficientNorm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.AnalyticAtValuationSubring
import P.SiegelSubdomainBounds.SiegelReductionTheory.SubmoduleIdentityLie
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def NullCondition (a b : matrixSymplecticGroup g ℚ) (𝔩 lieInProof_138 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ a * A * b ∈ lieInProof_138

private def lieInProof_91 (c d : matrixSymplecticGroup g ℚ) (hdc : d * c = 1) (𝔩 : Lie g) : Lie g where
  carrier := {A | c * A * d ∈ 𝔩}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add, add_mul] at *
    exact add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq, mul_smul_comm, smul_mul_assoc] at *
    exact 𝔩.smul_mem r hx
  lie_mem' := by
    intro x y hx hy
    have hl := 𝔩.lie_mem hx hy
    simp only [Set.mem_ofPred_eq, Ring.lie_def] at *
    convert hl using 1
    simp only [mul_sub, sub_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc d c, hdc, one_mul, ← mul_assoc]

private lemma nullConditionLie (a b : matrixSymplecticGroup g ℚ) (hba : b * a = 1) (lieInProof_138 : Lie g) :
    NullCondition a b (lieInProof_91 a b hba lieInProof_138) lieInProof_138 := fun _ => Iff.rfl

private lemma nullCondition_16 {a b : matrixSymplecticGroup g ℚ} (hab : a * b = 1) {𝔩 lieInProof_138 : Lie g}
    (h : NullCondition a b 𝔩 lieInProof_138) : NullCondition b a lieInProof_138 𝔩 := by
  intro B
  rw [h]
  have : a * (b * B * a) * b = B := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]
  rw [this]

private lemma nullConditionIdentity {a b : matrixSymplecticGroup g ℚ} (hab : a * b = 1) (hba : b * a = 1) (𝔩 : Lie g) :
    ∃ lieInProof_138, NullCondition a b 𝔩 lieInProof_138 :=
  ⟨lieInProof_91 b a hab 𝔩, nullCondition_16 hba (nullConditionLie b a hab 𝔩)⟩

private lemma toRIdentity_2 (A B : matrixSymplecticGroup g ℚ) : toR (A * B) = toR A * toR B :=
  Matrix.map_mul (f := Rat.castHom ℝ)

private lemma toREqOne : toR (1 : matrixSymplecticGroup g ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one

private lemma toREqOne_2 {a b : matrixSymplecticGroup g ℚ} (hab : a * b = 1) : toR a * toR b = 1 := by
  rw [← toRIdentity_2, hab, toREqOne]

private lemma toRMemSubmodule_6 {a b : matrixSymplecticGroup g ℚ} {𝔩 lieInProof_138 : Lie g} (h : NullCondition a b 𝔩 lieInProof_138) {Y : matrixSymplecticGroup g ℝ}
    (hY : Y ∈ submoduleInProof_2 𝔩) : toR a * Y * toR b ∈ submoduleInProof_2 lieInProof_138 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' : a * A * b ∈ lieInProof_138 := (h A).1 hA
    have : toR a * A.map (Rat.cast : ℚ → ℝ) * toR b = toR (a * A * b) := by
      rw [toRIdentity_2, toRIdentity_2]; rfl
    rw [this]
    exact Submodule.subset_span ⟨_, hA', rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add, add_mul]
    exact add_mem hx hy
  | smul r x _ hx =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private lemma submoduleIffToR {a b : matrixSymplecticGroup g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g}
    (h : NullCondition a b 𝔩 lieInProof_138) (Y : matrixSymplecticGroup g ℝ) : Y ∈ submoduleInProof_2 𝔩 ↔ toR a * Y * toR b ∈ submoduleInProof_2 lieInProof_138 := by
  refine ⟨toRMemSubmodule_6 h, fun hY => ?_⟩
  have := toRMemSubmodule_6 (nullCondition_16 hab h) hY
  have hbaImpl := toREqOne_2 hba
  rwa [← mul_assoc, ← mul_assoc, hbaImpl, one_mul, mul_assoc, hbaImpl, mul_one] at this

private lemma symplecticGroupMemIff_3 {a b : matrixSymplecticGroup g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {A : matrixSymplecticGroup g ℚ} (hA : SubringIsHomogeneousOneData A) : SubringIsHomogeneousOneData (a * A * b) := by
  have hJImpl : aᵀ * J (Fin g) ℚ * a = J (Fin g) ℚ := SymplecticGroup.mem_iff'.1 ha
  have hbt : bᵀ * aᵀ = 1 := by rw [← transpose_mul, hab, transpose_one]
  unfold SubringIsHomogeneousOneData at hA ⊢
  have key : aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a = 0 := by
    have e1 : aᵀ * (a * A * b)ᵀ = Aᵀ * aᵀ := by
      rw [← transpose_mul, ← transpose_mul, mul_assoc, mul_assoc, hba, mul_one]
    have e2 : (a * A * b) * a = a * A := by rw [mul_assoc, hba, mul_one]
    calc aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a
        = (aᵀ * (a * A * b)ᵀ) * J (Fin g) ℚ * a + aᵀ * J (Fin g) ℚ * ((a * A * b) * a) := by
          simp only [mul_add, add_mul, mul_assoc]
      _ = Aᵀ * (aᵀ * J (Fin g) ℚ * a) + (aᵀ * J (Fin g) ℚ * a) * A := by
          rw [e1, e2]; simp only [mul_assoc]
      _ = 0 := by rw [hJImpl, hA]
  calc (a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)
      = bᵀ * (aᵀ * ((a * A * b)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * (a * A * b)) * a) * b := by
        rw [← mul_assoc bᵀ, ← mul_assoc bᵀ, hbt, one_mul, mul_assoc _ a b, hab, mul_one]
    _ = 0 := by rw [key, mul_zero, zero_mul]

private def idealGal_2 {K : Type} [Field K] (a b : matrixSymplecticGroup g K) (hab : a * b = 1) (hba : b * a = 1) :
    matrixSymplecticGroup g K ≃ₗ[K] matrixSymplecticGroup g K where
  toFun Y := a * Y * b
  invFun Y := b * Y * a
  map_add' x y := by simp only [mul_add, add_mul]
  map_smul' r x := by simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
  left_inv x := by
    simp only [← mul_assoc, hba, one_mul]
    rw [mul_assoc, hba, mul_one]
  right_inv x := by
    simp only [← mul_assoc, hab, one_mul]
    rw [mul_assoc, hab, mul_one]

private lemma finrankIdentity_111 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (p q : Submodule K V) (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Module.finrank K q = Module.finrank K p := by
  have : p.map (e : V →ₗ[K] V) = q := by
    ext x
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [← this]
  exact LinearEquiv.finrank_map_eq e p

private lemma mulIff_75 {A B : matrixSymplecticGroup g ℝ} (hBA : B * A = 1) {τ τ' : Pt g}
    (hcx : ofRealIdentity τ' = A * ofRealIdentity τ * B) (Y : matrixSymplecticGroup g ℝ) : Y ∈ normLeSingle τ ↔ A * Y * B ∈ normLeSingle τ' := by
  simp only [normLeSingle, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, hcx]
  have e : A * ofRealIdentity τ * B * (A * Y * B) + A * Y * B * (A * ofRealIdentity τ * B) =
      A * (ofRealIdentity τ * Y + Y * ofRealIdentity τ) * B := by
    simp only [mul_add, add_mul, mul_assoc]
    congr 2 <;> simp only [← mul_assoc B A, hBA, one_mul, ← mul_assoc]
  rw [e]
  constructor
  · intro h0; rw [h0, mul_zero, zero_mul]
  · intro h0
    have := congrArg (fun Z => B * Z * A) h0
    simpa only [← mul_assoc, hBA, one_mul, mul_assoc _ B A, mul_zero, zero_mul, mul_one] using this

private lemma mulIdentity_1535 {K : Type} [Field K] {A B : matrixSymplecticGroup g K} (hBA : B * A = 1) (X Y : matrixSymplecticGroup g K) :
    A * X * B * (A * Y * B) = A * (X * Y) * B := by
  simp only [mul_assoc]
  rw [← mul_assoc B A, hBA, one_mul]

private lemma mulEqX_3 {K : Type} [Field K] {A B : matrixSymplecticGroup g K} (hAB : A * B = 1) (X : matrixSymplecticGroup g K) :
    A * (B * X * A) * B = X := by
  simp only [← mul_assoc, hAB, one_mul]
  rw [mul_assoc, hAB, mul_one]

private lemma toREqMatrix {K : Type} [Field K] {A B : matrixSymplecticGroup g K} (hBA : B * A = 1) (X : matrixSymplecticGroup g K) :
    (A * X * B).trace = X.trace := by
  rw [trace_mul_comm, ← mul_assoc, hBA, one_mul]

private lemma toRIdentity_14 (a b X : matrixSymplecticGroup g ℚ) : toR (a * X * b) = toR a * toR X * toR b := by
  rw [toRIdentity_2, toRIdentity_2]

private lemma minpolyIdentityIdentity_17 {a b : matrixSymplecticGroup g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g}
    (h : NullCondition a b 𝔩 lieInProof_138) {τ τ' : Pt g} (hcx : ofRealIdentity τ' = toR a * ofRealIdentity τ * toR b) :
    minpolyIdentity lieInProof_138 τ' = minpolyIdentity 𝔩 τ := by
  unfold minpolyIdentity
  rw [finrankIdentity_111 (idealGal_2 (toR a) (toR b) (toREqOne_2 hab) (toREqOne_2 hba))
    (submoduleInProof_2 𝔩 ⊓ normLeSingle τ) (submoduleInProof_2 lieInProof_138 ⊓ normLeSingle τ')]
  intro Y
  rw [Submodule.mem_inf, Submodule.mem_inf, submoduleIffToR hab hba h Y, mulIff_75 (toREqOne_2 hba) hcx Y]
  rfl

private lemma finrankIdentity_143 {a b : matrixSymplecticGroup g ℚ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g}
    (h : NullCondition a b 𝔩 lieInProof_138) : Module.finrank ℚ lieInProof_138 = Module.finrank ℚ 𝔩 :=
  finrankIdentity_111 (idealGal_2 a b hab hba) 𝔩.toSubmodule lieInProof_138.toSubmodule h

private lemma aMembership_53 (τ : Pt g) (A : matrixSymplecticGroup g ℚ) : A ∈ subDep τ ↔ ∀ 𝔥 : Lie g, ofRealIdentity τ ∈ submoduleInProof_2 𝔥 → A ∈ 𝔥 := by
  rw [subDep, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

private lemma nullConditionSubDep {a b : matrixSymplecticGroup g ℚ} (hab : a * b = 1) (hba : b * a = 1) {τ τ' : Pt g}
    (hcx : ofRealIdentity τ' = toR a * ofRealIdentity τ * toR b) : NullCondition a b (subDep τ) (subDep τ') := by
  intro A
  rw [aMembership_53, aMembership_53]
  constructor
  · intro hA lieInProof_140 toRInProof_7
    have hc := nullConditionLie a b hba lieInProof_140
    exact (hc A).1 (hA _ ((submoduleIffToR hab hba hc _).2 (hcx ▸ toRInProof_7)))
  · intro hA 𝔥 hLowIff
    obtain ⟨lieInProof_140, hc⟩ := nullConditionIdentity hab hba 𝔥
    exact (hc A).2 (hA lieInProof_140 (hcx ▸ toRMemSubmodule_6 hc hLowIff))

private lemma hcommMulAssoc {a b : matrixSymplecticGroup g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ)
    (hb : b ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1) (hba : b * a = 1) {τ τ' : Pt g}
    (hτ' : τ' ∈ pNeEval g) (hcx : ofRealIdentity τ' = toR a * ofRealIdentity τ * toR b) (hτ : FiniteDimensionalStarCondition τ) : FiniteDimensionalStarCondition τ' := by
  obtain ⟨-, t, ht, hcmImpl⟩ := hτ
  refine ⟨hτ', a * t * b, symplecticGroupMemIff_3 ha hab hba ht, fun A hA isIntegralInProof_181 => ?_⟩
  have hA0Impl : SubringIsHomogeneousOneData (b * A * a) := symplecticGroupMemIff_3 hb hba hab hA
  have hcomm : b * A * a * t = t * (b * A * a) := by
    calc b * A * a * t = b * (A * (a * t * b)) * a := by simp only [mul_assoc, hba, mul_one]
      _ = b * ((a * t * b) * A) * a := by rw [isIntegralInProof_181]
      _ = t * (b * A * a) := by
        simp only [mul_assoc]
        rw [← mul_assoc b a, hba, one_mul]
  have h0 := hcmImpl _ hA0Impl hcomm
  have hA : toR A = toR a * toR (b * A * a) * toR b := by
    rw [← toRIdentity_14, mulEqX_3 hab]
  rw [hcx, hA, mulIdentity_1535 (toREqOne_2 hba), mulIdentity_1535 (toREqOne_2 hba), h0]

private lemma mulIdentity_12 (A B : matrixSymplecticGroup g ℤ) : derivationInProof (A * B) = derivationInProof A * derivationInProof B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma mulIdentityOneIdentity_2 {a b : matrixSymplecticGroup g ℤ} (hab : a * b = 1) (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g}
    (h : NullCondition (derivationInProof a) (derivationInProof b) 𝔩 lieInProof_138) (N : ℕ) (hN : MatrixSubmoduleCondition (𝔩 : Set (matrixSymplecticGroup g ℚ)) N) :
    MatrixSubmoduleCondition (lieInProof_138 : Set (matrixSymplecticGroup g ℚ)) N := by
  have hMulEqMulIdentity_6 : derivationInProof a * derivationInProof b = 1 := by rw [← mulIdentity_12, hab, oneIdentity_5]
  have hMulEqMulIdentity_4 : derivationInProof b * derivationInProof a = 1 := by rw [← mulIdentity_12, hba, oneIdentity_5]
  obtain ⟨hN, hD⟩ := hN
  refine ⟨hN, fun A => ?_⟩
  obtain ⟨B₀, hB₀, hY⟩ := hD (b * A * a)
  refine ⟨a * B₀ * b, ?_, fun Y hY' => ?_⟩
  · rw [mulIdentity_12, mulIdentity_12]
    exact (h _).1 hB₀
  · have hValuationIdentity_5 : derivationInProof b * Y * derivationInProof a ∈ 𝔩 := (nullCondition_16 hMulEqMulIdentity_6 h Y).1 hY'
    have e₁ : derivationInProof a * ((N : ℚ) • derivationInProof (b * A * a) - derivationInProof B₀) * derivationInProof b =
        (N : ℚ) • derivationInProof A - derivationInProof (a * B₀ * b) := by
      simp only [mulIdentity_12]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mulEqX_3 hMulEqMulIdentity_6]
    have e : ((N : ℚ) • derivationInProof A - derivationInProof (a * B₀ * b)) * Y = derivationInProof a *
        ((((N : ℚ) • derivationInProof (b * A * a) - derivationInProof B₀) * (derivationInProof b * Y * derivationInProof a))) * derivationInProof b := by
      rw [← mulIdentity_1535 hMulEqMulIdentity_4, e₁, mulEqX_3 hMulEqMulIdentity_6]
    rw [e, toREqMatrix hMulEqMulIdentity_4]
    exact hY _ hValuationIdentity_5

private lemma nullCondition_15 {a b : matrixSymplecticGroup g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g} (h : NullCondition a b 𝔩 lieInProof_138) (hspImpl : MatrixMatrixCondition 𝔩) : MatrixMatrixCondition lieInProof_138 := by
  intro B hB
  have := symplecticGroupMemIff_3 ha hab hba (hspImpl _ ((nullCondition_16 hab h B).1 hB))
  rwa [mulEqX_3 hab] at this

private lemma nullConditionToR {a b : matrixSymplecticGroup g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g} (h : NullCondition a b 𝔩 lieInProof_138) {τ τ' : Pt g} (hτ' : τ' ∈ pNeEval g)
    (hcx : ofRealIdentity τ' = toR a * ofRealIdentity τ * toR b) (hN : SubSubmoduleCondition 𝔩 τ) : SubSubmoduleCondition lieInProof_138 τ' := by
  obtain ⟨-, hspImpl, hn⟩ := hN
  refine ⟨hτ', nullCondition_15 ha hab hba h hspImpl, fun B hB => ?_⟩
  have hB₀ := (nullCondition_16 hab h B).1 hB
  have hB : toR B = toR a * toR (b * B * a) * toR b := by
    rw [← toRIdentity_14, mulEqX_3 hab]
  have e : ofRealIdentity τ' * toR B - toR B * ofRealIdentity τ' =
      toR a * (ofRealIdentity τ * toR (b * B * a) - toR (b * B * a) * ofRealIdentity τ) * toR b := by
    rw [hcx, hB, mulIdentity_1535 (toREqOne_2 hba), mulIdentity_1535 (toREqOne_2 hba), mul_sub, sub_mul]
  rw [e]
  exact toRMemSubmodule_6 h (hn _ hB₀)

private lemma valuationPrimes_4 {a b : matrixSymplecticGroup g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g} (h : NullCondition a b 𝔩 lieInProof_138) {τ τ' : Pt g} (hτ' : τ' ∈ pNeEval g)
    (hcx : ofRealIdentity τ' = toR a * ofRealIdentity τ * toR b) (hT : valuationPrimes 𝔩 τ) : valuationPrimes lieInProof_138 τ' := by
  refine ⟨nullConditionToR ha hab hba h hτ' hcx hT.1, fun 𝔪 hIdealDivisibility => ?_⟩
  have hc := nullConditionLie a b hba 𝔪
  have hle : submoduleInProof_2 𝔩 ⊓ normLeSingle τ ≤ submoduleInProof_2 (lieInProof_91 a b hba 𝔪) := by
    intro Y hY
    rw [Submodule.mem_inf] at hY
    exact (submoduleIffToR hab hba hc Y).2
      (hIdealDivisibility (Submodule.mem_inf.2 ⟨toRMemSubmodule_6 h hY.1, (mulIff_75 (toREqOne_2 hba) hcx Y).1 hY.2⟩))
  intro B hB
  have := (hc _).1 (hT.2 _ hle ((nullCondition_16 hab h B).1 hB))
  rwa [mulEqX_3 hab] at this

private lemma nullCondition_17 {a b : matrixSymplecticGroup g ℚ} (ha : a ∈ symplecticGroup (Fin g) ℚ) (hab : a * b = 1)
    (hba : b * a = 1) {𝔩 lieInProof_138 : Lie g} (h : NullCondition a b 𝔩 lieInProof_138) {τ τ' : Pt g} (hτ' : τ' ∈ pNeEval g)
    (hcx : ofRealIdentity τ' = toR a * ofRealIdentity τ * toR b) (hA : IntegralIdentityLogCondition 𝔩 τ) : IntegralIdentityLogCondition lieInProof_138 τ' :=
  ⟨hτ', nullCondition_15 ha hab hba h hA.2.1, hcx ▸ toRMemSubmodule_6 h hA.2.2⟩

theorem isUnitDet_5 : SymplecticGroupSubDepCondition := by
  intro g α hα
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα
  have hab : α * α⁻¹ = 1 := mul_nonsing_inv α hu
  have hba : α⁻¹ * α = 1 := nonsing_inv_mul α hu
  have hβ : α⁻¹ ∈ symplecticGroup (Fin g) ℚ := by
    have := (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ)⁻¹.2
    rwa [SymplecticGroup.coe_inv'] at this
  obtain ⟨-, -, honeImpl, hact⟩ := zmultiplesInProof g
  have hR : (toR α)⁻¹ = toR α⁻¹ := inv_eq_right_inv (toREqOne_2 hab)
  have hcx : ∀ τ ∈ pNeEval g, castToBlocks α τ ∈ pNeEval g ∧ ofRealIdentity (castToBlocks α τ) = toR α * ofRealIdentity τ * toR α⁻¹ := by
    intro τ hτ
    obtain ⟨h1, h2, -⟩ := (hact α hα).2 τ hτ
    exact ⟨h1, by rw [h2, hR]⟩
  refine ⟨nullConditionIdentity hab hba, fun τ hτ => ?_, fun 𝔩 lieInProof_138 h => ?_⟩
  · obtain ⟨hs, hc⟩ := hcx τ hτ
    have hm := nullConditionSubDep hab hba hc
    exact ⟨hm, minpolyIdentityIdentity_17 hab hba hm hc, hcommMulAssoc hα hβ hab hba hs hc⟩
  refine ⟨finrankIdentity_143 hab hba h, fun γ hγ N hN => ?_, fun τ hτ => ?_⟩
  · have h1 : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
    have h2 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
    have hq : derivationInProof (γ⁻¹).1 = α⁻¹ := by
      rw [hγ]
      exact (inv_eq_right_inv (by rw [← mulIdentity_12, h1, oneIdentity_5])).symm
    refine mulIdentityOneIdentity_2 h1 h2 ?_ N hN
    rw [← hγ, hq]
    exact h
  obtain ⟨hs, hc⟩ := hcx τ hτ
  refine ⟨nullConditionToR hα hab hba h hs hc, valuationPrimes_4 hα hab hba h hs hc,
    nullCondition_17 hα hab hba h hs hc, ?_, minpolyIdentityIdentity_17 hab hba h hc⟩
  ext τ₂
  constructor
  · rintro ⟨τ₁, ⟨hτ₁, hd⟩, rfl⟩
    obtain ⟨hs₁, hc₁⟩ := hcx τ₁ hτ₁
    refine ⟨hs₁, ?_⟩
    rw [hc₁, hc, ← sub_mul, ← mul_sub]
    exact toRMemSubmodule_6 h hd
  · rintro ⟨hτ₂, hd⟩
    obtain ⟨hs₁, -, hcomp⟩ := (hact α⁻¹ hβ).2 τ₂ hτ₂
    have heq : castToBlocks α (castToBlocks α⁻¹ τ₂) = τ₂ := by
      rw [← hcomp α hα, hab, (honeImpl τ₂).1]
    refine ⟨castToBlocks α⁻¹ τ₂, ⟨hs₁, ?_⟩, heq⟩
    rw [submoduleIffToR hab hba h, mul_sub, sub_mul, ← (hcx _ hs₁).2, heq, ← hc]
    exact hd

end SiegelModularVarieties

import P.PureShimuraVarieties.AdelicGaloisAction.EngelUcs

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix Polynomial Module

variable {ι k K F : Type} [Fintype ι] [DecidableEq ι] [Field k] [Field K] [Field F] [Algebra F K] {c : ι → Matrix ι ι ℤ}
  {U : Submodule F (ι → F)}
theorem algebraMapIdentity_114 {ω : Matrix ι ι F} (a : ∀ x, ω * matrixInProof_158 c F x = matrixInProof_158 c F x * ω) (x) :
    ω.map (algebraMap F K) * matrixInProof_158 c K x = matrixInProof_158 c K x * ω.map (algebraMap F K) :=
  sumLeCard (K := F) (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft K (ω.map _) ∘ₗ matrixInProof_311 c K) (LinearMap.mulRight K (ω.map _) ∘ₗ matrixInProof_311 c K))
    (fun x _ => show _ * matrixInProof_158 c K _ = matrixInProof_158 c K _ * _ by
      simpa only [Matrix.map_mul, algebraMapIdentity_2] using congrArg (Matrix.map · (algebraMap F K)) (a x)) (iffSubtypeExistsLeftInverseOf.2 fun _ => trivial)
theorem topLeSubmodule_3 (h : ⊤ ≤ submoduleInProof_302 {ω | ∀ x, ω * matrixInProof_158 c F x = matrixInProof_158 c F x * ω} U) : ⊤ ≤ submoduleInProof_302 {ω | ∀ x, ω * matrixInProof_158 c K x = matrixInProof_158 c K x * ω} (ex K U) := by
  refine fun v _ => sumLeCard (K := F) (U := ⊤) (fun x a => ?_) (iffSubtypeExistsLeftInverseOf.2 fun _ => trivial)
  exact submoduleLeW_3 (W := ((submoduleInProof_302 {ω | ∀ x, ω * matrixInProof_158 c K x = matrixInProof_158 c K x * ω} (ex K U)).restrictScalars F).comap ((Algebra.linearMap F K).compLeft ι))
    (fun ω a x b => Submodule.subset_span ⟨_, algebraMapIdentity_114 a, _, algebraMapMembership_6 b, mapMatrixIdentity_7 _ ω x⟩) (h a)
theorem existsDerivationMvPolynomial {A : Matrix ι ι K} (h : ∀ x ∈ U, A *ᵥ (algebraMap F K ∘ x) ∈ ex K U) : ∀ x ∈ ex K U, A *ᵥ x ∈ ex K U :=
  sumLeCard (W := (ex K U).comap A.mulVecLin) h
theorem StarIdentityConstantCoeffCondition.factorialBound (h : StarIdentityConstantCoeffCondition c) [CharZero k] [CharZero K] [Algebra K k] [IsAlgClosed k] [IsGalois K k]
    (sp : ⊤ ≤ submoduleInProof_302 {ω | ∀ x, ω * matrixInProof_158 c F x = matrixInProof_158 c F x * ω} U) (sub : ∀ x ∈ U, ∀ y ∈ U, matrixInProof_158 c F x *ᵥ y ∈ U) {ω : Matrix ι ι F}
    (cm : ∀ x, ω * matrixInProof_158 c F x = matrixInProof_158 c F x * ω) {m : F[X]} (m1 : m.Separable) (prodEqMul : aeval ω m = 0)
    (oneLtLog : ∀ (μ : k) (v : ι → k), v ≠ 0 → (ω.map (algebraMap F K)).map (algebraMap K k) *ᵥ v = μ • v → ∀ f : K[X], f.Monic →
      f.natDegree ≤ finrank F U → ∀ α, aeval α f = 0 → ∃ p : K[X], aeval μ p = α)
    (a : ι → K) (s : (minpoly K (matrixInProof_158 c K a)).Separable) (st : ∀ x ∈ U, matrixInProof_158 c K a *ᵥ (algebraMap F K ∘ x) ∈ ex K U) :
    ∃ y y', (∃ s : Finset ℤ, aeval (matrixInProof_158 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧
      (∃ s : Finset ℤ, aeval (matrixInProof_158 c K y') (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ matrixInProof_158 c K y *ᵥ a = 0 ∧
      (∀ b b', matrixInProof_158 c K y *ᵥ b = 0 → matrixInProof_158 c K y *ᵥ b' = 0 → matrixInProof_158 c K b *ᵥ b' = 0) ∧ ∀ b, matrixInProof_158 c K a *ᵥ b = 0 ↔ matrixInProof_158 c K y' *ᵥ b = 0 := by
  have q := fun a (st : ∀ x ∈ ex K U, matrixInProof_158 c K a *ᵥ x ∈ ex K U) (s : SubringCoeffCondition ((matrixInProof_158 c K a).map (algebraMap K k))) =>
    (natDegreeEqPolynomial (topLeSubmodule_3 sp) (fun _ c => c a) st).elim fun f hf => h.hspImpl (algebraMapIdentity_114 cm)
      (endIsSemisimpleOfSquarefreeAevalEq ((m1.map (f := algebraMap F K)).map (f := algebraMap K k)) (by
        rw [← aevalIdentity_47, ← aevalIdentity_47, prodEqMul, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)])) s hf.2.2
      fun μ α v v0 e => oneLtLog μ v v0 e f hf.1 (hf.2.1.trans_le (finrankBound_76 U)) α
  obtain ⟨x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := h.hminImpl (k := k) (topLeSubmodule_3 sp) (fun _ => id) (fun x p => existsDerivationMvPolynomial fun y r => by
    rw [h.alt]
    exact neg_mem (existsDerivationMvPolynomial (fun x p => by rw [← algebraMapIdentity_2, ← mapMatrixIdentity_7]; exact algebraMapMembership_6 (sub y r x p)) x p)) (endIsSemisimpleOfSquarefreeAevalEq_2 (RingHom.id _) s) (existsDerivationMvPolynomial st)
  obtain ⟨y, h1, h2⟩ := q x x1 powBoundInProof_2
  obtain ⟨y', h3, h4⟩ := q a (existsDerivationMvPolynomial st) (endIsSemisimpleOfSquarefreeAevalEq_2 _ s)
  exact ⟨y, y', h1, h3, (h2 a).1 x2Impl, fun b b' c c' => powBoundInProof_8 b b' ((h2 b).2 c) ((h2 b').2 c'), h4⟩

end PureShimura.NumberFieldLamCondition

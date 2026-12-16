import P.AbcPolynomialMethod.AllDegreesAbc.ScalarColumnImage

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

def funcGtCardIdentity {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] (b : Basis n R S)
    (t : Matrix κ ι S) : Matrix (κ × n) (ι × n) R := Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

def matrixInProof_109 {R ι κ : Type} [CommRing R] (n : Type) [DecidableEq n] (t : Matrix κ ι R) : Matrix (κ × n) (ι × n) R :=
  Matrix.of fun k i => if k.2 = i.2 then t k.1 i.1 else 0

structure ClosedSubMatrixActData (T T' : ClosedSubmoduleSystem) (n : Type) [Fintype n] [DecidableEq n] where
  e : ∀ (ι : Type) [Fintype ι], T'.Sub ι ≃o T.Sub (ι × n)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e κ (S.map t) = (e ι S).map (matrixInProof_109 n t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, e ι (S.comap t) = (e κ S).comap (matrixInProof_109 n t)
  rel : ∀ {ι} [Fintype ι] (S S' : T'.Sub ι), Fintype.card n * T'.rel S S' = T.rel (e ι S) (e ι S')
  o : ∀ ι [Fintype ι], e ι (T'.o.pow ι) = T.o.pow (ι × n)
  mem : ∀ {ι} [Fintype ι] (S : T'.Sub ι), S ∈ T'.C ι ↔ e ι S ∈ T.C (ι × n)
  finrankEqSubmodule : ∀ t {ι} [Fintype ι] (S : T'.Sub ι), e ι (T'.scale t S) = T.scale t (e ι S)

def ClosedCondition_3 : Prop := ∀ (T : ClosedSubmoduleSystem) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n],
  ∃ T' : ClosedSubmoduleSystem, Nonempty (ClosedSubMatrixActData T T' n)

def ClosedSubgroupEquivCondition : Prop := ∀ (T T' : ClosedSubmoduleSystem) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (h : ClosedSubMatrixActData T T' n)
  (a : T.Action (renamingGroup MixedAlphabetIndex)), ∃ a' : T'.Action (renamingGroup MixedAlphabetIndex), ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a'.app g S) = a.app g (h.e ι S)

structure BasisBoundedLatticeHomSubActData {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : FiniteMassSubmoduleSystem.{0} ℚ)
    (N : FiniteMassSubmoduleSystem.{0} 𝔽) where
  e : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (N.Sub ι) (M.Sub (ι × n))
  logLeNatAbs : ∀ {ι} [Fintype ι] (S : N.Sub ι), FiniteMassSubmoduleSystem.rank (e ι S) = Fintype.card n * FiniteMassSubmoduleSystem.rank S
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e κ (S.map t) = (e ι S).map (funcGtCardIdentity b t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) S, e ι (S.comap t) = (e κ S).comap (funcGtCardIdentity b t)
  gEqInl : ∀ {ι} [Fintype ι] [DecidableEq ι] (S : M.Sub (ι × n)),
    (∀ a : 𝔽, S.map (funcGtCardIdentity b (a • (1 : Matrix ι ι 𝔽))) ≤ S) → ∃ S', e ι S' = S

def BasisCondition : Prop := ∀ (𝔽 n : Type) [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : FiniteMassSubmoduleSystem.{0} ℚ), ∃ N : FiniteMassSubmoduleSystem.{0} 𝔽, Nonempty (BasisBoundedLatticeHomSubActData b M N)

structure NumberFieldBasisFinrankActData (A : GaussianGeometry ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  B : GaussianGeometry 𝔽
  st : BasisBoundedLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  ext : ∀ (ι : Type) [Fintype ι], A.M.Sub ι →o B.M.Sub ι
  zEqW : ∀ ι [Fintype ι] (U : A.M.Sub ι), st.e ι (ext ι U) = SubmoduleSystem.Sub.pi fun _ => U
  step : ∀ x a, (B.F x).step a = ext Unit ((A.F x).step a)

def BasisConditionNumberFieldCondition : Prop := BasisCondition → ∀ (A : GaussianGeometry ℚ) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)), Nonempty (NumberFieldBasisFinrankActData A 𝔽 ω)

section BirationalData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω)

def NumberFieldBasisFinrankActData.SubCondition_3 : Prop :=
  (∀ ι [Fintype ι] (S : E.B.M.Sub ι), E.B.IsStepGenerated S → A.IsStepGenerated (E.st.e ι S)) ∧
  (∀ ι [Fintype ι] (U : A.M.Sub ι), A.IsStepGenerated U → E.B.IsStepGenerated (E.ext ι U)) ∧
  ∀ ι [Fintype ι] (S : E.B.M.Sub ι), ∀ ε > 0, ∃ S', E.B.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε

def NumberFieldBasisFinrankActData.PrimesSubCondition_9 (ok : ∀ (ι : Type) [Fintype ι], E.B.M.Sub ι → Prop) : Prop :=
  ∀ (ℓ : Nat.Primes) ι [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) (a : 𝓞 𝔽), ok ι S → a ≠ 0 →
    A.localImageDefectENNReal ℓ (funcGtCardIdentity ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) * FiniteMassSubmoduleSystem.rank S)

def matrixFinrank (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (π : Pair 𝔽) (ι : Type) :
    Matrix ι (ι × Fin (finrank ℚ 𝔽)) (AlgebraicClosureZMod π.1) := by
  classical exact Matrix.of fun k i => if k = i.1 then π.finrankBound (ω i.2) else 0

def NumberFieldBasisFinrankActData.polynomialIdentity (π : Pair 𝔽) {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) : (A.res π.1).M.Sub ι :=
  (A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)

def NumberFieldBasisFinrankActData.PairSubCondition : Prop := ∀ (π : Pair 𝔽) ι [Fintype ι] (S : E.B.M.Sub ι),
  FiniteMassSubmoduleSystem.rank (M := (A.res π.1).M) (E.polynomialIdentity π S) = FiniteMassSubmoduleSystem.rank S

def NumberFieldBasisFinrankActData.PairSubCondition_2 : Prop := ∀ π : Pair 𝔽,
  (∀ g ι [Fintype ι] (S : E.B.M.Sub ι), E.polynomialIdentity π ((E.B.act.hom g).app ι S) = ((A.res π.1).act.hom g).app ι (E.polynomialIdentity π S)) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ),
    E.polynomialIdentity π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polynomialIdentity π S).directSum (E.polynomialIdentity π S')) ∧
  (∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι),
    (E.polynomialIdentity π S).map (t.map π.finrankBound) ≤ E.polynomialIdentity π (S.map (mvPolynomialFractionRing t))) ∧
  ∀ U, E.polynomialIdentity π (E.ext Unit U) = A.red π.1 U

def NumberFieldBasisFinrankActData.PrimesMatrixCondition_9 : Prop :=
  ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittVectorSubfieldCarrier P)) ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (E.polynomialIdentity ⟨P, τ⟩ (S.map (intMatrixCast 𝔽 t))) ((E.polynomialIdentity ⟨P, τ⟩ S).map (intMatrixCast _ t)) ≤
      A.localImageDefectENNReal P (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)
end BirationalData

def NumberFieldBasisCondition_5 (Q : ∀ {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)},
    NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω → Prop) : Prop :=
  ∀ (A : ArithmeticGaussianGeometry) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω), Q E

def NumberFieldNormFinrankCondition_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (χ : 𝓞 𝔽 → ℝ) (c C : ℝ), 0 ≤ c →
  (∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b) → (∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * varLocalHeight a + C) →
  (∀ q : ℤ, q ≠ 0 → χ q = c * intLogHeight q) → ∀ a, a ≠ 0 → χ a = c * normFinrank a

def NumberFieldPrimesCondition_2 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes),
  (∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker (Pair.finrankBound ⟨P, τ⟩) ^ 2) ∧
  ∀ τ τ' : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, (∀ a, (τ a).coeff 0 = (τ' a).coeff 0) → τ = τ'

def NumberFieldPrimesCondition_3 : Prop := ∀ (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] (P : Nat.Primes) (ψ : 𝓞 𝔽 →+* AlgebraicClosureZMod P),
  ((P : ℕ) : 𝓞 𝔽) ∉ RingHom.ker ψ ^ 2 → ∃ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, Pair.finrankBound ⟨P, τ⟩ = ψ

def SubConditionCondition_2 : Prop := NumberFieldPrimesCondition_2 → NumberFieldPrimesCondition_3 → NumberFieldPrimesCondition
def SubConditionCondition : Prop := NumberFieldBasisCondition_5 fun E => E.SubCondition_3
def ArithmeticAllDegreesFormCondition_48 : Prop := NumberFieldNormFinrankCondition_2 → SubConditionCondition → NumberFieldBasisCondition_5 fun E => E.PrimesSubCondition_9 fun _ _ S => E.B.IsStepGenerated S
def ArithmeticAllDegreesFormCondition_43 : Prop := SubConditionCondition → (NumberFieldBasisCondition_5 fun E => E.PrimesSubCondition_9 fun _ _ S => E.B.IsStepGenerated S) →
  NumberFieldBasisCondition_5 fun E => E.PrimesSubCondition_9 fun _ _ _ => True
def ArithmeticAllDegreesFormCondition_42 : Prop := NumberFieldPrimesCondition_2 → (NumberFieldBasisCondition_5 fun E => E.PrimesSubCondition_9 fun _ _ _ => True) →
  NumberFieldBasisCondition_5 fun {A} _ _ _ _ E => PrimesMatrixCondition A → E.PairSubCondition
def ArithmeticAllDegreesFormCondition_38 : Prop := NumberFieldBasisCondition_5 fun E => E.PairSubCondition_2
def ArithmeticAllDegreesFormCondition_49 : Prop := NumberFieldPrimesCondition_2 → NumberFieldBasisCondition_5 fun E => E.PrimesMatrixCondition_9

structure NumberFieldBasisFinrankActData_2 {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
    (B : NumberFieldPrimesPlaceDegData A 𝔽) where
  b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽
  b_eq : ∀ j, b j = ω j
  st : BasisBoundedLatticeHomSubActData b A.M B.M
  act : ∀ g ι [Fintype ι] (S : B.M.Sub ι), st.e ι ((B.act.hom g).app ι S) = (A.act.hom g).app _ (st.e ι S)
  word : ∀ ι [Fintype ι] (S : B.M.Sub ι), B.IsStepGenerated S → A.IsStepGenerated (st.e ι S)
  zEqW : ∀ U, st.e Unit (B.ext U) = SubmoduleSystem.Sub.pi fun _ => U
  tau : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι),
    finrank ℚ 𝔽 * B.relGrpOver ℓ t S = A.localImageDefectENNReal ℓ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) (st.e ι S)

def ClosedConditionSubConditionCondition_2 : Prop := ClosedCondition_3 → ClosedSubgroupEquivCondition → NumberFieldBasisCondition_5 fun {A} {𝔽} _ _ {ω} E => E.SubCondition_3 →
  (E.PrimesSubCondition_9 fun _ _ _ => True) → E.PairSubCondition → E.PairSubCondition_2 → E.PrimesMatrixCondition_9 →
  ∃ B : NumberFieldPrimesPlaceDegData A 𝔽, Nonempty (NumberFieldBasisFinrankActData_2 (ω := ω) B)

def NumberFieldBasisCondition_13 : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽]
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (B : NumberFieldPrimesPlaceDegData A 𝔽), BasisFinrankHouseGramSchmidtData 𝔽 ω → NumberFieldBasisFinrankActData_2 (ω := ω) B →
  Nonempty (NumberFieldDegSubDegData d B)

theorem frobGood (basis : NumberFieldCondition_13) (power : ClosedCondition_3) (act : ClosedSubgroupEquivCondition) (intermediateFieldAlgebraicNumbers : BasisCondition)
    (filterLocal : BasisConditionNumberFieldCondition) (char : NumberFieldNormFinrankCondition_2) (prime : NumberFieldPrimesCondition_2) (uniformMordellCountSharpEqRoot : SubConditionCondition) (equivPerm : ArithmeticAllDegreesFormCondition_48)
    (mulBoundInProof : ArithmeticAllDegreesFormCondition_43) (pderivGt : ArithmeticAllDegreesFormCondition_42) (rw : ArithmeticAllDegreesFormCondition_38) (submoduleInProof_2 : ArithmeticAllDegreesFormCondition_49) (arith : ClosedConditionSubConditionCondition_2)
    (degree : NumberFieldBasisCondition_13) : NumberFieldCondition_33 := by
  intro A d 𝔽 _ _ frob
  obtain ⟨ω, good⟩ := basis 𝔽
  obtain ⟨E⟩ := filterLocal intermediateFieldAlgebraicNumbers A.toGaussianGeometry 𝔽 ω
  have all := mulBoundInProof uniformMordellCountSharpEqRoot (equivPerm char uniformMordellCountSharpEqRoot)
  obtain ⟨B, ⟨parInProof_2⟩⟩ := arith power act A 𝔽 ω E (uniformMordellCountSharpEqRoot A 𝔽 ω E) (all A 𝔽 ω E) (pderivGt prime all A 𝔽 ω E frob) (rw A 𝔽 ω E)
    (submoduleInProof_2 prime A 𝔽 ω E)
  exact ⟨B, degree A d 𝔽 ω B good parInProof_2⟩

end Arithmetic.AllDegreesForm

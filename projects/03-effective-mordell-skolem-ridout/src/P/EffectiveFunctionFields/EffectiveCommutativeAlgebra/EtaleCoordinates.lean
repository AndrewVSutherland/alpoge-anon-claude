module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype
open scoped Nat

section
variable {K ι : Type} [Field K] [CharZero K]

abbrev subalgebraInProof_16 (w : ι → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range w)

def subringInProof_59 (N : ℕ) (w : ι → K) : Subring K := Subring.closure (insert (N : K)⁻¹ (Set.range w))

abbrev evalEqZero_4 (w : ι → K) : Ideal (MvPolynomial ι ℤ) := RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K)

def detLogIff (w : ι → K) (u : MvPolynomial ι ℤ) {k : Type} [Field k] (ω : k) : Ideal (MvPolynomial ι k) :=
  (evalEqZero_4 w).map (mvPolynomialInProof_39 k) ⊔ Ideal.span {mvPolynomialInProof_39 k u - C ω}

structure ModelInProof (g : ℕ) (w : ι → K) where
  dim : ℕ
  base : Fin dim → MvPolynomial ι ℤ
  prim : MvPolynomial ι ℤ
  lead : ℕ
  eqn : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  minimal : Polynomial (MvPolynomial (Fin dim) ℤ)
  den : MvPolynomial (Fin dim) ℤ
  num : ι → Polynomial (MvPolynomial (Fin dim) ℤ)
  size : dim ≤ g ∧ lead ≤ g ∧ (∀ k, Bounded g (base k)) ∧ Bounded g prim ∧
    (∀ l, NatDegreeBoundedDegreeCondition g (eqn l) ∧ NatDegreeBoundedDegreeCondition g (num l)) ∧ NatDegreeBoundedDegreeCondition g minimal ∧ Bounded g den
  indep : AlgebraicIndependent ℚ fun k => aeval w (base k)
  hLeadPos : 0 < lead
  eqnMonic_2 : ∀ l, (eqn l).Monic
  hEqnMembership : ∀ l, (eqn l).eval₂ (aeval base).toRingHom (lead • (X l : MvPolynomial ι ℤ)) ∈ evalEqZero_4 w
  minimalMonic : minimal.Monic
  polynomialMvPolynomial_33 : ∀ q : Polynomial (MvPolynomial (Fin dim) ℤ),
    q.eval₂ (aeval base).toRingHom prim ∈ evalEqZero_4 w ↔ minimal ∣ q
  den_ne_zero : den ≠ 0
  den_mul : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom prim ∈ evalEqZero_4 w
end

def MvPolynomialTermMonomialIhaCases (g : ℕ) {σ : Type} (I : Ideal (MvPolynomial σ ℤ)) : Prop := ∃ f : Fin g → MvPolynomial σ ℤ,
  (∀ j, f j ∈ I ∧ Bounded g (f j)) ∧ ∀ F ∈ I, ∃ a : ℕ, g ! ^ a • F ∈ Ideal.span (Set.range f)

variable (G : ℕ → ℕ)

def NormedAddCommGroupInnerProduct_3 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.FamImpl g w →
  Nonempty (ModelInProof (G g) w)

def SpecialLinearGroupData : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.FamImpl g w →
  MvPolynomialTermMonomialIhaCases (G g) (evalEqZero_4 w)

def EtaleCoordinates_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.FamImpl g w → E.FamImpl g v → card κ ≤ g → ∃ (m : ℕ) (A : Matrix (Fin m) κ (MvPolynomial ι ℤ)),
    MatrixDerivationCondition (G g) A ∧ ∀ a : κ → E.K, (∀ j, a j ∈ gen w) →
      ((∀ s, ∑ j, a j * v (j, s) = 0) ↔ ∀ i, ∑ j, aeval w (A i j) * a j = 0)

def ToLinearMapSmulEqZModAddRightData : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K) (x : μ → E.K), E.FamImpl g w → E.FamImpl g v → E.FamImpl g x → card κ ≤ g →
  (∃ a : κ → subalgebraInProof_16 w, ∀ s, x s = ∑ j, a j * v (j, s)) → ∃ (N : ℕ) (a : κ → MvPolynomial ι ℤ), 0 < N ∧ N ≤ G g ∧
    (∀ j, Bounded (G g) (a j)) ∧ ∀ s, N * x s = ∑ j, aeval w (a j) * v (j, s)

def FamCardCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] (w : ι → E.K)
  (v : κ × μ → E.K), E.FamImpl g w → E.FamImpl g v → card κ ≤ g → ∃ b : Fin (G g) → κ → MvPolynomial ι ℤ,
    (∀ i j, Bounded (G g) (b i j)) ∧ (∀ i s, ∑ j, aeval w (b i j) * v (j, s) = 0) ∧
    ∀ N, N ≠ 0 → (G g)! ∣ N → ∀ a : κ → subringInProof_59 N w, (∀ s, ∑ j, a j * v (j, s) = 0) →
      ∃ z : Fin (G g) → subringInProof_59 N w, ∀ j, (a j : E.K) = ∑ i, z i * aeval w (b i j)

def FamFormallySmoothCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (w : ι → E.K) (z : κ → E.K),
  E.FamImpl g w → E.FamImpl g z → Algebra.FormallySmooth (subalgebraInProof_16 w) (Algebra.adjoin (subalgebraInProof_16 w) (Set.range z)) →
    ∀ N, N ≠ 0 → (G g)! ∣ N → Algebra.Smooth (subringInProof_59 N w) (Algebra.adjoin (subringInProof_59 N w) (Set.range z))

def PolynomialMvPolynomialCondition_30 : Prop := ∀ (g : ℕ) (σ : Type) [Fintype σ] (Φ : Polynomial ℤ)
  (W : Polynomial (MvPolynomial (Option σ) ℤ)), card σ ≤ g → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  W.Monic → NatDegreeBoundedDegreeCondition g W → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ ℂ)).toRingHom)) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 →
    Irreducible (W.map (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom)

def MvPolynomialPolynomialCondition_8 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ)
  (Φ : Polynomial ℤ), E.FamImpl g w → Bounded g u → Φ.Monic → Φ.natDegree ≤ g → (∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) →
  Polynomial.aeval u Φ ∈ evalEqZero_4 w → (∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → (detLogIff w u ω).IsPrime) →
  ∀ (k : Type) [Field k] (ω : k), ((G g)! : k) ≠ 0 → Polynomial.aeval ω Φ = 0 → (detLogIff w u ω).IsPrime ∧
    ∀ h, Bounded g h → h ∉ evalEqZero_4 w → mvPolynomialInProof_39 k h ∉ detLogIff w u ω ∧ ∀ h', Bounded g h' →
      (∀ x ∈ subalgebraInProof_16 w, aeval w h' * x / aeval w h ∈ subalgebraInProof_16 w → x / aeval w h ∈ subalgebraInProof_16 w) →
        ∀ x, mvPolynomialInProof_39 k h' * x ∈ detLogIff w u ω ⊔ Ideal.span {mvPolynomialInProof_39 k h} → x ∈ detLogIff w u ω ⊔ Ideal.span {mvPolynomialInProof_39 k h}

def ValuationSubringIdealCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.FamImpl g w →
  ∃ z : Fin (G g) → E.K, E.FamImpl (G g) z ∧ (∀ i, z i ∈ gen w ∧ IsIntegral (subalgebraInProof_16 w) (z i)) ∧
    ∀ x ∈ gen w, IsIntegral (subalgebraInProof_16 w) x → x ∈ Submodule.span (subalgebraInProof_16 w) (Set.range z)

section FiniteDimensionalSubalgebraCondition
variable {τ L : Type} [Field L] [Algebra (MvPolynomial τ ℚ) L]

def MvPolynomialPrimeCondition (M : Submodule (MvPolynomial τ ℚ) L) : Prop :=
  ∀ x : L, (∀ π : MvPolynomial τ ℚ, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ M) → x ∈ M

def arithmeticInProof_64 (O : Subalgebra (MvPolynomial τ ℚ) L) (D : MvPolynomial τ ℚ) : Set L :=
  {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = D • y}

def multipliersInProof (J : Set L) : Set L := {y | ∀ x ∈ J, y * x ∈ J}
end FiniteDimensionalSubalgebraCondition

def MvPolynomialFractionRingCondition_2 (P : ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L]
    [Algebra (FractionRing (MvPolynomial τ ℚ)) L], Subalgebra (MvPolynomial τ ℚ) L → MvPolynomial τ ℚ → Prop) : Prop :=
  ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] [Algebra (FractionRing (MvPolynomial τ ℚ)) L]
    [IsScalarTower (MvPolynomial τ ℚ) (FractionRing (MvPolynomial τ ℚ)) L]
    [FiniteDimensional (FractionRing (MvPolynomial τ ℚ)) L] (O : Subalgebra (MvPolynomial τ ℚ) L)
    (D : MvPolynomial τ ℚ), O.toSubmodule.FG → D ≠ 0 → (∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → D • x ∈ O) → P τ L O D

def MvPolynomialTraceCondition : Prop := MvPolynomialFractionRingCondition_2 fun τ L _ _ _ _ O D => ∀ x ∈ O, x ∈ arithmeticInProof_64 O D ↔ ∀ z ∈ O, ∀ i,
  ∃ c : MvPolynomial τ ℚ, Algebra.trace (FractionRing (MvPolynomial τ ℚ)) L (x * z) * algebraMap _ _ (pderiv i D) =
    algebraMap _ _ (D * c)

def SubalgebraMvPolynomialCondition_2 : Prop := MvPolynomialFractionRingCondition_2 fun τ L _ _ _ _ O D => ∃ O' : Subalgebra (MvPolynomial τ ℚ) L,
  (O' : Set L) = multipliersInProof (arithmeticInProof_64 O D) ∧ O ≤ O' ∧ O'.toSubmodule.FG ∧
    (MvPolynomialPrimeCondition O.toSubmodule → MvPolynomialPrimeCondition O'.toSubmodule) ∧
    (O' ≤ O → ∀ x : L, IsIntegral (MvPolynomial τ ℚ) x → x ∈ O)

def MvPolynomialSubmoduleCondition_5 : Prop := ∀ (τ L : Type) [Fintype τ] [Field L] [Algebra (MvPolynomial τ ℚ) L] (δ : ℕ) (e : Fin δ → L)
  (D : MvPolynomial τ ℚ) (M : ℕ → Submodule (MvPolynomial τ ℚ) L), Function.Injective (algebraMap (MvPolynomial τ ℚ) L) →
  LinearIndependent (MvPolynomial τ ℚ) e → D ≠ 0 → Monotone M → (∀ i, e i ∈ M 0) → (∀ j, MvPolynomialPrimeCondition (M j)) →
  (∀ j, ∀ x ∈ M j, D • x ∈ Submodule.span (MvPolynomial τ ℚ) (Set.range e)) → ∃ j ≤ δ * D.totalDegree, M (j + 1) ≤ M j

def MvPolynomialSubringCondition_16 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (z : Fin g → E.K) (D : MvPolynomial E.τ ℤ) (O : Subring E.K),
  E.FamImpl g z → Bounded g D → D ≠ 0 → (O : Set E.K) = Submodule.span (subalgebraInProof_16 E.y) (Set.range z) →
  (∀ x ∈ gen (Sum.elim E.y z), IsIntegral (subalgebraInProof_16 E.y) x → aeval E.y D * x ∈ O) →
  ∃ z' : Fin (G g) → E.K, E.FamImpl (G g) z' ∧ (Submodule.span (subalgebraInProof_16 E.y) (Set.range z') : Set E.K) =
    multipliersInProof {x | x ∈ O ∧ ∃ n : ℕ, ∃ y ∈ O, x ^ n = aeval E.y D * y}

def CharZeroDerivationCondition : Prop := SpecialLinearGroupData G ∧ ToLinearMapSmulEqZModAddRightData G ∧ FamCardCondition G ∧ FamFormallySmoothCondition G ∧ MvPolynomialPolynomialCondition_8 G ∧ ValuationSubringIdealCondition_2 G

def PairFilterLogUpdateCommData : Prop := SizeCalculus.ModelCondition G ∧ SizeCalculus.FamAlgebraicIndependentCondition G

def FamNatAbsCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (z : ι → E.K), E.FamImpl g c → E.FamImpl g z → ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), (∀ k i, (ℓ k i).natAbs ≤ G g) ∧
    E.FamImpl (G g) (fun k => ∑ i, ℓ k i * z i) ∧ AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
    ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i)

def FamIsAlgebraicCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K)
  (w : ι → E.K), E.FamImpl g c → E.FamImpl g w → (∀ l, IsAlgebraic (gen c) (w l)) → ∃ n : ι → ℤ,
    (∀ l, (n l).natAbs ≤ G g) ∧ ∀ l, w l ∈ IntermediateField.adjoin (gen c) {∑ i, (n i : E.K) * w i}

def MvPolynomialCardCondition_30 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (q : MvPolynomial E.τ ℤ), card E.τ ≤ g →
  AlgOfSize g E.y (aeval E.y q) → Bounded (G g) q

def LiftCondition_205 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → SizeCalculus.AlgOfSizeNatAbsCondition G → SizeCalculus.FamAlgebraicIndependentCondition_2 G → FamNatAbsCondition G'
def LiftCondition_196 : Prop := ∀ G G', Lift G G' → SizeCalculus.AlgOfSizeQuotOfSizeCondition G → SizeCalculus.FamAlgebraicIndependentCondition_2 G → FamIsAlgebraicCondition_2 G'
def LiftEtaleCoordinatesCondition_4 : Prop := ∀ G G', Lift G G' → MvPolynomialCardCondition_30 G'
def ArithmeticCondition_22 : Prop := ∀ G G', Lift G G' → PairFilterLogUpdateCommData G → FamNatAbsCondition G → FamIsAlgebraicCondition_2 G → MvPolynomialCardCondition_30 G →
  NormedAddCommGroupInnerProduct_3 G'
def LiftEtaleCoordinatesCondition_5 : Prop := ∀ G G', Lift G G' → CharZeroIntermediateFieldCondition_2 G → NormedAddCommGroupInnerProduct_3 G → SpecialLinearGroupData G'
def LiftEtaleCoordinatesCondition_3 : Prop := ∀ G G', Lift G G' → PairFilterLogUpdateCommData G → EtaleCoordinates_2 G'
def LiftEtaleCoordinatesCondition_2 : Prop := ∀ G G', Lift G G' → CharZeroIntermediateFieldCondition_2 G → SpecialLinearGroupData G → EtaleCoordinates_2 G → ToLinearMapSmulEqZModAddRightData G'
def LiftEtaleCoordinatesCondition : Prop := ∀ G G', Lift G G' → CharZeroIntermediateFieldCondition_2 G → SpecialLinearGroupData G → EtaleCoordinates_2 G → FamCardCondition G'
def LiftCondition_126 : Prop := ∀ G G', Lift G G' → CharZeroIntermediateFieldCondition_2 G → SpecialLinearGroupData G → FamFormallySmoothCondition G'
def LiftCondition_159 : Prop := ∀ G G', Lift G G' → MvPolynomialCardCondition_17 G → PolynomialMvPolynomialCondition_30 G'
def LiftCondition_190 : Prop := ∀ G G', Lift G G' → PairFilterLogUpdateCommData G → CharZeroIntermediateFieldCondition_2 G → NormedAddCommGroupInnerProduct_3 G → SpecialLinearGroupData G → ToLinearMapSmulEqZModAddRightData G →
  PolynomialMvPolynomialCondition_30 G → MvPolynomialPolynomialCondition_8 G'
def LiftCondition_132 : Prop := MvPolynomialTraceCondition → ∀ G G', Lift G G' → PairFilterLogUpdateCommData G → FamCardCondition G → MvPolynomialSubringCondition_16 G'
def ArithmeticCondition_95 : Prop := SubalgebraMvPolynomialCondition_2 → MvPolynomialSubmoduleCondition_5 → ∀ G G', ClosedConditionDimCondition 1 G G' → PairFilterLogUpdateCommData G → NormedAddCommGroupInnerProduct_3 G → MvPolynomialSubringCondition_16 G →
  ValuationSubringIdealCondition_2 G'

def jumpInProof_3 : ℕ → ℕ := jump^[6] fun b => (b + 2) ^ (b + 2)

def BallEtaleSizedIteratesData : Prop := MatrixMvPolynomialCondition_18 ∧ ValuationCondition jumpInProof_3 ∧ Computable jumpInProof_3 ∧ (∀ g, jumpInProof_3 g ≤ ack 11 (g + 5)) ∧
  ChainLiftValidData jumpInProof_3 fun G => PairFilterLogUpdateCommData G ∧ CharZeroIntermediateFieldCondition_2 G ∧ CharZeroDerivationCondition G

end Arithmetic.EffectiveAlgebra

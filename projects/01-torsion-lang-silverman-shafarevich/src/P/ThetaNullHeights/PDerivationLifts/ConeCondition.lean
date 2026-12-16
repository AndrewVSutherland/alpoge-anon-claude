module
public import P.ThetaNullHeights.SiegelMatrices.LabelLin
public import P.ThetaIntegralModels.ThetaFunctionCharts.IsNoetherianRingCharZeroCondition
public import P.ThetaNullHeights.GradedReductionModels.ConeConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial PDerivationLifts Matrix Arithmetic.CharZeroOpensCondition

structure RedData (B E Θ : Type) (g : ℕ) where
  t : Θ → B
  D : (Fin g → E) → B
  R : Θ → E → E → Θ → B

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : UltrafilterTendstoTendstoCharZero k}

structure ModelBaseDimRedData {T : Type} [CommRing T] [Algebra k T] (M : ModelInProof 𝒮 T) (Λ : RedData 𝒮.Base E Θ 𝒮.dim) where
  η : E → Fin 𝒮.dim → M.carrierInProof_5
  det_eq : ∀ I, (Matrix.of fun i => η (I i)).det = algebraMap _ _ (Λ.D I)
  ℓ : Fin 𝒮.dim → 𝒮.EtaleCoordinates → M.Lift
  sub_mem : ∀ b c c', M.subgroupGtArithmeticAction.red (ℓ b c) - M.subgroupGtArithmeticAction.red (ℓ b c') ∈ M.subgroupGtArithmeticAction.overlap c c'
  matrixDim_3 : ∀ f i, ∃ (v : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) M.carrierInProof_5) (d : 𝒮.EtaleCoordinates → Derivation ℤ M.Lift M.Lift),
    (∀ c b, d c (algebraMap _ _ b) = algebraMap _ _ ((M.partDerivative f).part i b)) ∧
    (∀ c, ∀ z ∈ M.subgroupGtArithmeticAction.liftedAlgebraHsurj c, d c z ∈ M.subgroupGtArithmeticAction.liftedAlgebraHsurj c) ∧
    (∀ c z, d c z = d M.subgroupGtArithmeticAction.origin z - ∑ a, ∑ b, v a b • (ℓ b c * M.subgroupGtArithmeticAction.derivationInProof_7 a z)) ∧
    ∀ a e e', 2 ^ 𝒮.dim * algebraMap _ _ (Λ.t a) ^ 2 * (η e ⬝ᵥ v *ᵥ η e') =
      ∑ c, algebraMap _ _ (Λ.R a e e' c) * (M.partDerivative f).part i (algebraMap _ _ (Λ.t c))

structure BaseDimGenRedData (𝒜 : GenIndexLocRedData 𝒮) (Λ : RedData 𝒮.Base E Θ 𝒮.dim) where
  gen : ModelBaseDimRedData 𝒜.gen Λ
  loc : ∀ a, ModelBaseDimRedData (𝒜.loc a) Λ
  res : ∀ a e, (𝒜.res a).matrix *ᵥ (fun i => (𝒜.res a).mvPolynomialInProof_36 ((𝒜.loc a).subgroupGtArithmeticAction.base ((loc a).η e i))) =
    fun i => 𝒜.gen.subgroupGtArithmeticAction.base (gen.η e i)
  toAlgebraSubtype : ∀ t e, (𝒜.toAlgebraSubtype t).matrix *ᵥ (fun i => (𝒜.toAlgebraSubtype t).mvPolynomialInProof_36 (𝒜.gen.subgroupGtArithmeticAction.base (gen.η e i))) =
    fun i => (t : k) • 𝒜.gen.subgroupGtArithmeticAction.base (gen.η e i)

section Laws
variable (𝒜 : GenIndexLocRedData 𝒮) (Λ : RedData 𝒮.Base E Θ 𝒮.dim) (p b : ℕ) {ℒ : Type} (P₀ : ℒ → 𝒮.Frame → E → 𝒮.Red)
  (P : ℒ → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red)

def CoeffIsWeightedHomogeneousCondition_2 : Prop := ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒮.naturalInProof_7 + 1) + b) ∧
  (∀ i, P l f e i ∈ 𝒮.grade (p * 𝒮.naturalInProof_7 + b)) ∧ ∑ i, P l f e i * 𝒮.red (𝒮.frame f i) ^ p = 0

def RedUpdateCondition : Prop := ∀ l f e I,
  𝒮.red (Λ.D I) ^ p * P₀ l f e = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P₀ l f (I j) ∧
    ∀ i, 𝒮.red (Λ.D I) ^ p * P l f e i = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P l f (I j) i

def RedBaseCondition_2 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.ElimCondition_2 x →
  MapAddDepMapMulLeftEqAddData p (x.comp 𝒮.red) 1 δ → ∀ l f f' e,
    x (𝒮.red (𝒮.jacobian f')) ^ p * (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i)) =
      x (𝒮.red (𝒮.jacobian f)) ^ p * (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))

def RedBaseCondition : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A), 𝒜.ElimCondition_2 x →
  (∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) → ∀ a f I,
  IsUnit (x (𝒮.red (Λ.t a * 𝒮.jacobian f * Λ.D I))) → ∀ z : E → A,
  (∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R a e e' c)) * v (Λ.t c) = 0) →
    ∀ l, ∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p = 0

def RedCoordCondition : Prop := ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) f I (ξ : 𝒮.Coord → A), 𝒜.RegularImpl x →
  x (𝒮.red (𝒮.jacobian f * Λ.D I)) ≠ 0 →
    LinearIndependent A fun j l => x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i

def LawsCondition : Prop := CoeffIsWeightedHomogeneousCondition_2 p b P₀ P ∧ RedUpdateCondition Λ p P₀ P ∧ RedBaseCondition_2 𝒜 p P₀ P ∧ RedBaseCondition 𝒜 Λ p P ∧ RedCoordCondition 𝒜 Λ P₀ P
end Laws

def PrimeCharPCondition_138 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E]
  [DecidableEq E] [Fintype Θ] (𝒮 : UltrafilterTendstoTendstoCharZero k) (𝒜 : GenIndexLocRedData 𝒮) (Λ : RedData 𝒮.Base E Θ 𝒮.dim) (b : ℕ), p ≠ 2 →
  BaseDimGenRedData 𝒜 Λ → 𝒮.rank * 𝒮.integerInProof_5 + (𝒮.rank + 1) * 𝒮.monicConditionFactorial = b →
    ∃ (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _), LawsCondition 𝒜 Λ p b P₀ P

def MinorMatrixCondition {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} (F : OpenFrameMemberRedData R K g) (ι : E → F.carrierInProof_4)
    (Λ : RedData R E Θ g) : Prop := F.naturalInProof_5 = 1 ∧ (∀ I, Λ.D I = F.minor (ι ∘ I)) ∧
  ∀ f i, ∃ (v : Matrix (Fin g) (Fin g) K) (d : F.carrierInProof_3 → Derivation ℤ K K),
    (∀ c j, d c (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) ∧
    (∀ o c a, d c (F.coord a / F.coord c) ∈ chartImpl (localizationAwayMap K (F.den o)) F.coord c) ∧
    (∀ c z, d c z = d F.origin z - ∑ j, ∑ l, v j l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin) * F.deriv j z)) ∧
    (∀ o e e', F.carrierInProof_2 e ⬝ᵥ v *ᵥ F.carrierInProof_2 e' ∈ localizationAwayMap K (F.den o)) ∧
    ∀ a e e', 2 ^ g * algebraMap R K (Λ.t a) ^ 2 * (F.carrierInProof_2 (ι e) ⬝ᵥ v *ᵥ F.carrierInProof_2 (ι e')) =
      ∑ c, algebraMap R K (Λ.R a e e' c) * d F.origin (algebraMap R K (Λ.t c))

def IsNoetherianRingCharZeroCondition : Prop := ∀ (R K E Θ : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
  [Algebra R K] [Fintype Θ] (g : ℕ), 0 < g → ∀ (F : OpenFrameMemberRedData R K g) (ι : E → F.carrierInProof_4) (Λ : RedData R E Θ g)
  (k : Type) [Field k] (ρ : F.NumberFieldFinrankCondition k), Nonempty F.Open → MinorMatrixCondition F ι Λ → ∃ 𝒜 : GenIndexLocRedData (F.sNeToFinset ρ),
    Nonempty (BaseDimGenRedData 𝒜 Λ) ∧ (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i I,
      IsUnit (x (ρ.red (F.den i * F.minor I))) → ρ.red (F.minor I) ≠ 0 → 𝒜.ElimCondition_2 x) ∧
    ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.RegularImpl x

def ConeFintypeDecEqLabelData.encodeBound {𝒞 : Cone} {g g' : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (h : g = g') {B : Type} [CommRing B]
    (π : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* B) : RedData B 𝓗.E 𝒞.θ g' :=
  ⟨fun a => π (X (.inl a)), fun I => π (𝓗.D (I ∘ Fin.cast h)), fun a e e' c => π (𝓗.R a e e' c)⟩

def ConeFintypeDecEqLabelData.RootMvPolynomialCondition_3 {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (b p₀ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ), root.IsWeightedHomogeneous 𝒞.expBound 0 ∧ q.Monic ∧
    Polynomial.aeval root q ∈ 𝒞.I ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    (∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) ∧ (q.map (Int.castRingHom (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p))).Separable ∧
    ∀ ω : ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p, Polynomial.aeval ω q = 0 → ∃ (𝒮 : UltrafilterTendstoTendstoCharZero (ArithmeticProofFramework.ResidueGeometry.PrimeFieldClosure p)) (𝒜 : GenIndexLocRedData 𝒮)
      (π : 𝒞.ConeIdealMvPolynomialToBaseData (𝒞.idealMvPolynomial_16 root ω) 𝒜) (h : g = 𝒮.dim) (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _),
        𝒮.naturalInProof_7 = 𝒞.k₁ ∧ LawsCondition 𝒜 (𝓗.encodeBound h π.toBase) p b P₀ P

def ConeCondition_6 : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : ConeFintypeDecEqLabelData 𝒞 g) (b p₀ : ℕ), 𝓗.RootMvPolynomialCondition_3 b p₀ → 𝓗.PrimeSubfieldCondition b p₀

end Arithmetic.AbelianHeights.ThetaNullHeight

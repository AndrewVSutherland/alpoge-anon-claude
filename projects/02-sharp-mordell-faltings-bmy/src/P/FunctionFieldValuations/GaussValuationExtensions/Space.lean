import P.FunctionFieldValuations.GaussValuationExtensions.Generate
import P.PointedCurveHeights.FamilyHeightBounds.WeilFamily
import P.PointedCurveHeights.FamilyHeightBounds.Filter

noncomputable section
namespace Arithmetic.FunctionFieldValuations
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module TensorProduct CategoryTheory AlgebraicGeometry SmoothCurve
open scoped Classical Polynomial.Bivariate

structure IrredInlCondition (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  b : X ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper b]
  ι : X.functionField →+* F

attribute [instance] IrredInlCondition.integral IrredInlCondition.proper

namespace IrredInlCondition
variable {F : Type} [Field F] (M : IrredInlCondition F)

def idealMvPowerSeries (y : M.X) : Subring F := (localRing y).map M.ι

def CommGroupTopologicalSpaceOpenData (U : M.X.Opens) (A : Subring F) : Prop := IsAffineOpen U ∧ genericPoint M.X ∈ U ∧
  M.ι '' specialisesLeLogHeight U = A ∧ ∀ y, y ∈ U ↔ A ≤ M.idealMvPowerSeries y

end IrredInlCondition

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

structure SpaceImpl {Q : Fin m → valuationSubringInProof K L} {d : Derivation K L L} {k : ℕ} (A : GenIndexLocRedData Q d k) : Type 1 where
  X : IrredInlCondition L
  T : IrredInlCondition K
  π : X.X ⟶ T.X
  [proper : IsProper π]
  V : Fin A.n → T.X.Opens
  U : Fin A.n → Bool → X.X.Opens
  chartImpl : ∀ j ∈ A.J, T.CommGroupTopologicalSpaceOpenData (V j) (natDegreeLtDerivative A.ρ j) ∧ (∀ b, X.CommGroupTopologicalSpaceOpenData (U j b) ((A.Δ j).ring (natDegreeLtDerivative A.ρ j) b)) ∧
    π ⁻¹ᵁ V j = U j false ⊔ U j true
  cover : ∀ t, ∃ j ∈ A.J, t ∈ V j
  compat : ∀ (y : X.X) (a : T.X.presheaf.stalk (π y)),
    X.ι (algebraMap _ _ (π.stalkMap y a)) = algebraMap K L (T.ι (algebraMap _ _ a))
  iteratedPreimage : ∀ y, ∃ j ∈ A.J, ∃ b, ∃ c ∈ (A.Δ j).valuationConditionIff b, ∃ O, y ∈ O ∧ O ≤ U j b ∧ X.CommGroupTopologicalSpaceOpenData O (c.ring (natDegreeLtDerivative A.ρ j))

def SpaceImpl.OriginValueCondition {Q : Fin m → valuationSubringInProof K L} {d : Derivation K L L} {k : ℕ} {A : GenIndexLocRedData Q d k} (S : SpaceImpl A) (l : L)
    (g : S.X.X → S.X.X.functionField) (w : EtaleCoordinates K L m → L) : Prop := ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).valuationConditionIff b, ∀ y,
  c.ring (natDegreeLtDerivative A.ρ j) ≤ S.X.idealMvPowerSeries y → SubringCondition_4 (S.X.idealMvPowerSeries y) (l * S.X.ι (g y) / w c)

structure ModelValuationSubringFieldAdjoinData (Δ : BaseRedAlgebraMapOnFunData K L m) (R : Subring K) (Q : Fin m → valuationSubringInProof K L) (E : Type) {M : Type} [Field E] [Field M]
    [Algebra E M] (P : Set (ValuationSubring M)) : Type where
  ψ : R →+* E
  χ : ∀ b, Δ.ring R b →+* M
  x : M
  tr : Transcendental E x
  const : ∀ b a, χ b (algebraMap R _ a) = algebraMap E M (ψ a)
  overlap : ∀ (y : Δ.ring R false) (y' : Δ.ring R true) (n : ℕ), y.1 = y'.1 * Δ.f ^ n → χ false y = χ true y' * x ^ n
  range : ∀ b, gen (⊤ : Subring E) (Set.range (χ b)) = subringInProof_23 (⊤ : Subring E) (if b then x⁻¹ else x)
  inj : ∀ b, letI := ψ.toAlgebra; ∀ Λ : E ⊗[R] Δ.ring R b →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap E M a * χ b y) →
    Function.Injective Λ
  marks : ∀ b, ∀ c ∈ Δ.valuationConditionIff b, ∀ (h a : Δ.ring R b) (O : ValuationSubring M), h.1 = c.val c.h → a.1 = c.existsMvPolynomialAeval_2 Q →
    Over E O → (if b then x⁻¹ else x) ∈ O → O.valuation (χ b h) = 1 → (O.valuation (χ b a) < 1 ↔ O ∈ P)

structure LocLocValuationIdentitySourceData (m : ℕ) : Type 1 where
  K : Type
  L : Type
  [small : Field K]
  [closed : IsAlgClosed K]
  [zero : CharZero K]
  [largeImpl : Field L]
  [algebra : Algebra K L]
  [fn : submoduleInProof_4 K L]
  Q : Fin m → valuationSubringInProof K L
  d : Derivation K L L
  ne : d ≠ 0
  A : GenIndexLocRedData Q d 16
  j : Fin A.n
  mem : j ∈ A.J

attribute [instance] SpaceImpl.proper LocLocValuationIdentitySourceData.small LocLocValuationIdentitySourceData.closed LocLocValuationIdentitySourceData.zero LocLocValuationIdentitySourceData.largeImpl LocLocValuationIdentitySourceData.algebra LocLocValuationIdentitySourceData.fn

def LocLocValuationIdentitySourceData.SrcCompatAevalIffTgtData (σ : LocLocValuationIdentitySourceData m) (E : Type) {M : Type} [Field E] [Field M] [Algebra E M] (P : Set (ValuationSubring M)) :
    Prop := Nonempty (ModelValuationSubringFieldAdjoinData (σ.A.Δ σ.j) (natDegreeLtDerivative σ.A.ρ σ.j) σ.Q E P)

structure IdealMvPolynomialCutMoveData (N : ℕ) (P : Fin m → valuationSubringInProof K L) (x y : L) (G : K[X][Y]) (a b : Fin m → K) : Prop where
  tr : Transcendental K x
  monic : G.Monic
  degree : G.natDegree = finrank K⟮x⟯ L
  le : G.natDegree ≤ N ∧ ∀ i, (G.coeff i).natDegree ≤ N
  root : aevalAeval x y G = 0
  top : K⟮x, y⟯ = ⊤
  point : ∀ j (P' : valuationSubringInProof K L), P' = P j ↔ P'.1 (x - algebraMap K L (a j)) < 1 ∧ P'.1 (y - algebraMap K L (b j)) < 1

def ValuationSubringDerivationCondition_2 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → valuationSubringInProof K L} {d : Derivation K L L}
    {k : ℕ} {A : GenIndexLocRedData Q d k}, SpaceImpl A → Prop) : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L)
  (d : Derivation K L L) (k : ℕ) (A : GenIndexLocRedData Q d k) (S : SpaceImpl A), d ≠ 0 → 0 < k → P S

def CharZeroOpensCondition : Prop := ∀ (F : Type) [Field F] [CharZero F], (∀ (ι : Type) [Fintype ι] (ρ : ι → F), ρ ≠ 0 →
  ∃ (M : IrredInlCondition F) (U : ι → M.X.Opens), (∀ j, ρ j ≠ 0 → M.CommGroupTopologicalSpaceOpenData (U j) (natDegreeLtDerivative ρ j)) ∧ ∀ y, ∃ W : ValuationSubring F,
    M.idealMvPowerSeries y ≤ W.toSubring ∧ ∀ j, ρ j ≠ 0 → natDegreeLtDerivative ρ j ≤ W.toSubring → y ∈ U j) ∧ ∀ M : IrredInlCondition F,
  (∀ U A, M.CommGroupTopologicalSpaceOpenData U A → ∀ h ∈ A, h ≠ 0 → ∃ O ≤ U, M.CommGroupTopologicalSpaceOpenData O (Subring.closure (insert h⁻¹ A))) ∧
    ∀ (F' : Type) [Field F'] (i : F →+* F') (M' : IrredInlCondition F'), (∀ y, ∃ U A, M.CommGroupTopologicalSpaceOpenData U A ∧ A.map i ≤ M'.idealMvPowerSeries y) →
      ∃ π : M'.X ⟶ M.X, IsProper π ∧ ∀ (y : M'.X) (a : M.X.presheaf.stalk (π y)),
        M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))

def ValuationSubringDerivationCondition : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) (d : Derivation K L L) (k : ℕ)
  (A : GenIndexLocRedData Q d k), Nonempty (SpaceImpl A)

def GeometricallyConnectedCondition : Prop := ValuationSubringDerivationCondition_2 fun S => GeometricallyConnected S.π

def UnivAlgebraMapCondition : Prop := IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) (R : Subring K) (c : EtaleCoordinates K L m),
  c.ValuationCondition R Q → (∃ δ : Derivation R (c.ring R) (c.ring R), IsDualising δ ∧ IsNodal δ ∧ ∀ y : c.ring R, y.1 = c.φ →
    SubringCondition_4 (c.ring R) ((δ y).1 / c.val (derivative c.G))) ∧ ∃ a : c.ring R, a.1 = c.existsMvPolynomialAeval_2 Q ∧ a ≠ 0 ∧
      Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
        ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1

def FunctionFieldBaseCondition : Prop := ValuationSubringDerivationCondition_2 fun {_ L} _ _ _ {_ _ d _ _} S => ∃ (θ : Ω[S.X.X.functionField⁄Base S.π])
  (c : S.X.X → S.X.X.functionField) (l : L), θ ≠ 0 ∧
  (∀ y, ∃ U e, y ∈ U ∧ IsNodalChart S.π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)) ∧
    S.OriginValueCondition l c fun c => d c.φ / c.val (derivative c.G)

def SchemeFunctionFieldCondition : Prop := ValuationSubringDerivationCondition_2 fun {_ _} _ _ _ {_ Q _ _ _} S => ∃ (Z : Scheme.{0}) (z : Z ⟶ S.X.X)
  (f : S.X.X → S.X.X.functionField), IsClosedImmersion z ∧ Etale (z ≫ S.π) ∧ (∀ y, ∃ (U : S.X.X.affineOpens)
    (h : genericPoint S.X.X ∈ U.1) (a : Γ(S.X.X, U.1)), y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, IsUnitAt w ((S.X.X.presheaf.germ U.1 _ h a : S.X.X.functionField) / f w)) ∧
    S.OriginValueCondition 1 f (fun c => c.existsMvPolynomialAeval_2 Q) ∧ ∀ y, y ∈ Set.range z ↔ ¬ IsUnitAt y (f y)

def ValuationBoundCondition_3 : Prop := ValuationSubringDerivationCondition_2 fun {_ L} _ _ _ {_ Q d k _} S => ∀ (l : L) g, S.OriginValueCondition l g (fun c => c.valuationBound_8 Q d) →
  IsAmple S.π g ∧ ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), IsPresentation g s r k

def CharZeroSmoothCurveCondition : Prop := ValuationSubringDerivationCondition_2 fun {_ _} _ _ _ {_ Q _ _ A} S => ∀ j ∈ A.J, ∀ (E : Type) [Field E] [CharZero E]
  (C : SmoothCurve E) (P : Set (ValuationSubring C.field)) f, ModelValuationSubringFieldAdjoinData (A.Δ j) (natDegreeLtDerivative A.ρ j) Q E P →
  S.OriginValueCondition 1 f (fun c => c.existsMvPolynomialAeval_2 Q) → ∃ (t : Spec (.of E) ⟶ S.T.X) (i : C.X ⟶ S.X.X), IsPullback i C.hom S.π t ∧
    ∀ p : C.X, ¬ IsUnitAt (i p) (f (i p)) ↔ ∃ O ∈ P, O.toSubring = localRing p

def InjectiveElimCondition : Prop := ∀ g m : ℕ, ∃ N, IsAlgClosedCharZeroCondition_9 fun K L _ _ _ => ∀ P : Fin m → valuationSubringInProof K L, genusImpl K L = g → Function.Injective P →
  ∃ x y G a b, IdealMvPolynomialCutMoveData N P x y G a b

def CharZeroAlgebraicClosureCondition : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → valuationSubringInProof K L) d k (Δ : BaseRedAlgebraMapOnFunData K L m) (R : Subring K),
  d ≠ 0 → Δ.ValuationCondition R Q d k → (∀ b, ∀ c ∈ Δ.valuationConditionIff b, c.IsSmoothInProof ⊤) ∧ (R ≤ W.toSubring →
    (∀ b, ∀ c ∈ Δ.valuationConditionIff b, c.IsSmoothInProof R) → ∀ V, isReducedCompleteOrthogonal W Δ.f = {V} → Nonempty (ModelValuationSubringFieldAdjoinData Δ R Q (ResidueField W)
      {O | ∃ j P, O = P.1.valuationSubring ∧ AnalyticOnNhdSubfieldCondition.detLog ⟨V, P⟩ Δ.f = detLog W Δ.f (bijectiveKer W (Q j))}))

def NumberFieldFinrankCondition_12 : Prop := ValuationSubringCondition_8 fun {K} L _ _ _ W => ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [submoduleInProof_4 k M]
  (ψ : W →+* k) (x y : L) (G : W[X][Y]) (x' y' : M), Function.Surjective ψ → Transcendental K x → G.Monic →
  K⟮x, y⟯ = ⊤ → aevalAeval x y (G.map (mapRingHom W.subtype)) = 0 → Transcendental k x' → k⟮x', y'⟯ = ⊤ →
  G.natDegree = finrank k⟮x'⟯ M → aevalAeval x' y' (G.map (mapRingHom ψ)) = 0 → genusImpl k M ≤ genusImpl K L ∧
    ∃ (V : OrderEmbOfFinCondition L W) (e : ResidueField W ≃+* k) (e' : V.AlgebraicClosureMvPolynomialCarrier ≃+* M), isReducedCompleteOrthogonal W x = {V} ∧ y ∈ V.V ∧ e' (V.polynomialIdentity x) = x' ∧
      e' (V.polynomialIdentity y) = y' ∧ (∀ a, e (residue W a) = ψ a) ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧
      G.natDegree = finrank K⟮x⟯ L

def FilterCondition : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (σ : Fin N → LocLocValuationIdentitySourceData m), ∀ (M : Type) [Field M]
  [Algebra (AlgebraicClosure ℚ) M] [submoduleInProof_4 (AlgebraicClosure ℚ) M] (P : Fin m → valuationSubringInProof (AlgebraicClosure ℚ) M),
  genusImpl (AlgebraicClosure ℚ) M = g → Function.Injective P →
    ∃ i, (σ i).SrcCompatAevalIffTgtData (AlgebraicClosure ℚ) (Set.range fun j => (P j).1.valuationSubring)

def CharZeroTrdegCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (m : ℕ), P.degree = m → ∃ (M : Type)
  (_ : Field M) (_ : Algebra (AlgebraicClosure ℚ) M) (_ : submoduleInProof_4 (AlgebraicClosure ℚ) M)
  (y : Fin m → valuationSubringInProof (AlgebraicClosure ℚ) M), genusImpl (AlgebraicClosure ℚ) M = P.C.genus ∧ Function.Injective y ∧
  ∀ σ : LocLocValuationIdentitySourceData m, σ.SrcCompatAevalIffTgtData (AlgebraicClosure ℚ) (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (τ : P.Split E m),
      σ.SrcCompatAevalIffTgtData E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing (τ.y j).valuationLtOne_4}

end Arithmetic.FunctionFieldValuations

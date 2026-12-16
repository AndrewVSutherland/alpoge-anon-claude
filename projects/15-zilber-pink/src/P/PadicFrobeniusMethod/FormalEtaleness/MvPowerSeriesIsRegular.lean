import P.PadicFrobeniusMethod.WeightSupportedMatrices.IsSaturated

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts
open Matrix MvPowerSeries PadicFrobenius
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open Ideal (span)

section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
abbrev idealValuationSubring (A : Type) [CommRing A] : Ideal A := span {(p : A)}
def EtaleIdealCondition (η : R →+* S) : Prop := ∃ f : R ⧸ idealValuationSubring p R →+* S ⧸ idealValuationSubring p S, f.Etale ∧ f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp η
def valuationSubringInProof_5 (W : Type) [CommRing W] : Prop := p.Prime ∧ IsRegularIsAdicCompleteCondition p W ∧ (idealValuationSubring p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a
def PrimeAlgebraicNumbersCondition (φ : R →+* R) (φ' : S →+* S) (i : R →+* S) : Prop :=
  IsRegularIsAdicCompleteCondition p S ∧ (idealValuationSubring p S).IsMaximal ∧ Lift p φ' ∧ φ'.comp i = i.comp φ ∧ EtaleIdealCondition p i
structure PadEtaleLamMvPolynomialMvPowerData (W : Type) [CommRing W] (m : ℕ) where
  S : Type
  [ring : CommRing S]
  j : W →+* S
  t : Fin m → S
  pad : IsRegularIsAdicCompleteCondition p S
  etaleLam : EtaleIdealCondition p (MvPolynomial.eval₂Hom j t)
attribute [instance] PadEtaleLamMvPolynomialMvPowerData.ring
variable {p} {m : ℕ} (U V : PadEtaleLamMvPolynomialMvPowerData p W m)
def MvPolynomialIsHomogeneousCondition (π : U.S →+* V.S) : Prop := π.comp U.j = V.j ∧ ∀ i, π (U.t i) = V.t i
def PadEtaleLamMvPolynomialMvPowerData.mvPowerSeries_2 : Set (U.S →+* W) := {z | z.comp U.j = RingHom.id W}
def PadEtaleLamMvPolynomialMvPowerData.MvPolynomialIsHomogeneousCondition_2 (𝒪 : Set (U.S →+* W)) : Prop := ∀ f, (∀ z ∈ U.mvPowerSeries_2, z ∈ 𝒪 → (p : W) ∣ z f) → (p : U.S) ∣ f
abbrev PadEtaleLamMvPolynomialMvPowerData.TrdegOverCondition : Prop := (idealValuationSubring p U.S).IsPrime
def PadEtaleLamMvPolynomialMvPowerData.matrixInProof_7 (z : U.S →+* W) (θ : U.S →+* SubmoduleSystemMatrixCondition m W) : Prop :=
  θ.comp U.j = C ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (U.t i) = C (z (U.t i)) + X i
variable {U V}
def submoduleInProof_12 (π : U.S →+* V.S) (z : U.S →+* W) (s : Set V.S) : Prop := ∃ (B Q : Type) (_ : CommRing B) (_ : CommRing Q) (θ : U.S →+* B)
  (r : B →+* SubmoduleSystemMatrixCondition m W) (β : B →+* Q) (F : V.S →+* Q), U.matrixInProof_7 z (r.comp θ) ∧ IsSaturatedImpl p β ∧ IsRegular (p : Q) ∧ F.comp π = β.comp θ ∧
    ∀ u ∈ s, F u ∈ β.range
end
def ValuationSubringPrimeCondition_7 (Q : ∀ (p : ℕ) {W : Type} [CommRing W] {m : ℕ}, PadEtaleLamMvPolynomialMvPowerData p W m → Prop) : Prop :=
  ∀ p (W : Type) [CommRing W] m (U : PadEtaleLamMvPolynomialMvPowerData p W m), valuationSubringInProof_5 p W → Q p U
def PrimeCondition_38 (Q : ∀ (_ : ℕ) {R S : Type} [CommRing R] [CommRing S], (R →+* S) → ∀ (A : Type) [CommRing A], Prop) : Prop :=
  ∀ (p : ℕ) (R S A : Type) [CommRing R] [CommRing S] [CommRing A] (η : R →+* S), p.Prime → IsRegularIsAdicCompleteCondition p S → EtaleIdealCondition p η → Q p η A

def IdealIsAdicCompleteCondition : Prop := PrimeCondition_38 fun p R S _ _ η B _ => ∀ I : Ideal B, IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
  y.comp η = (Ideal.Quotient.mk I).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk I).comp y' = y ∧ y'.comp η = x
def SubmonoidSubmoduleCondition : Prop := ∀ (p : ℕ) (A T : Type) [CommRing A] [CommRing T] (f : A ⧸ idealValuationSubring p A →+* T), IsRegular (p : A) → f.Etale →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T), IsRegularIsAdicCompleteCondition p B ∧ Function.Surjective q ∧ RingHom.ker q = idealValuationSubring p B ∧
    q.comp i = f.comp (Ideal.Quotient.mk _)
def PrimeMatrixCondition : Prop := PrimeCondition_38 fun p R S _ _ η A _ => ∀ x : R →+* A, IsRegular (p : A) → ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
  (y : S →+* B), IsRegularIsAdicCompleteCondition p B ∧ EtaleIdealCondition p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
    IsAdicComplete (idealValuationSubring p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v
def EtaleIsNoetherianRingCondition : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S), f.Etale → ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
  ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0
def ProdSymCondition : Prop := ValuationSubringPrimeCondition_7 fun p W _ m U => IsNoetherianRing U.S ∧ (idealValuationSubring p U.S).IsRadical ∧
  (∀ 𝔪 : Ideal U.S, 𝔪.IsMaximal → ∃ z ∈ U.mvPowerSeries_2, 𝔪 = (idealValuationSubring p W).comap z) ∧ U.MvPolynomialIsHomogeneousCondition_2 Set.univ ∧
  (∀ h, ∃ (V : PadEtaleLamMvPolynomialMvPowerData p W m) (π : U.S →+* V.S), MvPolynomialIsHomogeneousCondition U V π ∧ IsUnit (π h) ∧ (∀ b, ∃ a k, (p : V.S) ∣ π h ^ k * b - π a) ∧
    (∀ a, (p : V.S) ∣ π a → ∃ k, (p : U.S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (idealValuationSubring p T) T → IsUnit (u h) → ∃! w : V.S →+* T, w.comp π = u) ∧
  ∃ (n : ℕ) (ε : Fin n → U.S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : U.S), 1 - ε i}).IsPrime
def SubmoduleNonnegativeCondition : Prop := ValuationSubringPrimeCondition_7 fun p _ _ _ U => ∀ z ∈ U.mvPowerSeries_2, (∃! θ, U.matrixInProof_7 z θ) ∧ ∀ θ, U.matrixInProof_7 z θ → ∀ r h,
  θ r ∈ span {(p : SubmoduleSystemMatrixCondition _ _), θ h} → ∃ s, IsUnit (z s) ∧ s * r ∈ span {(p : U.S), h}
def IsHausdorffCondition : Prop := ValuationSubringPrimeCondition_7 fun p _ _ m U => (∀ V π, MvPolynomialIsHomogeneousCondition U V π → EtaleIdealCondition p π) ∧ ∃ d : Fin m → KillKillData U.S,
  (∀ i, (∀ w, d i (U.j w) = 0) ∧ ∀ l, d i (U.t l) = if i = l then 1 else 0) ∧
  (∀ (T : Type) [CommRing T] (u : U.S →+* T) (δ : KillKillData T), IsHausdorff (idealValuationSubring p T) T → ∀ f, δ (u f) = ∑ i, u (d i f) * δ (u (U.t i))) ∧
  ∀ τ : Fin m → U.S, IsUnit (of fun i l => d i (τ l)).det → EtaleIdealCondition p (MvPolynomial.eval₂Hom U.j τ)
def NontrivialIsSaturatedCondition : Prop := ValuationSubringPrimeCondition_7 fun p W _ _ U => (∀ 𝒪, U.MvPolynomialIsHomogeneousCondition_2 𝒪 → ∀ (i : ℕ) f, (∀ z ∈ U.mvPowerSeries_2, z ∈ 𝒪 → (p : W) ^ i ∣ z f) → (p : U.S) ^ i ∣ f) ∧
  ∀ V π, MvPolynomialIsHomogeneousCondition U V π → (∀ 𝒪, U.MvPolynomialIsHomogeneousCondition_2 𝒪 → V.MvPolynomialIsHomogeneousCondition_2 {z | z.comp π ∈ 𝒪}) ∧ (∀ 𝒪, V.TrdegOverCondition → U.MvPolynomialIsHomogeneousCondition_2 ((·.comp π) '' 𝒪) → V.MvPolynomialIsHomogeneousCondition_2 𝒪) ∧
    (U.TrdegOverCondition → Nontrivial V.S → IsSaturatedImpl p π ∧ ∃ h, ¬ (p : U.S) ∣ h ∧ ∀ z ∈ U.mvPowerSeries_2, IsUnit (z h) → ∃ z' : V.S →+* W, z'.comp π = z) ∧
    ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap π = P
def ValuationSubringMvPolynomial_2 : Prop := ValuationSubringPrimeCondition_7 fun p W _ m U => U.TrdegOverCondition → ∀ P : Polynomial U.S, P ≠ 0 → ∃ (h : U.S) (V : PadEtaleLamMvPolynomialMvPowerData p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ MvPolynomialIsHomogeneousCondition U V π ∧ ∀ z ∈ U.mvPowerSeries_2, IsUnit (z h) → ∀ θ u, U.matrixInProof_7 z θ → P.eval₂ θ u = 0 →
    ∃ θ' : V.S →+* SubmoduleSystemMatrixCondition m W, θ'.comp π = θ ∧ θ' y = u
def IntermediateFieldIsAlgClosed : Prop := ValuationSubringPrimeCondition_7 fun p W _ _ U => ∀ V π u, MvPolynomialIsHomogeneousCondition U V π → U.TrdegOverCondition → Nontrivial V.S →
  ((∀ z ∈ V.mvPowerSeries_2, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.mvPowerSeries_2, submoduleInProof_12 π z {u} →
    ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r) ∧
  ((∀ z ∈ V.mvPowerSeries_2, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) → (∀ z ∈ U.mvPowerSeries_2, submoduleInProof_12 π z {u}) → u ∈ π.range)
def ValuationSubringCondition_2 : Prop := ValuationSubringPrimeCondition_7 fun p W _ m U => ∀ (κ O : Type) [CommRing O] (y : U.S →+* O) (w : κ → O) (𝒪 : Set ((Fin m → W) × (κ → W))) (i : ℕ),
  (idealValuationSubring p O).IsMaximal → (∀ f : MvPolynomial (Fin m ⊕ κ) W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ MvPolynomial.eval (Sum.elim o.1 o.2) f) →
    (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y ∘ U.t) w)) → ∀ F : MvPolynomial κ U.S,
      (∀ o ∈ 𝒪, ∀ z ∈ U.mvPowerSeries_2, z ∘ U.t = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) → (p : O) ^ i ∣ F.eval₂ y w
def IsIntegralComapCondition : Prop := (PrimeCondition_38 fun p R S _ _ η O _ => ∀ φ (x : R →+* O) (Q : Ideal S), PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) → Q.IsPrime →
    Q.comap η = (idealValuationSubring p O).comap x → ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T) (y : S →+* T), PrimeAlgebraicNumbersCondition p φ ψ i ∧
      y.comp η = i.comp x ∧ Q = (idealValuationSubring p T).comap y) ∧
  ∀ (p : ℕ) (O S : Type) [CommRing O] [CommRing S] φ ψ (i : O →+* S) u, p.Prime → PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) → PrimeAlgebraicNumbersCondition p φ ψ i →
    (∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T), PrimeAlgebraicNumbersCondition p ψ χ γ → PrimeAlgebraicNumbersCondition p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u) → u ∈ i.range
abbrev psImpl (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
def IsAlgClosedLaurentSeriesCondition : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (LaurentSeries k) K]
  [FiniteDimensional (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K], ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap _ K (psImpl k (.C c))) = psImpl k (.C c)) ∧
    ∀ u, ρ u ∈ (psImpl k).range ↔ ((algebraMap _ K).comp (psImpl k)).IsIntegralElem u
def MatrixConditionNontrivialCondition : Prop := MatrixCondition_27 fun {p} e r _ => ∀ m (U V : PadEtaleLamMvPolynomialMvPowerData p e.W m) π, MvPolynomialIsHomogeneousCondition U V π → U.TrdegOverCondition → Nontrivial V.S → ∀ z ∈ U.mvPowerSeries_2,
  ∃ (f : U.S →+* SubmoduleSystemMatrixCondition 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f

section
variable (p : ℕ) {n l m : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
def SubalgebraSubringCondition (g : FlipCondition n A) : Prop := IsUnitCondition H.L g ∧ ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring F)
abbrev affineHeightIdeal (k : ℕ) : FlipCondition n A → FlipCondition n A → Prop := ChevalleyGroups.ForAllDataStdCondition (span {(p : A) ^ k})
def EvalCondition_2 : Set (FlipCondition n W) := {g | g ∈ ChevalleyGroups.G H (ChevalleyGroups.evalGt ⊤ μ) ⊤ ∧ g.map σ = g}
def sumSubDistribSubEqAddNegGt (N : ℕ) (ν : Fin l → ℤ) (A : Type) [CommRing A] : FlipCondition n A := diagonal fun i => (p : A) ^ (2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat
def PeriodPairMatrixPrimData (N : ℕ) : Set (FlipCondition n W) := {x | ∃ ν, ∃ g ∈ EvalCondition_2 H μ σ, (∀ i, |H.wt i ⬝ᵥ ν| ≤ N) ∧ x = sumSubDistribSubEqAddNegGt p H μ N ν W * g}
def subalgebraValuationSubring (π : FlipCondition n A) (i : Fin n) : Prop := π * π = π ∧ (∀ y, Commute π (ad H.L A y)) ∧ π *ᵥ Pi.single i 1 = Pi.single i 1
def mvPolynomialInProof_23 (π : FlipCondition n A) (i : Fin n) (ν : Fin l → ℤ) : Prop := H.wt i ⬝ᵥ ν = 0 ∧ ∀ j, π *ᵥ Pi.single j 1 = 0 → H.wt j ⬝ᵥ ν = 0
def InjInjectivePadicValNatData (k : ℕ) (G : FlipCondition n A) : Prop := ∃ u, DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u ∧ affineHeightIdeal p k u 1 ∧ G = derivationSubmodule p H μ A * u
structure subringInProof_21 (k : ℕ) (a : HasDerivAtCondition n m R) (U : PadEtaleLamMvPolynomialMvPowerData p W m) where
  x : R →+* U.S
  c : HasDerivAtCondition n m U.S
  e : FlipCondition n U.S
  matrixInProof_30 : ∀ i, x (a.t i) = U.t i ∧ c.t i = U.t i
  ok : c.SubringLamCondition p H μ ⊤ ∧ c.φ.comp U.j = U.j.comp σ ∧ InjInjectivePadicValNatData p H μ k c.G
  fr : SubalgebraSubringCondition H e ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ e ∧ (∀ d, MvPowerSeriesLiftCondition H a c d x (RingHom.id _) e) ∧ ∃ G, repEqZero p H a c.φ x G ∧ CommuteIsHomogeneousCondition c.φ G c.G e
variable {p H μ σ} {k : ℕ} {a : HasDerivAtCondition n m R} {U J : PadEtaleLamMvPolynomialMvPowerData p W m}
structure InjectiveRangeCondition_2 (I : subringInProof_21 p H μ σ k a J) (π : U.S →+* J.S) (x : R →+* U.S) : Prop where
  hm : MvPolynomialIsHomogeneousCondition U J π ∧ I.x = π.comp x ∧ π.Finite ∧ IsSaturatedImpl p π
  un : ∀ (A : Type) [CommRing A] φ (y : U.S →+* A) G G' ε, IsRegularIsAdicCompleteCondition p A → Lift p φ → repEqZero p H a φ (y.comp x) G → SubalgebraSubringCondition H ε → AddSubgroupMonoEqZeroOfNegEqZeroOf H μ ε →
    InjInjectivePadicValNatData p H μ k G' → CommuteIsHomogeneousCondition φ G G' ε → ∃! z : J.S →+* A, z.comp π = y ∧ affineHeightIdeal p k (I.e.map z) ε
  tr : ∀ (A : Type) [CommRing A] (z z' : J.S →+* A), IsRegularIsAdicCompleteCondition p A → (idealValuationSubring p A).IsPrime → z.comp π = z'.comp π →
    ∃ g ∈ EvalCondition_2 H μ σ, affineHeightIdeal p k (I.e.map z') (g.map (z.comp J.j) * I.e.map z)
def subringInProof_21.SubalgebraAbsoluteValueCondition (I : subringInProof_21 p H μ σ k a U) (I' : subringInProof_21 p H μ σ k a J) (π : U.S →+* J.S) : Prop := MvPolynomialIsHomogeneousCondition U J π ∧ I'.x = π.comp I.x ∧
  I'.e = I.e.map π ∧ I'.c.φ.comp π = π.comp I.c.φ ∧ I'.c.G = I.c.G.map π ∧ ∀ i, I'.c.A i = π ∘ I.c.A i
end
def ValuationSubringLiftCondition_2 (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : SingleSubmoduleSpanCoprimeData n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → HasDerivAtCondition n m R →
    PadEtaleLamMvPolynomialMvPowerData p W m → Prop) : Prop := DerivationCondition_11 fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : PadEtaleLamMvPolynomialMvPowerData p W m), valuationSubringInProof_5 p W → Lift p σ → Q p H μ σ a U
def SubalgebraForAllDataCondition_2 : Prop := CharZeroLieRingCondition fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : FlipCondition _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  IsUnitCondition H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring F) → SubalgebraSubringCondition H g
def SmoothAdjoinCondition : Prop := CharZeroLieRingCondition fun p _ _ H _ Λ _ => ∀ (A : Type) [CommRing A] (g : FlipCondition _ A) (k : ℕ), IsRegularIsAdicCompleteCondition p A → 0 < k →
  DerivationSubmoduleDiagonalCondition H Λ (g.map (Ideal.Quotient.mk (span {(p : A) ^ k}))) → ∃ g', DerivationSubmoduleDiagonalCondition H Λ g' ∧ affineHeightIdeal p k g' g
def IsUnitSubringCondition : Prop := ValuationSubringLiftCondition_2 fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (coeffEqSum H μ (a.G.map x)) →
    ∃ I : subringInProof_21 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : subringInProof_21 p H μ σ k a U), (∀ V π, MvPolynomialIsHomogeneousCondition U V π → ∃ I', I.SubalgebraAbsoluteValueCondition I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, IsRegularIsAdicCompleteCondition p A → Lift p φ → repEqZero p H a φ (z.comp I.x) G → (AddSubgroupMonoEqZeroOfNegEqZeroOf H μ G ↔ z.comp I.c.φ = φ.comp z)
def GeneralPositionLangCondition : Prop := CharZeroLieRingCondition fun p n _ H μ _ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) (u : FlipCondition n A) (k : ℕ), IsRegularIsAdicCompleteCondition p A → Lift p φ →
  DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u → SubalgebraSubringCondition H u → ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : FlipCondition n B), IsRegularIsAdicCompleteCondition p B ∧ EtaleIdealCondition p i ∧
    i.Finite ∧ (∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap i = P) ∧ Lift p ψ ∧
    ψ.comp i = i.comp φ ∧ DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) h ∧ affineHeightIdeal p k (h.map ψ * u.map i) h ∧ ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε,
      IsRegularIsAdicCompleteCondition p T → Lift p χ → χ.comp y = y.comp φ → DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) ε → affineHeightIdeal p k (ε.map χ * u.map y) ε →
        ∃! z : B →+* T, z.comp i = y ∧ affineHeightIdeal p k (h.map z) ε
def SubringDerivationSubmoduleCondition : Prop := ValuationSubringLiftCondition_2 fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : subringInProof_21 p H μ σ 0 a U) k,
  (∀ u : FlipCondition n U.S, I₀.c.G = derivationSubmodule p H μ U.S * u → SubalgebraSubringCondition H u) →
  ∃ (J : PadEtaleLamMvPolynomialMvPowerData p W m) (I : subringInProof_21 p H μ σ k a J) (π : U.S →+* J.S), InjectiveRangeCondition_2 I π I₀.x
def SubringLiftCondition : Prop := ValuationSubringLiftCondition_2 fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : subringInProof_21 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, IsRegularIsAdicCompleteCondition p A →
  Lift p φ → repEqZero p H I.c φ z G → (∃ Z u, SubmoduleCondition H μ ⊤ Z ∧ DerivationSubmoduleDiagonalCondition H (ChevalleyGroups.evalGt ⊤ μ) u ∧ affineHeightIdeal p k u 1 ∧ G = derivationSubmodule p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ PeriodPairMatrixPrimData p H μ σ N, ∃ G', submoduleInProof_38 p H μ ⊤ G' ∧ CommuteIsHomogeneousCondition φ G G' (x.map (z.comp U.j))
def RingHomLiftCondition : Prop := DerivationCondition_11 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : HasDerivAtCondition _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.SubringLamCondition p H μ Λ' → (∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (RingHom.id R) η Γ) → repEqZero p H a' a.φ η G' → CommuteIsHomogeneousCondition a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    IsRegularIsAdicCompleteCondition p A → Lift p φ → repEqZero p H a φ z G₁ → repEqZero p H a' φ (z.comp η) G₂ → CommuteIsHomogeneousCondition φ G₁ G₂ (Γ.map z)
def IsAlgClosedCharZeroCondition_4 : Prop := DerivationCondition_11 fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : HasDerivAtCondition n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → FlipCondition n (MvPowerSeries ι A)) Γ', IsRegularIsAdicCompleteCondition p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Γ s) ∧ ∀ d : KillKillData (MvPowerSeries ι A), (∀ c, d (C c) = 0) → MvPowerSeriesLiftCondition H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def ValuationSubringIsHomogeneous : Prop := CharZeroCondition_3 fun {p} e _ => ∀ N, (∀ Γ : FlipCondition e.s.N e.W, mvPolynomialInProof_6 p e.H (ChevalleyGroups.evalGt ⊤ e.μ) N Γ → affineHeightIdeal p (2 * N + 1) (Γ.map e.toRingHomSubtype) Γ →
    ∃ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃ g, IsUnitCondition e.H.L g ∧ Γ * derivationSubmodule p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (FlipCondition e.s.N e.W), ↑s ⊆ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N ∧ ∀ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃! x', x' ∈ s ∧
    ∃ g : FlipCondition e.s.N e.W, IsUnit g ∧ x = g * x'
def SubmoduleCondition_11 : Prop := CharZeroCondition_3 fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, PrimeAlgebraicNumbersCondition p φ φ (RingHom.id O) →
  SubmoduleCondition e.H e.μ ⊤ Z → DerivationSubmoduleDiagonalCondition e.H (ChevalleyGroups.evalGt ⊤ e.μ) u → affineHeightIdeal p (4 * N + 1) u 1 → IsUnit (coeffEqSum e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (derivationSubmodule p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N, ∃ g, IsUnitCondition e.H.L g ∧
    constInProof φ (derivationSubmodule p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def MatrixPosDefCondition : Prop := MatrixCondition_27 fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : HasDerivAtCondition _ m R) (a' : HasDerivAtCondition _ m R') (U V : PadEtaleLamMvPolynomialMvPowerData p e.W m) N
  (I : subringInProof_21 p e.H e.μ e.toRingHomSubtype (4 * N + 1) a U) (I' : subringInProof_21 p e.H e.μ e.toRingHomSubtype (4 * N + 1) a V) π, ∀ x ∈ PeriodPairMatrixPrimData p e.H e.μ e.toRingHomSubtype N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* SubmoduleSystemMatrixCondition 1 e.W) (F : V.S →+* r.O), a.SubringLamCondition p e.H e.μ ⊤ → a'.SubringLamCondition p e.H e.μ ⊤ → I.SubalgebraAbsoluteValueCondition I' π →
    IsUnitCondition e.H.L g → AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g → (∀ d, MvPowerSeriesLiftCondition e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → repEqZero p e.H a' I'.c.φ y G' →
    CommuteIsHomogeneousCondition I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → baseVarInProof r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      submoduleInProof_12 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
def SubmonoidEvalConditionCondition : Prop := CharZeroCondition_3 fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (FlipCondition e.s.N e.W)), ↑S ⊆ EvalCondition_2 e.H e.μ e.toRingHomSubtype →
  (∀ g ∈ EvalCondition_2 e.H e.μ e.toRingHomSubtype, affineHeightIdeal p k g 1 ∨ g ∈ ChevalleyGroups.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    subalgebraValuationSubring e.H π i ∧ (∀ ν (u : e.Wˣ), mvPolynomialInProof_23 e.H π i ν → e.toRingHomSubtype u = u → affineHeightIdeal p 1 (h * e.H.finrankEqSubmodule ν u) (e.H.finrankEqSubmodule ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = EvalCondition_2 e.H e.μ e.toRingHomSubtype
def ConstantCoeffDerivationSubmodule : Prop := CharZeroLieRingCondition fun p _ _ H μ Λ _ => ∀ (W : Type) [CommRing W] (σ : W →+* W) m (c : HasDerivAtCondition _ m (SubmoduleSystemMatrixCondition m W)), IsRegularIsAdicCompleteCondition p W → c.SubringLamCondition p H μ Λ →
  (∀ i, c.t i = X i ∧ constantCoeff (c.φ (X i)) = 0 ∧ ∀ w, c.d i (C w) = 0) → c.φ.comp C = C.comp σ → c.G = derivationSubmodule p H μ _ →
  (∀ i, SubmoduleCondition H μ Λ (c.A i)) ∧ ∀ b, ∃! q, constantCoeff q = 1 ∧ c.φ q = q ^ p ∧ ∀ i, c.d i q = q * c.A i b

end PureShimura.PadicEtaleCharts

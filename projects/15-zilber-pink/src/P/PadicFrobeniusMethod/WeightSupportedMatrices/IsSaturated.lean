import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowerSeriesLaurentSeries
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TopCanonicalHeightsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix MvPowerSeries
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

abbrev SubmoduleSystemMatrixCondition (m : ℕ) (A : Type) := MvPowerSeries (Fin m) A
def IsSaturatedSubalgebraCondition (p : ℕ) (A : Type) [CommRing A] : Prop := ∀ a : A, (p : A) ∣ a ^ p → (p : A) ∣ a
def IsSaturatedImpl {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (β : A →+* B) : Prop := ∀ a, (p : B) ∣ β a → (p : A) ∣ a
section
variable (p : ℕ) {n l m : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) (Λ : ChevalleyGroups.LtImpl l) {A R : Type} [CommRing A] [CommRing R]
def mvPolynomialInProof_6 (N : ℕ) (Γ : FlipCondition n A) : Prop := (∀ x, (p : A) ^ N • (Γ * ad H.L A x) = ad H.L A (Γ *ᵥ x) * Γ) ∧
  (∃ Γ', Γ * Γ' = (p : A) ^ (2 * N) • 1) ∧ ∀ i j, Γ i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def constInProof (φ : A →+* A) (G Γ₀ : FlipCondition n A) (N : ℕ) : FlipCondition n A := Γ₀.map (φ ^ N : A →+* A) * submonoidCharZero φ G N
structure Pair (φ : A →+* A) (N : ℕ) (G G' γ : FlipCondition n A) : Prop where
  wn : submoduleInProof_38 p H μ Λ G ∧ submoduleInProof_38 p H μ Λ G'
  up : mvPolynomialInProof_6 p H Λ N γ
  mvPolynomialNeAeval : CommuteIsHomogeneousCondition φ G G' γ
def MetricBallCondition (φ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A) (G₀ G₀' γ : FlipCondition n A) (G G' Γ : FlipCondition n (SubmoduleSystemMatrixCondition m A)) : Prop := ∃ g₀ α α' β β', G₀ = derivationSubmodule p H μ A * g₀ ∧
  (∀ k ∈ ({α, α', β, β'} : Set _), DerivationSubmoduleDiagonalCondition H Λ k ∧ k.map constantCoeff = 1) ∧ α' * γ.map C = γ.map C * α ∧
  β' * (γ.map C * derivationSubmodule p H μ _) = γ.map C * derivationSubmodule p H μ _ * β ∧ G = derivationSubmodule p H μ _ * ((β.map φ)⁻¹ * g₀.map C * α) ∧
  G' * β' = G₀'.map C * α' ∧ Γ = β' * γ.map C
def TotalDegreeTopCondition (d : ℕ) (G : FlipCondition n (SubmoduleSystemMatrixCondition 1 A)) : Prop := ∀ i j (s : Fin 1 →₀ ℕ), d < s 0 → coeff s (G i j) = 0
def FamImpl (a : HasDerivAtCondition n m R) (φ : A →+* A) (G : FlipCondition n A) (x : R →+* A) (k : FlipCondition n A) : Prop :=
  DerivationSubmoduleDiagonalCondition H Λ k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k ∧ ∃ G₁, repEqZero p H a φ x G₁ ∧ CommuteIsHomogeneousCondition φ G₁ G k
def HasDerivAtCondition.subringInProof_5 (a : HasDerivAtCondition n m R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (a.t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (a.t i) = τ i
end
structure subringPadicAlgCl {p : ℕ} (e : Loc p) where
  O : Type
  [ring : CommRing O]
  ι : SubmoduleSystemMatrixCondition 1 e.W →+* O
  φ₁ : SubmoduleSystemMatrixCondition 1 e.W →+* SubmoduleSystemMatrixCondition 1 e.W
  φ : O →+* O
  τ : Oˣ
  ρ : O →+* LaurentSeries (IsLocalRing.ResidueField e.W)
  A : ℕ → Subring O
  finrankEqSubmodule : LiftDerivationConditionCondition p e.toRingHomSubtype φ₁ ∧ φ.comp ι = ι.comp φ₁ ∧ τ.1 = ι (X 0)
  ringHomDFunLike : IsRegularIsAdicCompleteCondition p O ∧ Lift p φ ∧ (Ideal.span {(p : O)}).IsMaximal ∧ IsSaturatedImpl p ι
  res : Function.Surjective ρ ∧ ρ p = 0 ∧ ρ τ = HahnSeries.single 1 1 ∧
    ∀ y, (∃ f, HahnSeries.ofPowerSeries ℤ _ f = ρ y) ↔ ∃ s, (p : O) ∣ y - ι s
  mem : ∀ d, ∃ θ : SubmoduleSystemMatrixCondition 1 (SubmoduleSystemMatrixCondition 1 e.W) →+* O, θ.comp C = ι ∧ θ (X 0) = p * τ⁻¹.1 ^ d ∧ A d = θ.range
  sg : ∃ s : O →+* O, s.comp ι = ι.comp (MvPowerSeries.map e.toRingHomSubtype) ∧ s.comp φ = φ.comp s
attribute [instance] subringPadicAlgCl.ring
def subringPadicAlgCl.subringInProof_10 {p : ℕ} {e : Loc p} (r : subringPadicAlgCl e) (d : ℕ) (t : e.w.V) (ev : r.A d →+* e.w.V) : Prop := e.v.ν t.1 < 1 ∧
  (p : ℝ)⁻¹ < e.v.ν t.1 ^ d ∧ (∀ c h, ev ⟨r.ι (C c), h⟩ = e.ι c) ∧ ∀ h, ev ⟨r.τ.1, h⟩ = t
def MatrixCondition_27 (Q : ∀ {p : ℕ} (e : Loc p), subringPadicAlgCl e → ℕ → Prop) : Prop := CharZeroCondition_3 fun e c => ∀ r, Q e r c

def PrimeLiftCondition : Prop := ∀ (p m : ℕ) (A : Type) [CommRing A] (φ₀ : A →+* A), p.Prime → IsRegularIsAdicCompleteCondition p A → Lift p φ₀ →
  (∃! φ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A, LiftDerivationConditionCondition p φ₀ φ) ∧ (∀ φ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A, LiftDerivationConditionCondition p φ₀ φ → Lift p φ) ∧ IsRegularIsAdicCompleteCondition p (SubmoduleSystemMatrixCondition m A) ∧
  (IsSaturatedSubalgebraCondition p A → IsSaturatedSubalgebraCondition p (SubmoduleSystemMatrixCondition m A)) ∧ (∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → ∀ (j : A →+* B) (τ : Fin m → B),
    (∀ i, τ i ∈ I) → ∃! f : SubmoduleSystemMatrixCondition m A →+* B, f.comp C = j ∧ ∀ i, f (X i) = τ i) ∧
  IsAdicComplete (Ideal.span (Set.range (X : _ → SubmoduleSystemMatrixCondition m A))) (SubmoduleSystemMatrixCondition m A) ∧ IsAdicComplete (Ideal.span (insert (p : SubmoduleSystemMatrixCondition m A) (Set.range X))) (SubmoduleSystemMatrixCondition m A) ∧
  IsRegularIsAdicCompleteCondition p (PowerSeries A) ∧ ∃ φ : PowerSeries A →+* PowerSeries A, Lift p φ ∧ φ .X = .X ^ p ∧ ∀ c, φ (.C c) = .C (φ₀ c)
def AddSubmonoidProjCondition : Prop := ∀ (p : ℕ) (A : Type) [CommRing A] (φ : A →+* A) (h : A), p.Prime → IsRegular (p : A) → Lift p φ →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B), IsRegularIsAdicCompleteCondition p B ∧ Lift p ψ ∧ ψ.comp i = i.comp φ ∧ IsUnit (i h) ∧
    (∀ b, ∃ a k, (p : B) ∣ i h ^ k * b - i a) ∧ (∀ a, (p : B) ∣ i a → ∃ k, (p : A) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (f : A →+* T), IsAdicComplete (Ideal.span {(p : T)}) T → IsUnit (f h) → ∃! g : B →+* T, g.comp i = f
def MatrixConditionMonotoneCondition_2 : Prop := CharZeroCondition_3 fun e _ => Nonempty (subringPadicAlgCl e)
def MatrixConditionMonotoneCondition : Prop := MatrixCondition_27 fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ RangeIsAlgClosedCondition p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.subringInProof_10 d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.subringInProof_10 d t ev → ev y = 0) → y = 0
def MatrixConditionIsAlgebraicCondition : Prop := MatrixCondition_27 fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : SubmoduleSystemMatrixCondition 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def PtsMatrixCondition : Prop := MatrixCondition_27 fun {p} _ r _ => ∀ n (c : FlipCondition n r.O) (B B' : FlipCondition n (SubmoduleSystemMatrixCondition 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : FlipCondition n (SubmoduleSystemMatrixCondition 1 _), c = c₀.map r.ι
def MeasurableSpaceMeasureCondition : Prop := MatrixCondition_27 fun {p} e r _ => ∃ (φ₂ : SubmoduleSystemMatrixCondition 2 e.W →+* _) (axImpl : Fin 2 → SubmoduleSystemMatrixCondition 2 e.W →+* SubmoduleSystemMatrixCondition 1 e.W) (pr : Fin 2 → SubmoduleSystemMatrixCondition 1 e.W →+* SubmoduleSystemMatrixCondition 2 e.W)
  (β : SubmoduleSystemMatrixCondition 2 e.W →+* PowerSeries r.O), LiftDerivationConditionCondition p e.toRingHomSubtype φ₂ ∧ IsSaturatedImpl p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (axImpl 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (axImpl i) = (axImpl i).comp φ₂ ∧ constantCoeff.comp (axImpl i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (axImpl i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff

def PairCondition_5 : Prop := CharZeroLieRingCondition fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : FlipCondition n A), IsRegularIsAdicCompleteCondition p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (constInProof φ G γ N) ∧
    (∀ k, DerivationSubmoduleDiagonalCondition H Λ k → AddSubgroupMonoEqZeroOfNegEqZeroOf H μ γ → (AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (k * γ) ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k)) ∧
    ∀ m (ψ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A) G₁ hScIdentity Γ, LiftDerivationConditionCondition p φ ψ → MetricBallCondition p H μ Λ ψ G G' γ G₁ hScIdentity Γ → Pair p H μ Λ ψ N G₁ hScIdentity Γ ∧
      G₁.map constantCoeff = G ∧ hScIdentity.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def SubalgebraForAllDataCondition_3 : Prop := ChevalleyGroups.ForAllDataInProof fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], ChevalleyGroups.SubringLamCondition c (⊤ : Subring A) → ∀ g : FlipCondition _ A,
  DerivationSubmoduleDiagonalCondition H Λ g → ChevalleyGroups.ForAllDataStdCondition (IsLocalRing.maximalIdeal A) g 1 → g ∈ ChevalleyGroups.G H Λ ⊤
def LiftPairCondition_3 : Prop := CharZeroLieRingCondition fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : FlipCondition n B), IsRegularIsAdicCompleteCondition p B → Lift p φ →
  IsSaturatedSubalgebraCondition p B → Pair p H μ Λ φ N G G' Γ → IsUnit (coeffEqSum H μ G) → IsUnit (coeffEqSum H μ G') →
  ∃ Z, SubmoduleCondition H μ Λ Z ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ex H ((p : B) • Z) * constInProof φ G Γ N)
variable {p : ℕ} (e : Loc p)
def Loc.Wf (Λ : ChevalleyGroups.LtImpl e.l) (b h : FlipCondition e.s.N e.K) (G : FlipCondition e.s.N e.W) : Prop := h ∈ ChevalleyGroups.G e.H Λ ⊤ ∧ submoduleInProof_38 p e.H e.μ Λ G ∧
  b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
def SubtypePairCondition (r : subringPadicAlgCl e) (Λ : ChevalleyGroups.LtImpl e.l) (N : ℕ) (b h h' : FlipCondition e.s.N e.K) (G G' Γ : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) : Prop := ∃ G₀ G₀' γ,
  e.Wf Λ b h G₀ ∧ e.Wf Λ b h' G₀' ∧ h' * γ.map e.W.subtype = (p : e.K) ^ N • h ∧ Pair p e.H e.μ Λ e.toRingHomSubtype N G₀ G₀' γ ∧
  MetricBallCondition p e.H e.μ Λ r.φ₁ G₀ G₀' γ G G' Γ ∧ ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G ∧ ¬ (p : SubmoduleSystemMatrixCondition 1 e.W) ∣ coeffEqSum e.H e.μ G'
variable {e} in
def subringPadicAlgCl.ArithmeticCardConditionCarrier (r : subringPadicAlgCl e) (Λ : ChevalleyGroups.LtImpl e.l) (j : ℕ) (Γ : FlipCondition e.s.N (SubmoduleSystemMatrixCondition 1 e.W)) : Prop := ∃ Z, SubmoduleCondition e.H e.μ Λ Z ∧
  AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H ((p : r.O) • Z) * Γ.map r.ι) ∧ ∀ i, r.τ.1 ^ j * Z i ∈ r.A j
def UltrafilterDerivationCondition_2 : Prop := MatrixCondition_27 fun {p} e r c => ∀ Λ b, (∀ h, e.Xb Λ e.μ b h → ∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, ∃ G, e.Wf Λ b (h * k) G) ∧
  (∀ h G, e.Wf Λ b h G → b ∈ ChevalleyGroups.G e.H Λ ⊤ → e.Xb Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.Xb Λ e.μ b h → e.Wf Λ b h G₀ → e.Wf Λ b h' G₀' → e.TotalDegreeCondition N (h⁻¹ * h') →
    ∃ G G' Γ, SubtypePairCondition e r Λ N b h h' G G' Γ ∧ TotalDegreeTopCondition (c * p) G ∧ TotalDegreeTopCondition c Γ
def MatrixConditionCondition_6 : Prop := ∀ c₀ : ℕ, MatrixCondition_27 fun {p} e r c => ∀ Λ N b h h' G G' Γ, SubtypePairCondition e r Λ N b h h' G G' Γ →
  ∃ j, r.ArithmeticCardConditionCarrier Λ j (constInProof r.φ₁ G Γ N) ∧ (TotalDegreeTopCondition (c₀ * p) G → TotalDegreeTopCondition c₀ Γ → j ≤ c * p ^ N)
def MatrixConditionSubringCondition_2 : Prop := MatrixCondition_27 fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : HasDerivAtCondition _ m R) x G₂ (G : FlipCondition _ (SubmoduleSystemMatrixCondition 1 e.W)) g, a.SubringLamCondition p e.H e.μ ⊤ →
  a.subringInProof_5 p → baseVarInProof r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.IsUnitCondition e.H.L g →
  submoduleInProof_38 p e.H e.μ ⊤ G → repEqZero p e.H a r.φ x G₂ → CommuteIsHomogeneousCondition r.φ (G.map r.ι) G₂ g → ∃ f k, FamImpl p e.H e.μ ⊤ a r.φ₁ G f k ∧
    PrimrecPrimrecRelCondition e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)

end PureShimura.PadicFrobenius

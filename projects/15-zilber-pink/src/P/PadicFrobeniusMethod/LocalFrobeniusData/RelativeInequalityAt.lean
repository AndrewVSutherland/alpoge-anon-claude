import P.PadicFrobeniusMethod.LocalFrobeniusData.SubalgebraForAllDataCondition
import P.PadicFrobeniusMethod.LocalFrobeniusData.ContainsSpecialLinearIntermediate3

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)

section
variable (p : ℕ) {n l m : ℕ} (H : SingleSubmoduleSpanCoprimeData n l) (μ : Fin l → ℤ) (Λ : ChevalleyGroups.LtImpl l) {A R : Type} [CommRing A] [CommRing R]
def DerivationSubmoduleDiagonalCondition (g : FlipCondition n A) : Prop := IsUnitCondition H.L g ∧ ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ Λ
def AddSubgroupMonoEqZeroOfNegEqZeroOf (g : FlipCondition n A) : Prop := ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → g i j = 0
def derivationSubmodule (A : Type) [CommRing A] : FlipCondition n A := diagonal fun i => (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat
def submoduleInProof_38 (G : FlipCondition n A) : Prop := ∃ g, DerivationSubmoduleDiagonalCondition H Λ g ∧ G = derivationSubmodule p H μ A * g
def CommuteIsHomogeneousCondition (φ : A →+* A) (G G' c : FlipCondition n A) : Prop := G' * c = c.map φ * G
def coeffEqSum (G : FlipCondition n A) : A := (G.submatrix (fun i : {i // H.wt i ⬝ᵥ μ = 1} => i.1) fun i => i.1).det
def SubmoduleCondition (X : MatrixMvPolynomialCondition n A) : Prop := ∀ i, X i ≠ 0 → H.wt i ⬝ᵥ μ = -1 ∧ H.wt i ∈ Λ
def ex (X : MatrixMvPolynomialCondition n A) : FlipCondition n A := 1 + ad H.L A X + Ring.inverse (2 : A) • ad H.L A X ^ 2
def distLeAdd (I : Ideal A) (x x' : R →+* A) : Prop := ∀ f, x' f - x f ∈ I
def IsRegularIsAdicCompleteCondition (A : Type) [CommRing A] : Prop := IsRegular (p : A) ∧ IsAdicComplete (Ideal.span {(p : A)}) A
def Lift (φ : A →+* A) : Prop := ∀ f, φ f - f ^ p ∈ Ideal.span {(p : A)}
def RangeIsAlgClosedCondition (I : Ideal A) (π : A) : Prop := IsRegular (p : A) ∧ IsRegular π ∧ IsAdicComplete I A ∧ (p : A) ∈ I ∧ π ∈ I ∧
  ∃ q : ℕ → A, (∀ j, (j + 1).factorial • q j = π ^ j) ∧ (∀ j, q (j + 1) ∈ I) ∧ ∀ k, ∀ᶠ j in Filter.atTop, q j ∈ I ^ k
structure HasDerivAtCondition (n m : ℕ) (R : Type) [CommRing R] where
  t : Fin m → R
  d : Fin m → Derivation ℤ R R
  A : Fin m → MatrixMvPolynomialCondition n R
  φ : R →+* R
  G : FlipCondition n R
variable (a : HasDerivAtCondition n m R)
structure HasDerivAtCondition.SubringLamCondition : Prop where
  pad : IsRegularIsAdicCompleteCondition p R ∧ Lift p a.φ
  etaleLam : ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (τ : Fin m → B),
    (∀ i, τ i - x (a.t i) ∈ I) → ∃! x', distLeAdd I x x' ∧ ∀ i, x' (a.t i) = τ i
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  evalEqZero_7 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
  flipCondition : ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (Matrix.of fun i j => a.A i (e j).1).det
  flat : ∀ i, a.G.map (a.d i) + a.G * ad H.L R (a.A i) =
    ad H.L R (∑ j, a.d i (a.φ (a.t j)) • fun c => a.φ (a.A j c)) * a.G
  wn : submoduleInProof_38 p H μ Λ a.G
def supportMemIdeal : List (Fin m) → FlipCondition n R
  | [] => 1
  | i :: s => (supportMemIdeal s).map (a.d i) + supportMemIdeal s * ad H.L R (a.A i)
def PrimrecPrimrecRelCondition (I : Ideal A) (x x' : R →+* A) (Y : FlipCondition n A) : Prop := distLeAdd I x x' ∧ ∃ q : (Fin m → ℕ) → A,
  (∀ J, (∏ i, (J i).factorial) • q J = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i) ∧ ∀ k, ∀ᶠ N in Filter.atTop,
    ChevalleyGroups.ForAllDataStdCondition (I ^ k) Y (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      q J • (supportMemIdeal H a ((List.finRange m).flatMap fun i => List.replicate (J i) i)).map x)
def repEqZero (φ : A →+* A) (x : R →+* A) (G : FlipCondition n A) : Prop :=
  ∃ Y, PrimrecPrimrecRelCondition H a (Ideal.span {(p : A)}) (x.comp a.φ) (φ.comp x) Y ∧ G = Y * a.G.map x
end
def CharZeroLieRingCondition (Q : ∀ (_ : ℕ) {n l : ℕ}, SingleSubmoduleSpanCoprimeData n l → (Fin l → ℤ) → ChevalleyGroups.LtImpl l → ℕ → Prop) : Prop :=
  ChevalleyGroups.ForAllDataInProof fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c

instance (q : Nat.Primes) : Fact q.1.Prime := ⟨q.2⟩
abbrev expAevalIdentity (p : ℕ) := ∀ q : {q : Nat.Primes // q.1 ≠ p}, ℚ_[q.1.1]
structure submoduleInProof_7 where
  s : matrixInProof_3.DepTauCardDepData
  l : ℕ
  H : SingleSubmoduleSpanCoprimeData s.N l
  μ : Fin l → ℤ
  hH : ChevalleyGroups.Std H ∧ H.L = s.L ∧ ∀ a, H.wt a ⬝ᵥ μ + 1 = (s.w a : ℕ)
structure Loc (p : ℕ) extends submoduleInProof_7 where
  v : MatrixSubmoduleArithmeticAction p
  cp : ToMonoidHomUnderTheory.affineHeightIdeal v
  w : matrixInProof_3.valuationSubringInProof p
  valuationLePow_2 : ∀ x, x ∈ w.V ↔ v.ν x ≤ 1
  K : Subfield ℂ
  σ : K ≃+* K
  hK : (∀ x, (σ x : ℂ) = v.σ x) ∧ ∀ x, x ∈ K ↔ ∀ ε : ℝ, 0 < ε →
    ∃ b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}, v.ν (x - b) < ε
  ϖ : Kˣ
  hϖ : ϖ.1 = p
section
variable {p : ℕ} (e : Loc p)
def Loc.W : ValuationSubring e.K := e.w.V.comap e.K.subtype
def Loc.ι : e.W →+* e.w.V := (e.K.subtype.comp e.W.subtype).codRestrict e.w.V fun a => a.2
def Loc.toRingHomSubtype : e.W →+* e.W := (e.σ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
  (e.valuationLePow_2 _).2 (((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1).trans_le ((e.valuationLePow_2 _).1 a.2))
def Loc.Xb (Λ : ChevalleyGroups.LtImpl e.l) (μ' : Fin e.l → ℤ) (b h : FlipCondition e.s.N e.K) : Prop := h ∈ ChevalleyGroups.G e.H Λ ⊤ ∧
  ToMonoidHomUnderTheory.AddMonoidAlgebraCondition e.H Λ e.W.toSubring e.ϖ μ' (h⁻¹ * b * h.map e.σ)
def Loc.matrixMvPolynomial_3 (b : FlipCondition e.s.N e.K) : ℕ → FlipCondition e.s.N e.K → FlipCondition e.s.N e.K
  | 0, h => h
  | N + 1, h => b * (Loc.matrixMvPolynomial_3 b N h).map e.σ
def Loc.TotalDegreeCondition (N : ℕ) (g : FlipCondition e.s.N e.K) : Prop := ∀ i j, (p : e.K) ^ N * g i j ∈ e.W
def Loc.SubalgebraToSubringCondition (h h' : FlipCondition e.s.N e.K) : Prop := ∃ k ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring, h' = h * k
end
structure subgroupInProof_12 (D : Dt) (C : D.BaseBaseIsAlgebraicYData) extends submoduleInProof_7 where
  r : ℕ
  N₀ : ℕ
  K₁ : IntermediateField ℚ ℂ
  𝒢 : Set (matrixInProof_3.DomIsDomainIsUnitSubringData C s K₁ N₀)
  𝔱 : CoeffConstantZeroCondition D.n
  factorialBound : matrixInProof_3.ContainsSpecialLinearImpl D D.y₀ 𝔱
  addGtCard : r.Prime ∧ 0 < N₀ ∧ 3 * r ∣ N₀ ∧ matrixInProof_3.placeMax C s 𝒢
  l₀ : ℕ
  H₀ : SingleSubmoduleSpanCoprimeData D.n l₀
  P₀ : FlipCondition D.n ℂ
  derivationEqTop : ChevalleyGroups.Std H₀ ∧ IsUnit P₀ ∧ (∀ i j, IsAlgebraic ℚ (P₀ i j)) ∧ (∀ x, P₀ * ad H₀.L ℂ x = ad D.L ℂ (P₀ *ᵥ x) * P₀) ∧
    ∀ x, ChevalleyGroups.AddSubgroupIsOpenDifferentiableOn H₀ x → P₀ *ᵥ x ∈ Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 𝔱 : Set (MatrixMvPolynomialCondition D.n ℝ)))
structure padicAlgCl (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (p : ℕ) [Fact p.Prime] extends Loc p, subgroupInProof_12 D C where
  δ : FlipCondition D.n ℚ
  𝒜 : ∀ M, Set (matrixInProof_3.EtaleCoordinates w C s M)
  Φ : ∀ {M} (a : matrixInProof_3.EtaleCoordinates w C s M), (a.R →+* a.R) → FlipCondition s.N a.R
  fix : ¬ p ∣ N₀ ∧ (∀ a ∈ K₁, v.σ a = a) ∧ ∀ i j, v.σ (P₀ i j) = P₀ i j
  oneLtLog : matrixInProof_3.SubMembershipCoprimeRedUData w C r 3 D.y₀ 𝔱 δ
  matrixInProof_50 : matrixInProof_3.IntermediateFieldPhiIsDomainXData w C s H 𝒜 Φ 𝒢 r 3 D.y₀ 𝔱 δ
  valuationLePow : ∀ d α y, matrixInProof_3.DenEqvCondition D D d α → matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w C y → matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w C (matrixInProof_3.algebraicIndependentEqZero α y)
  cm : ∀ y ∈ D.X, D.sd y = 0 → matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 w C y
  addBound : ¬ r ∣ 3
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] (e : padicAlgCl D C p)
abbrev subringInProof_4 := Matrix (Fin e.s.N) (Fin D.n) ℂ
def padicAlgCl.subMemSubmodule {M : ℕ} (a : matrixInProof_3.EtaleCoordinates e.w C e.s M) (φ : a.R →+* a.R) : HasDerivAtCondition e.s.N e.s.m a.R := ⟨a.t, a.d, a.A, φ, e.Φ a φ⟩
def matrixInProof_10 {n : ℕ} (p : ℕ) (α : FlipCondition n ℚ) : FlipCondition n (expAevalIdentity p) := α.map fun x _ => (x : ℚ_[_])
def SubfieldCoprimeCondition {n : ℕ} (M : ℕ) (a b : FlipCondition n (expAevalIdentity p)) : Prop := ∀ i j q, ‖(a - b) i j q‖ ≤ ‖(M : ℚ_[q.1.1])‖
def subfieldInProof_3 {n : ℕ} (u : ℕ → FlipCondition n ℤ) (a : FlipCondition n (expAevalIdentity p)) : Prop := ∀ M, 0 < M → M.Coprime p → SubfieldCoprimeCondition M (matrixInProof_10 p (matrixInProof_3.isAlgebraicIff (u M))) a
variable (D p) in
def subgroupZMod : Set (FlipCondition D.n (expAevalIdentity p)) := {a | ∃ d α k, matrixInProof_3.DenEqvCondition D D d α ∧ a = matrixInProof_10 p α * k ∧
  ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.subMembership 3, SubfieldCoprimeCondition M (matrixInProof_10 p (algebraMapIffMul γ)) k}
variable (D p) in
def existsSingle (M : ℕ) : Set (FlipCondition D.n (expAevalIdentity p)) := {k | k ∈ subgroupZMod D p ∧ SubfieldCoprimeCondition M k 1 ∧ SubfieldCoprimeCondition 1 k⁻¹ 0}
def padicAlgCl.subfieldOneMem : Set (FlipCondition D.n (expAevalIdentity p)) := {a | ∃ d α, ∃ k ∈ existsSingle D p 3, matrixInProof_3.DenEqvCondition D D d α ∧ a = matrixInProof_10 p α * k ∧
  ∀ c ∈ e.𝒜 3, ∀ x y E, c.subringInProof_3 x y E → ∃ g ∈ ChevalleyGroups.G e.H ⊤ (⊤ : Subring ℂ), E * matrixInProof_3.idealEqFinrank α = g * E}
structure Pt where
  y : MatrixMvPolynomialCondition D.n ℝ
  a : FlipCondition D.n (expAevalIdentity p)
  E : subringInProof_4 e
variable {e}
def Pt.SubringLamCondition (P : Pt e) : Prop := matrixInProof_3.MvPolynomialIsHomogeneousCondition_4 e.w C P.y ∧ P.a ∈ subgroupZMod D p
def Pt.existsDetNatAbs (P : Pt e) (η : FlipCondition D.n (expAevalIdentity p)) : Pt e := ⟨P.y, P.a * η, P.E⟩
def Pt.finrankIdentity (g : FlipCondition e.s.N e.K) (P : Pt e) : Pt e := ⟨P.y, P.a, g.map e.K.subtype * P.E⟩
def SubgroupEquivSubmoduleCondition (d : ℕ) (P Q : Pt e) : Prop := ∃ α, matrixInProof_3.DenEqvCondition D D d α ∧ Q.y = matrixInProof_3.algebraicIndependentEqZero α P.y ∧ Q.a = matrixInProof_10 p α * P.a ∧ Q.E * matrixInProof_3.idealEqFinrank α = P.E
def Eq (P Q : Pt e) : Prop := ∃ d, d.Coprime p ∧ SubgroupEquivSubmoduleCondition d P Q
def RelativeInequalityAt (P : Pt e) (c : matrixInProof_3.EtaleCoordinates e.w C e.s 3) (x : c.R →+* e.w.V) (h : FlipCondition e.s.N ℂ) : Prop := c ∈ e.𝒜 3 ∧ P.SubringLamCondition ∧
  ∃ Q, Eq P Q ∧ Q.a ∈ existsSingle D p 3 ∧ ∃ E₀, c.subringInProof_3 x Q.y E₀ ∧ Q.E = h * E₀
def KillingFormToSubmoduleCondition (P Q : Pt e) : Prop := ∃ P' Q', Eq P P' ∧ Eq Q Q' ∧ P'.a ∈ existsSingle D p 3 ∧ ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.subMembership 3,
  matrixInProof_3.submoduleAddSubmonoid e.w C (3 * M) 0 (arithmeticAction γ P'.y) Q'.y ∧ SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p (algebraMapIffMul γ) * P'.a) Q'.a
def subringInProof_13 (P Q : Pt e) : Prop := KillingFormToSubmoduleCondition P Q ∧ ∃ c x x' h φ, ∃ (π : e.w.V) (Y : FlipCondition e.s.N e.w.V), RelativeInequalityAt P c x (h * Y.map e.w.V.subtype) ∧
  RelativeInequalityAt Q c x' h ∧ e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹ ∧ PrimrecPrimrecRelCondition e.H (e.subMemSubmodule c φ) (Ideal.span {π}) x x' Y
def intermediateFieldMatrix (P : Pt e) (h b : FlipCondition e.s.N e.K) : Prop := h ∈ ChevalleyGroups.G e.H ⊤ ⊤ ∧ ∃ (c : matrixInProof_3.EtaleCoordinates e.w C e.s 3) (x : c.R →+* e.W),
  RelativeInequalityAt P c (e.ι.comp x) (h.map e.K.subtype) ∧ ∃ φ G, matrixInProof_3.Lift c φ ∧ repEqZero p e.H (e.subMemSubmodule c φ) e.toRingHomSubtype x G ∧
    b * h.map e.σ * G.map e.W.subtype = (p : e.K) • h
structure ValuationAlgebraMapNatTraceDualData (Λ : ChevalleyGroups.LtImpl e.l) (P : Pt e) where
  m : ℕ
  a : HasDerivAtCondition e.s.N m (MvPowerSeries (Fin m) e.W)
  ok : a.SubringLamCondition p e.H e.μ Λ ∧ (∀ i, a.t i = .X i ∧ a.φ (.X i) = .X i ^ p) ∧ ∀ x, a.φ (.C x) = .C (e.toRingHomSubtype x)
  c : matrixInProof_3.EtaleCoordinates e.w C e.s 3
  F : c.R →+* MvPowerSeries (Fin m) e.W
  k : FlipCondition e.s.N (MvPowerSeries (Fin m) e.W)
  iso : IsUnitCondition e.H.L k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ k ∧ ∃ φ G, matrixInProof_3.Lift c φ ∧ repEqZero p e.H (e.subMemSubmodule c φ) a.φ F G ∧ CommuteIsHomogeneousCondition a.φ G a.G k
  h : FlipCondition e.s.N e.K
  constantCoeffMemSubalgebra : h ∈ ChevalleyGroups.G e.H Λ ⊤ ∧ ∃ P₀, subringInProof_13 P P₀ ∧ RelativeInequalityAt P₀ c (e.ι.comp (MvPowerSeries.constantCoeff.comp F))
    (h.map e.K.subtype * k.map fun f => ((MvPowerSeries.constantCoeff f : e.W) : e.K).1)
def ValuationAlgebraMapNatTraceDualData.subringInProof_3 {Λ : ChevalleyGroups.LtImpl e.l} {P : Pt e} (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (ρ : ℝ) (U : Pt e) (ev : MvPowerSeries (Fin Δ.m) e.W →+* e.w.V)
    (g : FlipCondition e.s.N ℂ) : Prop := KillingFormToSubmoduleCondition P U ∧ (∀ x, ev (.C x) = e.ι x) ∧ (∀ i, e.v.ν (ev (.X i)).1 ≤ ρ) ∧ ρ < 1 ∧
  g ∈ ChevalleyGroups.G e.H Λ ⊤ ∧ RelativeInequalityAt U Δ.c (ev.comp Δ.F) (g * Δ.k.map fun f => (ev f).1)
def numberFieldHeight (τ : ℂ ≃+* ℂ) (P Q : Pt e) : Prop := ∃ c x x' h, RelativeInequalityAt P c x h ∧ RelativeInequalityAt Q c x' (h.map τ) ∧ (∀ f, (x' f : ℂ) = τ (x f)) ∧
  ∃ y' u u' E, C.SrcTgtCoreConditionToRData τ P.y y' u ∧ subfieldInProof_3 u u' ∧ Eq ⟨y', u' * P.a, E⟩ Q
variable (e)
structure submoduleInProof_94 (c : ℕ) (Y : ℕ → Pt e → FlipCondition e.s.N e.K → Pt e → Prop) : Prop where
  ex : ∀ N P h b h', intermediateFieldMatrix P h b → e.Xb ⊤ e.μ b h' → e.TotalDegreeCondition N (h⁻¹ * h') → ∃ Q, Y N P h' Q
  mk' : ∀ N P h b h' Q, intermediateFieldMatrix P h b → Y N P h' Q → ∃ h'', intermediateFieldMatrix Q h'' b ∧ e.SubalgebraToSubringCondition (e.matrixMvPolynomial_3 b N h') h''
  uniq : ∀ N P P' h' h'' Q Q', Y N P h' Q → Y N P' h'' Q' → subringInProof_13 P P' → e.SubalgebraToSubringCondition h' h'' → subringInProof_13 Q Q'
  hk : ∀ N P h' Q, ∀ η ∈ e.subfieldOneMem, Y N P h' Q → Y N (P.existsDetNatAbs η) h' (Q.existsDetNatAbs η)
  fr : ∀ N P h' Q, ∀ g ∈ ChevalleyGroups.G e.H ⊤ ⊤, Y N P h' Q → Y N (P.finrankIdentity g) (g * h') (Q.finrankIdentity g)
  cjImpl : ∀ N P h' Q P' Q', Y N P h' Q → numberFieldHeight e.v.σ P P' → numberFieldHeight e.v.σ Q Q' → Y N P' (h'.map e.σ) Q'
  ofRealEqZero : ∀ N P h b h' Q Λ (Δ : ValuationAlgebraMapNatTraceDualData Λ P) (Δ' : ValuationAlgebraMapNatTraceDualData Λ Q), intermediateFieldMatrix P h b → Y N P h' Q → e.Xb Λ e.μ b Δ.h → e.Xb Λ e.μ b h' →
    ∃ U U' ev evalEqZero_5 g, Δ.subringInProof_3 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧ Δ'.subringInProof_3 (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' evalEqZero_5 g ∧
      SubgroupEquivSubmoduleCondition (p ^ (2 * N)) U U' ∧ ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
def SubgroupTopCondition_2 (Q : ∀ {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime], padicAlgCl D C p → ℕ → Prop) : Prop :=
  ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : subgroupInProof_12 D C), Top.CastAddCondition D → ∃ c, 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : padicAlgCl D C p), e.tosubgroupInProof_12 = g → c < p → Q e c
def SubmoduleCondition_22 : Prop := SubgroupTopCondition_2 fun e c => ∃ Y, submoduleInProof_94 e c Y

end PureShimura.PadicFrobenius

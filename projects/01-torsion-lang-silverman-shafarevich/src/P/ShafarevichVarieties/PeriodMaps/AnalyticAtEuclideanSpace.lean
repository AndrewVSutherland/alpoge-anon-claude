import P.ShafarevichVarieties.HolomorphicMaps.ValuationSubringMatrixConditionData
import P.ShafarevichVarieties.AlternantForms.ArithmeticUnivCondition

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties

variable {σ : DepTauCardDepData} {J' : Type}

def submoduleResidueField.aevalEqZero_2 (J : Type) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop :=
  SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, valuationBound_10 ϑ G' P y v = 0
def submoduleResidueField.const (J : Type) (ν : (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ℝ) : Prop :=
  SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
def submoduleResidueField.polynomialIdentity_2 (J : Type) (θ : AddSubmonoidIsFormCondition σ.N' J') (ϑ : AddSubmonoidMultilinearMapCarrier σ J') (ν : (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ℝ) : Prop :=
  SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖valuationBound_10 ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖polynomialMvPolynomial σ.d' θ G' y v₀‖ * ‖valuationBound_10 ϑ G' P y v‖
def submoduleResidueField.differentiableAtGtTop (J : Type) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop :=
  SubmonoidCondition_4 J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] ProjectiveVarietiesCarrier),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, valuationBound_10 ϑ G' P y' v = T y' (η y')
def submoduleResidueField.algebraMapMemEval (J : Type) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop :=
  SubmonoidCondition_4 J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, valuationBound_10 ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < matrixGram (fun a => valuationBound_10 ϑ G' P y (v a)) → ∀ w,
      AnalyticAtExpCondition (fun t => matrixGram fun a => valuationBound_10 ϑ G' P (y + t • w) (v a)) 0 0
def submoduleResidueField.first (J : Type) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop :=
  SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, valuationBound_10 ϑ G' P y ![] ≠ 0 → ∀ w,
    AnalyticAtExpCondition (fun t => ‖valuationBound_10 ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖valuationBound_10 ϑ G' P y ![w]‖ ^ 2 / ‖valuationBound_10 ϑ G' P y ![]‖ ^ 2))
def submoduleResidueField.evalIffFilter (J : Type) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop :=
  SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U, valuationBound_10 ϑ G' P y ![] = 0 → ∀ x ∈ coneImpl (G' y), ∀ β w,
    (∀ a, w a ∈ tangent (gen (G' y)) (RingHom.id ℂ) x) → (P y).natDegreeIdentity (RingHom.id ℂ) β x w = 0
def submoduleResidueField.integralIdentityIdentity_2 (J : Type) (u u' : ℕ) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop :=
  ∃ B : ℝ, SubmonoidCondition_4 J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → addSubmonoidInProof σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), AddSubmonoidIsOpenIsOpenAnalyticOn σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ coneImpl (G₁ y) ↔ (g y).mulVec x ∈ coneImpl (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(elimGt σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ coneImpl (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (adjugateEqPerm (G₁ y) ι κ)‖) →
      ‖valuationBound_10 ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖valuationBound_10 ϑ G' P y ![]‖
def submoduleResidueField.submoduleEqTop (J : Type) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') (ν : (J' → addSubmonoidInProof σ.N') → GenData σ ℂ → ℝ) : Prop :=
  SubmonoidCondition_4 J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ coneImpl (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent (gen (G y)) (RingHom.id ℂ) ((P y).mvPolynomialEqAeval (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).mvPolynomialEqAeval (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖valuationBound_10 ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
def submoduleResidueField.eNNRealLeMetric (J : Type) (ϑ : AddSubmonoidMultilinearMapCarrier σ J') : Prop :=
  SubmonoidCondition_4 J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ coneImpl (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖valuationBound_10 ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).natDegreeIdentity (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

end ProjectiveVarieties

namespace ProjectiveVarieties.Hodge
open SmoothHypersurfaces.Hodge

variable {σ : DepTauCardDepData} {J J' : Type}

def vEqZero (p : E (σ.r * σ.n) → E σ.N') (y : E (σ.r * σ.n)) (a : Fin σ.r × Fin σ.n) : E σ.N' := natAbsEqFactorial p y (finProdFinEquiv a)

def EtaleCoordinatesEvalCondition_2 (G' : J' → addSubmonoidInProof σ.N') (P : GenData σ ℂ) {Z : submonoidInProof_2 (σ.r * σ.n)} (ε : Z.M → FlipCondition σ.N') (Ω : Z.M → ℂ) : Prop :=
  PosTopCardEventuallyCurryIffData (n := σ.r * σ.n) Ω ∧ ∀ (c : EtaleCoordinates (σ.r * σ.n) Z.M) p x β, SourceChartAtCondition c → IdealIndRenameBindData G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
    toPDet_2 Ω c (c x) = P.natDegreeIdentity (RingHom.id ℂ) β (p (c x)) (vEqZero p (c x))
def ConeEvalCondition_3 (G' : J' → addSubmonoidInProof σ.N') (P : GenData σ ℂ) {M : Type} (ε : M → FlipCondition σ.N') (g : FlipCondition σ.N) (e : Fin σ.r → M → FlipCondition σ.N) :
    Prop := ∀ x ∈ coneImpl G', ∀ β z i, eval x (P.h β) ≠ 0 → ε z = continuousLinearMapProj x → e i z = continuousLinearMapProj (g *ᵥ P.mvPolynomialEqAeval (RingHom.id ℂ) β x i)

structure DataImpl (σ : DepTauCardDepData) (J' : Type) where
  m : ℕ
  𝒢 : NormedAddCommGroupNormedSpaceCond (σ.r * σ.n) (Fin m → ℂ)
  Z : (J' → addSubmonoidInProof σ.N') → submonoidInProof_2 (σ.r * σ.n)
  ε : ∀ G', (Z G').M → FlipCondition σ.N'
  K : ∀ G', ModelInProof 𝒢 (Z G')
  Ω : ∀ G', GenData σ ℂ → (Z G').M → ℂ
  e : ∀ G', GenData σ ℂ → Fin σ.r → (Z G').M → FlipCondition σ.N
  γ : ∀ G', GenData σ ℂ → Fin σ.r → (Z G').M → FlipCondition (σ.r * σ.n)
  θ : AddSubmonoidIsFormCondition σ.N' J'
  ϑ : AddSubmonoidMultilinearMapCarrier σ J'

def DataImpl.ν (D : DataImpl σ J') (G' : J' → addSubmonoidInProof σ.N') (P : GenData σ ℂ) : ℝ := √((D.K G').finrankLeMinpoly : ℝ) +
  (σ.N : ℝ) ^ ((σ.n + 1) * σ.r) * |∫ x, (∑ i, D.γ G' P i x).det.re / ((D.Z G').g x).det.re ∂(D.K G').μ|

def DataImpl.SubringLamCondition (D : DataImpl σ J') (J : Type) : Prop := ∀ G',
  (∃ (Z' : submonoidInProof_2 (σ.r * σ.n)) (ε' : Z'.M → FlipCondition σ.N'), AddSubmonoidFormIsHomogeneousData σ.d' G' Z' ε') → AddSubmonoidFormIsHomogeneousData σ.d' G' (D.Z G') (D.ε G') ∧
    (∀ k, (D.K G').finrankLeMinpoly = k → ∃ (b : Fin k → Completion (D.K G').S) (ι : EuclideanSpace ℂ (Fin k × Fin k) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier)
      (ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier), (D.K G').P.OrthonormalCondition b ∧
      (∀ ξ μ, IsHomogeneousEtaleCoordinates σ.d' G' ξ (D.ε G') μ → D.θ G' ξ = ((√(k : ℝ) : ℝ) : ℂ)⁻¹ • ι (inlIdentity (matrixInProof_100 b ((D.K G').flipCondition μ)))) ∧
      ∀ P (j : ℕ) (ξ : Fin j → _) (μ : Fin j → _), (∀ i, IsHomogeneousEtaleCoordinates σ.d' G' (ξ i) (D.ε G') (μ i)) →
        D.ϑ G' P j ξ = ι' (ev ((D.K G').idealInclusion b (List.ofFn μ) (D.Ω G' P)))) ∧
    ∀ (G : J → addSubmonoidInProof σ.N) P, IsHomogeneousPtsSubringGenData G G' P → EtaleCoordinatesEvalCondition_2 G' P (D.ε G') (D.Ω G' P) ∧ ConeEvalCondition_3 G' P (D.ε G') 1 (D.e G' P) ∧
      ∀ i, PosSemidefEtaleCoordinatesCondition (D.e G' P i) (D.γ G' P i)

def DataCondition (q : ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J] [Fintype J'] (dataInProof_11 : DataImpl σ J'), Prop) : Prop :=
  ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J] [Fintype J'] (D : DataImpl σ J'), D.SubringLamCondition J → q σ J J' D

def AddSubmonoidCondition_5 (q : ∀ (σ : DepTauCardDepData) (J J' : Type) (_G : J → addSubmonoidInProof σ.N) (addSubmonoidInProof_16 : J' → addSubmonoidInProof σ.N') (_P : GenData σ ℂ)
    (Z : submonoidInProof_2 (σ.r * σ.n)) (_ε : Z.M → FlipCondition σ.N'), Prop) : Prop := ∀ (σ : DepTauCardDepData) (J J' : Type) (G : J → addSubmonoidInProof σ.N)
  (G' : J' → addSubmonoidInProof σ.N') (P : GenData σ ℂ) (Z : submonoidInProof_2 (σ.r * σ.n)) (ε : Z.M → FlipCondition σ.N'), IsHomogeneousPtsSubringGenData G G' P → AddSubmonoidFormIsHomogeneousData σ.d' G' Z ε →
    q σ J J' G G' P Z ε

def ProjectiveVarietiesAnalyticAt : Prop := ∀ (σ : DepTauCardDepData) (J J' : Type), ProjectiveVarieties.SubmonoidCondition_4 (σ := σ) J J' fun p U _ _ P => ∀ y ∈ U, ∀ x β,
  AnalyticAt ℂ (fun q : E σ.N' × E p => eval q.1 ((P q.2).h β)) (x, y) ∧
  (∀ a : ℂ, a ≠ 0 → eval (a • x) ((P y).h β) = a ^ σ.e * eval x ((P y).h β) ∧
    (P y).mvPolynomialEqAeval (RingHom.id ℂ) β (a • x) = (P y).mvPolynomialEqAeval (RingHom.id ℂ) β x) ∧
  (eval x ((P y).h β) ≠ 0 → (∀ i, AnalyticAt ℂ (fun q : E σ.N' × E p => (P q.2).mvPolynomialEqAeval (RingHom.id ℂ) β q.1 i) (x, y)) ∧
    ∀ w, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') =>
      (P q.1.2).natDegreeIdentity (RingHom.id ℂ) β q.1.1 q.2) ((x, y), w))

def ConeTangentCondition : Prop := AddSubmonoidCondition_5 fun σ _ _ _ G' P _ ε => (∃ Ω, EtaleCoordinatesEvalCondition_2 G' P ε Ω) ∧
  (EtaleCoordinatesEvalCondition_2 G' P ε 0 → ∀ x ∈ coneImpl G', ∀ β w, (∀ a, w a ∈ tangent (gen G') (RingHom.id ℂ) x) →
    P.natDegreeIdentity (RingHom.id ℂ) β x w = 0) ∧
  ∀ (p : E (σ.r * σ.n) → E σ.N') y β, AnalyticAt ℂ p y → eval (p y) (P.h β) ≠ 0 →
    (∀ i, AnalyticAt ℂ (fun z => P.mvPolynomialEqAeval (RingHom.id ℂ) β (p z) i) y) ∧ P.natDegreeIdentity (RingHom.id ℂ) β (p y) (vEqZero p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        natAbsEqFactorial (fun z => P.mvPolynomialEqAeval (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det
def DetEtaleCoordinatesCondition : Prop := AddSubmonoidCondition_5 fun σ _ _ _ G' P Z ε => ∀ g : FlipCondition σ.N, g.det ≠ 0 → (∃ e, ConeEvalCondition_3 G' P ε g e) ∧
  ∀ e, ConeEvalCondition_3 G' P ε g e → (∀ i x, ∃ c q, SourceAnalyticAtCondition (e i) c q x) ∧
    ∀ (c : EtaleCoordinates (σ.r * σ.n) Z.M) p x β i, SourceChartAtCondition c → IdealIndRenameBindData G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      SourceAnalyticAtCondition (e i) c (fun y => g *ᵥ P.mvPolynomialEqAeval (RingHom.id ℂ) β (p y) i) x

def DataCondition_3 : Prop := ∀ (σ : DepTauCardDepData) (J J' : Type), ∃ D : DataImpl σ J', D.SubringLamCondition J

def DataConditionProjectiveVarieties_2 : Prop := DataCondition fun σ J J' _ _ D => ProjectiveVarieties.SubmonoidCondition_4 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) Φ A c₀ c φ Q,
  O ⊆ U → AddSubmonoidEtaleCoordinatesIsOpen G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q → ∀ q ∈ A, ∃ A', IsOpen A' ∧ q ∈ A' ∧
    A' ⊆ A ∧ ∃ F : E (σ.r * σ.n) × E p → ℂ, ContDiffOn ℝ ∞ F A' ∧
      (∀ q ∈ A', DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
      ∀ (t : O) y, (y, t.1) ∈ A' → toPDet_2 (D.Ω (G' t) (P t)) (c t) (φ (y, t)) = F (y, t)
def DataConditionProjectiveVarieties_3 : Prop := DataCondition fun _ J J' _ _ D => ProjectiveVarieties.SubmonoidCondition_4 J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) (hs : s ∈ O)
  (Φ : ∀ t : O, (D.Z (G' s)).M ≃ₜ (D.Z (G' t)).M), O ⊆ U → Φ ⟨s, hs⟩ = Homeomorph.refl _ →
  (∀ x, ∃ A c₀ c φ Q, AddSubmonoidEtaleCoordinatesIsOpen G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧
    (c₀ x, s) ∈ A) →
  ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0

def DataConditionProjectiveVarieties : Prop := DataCondition fun σ J J' _ _ D => ProjectiveVarieties.SubmonoidCondition_4 J J' fun p U _ G' P => ∀ s ∈ U, ∃ O : Set (E p), s ∈ O ∧
  O ⊆ U ∧ ∃ Φ μ', SubmonoidIsOpenIsOpenChartAtData O (fun t => D.Z (G' t)) (D.Z (G' s)) Φ μ' {fun t => D.Ω (G' t) (P t)} ∧
    (∀ t ∈ O, ∀ v μ, IsHomogeneousEtaleCoordinates σ.d' (G' t) (elimGt σ.d' G' t v) (D.ε (G' t)) μ → ModelCondition_3 (μ' t v - μ)) ∧
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0
def DataConditionProjectiveVarieties_4 : Prop := DataCondition fun σ J J' _ _ D => ProjectiveVarieties.SubmonoidCondition_4 J J' fun p U _ G' P => ∀ s ∈ U, ∃ (k : ℕ) (O : Set (E p))
  (θ' : E p → E p →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : E p → Fin k → ℂ), s ∈ O ∧
    AddSubmonoidMatrixCommCommuteData (σ.r * σ.n) k O θ' (fun _ => {x}) ∧ ∀ t ∈ O, (D.K (G' t)).finrankLeMinpoly = k ∧
      (∀ v, ‖inlIdentity (θ' t v)‖ = √(k : ℝ) * ‖polynomialMvPolynomial σ.d' D.θ G' t v‖) ∧ ∃ ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] ProjectiveVarietiesCarrier,
        ∀ (j : ℕ) (v : Fin j → E p), valuationBound_10 D.ϑ G' P t v = ι' (ev ((List.ofFn fun i => θ' t (v i)).prod *ᵥ x t))

def DataConditionProjectiveVarieties_5 : Prop := DataCondition fun _ J J' _ _ D => ProjectiveVarieties.SubmonoidCondition_4 J J' fun _ U _ G' P => ∀ y ∈ U,
  Continuous (fun x => ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re) ∧ ‖valuationBound_10 D.ϑ G' P y ![]‖ ^ 2 =
    ∫ x, ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re ∂(D.K (G' y)).μ

def ProjectiveVarietiesMeasurableSet : Prop := ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J'], ProjectiveVarieties.SubmonoidCondition_4 (σ := σ) J J' fun p U _ G' P =>
  Nonempty (Fin σ.q) → ∃ (Q : ℕ → E (σ.r * σ.n) × E p → E σ.N') (β : ℕ → Fin σ.q) (A : ℕ → Set (E (σ.r * σ.n) × E p)),
    (∀ i, MeasurableSet (A i) ∧ (∃ Ω D O l L, InrInlCondition_4 G' Ω D O l L (Q i) ∧ O ⊆ U ∧ A i ⊆ D ×ˢ O) ∧ ∀ z ∈ A i,
      eval (Q i z) ((P z.2).h (β i)) ≠ 0 ∧ ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → Q i' z' = a • Q i z → i' = i ∧ z' = z) ∧
    ∀ t ∈ U, ∀ x ∈ coneImpl (G' t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • Q i (y, t)

def AddSubmonoidDetCondition_2 : Prop := AddSubmonoidCondition_5 fun σ J _ G G' P Z ε => ∀ (G₁ : J → addSubmonoidInProof σ.N) (X : submonoidInProof_2 σ.n) (ε₁ : X.M → FlipCondition σ.N) (g : FlipCondition σ.N) Ω,
  AddSubmonoidFormIsHomogeneousData σ.d G₁ X ε₁ → g.det ≠ 0 → (∀ x, x ∈ coneImpl G₁ ↔ g *ᵥ x ∈ coneImpl G) → EtaleCoordinatesEvalCondition_2 G' P ε Ω →
    ∃ ψ : Fin σ.r → Z.M → X.M, ConeEvalCondition_3 G' P ε g⁻¹ (fun i z => ε₁ (ψ i z)) ∧ ContinuousEtaleCoordinatesCondition_2 ψ Ω

def push {p : ℕ} (P : E p → GenData σ ℂ) (g : E p → FlipCondition σ.N) (β : Fin σ.q) (i : Fin σ.r) (q : E σ.N' × E p) : E σ.N :=
  (g q.2)⁻¹ *ᵥ (P q.2).mvPolynomialEqAeval (RingHom.id ℂ) β q.1 i

def ConeEvalCondition_2 {N : ℕ} (G ξ : J → addSubmonoidInProof N) (x ν : E N) : Prop :=
  x ∈ coneImpl G ∧ (∀ j, instLogDetMax G x ν j + eval x (ξ j) = 0) ∧ ∀ w, instLogDetMax G x w = 0 → matrixInProof_140 x ν w = 0

def ProjectiveVarietiesAddSubmonoid_2 (q : ∀ (σ : DepTauCardDepData) (Z : submonoidInProof_2 (σ.r * σ.n)) (X : submonoidInProof_2 σ.n) (finiteIndexInProof_42 : Fin σ.r → Z.M → X.M)
    (_μ : Z.M → E (σ.r * σ.n) →L[ℝ] E (σ.r * σ.n)) (realInProof_124 : X.M → E σ.n →L[ℝ] E σ.n)
    (finiteIndexInProof_73 : (Fin σ.r → Z.M → E σ.n) → Prop), Prop) : Prop :=
  ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties.SubmonoidCondition_4 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → addSubmonoidInProof σ.N) (g : E p → FlipCondition σ.N), ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ coneImpl (G₁ y) ↔ g y *ᵥ x ∈ coneImpl (G y)) → ∀ y ∈ U,
    ∀ (Z : submonoidInProof_2 (σ.r * σ.n)) (ε : Z.M → FlipCondition σ.N') (X : submonoidInProof_2 σ.n) (ε₁ : X.M → FlipCondition σ.N) (ψ : Fin σ.r → Z.M → X.M) v μ ν,
      AddSubmonoidFormIsHomogeneousData σ.d' (G' y) Z ε → AddSubmonoidFormIsHomogeneousData σ.d (G₁ y) X ε₁ → ConeEvalCondition_3 (G' y) (P y) ε (g y)⁻¹ (fun i z => ε₁ (ψ i z)) →
      (∀ i, Continuous (ψ i)) → IsHomogeneousEtaleCoordinates σ.d' (G' y) (elimGt σ.d' G' y v) ε μ → IsHomogeneousEtaleCoordinates σ.d (G₁ y) (elimGt σ.d G₁ y v) ε₁ ν →
      q σ Z X ψ μ ν fun w => ∀ z i x η β (c' : EtaleCoordinates σ.n X.M) p₁ (s : ℂ), ε z = continuousLinearMapProj x →
        ConeEvalCondition_2 (G' y) (elimGt σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → SourceChartAtCondition c' → IdealIndRenameBindData (G₁ y) ε₁ c' p₁ (ψ i z) →
        push P g β i (x, y) = s • p₁ (c' (ψ i z)) → chartAtInProof c' (c' (ψ i z)) (w i z) =
          evalEqZero_12 p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z))

def ProjectiveVarietiesAddSubmonoid : Prop := ∀ (σ : DepTauCardDepData) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties.SubmonoidCondition_4 (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → addSubmonoidInProof σ.N) (g : E p → FlipCondition σ.N), ProjectiveVarieties.AddSubmonoidIsOpenIsOpenAnalyticOn σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ coneImpl (G₁ y) ↔ g y *ᵥ x ∈ coneImpl (G y)) → ∀ y ∈ U, ∀ x ∈ coneImpl (G' y), ∀ β i,
      eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) ∧ push P g β i (x, y) ∈ coneImpl (G₁ y) ∧ ∀ v η,
        (∀ j, instLogDetMax (G' y) x η j + eval x (elimGt σ.d' G' y v j) = 0) →
        (∀ j, instLogDetMax (G₁ y) (push P g β i (x, y)) (fderiv ℂ (push P g β i) (x, y) (η, v)) j +
          eval (push P g β i (x, y)) (elimGt σ.d G₁ y v j) = 0) ∧
        ∀ β' (a b : ℂ), a ≠ 0 → eval (a • x) ((P y).h β') ≠ 0 → ∃ a' b' : ℂ,
          push P g β' i (a • x, y) = a' • push P g β i (x, y) ∧ fderiv ℂ (push P g β' i) (a • x, y) (a • η + b • x, v) =
            a' • fderiv ℂ (push P g β i) (x, y) (η, v) + b' • push P g β i (x, y)
def ProjectiveVarietiesCondition_47 : Prop := ProjectiveVarietiesAddSubmonoid_2 fun _ _ _ _ _ _ H => ∃ w, H w
def ProjectiveVarietiesCondition_46 : Prop := ProjectiveVarietiesAddSubmonoid_2 fun _ _ _ ψ μ ν _ => ChartAtSummableBoundCondition ψ μ ν

structure AnalyticAtData : Prop extends DepConditionSourceData where
  (SubalgebraAddBoundMatrixIdentityData : ProjectiveVarietiesAnalyticAt) (SubmoduleMatrixCondition_2 : ConeTangentCondition) (DerivationMvPowerSeriesCondition : DetEtaleCoordinatesCondition) (hasSumTerm : DataConditionProjectiveVarieties) (ContainsSpecialLinearCardCondition_8 : DataConditionProjectiveVarieties_4) (ContainsSpecialLinearCardCondition_11 : DataConditionProjectiveVarieties_5) (MvPolynomialContainsSpecialLinear : ProjectiveVarietiesMeasurableSet) (ContainsSpecialLinearCondition_4 : AddSubmonoidDetCondition_2) (hMap_21 : ProjectiveVarietiesCondition_46)

structure CardConditionDataConditionAnalytic : Prop where
  SubalgebraAddBoundMatrixIdentityData : ProjectiveVarietiesAnalyticAt
  SubmoduleMatrixCondition_2 : DepConditionSourceData → ConeTangentCondition
  DerivationMvPowerSeriesCondition : DepConditionSourceData → ConeTangentCondition → DetEtaleCoordinatesCondition
  CardCondition_7 : DepConditionSourceData → ConeTangentCondition → DetEtaleCoordinatesCondition → DataCondition_3
  hMap_124 : DepConditionSourceData → ProjectiveVarietiesAnalyticAt → DataConditionProjectiveVarieties_2
  hMap_72 : DepConditionSourceData → ProjectiveVarietiesAnalyticAt → DataConditionProjectiveVarieties_3
  hasSumTerm : DepConditionSourceData → DataConditionProjectiveVarieties_2 → DataConditionProjectiveVarieties_3 → DataConditionProjectiveVarieties
  ContainsSpecialLinearCardCondition_8 : DepConditionSourceData → DataConditionProjectiveVarieties → DataConditionProjectiveVarieties_4
  ContainsSpecialLinearCardCondition_11 : DepConditionSourceData → DataConditionProjectiveVarieties_5
  MvPolynomialContainsSpecialLinear : DepConditionSourceData → ProjectiveVarietiesAnalyticAt → ProjectiveVarietiesMeasurableSet
  ContainsSpecialLinearCondition_4 : DepConditionSourceData → ConeTangentCondition → DetEtaleCoordinatesCondition → AddSubmonoidDetCondition_2
  hMap_21 : DepConditionSourceData → ProjectiveVarietiesAnalyticAt → ProjectiveVarietiesAddSubmonoid
  hMap_94 : DepConditionSourceData → ProjectiveVarietiesAddSubmonoid → ProjectiveVarietiesCondition_47
  hMap_102 : DepConditionSourceData → ProjectiveVarietiesAddSubmonoid → ProjectiveVarietiesCondition_47 → ProjectiveVarietiesCondition_46
  hDataConditionGtPolynomialIdentity : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.aevalEqZero_2 J D.ϑ ∧ submoduleResidueField.polynomialIdentity_2 J D.θ D.ϑ D.ν ∧ submoduleResidueField.differentiableAtGtTop J D.ϑ
  hDataConditionGt_2 : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.algebraMapMemEval J D.ϑ ∧ submoduleResidueField.first J D.ϑ
  hDataConditionGtConst : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.const J D.ν ∧ submoduleResidueField.evalIffFilter J D.ϑ
  hDataConditionGt_3 : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.submoduleEqTop J D.ϑ D.ν
  hDataConditionGt : AnalyticAtData → DataCondition fun _ J _ _ _ D => submoduleResidueField.eNNRealLeMetric J D.ϑ
  dataCondition : AnalyticAtData → ∀ N n d : ℕ, ∃ u u' : ℕ, DataCondition fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → submoduleResidueField.integralIdentityIdentity_2 J u u' D.ϑ

theorem CardConditionDataConditionAnalytic.hvImpl (R : CardConditionDataConditionAnalytic) (o : DepConditionSourceData) (tm : ProjectiveVarietiesCondition_30) : ProjectiveVarieties.ArithmeticUnivCondition := by
  have z1Impl := R.SubmoduleMatrixCondition_2 o
  have z2Impl := R.DerivationMvPowerSeriesCondition o z1Impl
  have finCasesExacts := R.hasSumTerm o (R.hMap_124 o R.SubalgebraAddBoundMatrixIdentityData) (R.hMap_72 o R.SubalgebraAddBoundMatrixIdentityData)
  have hAIdentity := R.hMap_21 o R.SubalgebraAddBoundMatrixIdentityData
  have q : AnalyticAtData := ⟨o, R.SubalgebraAddBoundMatrixIdentityData, z1Impl, z2Impl, finCasesExacts, R.ContainsSpecialLinearCardCondition_8 o finCasesExacts, R.ContainsSpecialLinearCardCondition_11 o, R.MvPolynomialContainsSpecialLinear o R.SubalgebraAddBoundMatrixIdentityData, R.ContainsSpecialLinearCondition_4 o z1Impl z2Impl, R.hMap_102 o hAIdentity (R.hMap_94 o hAIdentity)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.dataCondition q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.CardCondition_7 o z1Impl z2Impl σ J J'
  obtain ⟨κ, hκ⟩ := tm (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1, fun k hk =>
    let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.hDataConditionGtPolynomialIdentity q σ J J' D hD
  have b := R.hDataConditionGt_2 q σ J J' D hD
  have e := R.hDataConditionGtConst q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.hDataConditionGt_3 q σ J J' D hD,
    R.hDataConditionGt q σ J J' D hD⟩

end ProjectiveVarieties.Hodge

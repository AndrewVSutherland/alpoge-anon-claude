import P.PureShimuraBounds.CongruenceSpans.GeneralPosition
import P.IntegralShimuraModels.IntegralAffineCharts.MatrixSubmoduleMatrixCondition
import P.IntegralShimuraModels.IntegralLieConnections.RowMat

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C
open Matrix MvPolynomial NumberField PureShimura PureShimura.IntegralLieConnections
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is AlgebraicNumbersImpl)
open matrixInProof_3 (DepTauCardDepData DomIsDomainIsUnitSubringData placeMax idealEqFinrank)
open GaloisActionOnPoints (HasDerivAtCondition)
open IntegralAffineCharts (DetIdentityAlgAlgebraicNumbersToData dualNumber periodPair_4 PrimrecPrimrecRelCondition SubmoduleSubalgebraMonoConditionData)
open M (existsSingle_2 inlEqPow submoduleAddSubmonoid modelInProof_2 ModelElimCondition elimInProof_4 subgroupInProof_8 GeneralPositionImpl)

section
variable (R : ℕ) {σ B : Type} [Fintype σ] [CommRing B] (ρ : σ → B)
def AnalyticOnNhdBallMapsToKroneckerData (a : B) : Prop := ∃ P, TotalDegreeCondition R P ∧ a = aeval ρ P
def MatrixRootCondition : Prop := Fintype.card σ ≤ R ∧ Subring.closure (Set.range ρ) = ⊤ ∧ ElimCardValuationSubringCondition R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ
def TotalDegreeCoeffCondition_3 {N n : ℕ} (P : RangeIsAlgClosedCondition B N n) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)) : Prop := MatrixRootCondition R ρ ∧
  (∀ b, AnalyticOnNhdBallMapsToKroneckerData R ρ (P.t b) ∧ (∀ i, AnalyticOnNhdBallMapsToKroneckerData R ρ (P.d b (ρ i))) ∧ ∀ i, AnalyticOnNhdBallMapsToKroneckerData R ρ (P.l b i) ∧ ∀ j, AnalyticOnNhdBallMapsToKroneckerData R ρ (P.Γ b i j)) ∧
  (∀ i, AnalyticOnNhdBallMapsToKroneckerData R ρ (P.h i) ∧ ∀ j k, AnalyticOnNhdBallMapsToKroneckerData R ρ (P.c i j k)) ∧ ∀ Q ∈ 𝒬, (P.τ Q).totalDegree ≤ R ∧ ∀ e, AnalyticOnNhdBallMapsToKroneckerData R ρ ((P.τ Q).coeff e)
end
def IdealIsMaximalCondition_3 (N R : ℕ) {s : DepTauCardDepData} {σ B : Type} [CommRing B] (ρ : σ → B) (P : RangeIsAlgClosedCondition B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ 𝔪 : Ideal B, 𝔪.IsMaximal → (N : B) ∉ 𝔪 → ∃ (U : Type) (_ : CommRing U) (_ : IsDomain U) (ι : B →+* U) (g : FlipCondition s.N U) (n : ℕ)
    (υ : Fin n → U) (q : Ideal U), IsUnit (N : U) ∧ ι.Etale ∧ subsemiringDep P 𝒬 ι g ∧ q.IsPrime ∧ q.comap ι = 𝔪 ∧ MatrixRootCondition R υ ∧ (∀ i, AnalyticOnNhdBallMapsToKroneckerData R υ (ι (ρ i))) ∧
      ∀ b d a, (∀ j, d (ι (P.t j)) = if b = j then 1 else 0) → addSubgroupLam P ι g d a → (∀ i, AnalyticOnNhdBallMapsToKroneckerData R υ (d (υ i))) ∧ ∀ i, AnalyticOnNhdBallMapsToKroneckerData R υ (a i)
def PrimeIsAlgClosedCondition_11 (N₀ : ℕ) {s : DepTauCardDepData} {B : Type} [CommRing B] (P : RangeIsAlgClosedCondition B s.N s.m) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop :=
  ∀ p e : ℕ, p.Prime → ¬ p ∣ N₀ → 0 < e → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (x : B →+* k), (∀ a, x a ^ p ^ e = x a) →
    ∃ (U : Type) (_ : CommRing U) (ι : B →+* U) (g : FlipCondition s.N U) (y : U →+* k), ι.Etale ∧ subsemiringDep P 𝒬 ι g ∧ y.comp ι = x ∧ ∀ r, y r ^ p ^ e = y r
structure SubmoduleMvPolynomialOutRowData (R : ℕ) (s : DepTauCardDepData) {l : ℕ} (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ) (𝒬 : Finset (MvPolynomial (Fin s.N) ℤ)) : Prop
    extends submoduleInProof_7 s H μ 𝒬 where
  sz : MatrixDerivationCondition s.L R ∧ l ≤ R ∧ (∀ i a, |H.wt i a| ≤ R) ∧ (∀ a, |μ a| ≤ R) ∧ ∀ Q ∈ 𝒬, TotalDegreeCondition R Q
  out : ∃ S : Finset (FlipCondition s.N ℚ), (∀ δ ∈ S, ∀ i j, IsAlgebraicSubringCondition R (δ i j)) ∧ ∀ g, Lie.IsUnitCondition H.L g → ∃ δ ∈ S, ∃ k ∈ ChevalleyGroups.G H ⊤ ⊤, g = k * idealEqFinrank δ
  lang : ∀ (p e : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p], p.Prime → R < p → 0 < e → ∀ g : FlipCondition s.N k, Lie.IsUnitCondition H.L g →
    Commute g (matrixMembership s k) → (∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) g Q = map (Int.castRingHom k) Q) → ∃ u : FlipCondition s.N k, Lie.IsUnitCondition H.L u ∧
      Commute u (matrixMembership s k) ∧ (∀ Q ∈ 𝒬, constantCoeffEqAdd (Int.castRingHom k) u Q = map (Int.castRingHom k) Q) ∧ u.map (· ^ p ^ e) * g = u
variable (F : ℕ → ℕ)
def MvPolynomialTotalDegreeCondition_13 (Q : ∀ (_ : ℕ) {σ B : Type} [Fintype σ] [CommRing B], (σ → B) → Prop) : Prop :=
  ∀ R (σ B : Type) [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] (ρ : σ → B), ContainsSpecialLinearImpl R → MatrixRootCondition R ρ → Q R ρ
def CardCondition_64 : Prop := MvPolynomialTotalDegreeCondition_13 fun R _ B _ _ ρ => ∀ (ι : Type) [Fintype ι] (a : ι → B) b, Fintype.card ι ≤ R → (∀ i, AnalyticOnNhdBallMapsToKroneckerData R ρ (a i)) → AnalyticOnNhdBallMapsToKroneckerData R ρ b →
  (∀ x : B →+* ℂ, (∀ i, x (a i) = 0) → x b = 0) → ∃ N e : ℕ, 0 < N ∧ N ≤ F R ∧ e ≤ F R ∧ ∃ c : ι → B, (∀ i, AnalyticOnNhdBallMapsToKroneckerData (F R) ρ (c i)) ∧
    N * b ^ e = ∑ i, c i * a i
def AlgebraMapLocalizationCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun R _ B _ _ ρ => ∀ n (t : Fin n → B) (N : ℕ), (∀ b, AnalyticOnNhdBallMapsToKroneckerData R ρ (t b)) → 0 < N →
  SubmoduleSubalgebraMonoConditionData (algebraMap B (Localization.Away (N : B)) ∘ t) → SubmoduleSubalgebraMonoConditionData (algebraMap B (Localization.Away ((F R).factorial : B)) ∘ t)
def SubsemiringDepAlgebraMapCondition : Prop := MvPolynomialTotalDegreeCondition_13 fun R _ B _ _ ρ => ∀ (s : DepTauCardDepData) l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) μ 𝒬 (P : RangeIsAlgClosedCondition B s.N s.m), SubmoduleMvPolynomialOutRowData R s H μ 𝒬 → P.SubringLamCondition → TotalDegreeCoeffCondition_3 R ρ P 𝒬 →
  (∀ ε : B →+* ℂ, ∃ g, subsemiringDep P 𝒬 ε g) → SubmoduleSubalgebraMonoConditionData (algebraMap B (Localization.Away (R.factorial : B)) ∘ P.t) →
    ∀ N, 0 < N → (F R).factorial ∣ N → PrimeIsAlgClosedCondition_11 N P 𝒬 ∧ IdealIsMaximalCondition_3 N (F N) ρ P 𝒬
def IsLocalizationAwayCondition : Prop := ∀ R N (s : DepTauCardDepData) (σ B B' : Type) [CommRing B] [CommRing B'] [Algebra B B'] [IsLocalization.Away (N : B) B'] (ρ : σ → B)
  (P : RangeIsAlgClosedCondition B s.N s.m) P' 𝒬, P.mvPolynomialInProof_6 (algebraMap B B') 𝒬 P' → IdealIsMaximalCondition_3 N R ρ P 𝒬 →
    IdealIsMaximalCondition_3 1 R (algebraMap B B' ∘ ρ) P' 𝒬
def subgroupInProof_3 (R : ℕ) {K : dualNumber} (ζ : 𝓞 K) : Prop := IsAlgebraicSubringCondition R ζ ∧ K = .adjoin ℚ {((ζ : K) : ℂ)}
def ContainsSpecialLinearElimCard_3 : Prop := ∀ R, ContainsSpecialLinearImpl R → ∃ (ζ : 𝓞 (existsSingle_2 R)) (N : ℕ), 0 < N ∧ N ≤ F R ∧ subgroupInProof_3 (F R) ζ ∧
  (∀ z, IsAlgebraicSubringCondition R z → AnalyticOnNhdBallMapsToKroneckerData (F R) ![((ζ : existsSingle_2 R) : ℂ), (N : ℂ)⁻¹] z) ∧ (∀ a : 𝓞 (existsSingle_2 R), ((a : existsSingle_2 R) : ℂ) ∈ Subring.closure {((ζ : existsSingle_2 R) : ℂ), (N : ℂ)⁻¹}) ∧
    Ab (F R) fun p V => ∀ a ∈ existsSingle_2 R, V.valuation a < 1 → a / p ∈ V

def subringInProof_13 (D : Dt) (α : FlipCondition D.n ℚ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := matrixInProof_4 α *ᵥ y = y ∧ ∃ (V : ValuationSubring ℂ) (e : ℂ), e ≠ 0 ∧ V.valuation e < 1 ∧
  LinearMap.range (D.pm y).mulVecLin ≤ ⨆ l, ⨆ _ : V.valuation l = V.valuation e, Module.End.eigenspace (idealEqFinrank α).mulVecLin l
section
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n : ℕ} (c : IntegralLieConnections.LstSubgroupCondition μ n)
def cardEqT (w : List (Fin n)) (b : Fin n) (w' : List (Fin n)) (b' : Fin n) : μ.M := c.row w b ⬝ᵥ (isKillingDistinct D.L μ.M)⁻¹ *ᵥ c.row w' b'
def SubMembershipSubmoduleCondition_2 (a : μ.M) : Prop := ∀ γ ∈ D.subMembership 3, ∀ π, μ.SubalgebraAbsoluteValueCondition (algebraMapIffMul γ) π → π a = a
end
def SubmoduleSubMembershipCondition_2 : Prop := ∀ (D : Dt) (W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)), (∀ x, CutOutInWeightContainsSpecial D x → x ∈ W) → (∀ γ ∈ D.subMembership 3, ∀ x ∈ W, idealEqFinrank (algebraMapIffMul γ) *ᵥ x ∈ W) →
  ∀ z, ∀ x ∈ W, ad D.L ℂ z *ᵥ x ∈ W
def GenNeBotCondition : Prop := IsTranscendenceBasisSubringCondition fun {D _} μ {n} c => ∀ N α π y (P : RangeIsAlgClosedCondition μ.M N n) (e Z : FlipCondition N μ.M) (w : Fin N → List (Fin n)) (b : Fin N → Fin n),
  D.subsemiringDep D α → subringInProof_13 D α y → μ.SubalgebraAbsoluteValueCondition α π → c.CoeffEvalCondition y → (∀ i, P.t i = c.t i ∧ SubMembershipSubmoduleCondition_2 (c.t i) ∧ ∀ a, P.d i a = c.δ i a) →
  (∀ i j, (P.l i j ∈ μ.O y ∧ SubMembershipSubmoduleCondition_2 (P.l i j)) ∧ ∀ k, P.Γ i j k ∈ μ.O y ∧ SubMembershipSubmoduleCondition_2 (P.Γ i j k) ∧ e j k ∈ μ.O y ∧ Z j k ∈ μ.O y ∧ SubMembershipSubmoduleCondition_2 (Z j k)) →
  Z * (of fun i => P.supportMemIdeal (w i) (b i)) = 1 → (P.l.map (μ.val y)).rank = n →
  (∀ i, e.map (P.d i) + e * P.Γ i = P.isIntegralToSubring π.toRingHom (P.d i) * e) → P.l.map π * e = (of fun b i => P.d i (π (P.t b))) * P.l →
    ∀ u a, c.row u a = (P.supportMemIdeal u a ᵥ* Z) ᵥ* of fun i => c.row (w i) (b i)
def SubtypeRowCondition : Prop := ValuationSubringCondition_4 fun {_ D} o _ {_} μ ψ {n} a c x L => ∀ s E₀, FInProof D s E₀ → ∃ (P : RangeIsAlgClosedCondition L s.N n) (w : Fin s.N → List (Fin n)) (b : Fin s.N → Fin n),
  P.SubringLamCondition ∧ a.SrcCompatAevalIffTgtData P ∧ Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i)) ∧ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr x))).rank = s.N ∧
    ∀ i, (w i).length ≤ 2 ∧ P.supportMemIdeal (w i) (b i) = Pi.single i 1 ∧ (P.h i = 0 ∨ P.h i = -1)
def TraceCondition : Prop := IsTranscendenceBasisSubringCondition fun {D _} μ {n} c => ∀ N (A : Type) [CommRing A] (P : RangeIsAlgClosedCondition A N n) (φ : A →+* μ.M) 𝓔, Real c P φ 𝓔 →
  𝓔 * (isKillingDistinct D.L μ.M)⁻¹ * 𝓔ᵀ * (of fun i j => φ (P.c i * P.c j).trace) = 1 ∧
    ∀ b j k, φ ((P.l b ᵥ* P.c j) k) = φ (∑ i, (P.l i k * P.supportMemIdeal [i] b j - P.l i j * P.supportMemIdeal [i] b k))
def SecSubgroupZModCondition : Prop := SubalgebraEndCondition fun {T D} o m => ∀ (K : HasDerivAtCondition D) (h : K.N = T.n), ∃ t : ℂ, t ≠ 0 ∧ ∀ I, ∀ y ∈ D.X, T.ev (o.sec y) (m.J I) =
  t * AdelicGaloisAction.pderivDivisibility K.toMatrixIsOpenConvexIsConnectedData (fun i x => T.ev (o.sec x) (m.z (I (i.cast (congrArg (· + 1) h))))) y ^ T.k
abbrev submoduleInProof_6 (n : ℕ) := (Fin 3 → Option (Fin n)) × Fin n
def derivMemW {n : ℕ} (u : submoduleInProof_6 n) : List (Fin n) := (List.ofFn u.1).reduceOption
section
variable (R : ℕ) {T : subgroupInProof} {D : Dt} (o : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate)
def subringInProof_5 : Prop := D.n ≤ R ∧ ModelElimCondition m R ∧ ∃ x g, subringInProof_13 D (o.mat g) (o.pr x) ∧ elimInProof_4 m R x ∧ subgroupInProof_8 m R m g
def subgroupInProof_4 (ξ : T.X) (ε : T.F →+* ℂ) : Prop := GeneralPositionImpl ξ ∧ ∀ f, Val ⊥ ξ f (ε f)
def subringMvPolynomial_3 {n : ℕ} (a : subalgebraInProof_5 m n) (S : T.R → Prop) (f : T.F) : Prop := ∃ e ≤ R, ∃ Φ ∈ T.aevalEqU m.Γ, S Φ ∧
  T.matrixInProof_16 (e * (T.k * (T.n + 1) + 2)) Φ ∧ T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ
end
def SubmoduleCharZeroCondition (Q : ∀ {T : subgroupInProof} (_ : T.AlgebraicNumbersMatrixIntermediate) (_ : ℕ), T.X → (T.F →+* ℂ) → Prop) : Prop := M.CharZeroCondition_7 fun _ m R => ∀ ξ ε, subgroupInProof_4 ξ ε → Q m R ξ ε
def AlgebraicIndependentAdjoinCondition_2 : Prop := SubmoduleCharZeroCondition fun {_} m R ξ ε => ∀ n (a : subalgebraInProof_5 m n) i f, a.subalgebraInProof ξ → SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (ε f) → SubmoduleMatrixCondition ℂ (F R) (inlEqPow m ξ) (ε (a.d i f))
def CardValCondition : Prop := SubmoduleCharZeroCondition fun {T} m R ξ ε => ∀ (ι : Type) [Fintype ι] (f : ι → T.F), Fintype.card ι ≤ R → SubmoduleMatrixCondition ℂ R (inlEqPow m ξ) (ε ∘ f) →
  ∃ S : (ι → ℂ) → Prop, ElimCardValuationSubringCondition (F R) S ∧ S (ε ∘ f) ∧ ∀ v, S v → ∃ x, ∀ i, Val ⊥ x (f i) (v i)
def NumberFieldValuationSubringCondition_2 : Prop := SubmoduleCharZeroCondition fun {T} m R ξ ε => ∀ D (o : SubgroupMatRangeMatData T D) (K : HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K) ψ n (a a' : subalgebraInProof_5 m n) (c c' : IntegralLieConnections.LstSubgroupCondition μ n) g π, FrameCastCondition μ o m ψ →
  (∀ b, ψ (a.t b) = c.t b ∧ ψ (a'.t b) = c'.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f) ∧ ψ (a'.d b f) = c'.δ b (ψ f)) → μ.SubalgebraAbsoluteValueCondition (o.mat g) π →
  subgroupInProof_8 m R m g → a.subalgebraInProof ξ → a'.subalgebraInProof ξ → ∃ κ : submoduleInProof_6 n → submoduleInProof_6 n → T.F, SubmoduleMatrixCondition ℂ (F R) (inlEqPow m ξ) (fun u v => ε (κ u v)) ∧
    (∀ x, a.subalgebraInProof x → a'.subalgebraInProof (g • x) → ∀ u v, ∃ z, Val ⊥ x (κ u v) z) ∧ ∀ u, (π ∘ c'.row (derivMemW u) u.2) ᵥ* (idealEqFinrank (o.mat g)).map (algebraMap ℂ μ.M) =
      ∑ v, ψ (κ u v) • c.row (derivMemW v) v.2
def UniformBoundsCondition_2 (Q : ∀ {T : subgroupInProof} {D : Dt} (_ : SubgroupMatRangeMatData T D) (m : T.AlgebraicNumbersMatrixIntermediate) (_ : ℕ) (s : DepTauCardDepData) (_ : Matrix (Fin s.N) (Fin D.n) ℂ) {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K}
    (_ : T.F →+* μ.M), subalgebraInProof_5 m s.m → IntegralLieConnections.LstSubgroupCondition μ s.m → Prop) : Prop := SubalgebraEndCondition fun {_ D} o m => ∀ R s E₀ (K : HasDerivAtCondition D) (μ : IdealMembershipIsOpenIsCompactData K) ψ (a : subalgebraInProof_5 m s.m)
  (c : IntegralLieConnections.LstSubgroupCondition μ s.m), subringInProof_5 R o m → FInProof D s E₀ → FrameCastCondition μ o m ψ → (∃ x, a.subalgebraInProof x) → (∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) →
    (∀ x, a.subalgebraInProof x → c.CoeffEvalCondition (o.pr x)) → Q o m R s E₀ ψ a c
def submonoidInProof (S : ∀ {T : subgroupInProof}, T.AlgebraicNumbersMatrixIntermediate → ℕ → T.R → Prop) : Prop := UniformBoundsCondition_2 fun {_ _} _ m R _ _ _ _ ψ a c => ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 →
  ∃ f, ψ f = cardEqT c w b w' b' ∧ subringMvPolynomial_3 (F R) m a (S m (F R)) f
def idealMvPowerSeries_3 (S : ∀ {T : subgroupInProof}, T.AlgebraicNumbersMatrixIntermediate → ℕ → T.R → Prop) : Prop := UniformBoundsCondition_2 fun {_ D} _ m R s E₀ _ μ ψ a c => ∀ l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) ν 𝒬, SubmoduleMvPolynomialOutRowData R s H ν 𝒬 →
  ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), (∀ i, (w i).length ≤ 2) → ∀ Q ∈ 𝒬, ∀ e, ∃ f, subringMvPolynomial_3 (F R) m a (S m (F R)) f ∧
    ψ f = (constantCoeffEqAdd (Int.castRingHom μ.M) (E₀.map (algebraMap ℂ μ.M) * (isKillingDistinct D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) Q).coeff e
def OneCoreCondition : Prop := submonoidInProof F (fun _ _ _ => True) ∧ idealMvPowerSeries_3 F fun _ _ _ => True
def SubmonoidAlgebraicNumbersCondition : Prop := submonoidInProof F submoduleAddSubmonoid
def AlgebraicNumbersSubringCondition : Prop := idealMvPowerSeries_3 F submoduleAddSubmonoid
def AlgebraicNumbersSubringCondition_2 : Prop := SubalgebraEndCondition fun {T D} o m => ∀ R s l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) ν 𝒬 E₀ R' (q : Fin 2 → AlgebraicNumbersImpl), subringInProof_5 R o m → SubmoduleMvPolynomialOutRowData R s H ν 𝒬 → FInProof D s E₀ →
  F R ≤ R' → (∀ i, IsAlgebraicSubringCondition R' (q i)) → (∀ z, IsAlgebraicSubringCondition (F R) z → AnalyticOnNhdBallMapsToKroneckerData R' q z) → ∃ (r : ℕ) (a : Fin r → submoduleInProof_22 o m H 𝒬 E₀), (∀ x, D.FiniteDimensionalStarCondition (o.pr x) → AlgImpl x) ∧
    (∀ i j, DenEqvCondition (a i) (a j)) ∧ (∀ c ∈ m.χ, ∃ (k : ℕ) (b : Fin r → T.R), (∀ j, submoduleAddSubmonoid m (F R) (b j)) ∧ m.optionEquivLeftEqZero c ^ k = ∑ j, b j * (a j).u) ∧
    ∀ j, ↑(a j).cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → (a j).A, TotalDegreeCoeffCondition_3 (F R') ρ (a j).P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbersImpl T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z ((a j).I 0))

section
variable (R : ℕ) {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber}
def MatrixAttributeFromColsData {N : ℕ} (g : DomIsDomainIsUnitSubringData C s K N) : Prop := ∃ (n : ℕ) (υ : Fin n → g.R) (ζ : 𝓞 K), MatrixRootCondition R υ ∧ subgroupInProof_3 R ζ ∧ AnalyticOnNhdBallMapsToKroneckerData R υ (g.o ζ) ∧ (∀ l, AnalyticOnNhdBallMapsToKroneckerData R υ (g.f l)) ∧
  ∀ b, g.t b ∈ Set.range g.f ∧ (∀ i, AnalyticOnNhdBallMapsToKroneckerData R υ (g.d b (υ i))) ∧ ∀ i, AnalyticOnNhdBallMapsToKroneckerData R υ (g.A b i)
def SubgroupRangeCondition (W : DetIdentityAlgAlgebraicNumbersToData D C s K) : Prop := W.k ≤ R ∧ ∃ ζ, subgroupInProof_3 R ζ ∧ ∀ j, (∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) ∧
  ∃ ρ : Option (Fin (C.r 3)) → W.S j, (∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) ∧ IdealIsMaximalCondition_3 1 R ρ (W.P j) W.𝒬
end
def SubringFactorialCondition : Prop := SubalgebraEndCondition fun {T D} o m => ∀ (C : D.BaseBaseIsAlgebraicYData) ε R s l (H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) ν 𝒬 E₀, Is o 1 C 3 m → MulSemiringActionCarrier.ProjectiveVarietiesCondition_3 C o m ε →
  subringInProof_5 R o m → SubmoduleMvPolynomialOutRowData R s H ν 𝒬 → FInProof D s E₀ → IsAlgebraicSubringCondition R (C.ζ 3) → ∃ R' ≤ F R, ∃ N₀ ≤ F R, R ≤ R' ∧ 0 < N₀ ∧ R.factorial ∣ N₀ ∧
    ∃ (W : DetIdentityAlgAlgebraicNumbersToData D C s (existsSingle_2 R')) (ψ : W.F ≃+* T.F), SubgroupRangeCondition (F R) W ∧ periodPair_4 o m ε W ψ ∧
    (∀ p (v : matrixInProof_3.valuationSubringInProof p), p.Prime → ¬ p ∣ N₀ → ∀ a ∈ existsSingle_2 R', v.V.valuation a < 1 → a / p ∈ v.V) ∧
    ∀ G : W.FinFiniteDimensionalAlgebraicData H N₀ → W.FinFiniteDimensionalAlgebraicData H N₀, PrimrecPrimrecRelCondition (G · |>.fin) ∧ PrimrecPrimrecRelCondition (G · |>.gen) ∧ PrimrecPrimrecRelCondition (G · |>.evalEqFderiv) ∧ PrimrecPrimrecRelCondition (G · |>.etaleLam) ∧
      PrimrecPrimrecRelCondition (G · |>.mvPolynomialIff_4) ∧ PrimrecPrimrecRelCondition (G · |>.fr) ∧ PrimrecPrimrecRelCondition (G · |>.constantCoeffEqAlgebraMap) ∧ PrimrecPrimrecRelCondition (G · |>.hk)
def LiePlaceMaxCondition : Prop := IntegralAffineCharts.IsAlgClosedCharZeroCondition_5 fun {_ C s _} W _ _ N => ∀ R, SubgroupRangeCondition R W → W.PrimeValuationSubringCondition_4 N → ∃ 𝒢, W.IsAlgClosedSubringCondition_2 N 𝒢 ∧ placeMax C s 𝒢 ∧ ∀ g ∈ 𝒢, MatrixAttributeFromColsData R g

end PureShimuraBounds.C

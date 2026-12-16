import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.ProjectiveEndomorphisms.Size
set_option autoImplicit false

namespace UniformBoundedness.S
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal Matrix
noncomputable section
structure FamImpl (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (subringInProof_4 M Ω)
  hom : Hom I
  aMemIntermediateField : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (subringInProof_4 M Ω ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → subringInProof_4 M Ω
  isHomogeneousInProof : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  mNePolynomial : ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L) (x : Fin (M + 1) → L), (∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) →
    (∀ i, algebraMap Ω L (b i) ∈ O) → I ≤ colLeSpan Ω x → valueGroupInProof O (eNNRealIdentity F x) = valueGroupInProof O x ^ δ
def CharZeroFamCondition_3 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : FamImpl ℚ Ω), ∃ (A : InrInlCondition_2 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DerivationIsTranscendenceBasisDual ℚ D y → AlgebraicIndependentIntermediate Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      CoeffEvalCondition D (η * (C.map (algebraMap Ω L) *ᵥ evalEqSum (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valueGroupInProof O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, valueGroupInProof O ((eNNRealIdentity Φ.F)^[ν] (x i)) ^ w a

structure submoduleInProof_22 (d : ℕ) (σ : UltrafilterTendstoAtTopRepData) extends UniformBoundedness.submoduleInProof_22 σ where
  K : σ.I → modularFormCard
  deg : ∀ i, Module.finrank ℚ (K i).F ≤ d
  ω : σ.I → ℝ
  nn : ∀ i, 0 ≤ ω i
variable {σ : UltrafilterTendstoAtTopRepData} {d : ℕ}
def SubmoduleMatrixCondition (K : σ.I → modularFormCard) (a : σ.Q) : Prop := ∀ᶠ i in σ.U, σ.rep a i ∈ (K i).F
def submoduleInProof_22.idealInProof_3 (D : submoduleInProof_22 d σ) (c : ℕ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ colLeSpan σ.Q x ∧ (∀ j, SubmoduleMatrixCondition D.K (x j)) ∧
  ∀ᶠ i in σ.U, ∃ C : ℝ, ∀ n, affineHeightImpl ((eNNRealIdentity (D.f i))^[n] fun j => σ.rep (x j) i) ≤ c * D.ω i * D.δ ^ n + C}
def submoduleInProof_22.P (D : submoduleInProof_22 d σ) : Set (Fin (D.M + 1) → σ.Q) := ⋃ c, D.idealInProof_3 c
structure CardSubMembershipCondition (d : ℕ) (σ : UltrafilterTendstoAtTopRepData) extends toS : submoduleInProof_22 d σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (subringInProof_4 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  adjoinLeSubmodule : ∀ x ∈ toS.P, ∃ c : σ.Q, c • eNNRealIdentity F x ∈ toS.P
  dense : ∀ (G : subringInProof_4 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toS.idealInProof_3 1, eval x G ≠ 0
def CardSubMembershipCondition.SubgroupIndexCondition (D : CardSubMembershipCondition d σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  colLeSpan σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ valueGroupInProof O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure TwoFamGenSymData (d : ℕ) (σ : UltrafilterTendstoAtTopRepData) extends CardSubMembershipCondition d σ where
  tendstoGtCompletion : toCardSubMembershipCondition.SubgroupIndexCondition
  frame : 1 ∈ toS.P ∧ ∀ j, Pi.single j 1 ∈ toS.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toS.P ∧ y i 0 = 1
  small : σ.mvPolynomialIffHyperfilter ω = 0
  one : σ.gam y.uncurry = 1
  differentiableOnGtEval : logDet (adjoin ℚ (Set.range y.uncurry)) I F
abbrev TwoFamGenSymData.E (D : TwoFamGenSymData d σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev TwoFamGenSymData.J (D : TwoFamGenSymData d σ) : Ideal (subringInProof_4 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def CardSubMembershipCondition.TendstoNhdsCondition (D : CardSubMembershipCondition d σ) : Prop := Tendsto D.ω σ.U (nhds 0)
def SubmoduleIsHomogeneousCondition : Prop := ¬ MatrixDerivationCondition → ∃ σ, ∃ D : CardSubMembershipCondition 1 σ, D.TendstoNhdsCondition
def PtsTailGtCondition : Prop := ∀ σ (D : CardSubMembershipCondition 1 σ), D.TendstoNhdsCondition → ∃ D : CardSubMembershipCondition 1 σ, D.TendstoNhdsCondition ∧ D.SubgroupIndexCondition
def MatrixIsHomogeneousCondition : Prop := ∀ σ (D : CardSubMembershipCondition 1 σ), D.TendstoNhdsCondition → D.SubgroupIndexCondition → ∃ σ', Nonempty (TwoFamGenSymData 1 σ')
def LangToSCondition : Prop := ¬ LangImpl → ∃ d σ, Nonempty (TwoFamGenSymData d σ)
def OverCondition_4 : Prop := MatrixDerivationCondition → FilterExpCondition_3
def AffineHeightSubfieldCondition : Prop := ∀ d σ (D : TwoFamGenSymData d σ), ∃ C ≠ ⊤, ∀ x ∈ D.toS.P, σ.gam x ≤ C
def submoduleInProof_109 (d : ℕ) : Prop := ∃ c : ℕ, ∀ (σ : UltrafilterTendstoAtTopRepData) (K : σ.I → modularFormCard) (T : Set σ.Q) (H : ℝ≥0∞), (∀ i, Module.finrank ℚ (K i).F ≤ d) → H ≠ ⊤ →
  (∀ a ∈ T, SubmoduleMatrixCondition K a ∧ σ.gam ![1, a] ≤ H) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L] (e : L →+* σ.Q) n
  (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), DerivationIsTranscendenceBasisDual ℚ D y → (∀ i, e (y i) ∈ adjoin ℚ T) →
  (∀ u ∈ U, aevalInProof_3 D u ≠ 0 ∧ ∀ i, e (u i) ∈ adjoin ℚ T) → σ.RepMonoCondition (fun u : U => e (aevalInProof_3 D u.1)) (fun u i => e (u.1 i)) (c * H)
def subIff (d : ℕ) : Prop := ∀ σ (D : TwoFamGenSymData d σ), ∃ (A : InrInlCondition_2 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.toS.P) → AlgebraicIndependentIntermediate D.J D.κ x → σ.gam (C *ᵥ evalEqSum (A.P a) x) ≤ C₀
def InrInlCondition (d : ℕ) : Prop := ∀ σ (D : TwoFamGenSymData d σ), ∃ (A : InrInlCondition_2 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : subringInProof_4 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.toS.P ∧
    ∀ a, ∀ z ∈ ({x, eNNRealIdentity D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.gam (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def submoduleMatrixBinaryPolynomial : Prop := AffineHeightSubfieldCondition → (submoduleInProof_109 1 → UniformBoundedness.CharZeroFamCondition_3 → subIff 1) ∧ ∀ d, submoduleInProof_109 d → CharZeroFamCondition_3 → subIff d
def SubIffIsEmptyCondition : Prop := ∀ d, subIff d → InrInlCondition d
def SubfieldAddSubmonoidCondition : Prop := AffineHeightSubfieldCondition → ∀ d, InrInlCondition d → ∀ σ, IsEmpty (TwoFamGenSymData d σ)

theorem matrixInProof_192 (red : SubmoduleIsHomogeneousCondition) (idealEqLog : PtsTailGtCondition) (vEqZero : MatrixIsHomogeneousCondition) (hb : AffineHeightSubfieldCondition) (stepSub : submoduleInProof_109 1) (finInProof_2 : UniformBoundedness.CharZeroFamCondition_3) (p3Impl : submoduleMatrixBinaryPolynomial) (cr : SubIffIsEmptyCondition) (en : SubfieldAddSubmonoidCondition) : MatrixDerivationCondition :=
  by_contra fun h => by
    obtain ⟨σ, D, t⟩ := red h
    obtain ⟨D, t, c⟩ := idealEqLog σ D t
    obtain ⟨σ, ⟨G⟩⟩ := vEqZero σ D t c
    exact (en hb 1 (cr 1 ((p3Impl hb).1 stepSub finInProof_2)) σ).false G
theorem langInProof_15 (red : LangToSCondition) (hb : AffineHeightSubfieldCondition) (stepSub : ∀ d, submoduleInProof_109 d) (finInProof_2 : CharZeroFamCondition_3) (p3Impl : submoduleMatrixBinaryPolynomial) (cr : SubIffIsEmptyCondition) (en : SubfieldAddSubmonoidCondition) : LangImpl := by_contra fun h => by
  obtain ⟨d, σ, ⟨G⟩⟩ := red h
  exact (en hb d (cr d ((p3Impl hb).2 d (stepSub d) finInProof_2)) σ).false G

end
end UniformBoundedness.S

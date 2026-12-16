import P.TranscendenceValuations.ProjectiveEndomorphisms.Uniform
import P.TranscendenceValuations.MordellLangCurves.RelativeInequalityAt
import P.TranscendenceValuations.FunctionFieldHeights.ValuationIdentity
set_option autoImplicit false

namespace UniformBoundedness
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal Matrix
noncomputable section
abbrev subringInProof_4 (M : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (M + 1)) R
def eNNRealIdentity {M : ℕ} {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (F : Fin (M + 1) → subringInProof_4 M R) (x : Fin (M + 1) → L) :
    Fin (M + 1) → L := fun j => aeval x (F j)

section
variable (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
def OverValuationCondition_3 (O : ValuationSubring L) (u : Fin (n + 1) → L) : Prop := Over k O ∧ u 0 ≠ 0 ∧ O.valuation (u 0) < 1 ∧
  ∀ P : MvPolynomial (Fin n) k, P ≠ 0 → O.valuation (aeval (fun i => u i.succ) P) = 1
structure DerivationIsTranscendenceBasisDual (D : Fin n → Derivation k L L) (y : Fin n → L) : Prop where
  tb : IsTranscendenceBasis k y
  dual : ∀ a b, D a (y b) = if a = b then 1 else 0
variable {k}
def CoeffEvalCondition (D : Fin (n + 1) → Derivation k L L) (g : L) (A : ℕ) (w : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∀ O u, OverValuationCondition_3 k O u → O.valuation g ^ A < O.valuation (aevalInProof_3 D u) ^ A * w O
end
def ValuationSubringCondition_4 (P : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (n : ℕ), (Fin (n + 1) → Derivation k L L) → (Fin (n + 1) → L) → Prop) :
    Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] n D y, DerivationIsTranscendenceBasisDual k D y → P k L n D y
def ValueGroupValuationSubringCondition : Prop := ValuationSubringCondition_4 fun k L _ _ _ n D y => ∀ (g : L) (A l : ℕ) (s : Fin l → L), 0 < A → CoeffEvalCondition D g A (valueGroupInProof · s) →
  ∀ O : ValuationSubring L, Over k O → O ≠ ⊤ → ∃ z : Fin (n + 1) → L,
    (∀ j, z j ≠ 0 ∧ IsAlgebraic (adjoin k (y '' Set.Iio j)) (y j - z j)) ∧ O.valuation (g * ∏ j, z j) ^ A < valueGroupInProof O s
def IsCompactSpanBoundCondition : Prop := ValuationSubringCondition_4 fun k L _ _ _ n D y => ∀ (E : IntermediateField k L) (A r l l' l'' : ℕ) (g : Fin r → L) (s : Fin l → L)
  (s' : Fin l' → L) (b : Fin l'' → L), (∀ i, y i ∈ E) → (∀ i, g i ∈ E) → (∀ i, s i ∈ E) → (∀ i, s' i ∈ E) → (∀ i, b i ∈ E) → 0 < A →
  s ≠ 0 → (∀ i, CoeffEvalCondition D (g i) A (valueGroupInProof · s)) → (∀ O : ValuationSubring L, Over k O → (∀ i, b i ∈ O) → valueGroupInProof O s = valueGroupInProof O s' ^ A) →
  ∃ U : Finset (Fin (n + 1) → L), (∀ u ∈ U, aevalInProof_3 D u ≠ 0 ∧ ∀ i, u i ∈ E) ∧ ∀ O : ValuationSubring L, Over k O → ∃ u ∈ U, (∀ i, O.valuation (u i) = 1) ∧
      valueGroupInProof O g ^ A ≤ O.valuation (aevalInProof_3 D u) ^ A * (valueGroupInProof O s * max 1 (valueGroupInProof O b) ^ A)

structure FamImpl (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] where
  (s M κ δ : ℕ)
  b : Fin s → Ω
  top : adjoin k (Set.range b) = ⊤
  reg : ∀ a : Ω, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k Ω)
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
structure InrInlCondition_2 {M : ℕ} {Ω : Type} [Field Ω] (I : Ideal (subringInProof_4 M Ω)) where
  e : ℕ
  r : Fin 2 → ℕ
  P : ∀ a, Fin (r a) → subringInProof_4 M Ω
  hom : ∀ a j, (P a j).IsHomogeneous (e + 1 + a)
  ind : ∀ a, LinearIndependent Ω fun j => Ideal.Quotient.mk I (P a j)
  mul : Submodule.span Ω (Set.range fun j => Ideal.Quotient.mk I (P 1 j)) =
    Submodule.span Ω (Set.range fun p : Fin (M + 1) × Fin (r 0) => Ideal.Quotient.mk I (X p.1 * P 0 p.2))
  ne : 0 < r 0
def evalEqSum {M m r : ℕ} {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (P : Fin r → subringInProof_4 M Ω) (x : Fin m → Fin (M + 1) → L)
    (J : Fin m → Fin r) : L := ∏ i, aeval (x i) (P (J i))
def AlgebraicIndependentIntermediate {M : ℕ} {Ω L ι : Type} [Field Ω] [Field L] [Algebra Ω L] (I : Ideal (subringInProof_4 M Ω)) (κ : ℕ) (x : ι → Fin (M + 1) → L) : Prop :=
  (∀ i, I ≤ colLeSpan Ω (x i) ∧ ∃ j, x i j = 1) ∧ ∀ s : Finset ι, algebraicIndependentEqZero Ω {a | ∃ i ∈ s, ∃ j, a = x i j} = (s.card * κ : ℕ)
def CharZeroFamCondition_3 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : FamImpl ℚ Ω), ∃ (A : InrInlCondition_2 Φ.I) (l c : ℕ) (b : Fin l → Ω) (w : Fin 2 → ℕ),
  ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L]
    [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DerivationIsTranscendenceBasisDual ℚ D y → AlgebraicIndependentIntermediate Φ.I Φ.κ x →
    (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      CoeffEvalCondition D (η * (C.map (algebraMap Ω L) *ᵥ evalEqSum (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valueGroupInProof O (algebraMap Ω L ∘ b)) ^ (c * Φ.δ ^ ν) * ∏ i, valueGroupInProof O ((eNNRealIdentity Φ.F)^[ν] (x i)) ^ w a

instance (σ : UltrafilterTendstoAtTopRepData) : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier σ.Q).injective
structure submoduleInProof_22 (σ : UltrafilterTendstoAtTopRepData) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier
  isHomogeneousInProof_7 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → subringInProof_4 M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (subringInProof_4 M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ colLeSpan σ.Q x → eNNRealIdentity F x = 0 → x = 0
variable {σ : UltrafilterTendstoAtTopRepData}
def SubmoduleMatrixCondition (a : σ.Q) : Prop := ∀ᶠ i in σ.U, ∃ q : ℚ, σ.rep a i = q
def submoduleInProof_22.P (D : submoduleInProof_22 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ colLeSpan σ.Q x ∧ (∀ j, SubmoduleMatrixCondition (x j)) ∧
  ∀ᶠ i in σ.U, ∃ (m n : ℕ) (c : AlgebraicClosureCarrier), m < n ∧ (eNNRealIdentity (D.f i))^[n] (fun j => σ.rep (x j) i) = c • (eNNRealIdentity (D.f i))^[m] (fun j => σ.rep (x j) i)}
structure CardSubMembershipCondition (σ : UltrafilterTendstoAtTopRepData) extends submoduleInProof_22 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (subringInProof_4 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  adjoinLeSubmodule : ∀ x ∈ tosubmoduleInProof_22.P, ∃ c : σ.Q, c • eNNRealIdentity F x ∈ tosubmoduleInProof_22.P
  dense : ∀ (G : subringInProof_4 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ tosubmoduleInProof_22.P, eval x G ≠ 0
def CardSubMembershipCondition.SubgroupIndexCondition (D : CardSubMembershipCondition σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  colLeSpan σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ valueGroupInProof O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
def logDet {M : ℕ} {k Q : Type} [Field k] [Field Q] [Algebra k Q] (E : IntermediateField k Q) (I : Ideal (subringInProof_4 M Q)) (F : Fin (M + 1) → subringInProof_4 M Q) :
    Prop := (∀ j α, (F j).coeff α ∈ E) ∧ (I.comap (MvPolynomial.map (algebraMap E Q))).map (MvPolynomial.map (algebraMap E Q)) = I
structure TwoFamGenSymData (σ : UltrafilterTendstoAtTopRepData) extends CardSubMembershipCondition σ where
  tendstoGtCompletion : toCardSubMembershipCondition.SubgroupIndexCondition
  frame : 1 ∈ tosubmoduleInProof_22.P ∧ ∀ j, Pi.single j 1 ∈ tosubmoduleInProof_22.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ tosubmoduleInProof_22.P ∧ y i 0 = 1
  one : σ.gam y.uncurry = 1
  differentiableOnGtEval : logDet (adjoin ℚ (Set.range y.uncurry)) I F
abbrev TwoFamGenSymData.E (D : TwoFamGenSymData σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev TwoFamGenSymData.J (D : TwoFamGenSymData σ) : Ideal (subringInProof_4 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def SubmoduleIsHomogeneousCondition : Prop := ¬ UniformImpl → ∃ σ, Nonempty (CardSubMembershipCondition σ)
def PtsTailGtCondition : Prop := ∀ σ, CardSubMembershipCondition σ → ∃ D : CardSubMembershipCondition σ, D.SubgroupIndexCondition
def AddSubgroupRowCondition : Prop := ∀ σ (D : submoduleInProof_22 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → SubmoduleMatrixCondition c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, logDet E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → subringInProof_4 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def IsAlgClosedIntermediateField : Prop := ∀ (σ : UltrafilterTendstoAtTopRepData) (T : Type) (c : ℕ → σ.I → T → Prop), (∀ n, ∀ᶠ i in σ.U, ∃ t, ∀ m ≤ n, c m i t) →
  ∃ t : σ.I → T, ∀ n, ∀ᶠ i in σ.U, c n i (t i)
def IntermediateFieldCountableCondition : Prop := ∀ (k Q : Type) [Field k] [Field Q] [IsAlgClosed Q] [Algebra k Q] (E : IntermediateField k Q) M δ (I : Ideal (subringInProof_4 M Q))
  (F : Fin (M + 1) → subringInProof_4 M Q) (Y : Set (Fin (M + 1) → Q)), I.IsPrime → Hom I → (∀ j, (F j).IsHomogeneous δ) →
  (∀ x : Fin (M + 1) → Q, I ≤ colLeSpan Q x → eNNRealIdentity F x = 0 → x = 0) → (∀ (G : subringInProof_4 M Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ Y, eval x G ≠ 0) →
  (∀ x ∈ Y, I ≤ colLeSpan Q x ∧ (∀ j, x j ∈ E) ∧ ∃ c : Q, c ≠ 0 ∧ ∀ j, c * eNNRealIdentity F x j ∈ E) →
  ∃ (c : Q) (F' : Fin (M + 1) → subringInProof_4 M Q), c ≠ 0 ∧ (∀ j, (F' j).IsHomogeneous δ ∧ F' j - C c * F j ∈ I) ∧ logDet E I F'
def MatrixIsHomogeneousCondition : Prop := ∀ σ (D : CardSubMembershipCondition σ), D.SubgroupIndexCondition → ∃ σ', Nonempty (TwoFamGenSymData σ')
def AffineHeightSubfieldCondition : Prop := ∀ σ (D : TwoFamGenSymData σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.gam x ≤ C
def submoduleInProof_109 : Prop := ∀ (σ : UltrafilterTendstoAtTopRepData) (T : Set σ.Q), (∀ a ∈ T, SubmoduleMatrixCondition a ∧ σ.gam ![1, a] ≠ ⊤) → ∀ (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
  (e : L →+* σ.Q) n (D : Fin n → Derivation ℚ L L) y (U : Finset (Fin n → L)), DerivationIsTranscendenceBasisDual ℚ D y → (∀ i, e (y i) ∈ T) →
  (∀ u ∈ U, aevalInProof_3 D u ≠ 0 ∧ ∀ i, e (u i) ∈ T) → σ.RepMonoCondition (fun u : U => e (aevalInProof_3 D u.1)) (fun u i => e (u.1 i)) 0
def subIff : Prop := ∀ σ (D : TwoFamGenSymData σ), ∃ (A : InrInlCondition_2 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → AlgebraicIndependentIntermediate D.J D.κ x → σ.gam (C *ᵥ evalEqSum (A.P a) x) ≤ C₀
def submoduleMatrixBinaryPolynomial : Prop := AddSubgroupRowCondition → AffineHeightSubfieldCondition → submoduleInProof_109 → IsCompactSpanBoundCondition → CharZeroFamCondition_3 → subIff
def CardFiniteDimensionalCondition : Prop := ∀ (σ : UltrafilterTendstoAtTopRepData) (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) σ.Q) (w : Fin m → Fin 2 × Fin r → Fin r → σ.Q)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ≥0∞), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  (∀ i : Fin m → Fin 2 × Fin r, σ.gam (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, σ.gam ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * Θ
def InrInlCondition : Prop := ∀ σ (D : TwoFamGenSymData σ), ∃ (A : InrInlCondition_2 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : subringInProof_4 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, eNNRealIdentity D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.gam (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def SubIffIsEmptyCondition : Prop := AddSubgroupRowCondition → IsAlgClosedIntermediateField → CardFiniteDimensionalCondition → subIff → InrInlCondition
def SubfieldAddSubmonoidCondition : Prop := AddSubgroupRowCondition → IntermediateFieldCountableCondition → AffineHeightSubfieldCondition → InrInlCondition → ∀ σ, IsEmpty (TwoFamGenSymData σ)

theorem abcStatementUniform (red : SubmoduleIsHomogeneousCondition) (idealEqLog : PtsTailGtCondition) (subgroupInProof_5 : AddSubgroupRowCondition) (sat : IsAlgClosedIntermediateField) (differentiableOnGtEval : IntermediateFieldCountableCondition) (vEqZero : MatrixIsHomogeneousCondition) (hb : AffineHeightSubfieldCondition) (stepSub : submoduleInProof_109) (loc : IsCompactSpanBoundCondition) (finInProof_2 : CharZeroFamCondition_3)
    (p3Impl : submoduleMatrixBinaryPolynomial) (det : CardFiniteDimensionalCondition) (cr : SubIffIsEmptyCondition) (en : SubfieldAddSubmonoidCondition) : UniformImpl := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := idealEqLog σ D
  obtain ⟨σ, ⟨G⟩⟩ := vEqZero σ D c
  exact (en subgroupInProof_5 differentiableOnGtEval hb (cr subgroupInProof_5 sat det (p3Impl subgroupInProof_5 hb stepSub loc finInProof_2)) σ).false G

end
end UniformBoundedness

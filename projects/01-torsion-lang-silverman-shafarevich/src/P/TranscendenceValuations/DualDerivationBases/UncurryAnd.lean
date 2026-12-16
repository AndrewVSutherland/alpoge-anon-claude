import P.TranscendenceValuations.DualDerivationBases.LeMulOfLeOfOneLeOneLeMul
import P.TranscendenceValuations.DualDerivationBases.MatrixDerivationCondition
import P.TranscendenceValuations.DualDerivationBases.RecOneLeInvMul
set_option autoImplicit false

namespace ProjectivizationRepTheory
open UniformBoundedness MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights ENNReal Matrix
noncomputable section
theorem aevalIdentity_28 {ι τ : Type} [Fintype ι] [Fintype τ] (a : τ → MvPolynomial ι AlgebraicClosureCarrier) {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ z, affineHeightImpl (fun j => aeval z (a j)) ≤ d * affineHeightImpl z + C := by
  by_contra! q
  have σ : UltrafilterTendstoAtTopRepData := ⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  choose z hz using fun i : σ.I => q (σ.J i)
  obtain ⟨w, e⟩ := UniformBoundedness.MatrixMvPolynomialCondition_3.repIdentity_18 z
  have e' := eventually_all.2 fun j => UniformBoundedness.MatrixMvPolynomialCondition_3.repEqAeval_2 (MvPolynomial.map (algebraMap AlgebraicClosureCarrier σ.Q) (a j)) (fun _ => a j) (a j).support
    (fun _ _ => notMem_support_iff.1) (fun α => by rw [coeff_map]; exact σ.repEqC _) w
  obtain ⟨C, hC⟩ := σ.affineHeightBound_5 (fun j => aeval w (MvPolynomial.map (algebraMap AlgebraicClosureCarrier σ.Q) (a j))) w (fun c => by
    obtain ⟨i, a1, a2, a3, a4Impl⟩ := (e.and (e'.and (σ.repEqZero_2.and (σ.tendstoGtHyperfilter.eventually_ge_atTop 0)))).exists
    have := hz i
    rw [← a1, ← funext a2, funext fun j => (congrArg (σ.rep · i) (congrFun c j)).trans a3, affineHeightEqZero] at this
    exact this.not_ge (add_nonneg (mul_nonneg d.cast_nonneg (affineHeightNonneg _)) a4Impl)) 1 d one_ne_zero fun O o => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun j _ => ?_
      have := UniformBoundedness.MatrixMvPolynomialCondition_3.valuationLeMul_2 O ((h j).map (algebraMap AlgebraicClosureCarrier σ.Q)) w 1 (d := 1) fun α _ => by
        rw [mul_one, coeff_map]; exact (O.valuation_le_one_iff _).2 (o _)
      rwa [mul_one, mul_one] at this
  obtain ⟨i, a1, a2, a3, a4Impl⟩ := (e.and (e'.and (hC.and (σ.tendstoGtHyperfilter.eventually_ge_atTop C)))).exists
  rw [funext a2, a1, Nat.cast_one, one_mul] at a3
  exact (hz i).not_ge (a3.trans (add_le_add le_rfl a4Impl))
theorem subringInProof_5.smul {ι : Type} [Fintype ι] {g : (ι → AlgebraicClosureCarrier) → ι → AlgebraicClosureCarrier} {δ k : ℕ} (hg : ∀ (c : AlgebraicClosureCarrier) y, g (c • y) = c ^ δ • g y) {c : AlgebraicClosureCarrier}
    (c0 : c ≠ 0) {z : ι → AlgebraicClosureCarrier} : subringInProof_5 affineHeightImpl g δ (1 * (k + 1)) z → subringInProof_5 affineHeightImpl g δ k (c • z) :=
  subringInProof_5.map affineHeightNonneg (Z := fun v w => ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, c0, e⟩ => ⟨_, pow_ne_zero δ c0, e ▸ hg c v⟩)
    (fun v _ ⟨c, c0, e⟩ => by rw [e, affineHeightIdentity v c0, Nat.cast_one, one_mul, add_zero]) ⟨c, c0, rfl⟩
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
def submoduleInProof_22.P (D : submoduleInProof_22 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ colLeSpan σ.Q x ∧ (∀ j, SubmoduleMatrixCondition (x j)) ∧
  ∀ k, ∀ᶠ i in σ.U, subringInProof_5 affineHeightImpl (eNNRealIdentity (D.f i)) D.δ k fun j => σ.rep (x j) i}
structure CardSubMembershipCondition (σ : UltrafilterTendstoAtTopRepData) extends submoduleInProof_22 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (subringInProof_4 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  adjoinLeSubmodule : ∀ x ∈ tosubmoduleInProof_22.P, ∃ c : σ.Q, c • eNNRealIdentity F x ∈ tosubmoduleInProof_22.P
  dense : ∀ (G : subringInProof_4 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ tosubmoduleInProof_22.P, eval x G ≠ 0
def CardSubMembershipCondition.SubgroupIndexCondition (D : CardSubMembershipCondition σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  colLeSpan σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ valueGroupInProof O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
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
def SubmoduleIsHomogeneousCondition : Prop := ¬ MatrixDerivationCondition → ∃ σ, Nonempty (CardSubMembershipCondition σ)
def PtsTailGtCondition : Prop := ∀ σ, CardSubMembershipCondition σ → ∃ D : CardSubMembershipCondition σ, D.SubgroupIndexCondition
def AddSubgroupRowCondition : Prop := ∀ σ (D : submoduleInProof_22 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → SubmoduleMatrixCondition c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, logDet E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → subringInProof_4 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def MatrixIsHomogeneousCondition : Prop := ∀ σ (D : CardSubMembershipCondition σ), D.SubgroupIndexCondition → ∃ σ', Nonempty (TwoFamGenSymData σ')
def AffineHeightSubfieldCondition : Prop := ∀ σ (D : TwoFamGenSymData σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.gam x ≤ C
def subIff : Prop := ∀ σ (D : TwoFamGenSymData σ), ∃ (A : InrInlCondition_2 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → AlgebraicIndependentIntermediate D.J D.κ x → σ.gam (C *ᵥ evalEqSum (A.P a) x) ≤ C₀
def submoduleMatrixBinaryPolynomial : Prop := AddSubgroupRowCondition → AffineHeightSubfieldCondition → submoduleInProof_109 → IsCompactSpanBoundCondition → CharZeroFamCondition_3 → subIff
def InrInlCondition : Prop := ∀ σ (D : TwoFamGenSymData σ), ∃ (A : InrInlCondition_2 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : subringInProof_4 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, eNNRealIdentity D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.gam (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def SubIffIsEmptyCondition : Prop := AddSubgroupRowCondition → IsAlgClosedIntermediateField → CardFiniteDimensionalCondition → subIff → InrInlCondition
def SubfieldAddSubmonoidCondition : Prop := AddSubgroupRowCondition → IntermediateFieldCountableCondition → AffineHeightSubfieldCondition → InrInlCondition → ∀ σ, IsEmpty (TwoFamGenSymData σ)

theorem matrixInProof_192 (red : SubmoduleIsHomogeneousCondition) (idealEqLog : PtsTailGtCondition) (subgroupInProof_5 : AddSubgroupRowCondition) (sat : IsAlgClosedIntermediateField) (differentiableOnGtEval : IntermediateFieldCountableCondition) (vEqZero : MatrixIsHomogeneousCondition) (hb : AffineHeightSubfieldCondition) (stepSub : submoduleInProof_109) (loc : IsCompactSpanBoundCondition) (finInProof_2 : CharZeroFamCondition_3)
    (p3Impl : submoduleMatrixBinaryPolynomial) (det : CardFiniteDimensionalCondition) (cr : SubIffIsEmptyCondition) (en : SubfieldAddSubmonoidCondition) : MatrixDerivationCondition := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := idealEqLog σ D
  obtain ⟨σ, ⟨G⟩⟩ := vEqZero σ D c
  exact (en subgroupInProof_5 differentiableOnGtEval hb (cr subgroupInProof_5 sat det (p3Impl subgroupInProof_5 hb stepSub loc finInProof_2)) σ).false G

end
end ProjectivizationRepTheory

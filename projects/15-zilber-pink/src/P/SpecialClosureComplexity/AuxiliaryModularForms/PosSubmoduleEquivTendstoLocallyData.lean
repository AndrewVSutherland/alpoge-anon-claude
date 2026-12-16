import P.SpecialClosureComplexity.AuxiliaryModularForms.IsSl2TripleTwoNsmul
import P.SpecialClosureComplexity.AuxiliaryModularForms.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT SiegelModularVarieties.IntegralClosureBounds
open Top (SubmoduleForAllDataCondition)
open InvariantKernel (matrixInProof_8 PlaceValuationIdentityCondition)
variable {S : EvenAevalIdentityValuationData} {D D' D'' : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}

variable (S U y) in
def PosSubmoduleEquivTendstoLocallyData (𝒰 : Set (CoeffConstantZeroCondition D'.n)) (α : submoduleInProof_31 D D') (B : ℕ) : Prop := (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∧ ∃ W ∈ 𝒰, ∃ x ∈ submoduleInProof_2 W, ∃ k t,
  (S.C D').subalgebraInProof k x ∧ (S.C D').DerivationMvPolynomialCondition k x B ∧ finrank ℚ k ≤ B ∧ subgroupInProof_4 D' x (U.map α.mulVecLin) t B ∧ SubmoduleSpanCondition_3 D D' U α y x
theorem existsNumberFieldFinrank (X : Ext S) (ty : AevalIdentitySubmoduleSubmodule) (polynomialMvPolynomial : SubalgebraValuationPrimesCondition S) (r1 : R1Impl S) (fractionRingAlgebraMap : SubmoduleIsHomogeneousCondition) (leCiSupBddAboveRangeLe : LieDerivationCondition) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition)
    (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fd : F.RelBoundSubmoduleSubmoduleCondition_2) (smImpl : MatrixCondition_3) (p0 : SubmoduleSubmoduleCondition_2) (t1 : LieCastCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) {α : submoduleInProof_31 D D'} {U₀} (h : D.Hom D' α) (s : SubmoduleForAllDataCondition D' U₀)
    (cr : PlaceValuationIdentityCondition D') (l : ∀ a, α *ᵥ a ∈ U₀) : ∃ (𝒰 : Set (CoeffConstantZeroCondition D'.n)) (c : ℕ), 𝒰.Finite ∧ (∀ W ∈ 𝒰, SubmoduleForAllDataCondition D' W) ∧
      ∀ y k η U (Z B : ℕ), (S.C D).subalgebraInProof k y → (S.C D).DerivationMvPolynomialCondition k y η → PushLamCondition D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.subMembership 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → PosSubmoduleEquivTendstoLocallyData S U y 𝒰 (algebraMapIffMul γ * α) B := by
  have a0 : ∀ y ∈ D.X, D'.IntegralIdentityLogCondition U₀ (matrixInProof_4 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, toRMemSubmodule.2 fun φ => matrixIdentity_24 φ α y ▸ l _⟩
  obtain ⟨N₀, n0⟩ := (addBound_3 _ _ _ (submoduleSpanInduction (a0 _ (mem_connectedComponentIn D.mem)))).1
  obtain ⟨c₀, PP, c0, fractionRingAlgebraMap⟩ := fractionRingAlgebraMap D'
  have fin : {W | SubmoduleForAllDataCondition D' W ∧ W ∈ ⋃ P ∈ PP, {U | D'.MatrixSubmoduleCondition U N₀ ∧ ∃ y, D'.KillingFormToSubmoduleCondition P c₀ y ∧ D'.SubSubmoduleCondition U y}}.Finite :=
    (PP.finite_toSet.biUnion fun P _ => fd D' P c₀ N₀ c0).subset fun _ => And.right
  obtain ⟨c₁, hm⟩ := X.selImpl.2.1 D D' α h
  obtain ⟨c₂, r1⟩ := valuationIdentity_2 fin fun W u => r1 D' W u.1
  obtain ⟨c₃, existsIsUnitFactorial_2⟩ := valuationIdentity_2 PP.finite_toSet fun P _ => submoduleSubmoduleLePow leCiSupBddAboveRangeLe addBound_3 dimInProof_2 smImpl p0 t1 D' P c0
  obtain ⟨c₄, polynomialMvPolynomial⟩ := polynomialMvPolynomial D' cr
  obtain ⟨e₁, b1Impl⟩ : PbImpl fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2 := by pb
  obtain ⟨c, b2Impl⟩ : PbImpl fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃ := by pb
  refine ⟨_, c, fin, fun _ => And.left, fun y k η U Z B i1Impl h1 ex z b => ?_⟩
  have hValuePos_3 := h1.1
  have z1Impl : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace b1Impl := b1Impl Z (by omega)
  replace b2Impl := (b2Impl Z (by omega)).trans b
  beta_reduce at b1Impl b2Impl
  obtain ⟨k₁, -, k1Impl, k2Impl, k3⟩ := hm y k η i1Impl h1
  replace k1Impl := k1Impl.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans z1Impl))
  obtain ⟨γ, g1, P, g2, continuousLinearMapInProof⟩ := fractionRingAlgebraMap _ k2Impl.1
  refine ⟨γ, g1, fun i => ?_⟩
  have auImpl := (((lv D' 3).1 γ).1 g1).1
  have h' := mulEqAntidiagonal h ((lv D' 3).2 γ auImpl).2.2
  have i' : ∀ a ∈ U, (algebraMapIffMul γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← invEqRightInvMemPtsEq γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := matrixInProof_281 (U := U) h' i1Impl.1
  have e' := w.evalInProof_2 ex i' ((Submodule.map_mono ex.2.1).trans (subDepBound h' i1Impl.1))
  rw [show matrixInProof_4 (algebraMapIffMul γ * α) *ᵥ y = arithmeticAction γ (W.aevalIff_2 α y) by rw [mulIdentity_4, ← mulVec_mulVec, TorCondition.matrixEqArithmeticAction]; rfl] at w e'
  have o := (TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction auImpl (submoduleSpanInduction (a0 y i1Impl.1))).1
  have m := TorCondition.arithmeticActionMemSubmodule (γ := γ) (a0 y i1Impl.1).2.2
  have u := And.intro (mulVecLinInProof_2 auImpl s o.2.1) (Set.mem_biUnion (t := fun P => {U | D'.MatrixSubmoduleCondition U N₀ ∧ ∃ y, D'.KillingFormToSubmoduleCondition P c₀ y ∧ D'.SubSubmoduleCondition U y}) g2
    ⟨TorCondition.mulVecLinInProof auImpl n0, _, continuousLinearMapInProof, o⟩)
  replace k3 := arithmeticActionInProof_11 g1 k2Impl.1 continuousLinearMapInProof.1 (normLeHeight (η' := (Z ^ c₁ : ℕ)) k3 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace k2Impl := (univPiFinset D' _ k₁ _ k2Impl).1 γ g1
  obtain ⟨c', q1Impl, q2Impl⟩ := r1 _ u
  obtain ⟨N, n1, n2Impl⟩ := q2Impl _ m k₁ _ _ k2Impl k3 e'
  replace n2Impl : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast n2Impl).trans
    ((pow_le_pow (by omega) (by omega) q1Impl).trans ((le_self_add.trans le_self_add).trans b1Impl))
  obtain ⟨c'', q3Impl, q4Impl⟩ := existsIsUnitFactorial_2 P g2
  obtain ⟨t, x, x1, x2Impl, powBoundInProof_2, powBoundInProof_8⟩ := q4Impl _ (U.map (algebraMapIffMul γ * α).mulVecLin) _ (Z ^ e₁) (by omega) continuousLinearMapInProof m u.1.1 (mulVecLinInProof_3 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (algebraMapIffMul γ) α⟩) e' ⟨N, n2Impl, n1⟩ ⟨N₀, by omega, TorCondition.mulVecLinInProof auImpl n0⟩
  have q5 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) q3Impl
  obtain ⟨k', -, j1Impl, j2Impl, hValuationSubringGtPowerSeries, -⟩ := polynomialMvPolynomial _ k₁ _ _ t x _ k2Impl k3 (valuationPrimesAevalIdentity e'.1) (denIdentity n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (cenIdentity.symm ▸ x1) (cenIdentity.symm ▸ powBoundInProof_2.fullEqSingle.1) (powBoundInProof_8.trans (Int.ofNat_le.2 (q5.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have q6 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) n2Impl
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans b2Impl)
  have hSubmoduleIdentity_4 := q5.trans (le_add_self.trans b2Impl)
  exact ⟨i', _, u, x, x2Impl, k', t, j2Impl, normLeHeight hValuationSubringGtPowerSeries le_rfl q6, Nat.cast_le.1 (j1Impl.trans q6), ⟨⟨powBoundInProof_2.evalInProof_2.1, powBoundInProof_2.evalInProof_2.2.imp fun _ v =>
    ⟨v.1.trans hSubmoduleIdentity_4, v.2⟩⟩, powBoundInProof_2.fullEqSingle.1, fun j => (powBoundInProof_2.fullEqSingle.2.1 j).trans (Int.ofNat_le.2 hSubmoduleIdentity_4), powBoundInProof_2.fullEqSingle.2.2⟩,
    Matrix.one_mul (algebraMapIffMul γ * α) ▸ w.comp (oneMulVecImpliesTrue x1) fun a v => ⟨a, v, rfl⟩⟩
theorem starIdentity (pa : InrGtCondition S) (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) (pc : submoduleInProof_14) {𝒰 𝒰'} (cr : PlaceValuationIdentityCondition D')
    (f : 𝒰.Finite) (f' : 𝒰'.Finite) (s : ∀ W ∈ 𝒰, SubmoduleForAllDataCondition D' W) (s' : ∀ W ∈ 𝒰', SubmoduleForAllDataCondition D'' W) : ∃ c : ℕ, ∀ U y (α : submoduleInProof_31 D D')
      (α' : submoduleInProof_31 D D'') B e e' (ψ : PrimrecConstCondition D''.n D'.n ℂ), 2 ≤ B → D.SubSubmoduleCondition U y → PosSubmoduleEquivTendstoLocallyData S U y 𝒰 α B → PosSubmoduleEquivTendstoLocallyData S U y 𝒰' α' B →
      subalgebraValuationSubring D'.L (integralBound (aevalIdentity_2 D' (U.map α.mulVecLin))) e → subalgebraValuationSubring D''.L (integralBound (aevalIdentity_2 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ integralBound U, ψ *ᵥ matrixInProof_8 α *ᵥ a = (e' * matrixInProof_8 α') *ᵥ a) → IsIntegralIsIntegralAlgebraMap (B ^ c) ψ := by
  obtain ⟨c, pa⟩ := valuationIdentity_2 (f.prod f') fun p u => pa D' p.1 D'' p.2 (s _ u.1) cr (s' _ u.2)
  refine ⟨4 * c, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, a4Impl, ackBound_2⟩
    ⟨i', W', w', x', m', k₂, _, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa (W, W') ⟨w, w'⟩
  obtain ⟨β, d1, d2⟩ := ackBound_2.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have mulLePow := d2.comp pointSubmoduleLePow (mulVecLinInProof_3 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := b1Impl.2.1
  obtain ⟨N, ⟨n1, j, n2Impl⟩, toNNRealSubmodule⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (valuationLeOne_6 a1 le_sup_left inferInstance)
    (normLeHeight a2 le_sup_left le_rfl) (valuationLeOne_6 b1Impl le_sup_right inferInstance) (normLeHeight b2Impl le_sup_right le_rfl) a4Impl b4Impl.evalInProof_2.1 b4Impl.evalInProof_2.2
    ⟨⟨integralBoundIff_2.2 h, integralBoundIff_2.2 h'⟩, ⟨le_antisymm (mulVecLinInProof_3 (mulVecLinInProof_3 fun a u => ⟨a, u, (d3 a u).symm⟩)) (mulVecLinInProof_3 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨mulVecLinInProof_3 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (mulLePow.2 a u).1⟩⟩, p1, fun a u => (integralBound_7 (B := e' * matrixInProof_8 (α' * β))
          (mulVecLinInProof_3 fun a u => by rw [← mulVec_mulVec, matrixIdentity_62, d3 a u, mulVecLin_apply, ← matrixIdentity_62, ← matrixIdentity_62, p2 _ (qParamIff u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => canonicalHeightsExpSym f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 pc ⟨a4Impl.evalInProof_2.1.1, mulLePow⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 b3Impl)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast toNNRealSubmodule).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using n2Impl i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
theorem mvPolynomialNeZero_4 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (sp : MvPolynomialSubgroupCondition) {α : submoduleInProof_31 D D'} (h : D.Hom D' α) (m : IntermediateFieldBaseSubmoduleSum D y U) :
    (∀ a ∈ U, α *ᵥ a = 0 → a = 0) ∨ ∀ a ∈ U, α *ᵥ a = 0 :=
  (Top.MulVecNegTopTheory.idealIdentity_3 addBound_3 dimInProof_3 dimInProof_2 sp m (V := U ⊓ LinearMap.ker α.mulVecLin) inf_le_left fun a u b v => ⟨m.1.1.1.2.1 a u b v.1,
    (((matrixInProof_281 h m.1.1.1.1).2 a u).1 b v.1).trans ((congrArg _ v.2).trans (mulVec_zero _))⟩).imp (fun e _ u v => e.le ⟨u, v⟩)
      fun e _ u => (e.ge u).2
theorem supIdentity (X : Ext S) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (sp : MvPolynomialSubgroupCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (D : Dt) : ∃ (ι : Type) (_ : Fintype ι)
    (E : ι → Dt) (α : ∀ j, submoduleInProof_31 D (E j)) (β : ∀ j, submoduleInProof_31 (E j) D), (∀ j, D.Hom (E j) (α j) ∧ PlaceValuationIdentityCondition (E j) ∧ ∃ U₀, SubmoduleForAllDataCondition (E j) U₀ ∧
      ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, PushLamCondition D U y → IntermediateFieldBaseSubmoduleSum D y U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a := by
  classical
  obtain ⟨m, F, π, d1, d2⟩ := X.selImpl.2.2.2 D
  let p := fun j => ∃ g m, Nonempty (SymplecticEmbeddingZilberPink.UniformlyEncardCondition (F j).L (F j).y₀ g m)
  choose E ι _ e1 e2 e3Impl using fun j : {j // ¬ p j} => X.selImpl.1 (F j) ⟨(d1 j).2.1, (d1 j).1.2⟩ j.2
  obtain ⟨⟨V, v1, v2, v3⟩, -⟩ := sp D
  obtain ⟨g, hg⟩ := ((LinearMap.pi fun j => (ι j * π j).mulVecLin).comp (V ⊓ ⨅ j : {j // p j},
    LinearMap.ker (π j).mulVecLin).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun a u => Subtype.ext
      (v1.disjoint.le_bot ⟨a.2.1, (v2 _).2 (d2 a fun j => (em (p j)).elim (fun c => (Submodule.mem_iInf _).1 a.2.2 ⟨j, c⟩) fun c =>
        (Submodule.finrank_eq_zero.1 (Nat.add_eq_left.1 ((ι ⟨j, c⟩).mulVecLin.finrank_range_add_finrank_ker.trans
          ((finrank_fin_fun ℚ).trans (e3Impl ⟨j, c⟩).2.1.symm)))).le ((mulVec_mulVec a.1 (ι ⟨j, c⟩) (π j)).trans (congrFun u ⟨j, c⟩)))⟩))
  refine ⟨_, inferInstance, E, fun j => ι j * π j, fun j => LinearMap.toMatrix' (((Submodule.subtype _).comp g).comp
    (LinearMap.single ℚ (fun j => MatrixMvPolynomialCondition (E j).n ℚ) j)), fun j => ⟨mulEqAntidiagonal (d1 j).2.2.1 ⟨(e3Impl j).2.2.1, (e3Impl j).2.2.2.1⟩, e2 j, _, e1 j,
      fun a => ⟨_, mulVec_mulVec a (ι j) (π j)⟩⟩, fun U y ex aevalEqZero a u => ?_⟩
  simp only [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply _ (LinearMap.single ℚ _ _), LinearMap.single_apply, ← map_sum]
  rw [Finset.univ_sum_single fun j => (ι j * π j) *ᵥ a]
  refine congrArg Subtype.val (LinearMap.congr_fun hg ⟨a, (v3 y ex.1.1.1).2.2 U ex.1 u, (Submodule.mem_iInf _).2 fun j =>
    (mvPolynomialNeZero_4 addBound_3 dimInProof_3 dimInProof_2 sp (d1 j).2.2.1 aevalEqZero).resolve_left (fun i => ?_) a u⟩)
  obtain ⟨_, _, ⟨c⟩⟩ := j.2
  have w := matrixInProof_281 (U := U) (d1 j).2.2.1 ex.1.1.1
  exact (pushIff.1 ex).2.2 U le_rfl aevalEqZero.1.2 ex.1 (w.sSupInsert (U' := ⊤) i (fun _ _ => trivial) (topCoefficientNorm on c w.1))

end PureShimura.SpecialClosureComplexity.R

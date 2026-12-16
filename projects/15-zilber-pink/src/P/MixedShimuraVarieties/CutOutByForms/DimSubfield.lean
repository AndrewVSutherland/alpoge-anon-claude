import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.CutOutByForms.Noeth

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open PureShimura SubmoduleFinAttributeCandData SiegelModularVarieties.F Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r}

theorem arithmeticActionIdentity_89 {n : ℕ} (γ δ : memPts n) (y : MatrixMvPolynomialCondition n ℝ) : arithmeticAction (δ * γ) y = arithmeticAction δ (arithmeticAction γ y) := by
  have : (δ * γ).1.map (Int.cast : ℤ → ℝ) = δ.1.map Int.cast * γ.1.map Int.cast := Matrix.map_mul (f := Int.castRingHom ℝ)
  simp only [arithmeticAction, this, mulVec_mulVec]
theorem arithmeticActionEqY_3 {n : ℕ} (y : MatrixMvPolynomialCondition n ℝ) : arithmeticAction 1 y = y := by
  have : (1 : memPts n).1.map (Int.cast : ℤ → ℝ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [arithmeticAction, this, one_mulVec]
theorem nIdentity_2 (x : B.P r) : valuationStrictBound 1 1 x = x := Prod.ext (OptimalSubvarieties.arithmeticActionEqEval _) (arithmeticActionEqY_3 _)
theorem mulIdentity_18 (a : SubmoduleFrameSubalgebraEmbGraphData) {γ γ' : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} (h : OptimalSubvarieties.baseVarInProof γ) (h' : OptimalSubvarieties.baseVarInProof γ') (δ δ' : memPts B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    valuationStrictBound (γ' * γ) (δ' * δ) x = valuationStrictBound γ' δ' (valuationStrictBound γ δ x) := Prod.ext (OptimalSubvarieties.arithmeticActionIdentity a.G a.l h h' hx.1) (arithmeticActionIdentity_89 _ _ _)
theorem subringEqNorm (a : SubmoduleFrameSubalgebraEmbGraphData) {γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} (h : OptimalSubvarieties.baseVarInProof γ) (δ : memPts B.D.n) {x : B.P r} (hx : x ∈ B.X r) :
    valuationStrictBound γ⁻¹ δ⁻¹ (valuationStrictBound γ δ x) = x := by rw [← mulIdentity_18 a h (OptimalSubvarieties.baseVarInProof_3 a.l h) _ _ hx, inv_mul_cancel, inv_mul_cancel, nIdentity_2]
theorem subMembershipLePow (lv : F.CanonicalHeightsImpl) (D : Dt) {M' : ℕ} (h : M' ∣ M) : D.subMembership M ≤ D.subMembership M' := fun γ u =>
  ((lv D M').1 γ).2 ⟨(((lv D M).1 γ).1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((((lv D M).1 γ).1 u).2 i j)⟩
theorem xMembership {W : Set (B.P r)} {x : B.P r} (h : x ∈ W) : x ∈ fixedFieldMemIcc M W := ⟨1, one_mem _, 1, one_mem _, x, h, (nIdentity_2 x).symm⟩
theorem lieSubset {W W' : Set (B.P r)} (h : W ⊆ W') : fixedFieldMemIcc M W ⊆ fixedFieldMemIcc M W' := fun _ ⟨γ, a, δ, b, x, c, e⟩ => ⟨γ, a, δ, b, x, h c, e⟩
theorem xMembership_5 (a : SubmoduleFrameSubalgebraEmbGraphData) {W : Set (B.P r)} (hW : W ⊆ B.X r) {z : B.P r} (h : z ∈ fixedFieldMemIcc M W) : ∃ x ∈ W, x ∈ fixedFieldMemIcc M {z} ∧ z ∈ fixedFieldMemIcc M {x} :=
  let ⟨γ, u, δ, v, x, c, e⟩ := h
  ⟨x, c, ⟨γ⁻¹, inv_mem u, δ⁻¹, inv_mem v, z, rfl, by rw [e]; exact (subringEqNorm a (OptimalSubvarieties.baseVarInProof_2 a.l u) δ (hW c)).symm⟩, γ, u, δ, v, x, rfl, e⟩
theorem equivMulRight (a : SubmoduleFrameSubalgebraEmbGraphData) {W : Set (B.P r)} (hW : W ⊆ B.X r) : fixedFieldMemIcc M (fixedFieldMemIcc M W) ⊆ fixedFieldMemIcc M W := by
  rintro _ ⟨γ, u, δ, v, _, ⟨γ', u', δ', v', x, c, rfl⟩, rfl⟩
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', x, c, (mulIdentity_18 a (OptimalSubvarieties.baseVarInProof_2 a.l u') (OptimalSubvarieties.baseVarInProof_2 a.l u) _ _ (hW c)).symm⟩
theorem lieLeL (a : SubmoduleFrameSubalgebraEmbGraphData) {l : B.L r} {x : B.P r} (h : IntegralIdentityLogCondition l x) (u : OptimalSubvarieties.detNeAlgebraMap g 𝔲 ≤ l.1) : lieInProof_2 𝔲 x ≤ l :=
  ⟨sup_le (h.1.subDepLeU a.l) u, sInf_le ⟨h.2.2.1, h.2.2.2⟩⟩
theorem submoduleSubmoduleIdentity_2 (traceMemSpan : BaseVarSubMembershipCondition) (l1 : LieMinpolyIdentityCondition) (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {γ : SiegelModularVarieties.submoduleAddSubmonoid (g + r)} (h : OptimalSubvarieties.baseVarInProof γ) {δ : memPts B.D.n} (h' : δ ∈ B.D.subMembership 3)
    {x : B.P r} (hx : x ∈ B.X r) : valuationStrictBound γ δ x ∈ B.X r ∧ valuationStrictBound γ δ '' submoduleSubmodule (lieInProof_2 𝔲 x) x = submoduleSubmodule (lieInProof_2 𝔲 (valuationStrictBound γ δ x)) (valuationStrictBound γ δ x) ∧
      minpolyIdentity (lieInProof_2 𝔲 (valuationStrictBound γ δ x)) (valuationStrictBound γ δ x) = minpolyIdentity (lieInProof_2 𝔲 x) x := by
  obtain ⟨η, -, -, t1, t2⟩ := (traceMemSpan g r B).1 γ h δ h'
  obtain ⟨l', -, -, -, t3Impl⟩ := t2 (lieInProof_2 𝔲 x)
  obtain ⟨-, -, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10⟩ := t3Impl x (((l1 g r B).2 _ x).1 ((l1 g r B).1 𝔲 subIsSymm x hx).1).1
  rw [powBoundInProof_10 𝔲 rfl] at univPiFinset ltOfLeOfNeSubAddCancel
  exact ⟨(t1 x hx).1, univPiFinset, ltOfLeOfNeSubAddCancel⟩
theorem SubmoduleFinAttributeCandData.submoduleInProof_25.move {l : B.L r} {lieInProof_139 t} {x z : B.P r} {x'} (l1 : LieMinpolyIdentityCondition) (h : submoduleInProof_25 l lieInProof_139 t x x') (hz : z ∈ submoduleSubmodule l x) : submoduleInProof_25 l lieInProof_139 t z x' :=
  ⟨((((l1 g r B).2 l x).2 h.1).2.2.1 z hz).1, ⟨h.2.1.1, by simpa using sub_mem h.2.1.2 hz.1.2⟩, h.2.2.1,
    ⟨h.2.2.2.1.1, by simpa using sub_mem h.2.2.2.1.2 hz.2.2⟩, h.2.2.2.2⟩

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {subMembershipSubalgebra : Set A → Prop} (n1 : submoduleMatrix) (no : EmptyClosedUnionDimData X 𝓕)
theorem dimBound_11 {W Z : Set A} (h : subMembershipSubalgebra Z) (s : W ⊆ Z) : defect X 𝓕 subMembershipSubalgebra W ≤ dim X 𝓕 Z - dim X 𝓕 W :=
  sub_le_sub_right (by exact_mod_cast Nat.sInf_le (s := {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨Z, h, s, rfl⟩) _
include n1 no
theorem dimIdentity_4 {W Z : Set A} (h : IsLeast {Z | subMembershipSubalgebra Z ∧ W ⊆ Z} Z) : defect X 𝓕 subMembershipSubalgebra W = dim X 𝓕 Z - dim X 𝓕 W := by
  refine le_antisymm (dimBound_11 h.1.1 h.1.2) (sub_le_sub_right ?_ _)
  obtain ⟨Z', u, v, e⟩ := Nat.sInf_mem (s := {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, Z, h.1.1, h.1.2, rfl⟩
  exact_mod_cast ((n1 A X 𝓕 no).2.2.2.1 _ _ (h.2 ⟨u, v⟩)).trans e.le
theorem existsSSupMemDim (subMembershipSubalgebra : Set A → Prop) {V W₀ : Set A} (h : Subvariety X 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ Optimal X 𝓕 subMembershipSubalgebra V W ∧ defect X 𝓕 subMembershipSubalgebra W ≤ defect X 𝓕 subMembershipSubalgebra W₀ := by
  have valuationLePow : BddAbove (dim X 𝓕 '' {W | Subvariety X 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ defect X 𝓕 subMembershipSubalgebra W ≤ defect X 𝓕 subMembershipSubalgebra W₀}) :=
    ⟨dim X 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 A X 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) valuationLePow
  refine ⟨W, w2Impl, ⟨w1Impl, submoduleExpSym, fun W' u v w => lt_of_le_of_lt submoduleInProof_20 (not_le.1 fun z => ?_)⟩, submoduleInProof_20⟩
  exact absurd (((n1 A X 𝓕 no).2.2.2.2 W w1Impl).2 W' u v) (not_lt.2 ((le_csSup valuationLePow ⟨W', ⟨u, w2Impl.trans v.le, w, z⟩, rfl⟩).trans e.ge))
end

theorem FinModelModelPData.valueEqZero_559 (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (k : OptimalSubvarieties.ConjData) (S : FinModelModelPData) {p : S.A} (hp : p ∈ S.X) : ∃ w ∈ S.prodIdentity_3 AlgebraicNumbersImpl p, S.aevalLeMul w = 0 := by
  classical
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (S.model.ne p hp)
  obtain ⟨T, hT, h0⟩ := S.model.aevalIdentity_3 p hp
  obtain ⟨e, he⟩ := G.f.conjInProof_58 (Finset.univ.image (totalDegreeEqAeval S.θ c₀ p))
  have m : ∀ c, totalDegreeEqAeval S.θ c₀ p c ∈ Subfield.closure ((Finset.univ.image (totalDegreeEqAeval S.θ c₀ p) : Finset ℂ) : Set ℂ) := fun c =>
    Subfield.subset_closure (by simp)
  obtain ⟨x, x1, x2Impl, L, f1, -, f2⟩ := he _ (totalDegreeEqAeval S.θ c₀ p) c₀ 1 (∏ i ∈ T, MvPolynomial.X i) (div_self hc)
    ⟨⊥, inferInstance, by simp, fun c c' => IntermediateField.algebraMap_mem _ (⟨_, div_mem (m c') (m c)⟩ : Subfield.closure _)⟩
    (OptimalSubvarieties.overMemMvPolynomial AlgebraicNumbersImpl T) (by
      simp only [map_prod, eval_X, totalDegreeEqAeval]
      exact Finset.prod_ne_zero_iff.2 fun i hi => div_ne_zero (Finset.prod_ne_zero_iff.1 h0 i hi) hc)
  have z : ∀ P, OptimalSubvarieties.Over AlgebraicNumbersImpl P → eval (totalDegreeEqAeval S.θ c₀ p) P = 0 → eval x P = 0 := fun P o u => x1 P (Ideal.subset_span ⟨o, u⟩)
  have torsionPoints_4 : ∀ j (P : MvPolynomial S.κ ℂ), P.IsHomogeneous j → OptimalSubvarieties.Over AlgebraicNumbersImpl P → eval (S.θ p) P = 0 → eval x P = 0 := fun j P u o v =>
    z P o (by rw [OptimalSubvarieties.rationalPointSmul, OptimalSubvarieties.mvPolynomialIdentity_2 u, v, mul_zero])
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := OptimalSubvarieties.existsImageSubmodule (c₀ := c₀) S.model S.derivLogDeriv
    (by
      have := z (MvPolynomial.X c₀ - 1) (OptimalSubvarieties.specIff.2 ⟨MvPolynomial.X c₀ - 1, by simp⟩) (by simp [totalDegreeEqAeval, show S.θ p c₀ ≠ 0 from hc])
      rwa [map_sub, eval_X, map_one, sub_eq_zero] at this)
    ⟨T, hT, by simpa only [map_prod, eval_X] using x2Impl⟩ fun j P u o v => torsionPoints_4 j P u o (v p hp)
  refine ⟨w, ⟨w1Impl, ?_⟩, (OptimalSubvarieties.iffDivZeroZeroMem k.hRK (S.model.ne w w1Impl)).2 fun c i => ?_⟩
  · rintro _ ⟨j, P, u, o, rfl⟩ v
    have := torsionPoints_4 j P u o v
    rw [← submoduleExpSym, OptimalSubvarieties.rationalPointSmul, OptimalSubvarieties.mvPolynomialIdentity_2 u] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero w2Impl))
  · have e1 : S.θ w i / S.θ w c = x i / x c := by rw [← submoduleExpSym]; exact (div_div_div_cancel_right₀ w2Impl _ _).symm
    have al : IsAlgebraic (⊥ : Subfield ℂ) (x i / x c) :=
      (IsAlgebraic.of_finite (⊥ : Subfield ℂ) (⟨_, f2 c i⟩ : L)).algebraMap
    rw [e1]
    exact OptimalSubvarieties.xMemK (al.ringHom_of_comp_eq (Subfield.inclusion (bot_le (a := AlgebraicNumbersImpl))) (RingHom.id ℂ) (RingHom.injective _) rfl)
end MixedShimura

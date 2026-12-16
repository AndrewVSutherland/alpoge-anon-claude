import P.SpecialClosureComplexity.AuxiliaryModularForms.SpanIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)

variable {D : Dt} {u u' : ℕ → FlipCondition D.n ℤ} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem valueEqZero_520 {U : CoeffConstantZeroCondition D.n} {r : MatrixMvPolynomialCondition D.n ℚ} (o : ∀ a ∈ U, lamNeZero_2 D r a = 0) {w : MatrixMvPolynomialCondition D.n ℝ} (hw : w ∈ submoduleInProof_2 U) :
    lamNeZero_2 D (isAdicCompleteIdeal r) w = 0 := by
  have z := TorCondition.submoduleIdentity_3 (Matrix.toLinearMap₂' ℝ (isKillingDistinct D.L ℝ) (isAdicCompleteIdeal r)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', TorCondition.mulVecDotProductEq_3, show _ ⬝ᵥ _ = _ from o a ha]; simp) hw
  rwa [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z

theorem subgroupZMod_3 (m0 : modelInProof_2) (prodEqZero : SubgroupZModCondition) (hk : YPairCondition) (el : NumberFieldSubfieldCondition_2) : SubringSubmoduleConditionCondition := by
  intro D T σ y y' u a pa m h
  obtain ⟨u', w, -⟩ := (m0 D T σ y y' u m).1
  obtain ⟨α, Q, a1, a2, a3, a4Impl⟩ := el D y (T.wf _ _ _ _ m).1 a h
  obtain ⟨β, -, b2Impl, b3Impl, -⟩ := hk D D T T σ α y y' y' u u pa a1 m (a2.symm ▸ m)
  obtain ⟨a', c1, c2⟩ := (prodEqZero D u u' w).2.2.1 a _ (a4Impl ▸ (prodEqZero D u u' w).2.2.2 α β Q b2Impl)
  refine ⟨a', ?_, c1⟩
  obtain ⟨Q', rfl⟩ := Polynomial.dvd_iff_isRoot.2 a3
  have e : matrixInProof_4 (β - 1) = matrixInProof_4 β - 1 := (map_sub (Rat.castHom ℝ).mapMatrix β 1).trans (by rw [map_one]; rfl)
  rw [HdImpl, mulVecDotProductEq, matrixIdentity_12, ← c2, mul_comm, map_mul, mulIdentity_4, ← mulVec_mulVec, map_sub, Polynomial.aeval_X, map_one, map_one, e,
    sub_mulVec, one_mulVec, ← b3Impl, sub_self, mulVec_zero, neg_zero]

theorem wittVectorCastAddHom : HscalarModelCondition := by
  intro f3Impl m0 prodEqZero sp pc subgroupZMod_3 D C σ y u m
  obtain ⟨u', w, -⟩ := (m0 D (linExpSym C) σ y y u m).1
  obtain ⟨hy, -, wittVector, -⟩ := C.wf _ _ _ _ m
  have l1 := (prodEqZero D u u' w).1
  let c : MatrixMvPolynomialCondition D.n ℤ →+ MatrixMvPolynomialCondition D.n ℚ := (Int.castAddHom ℚ).compLeft _
  let A := (D.cenImpl (D.subDep y)).toAddSubgroup.comap c
  choose ρ r1 r2 using fun a : A => show ∃ b : A, SubmoduleParSubalgebraMatrixBindData u (zeroLocusGt a.1) (zeroLocusGt b.1) ∧
      ∀ N : ℕ, 0 < N → ∀ i, (N : ℤ) ∣ (u N *ᵥ a.1 - b.1) i by
    obtain ⟨a', h1, h2⟩ := subgroupZMod_3 D (linExpSym C) σ y y u _ (pc D D C C) m ((cenIff_2 hy).1 a.2)
    obtain ⟨b, rfl, h3⟩ := (l1 _ _ h2).2.2.2.2.2 a.1 rfl
    exact ⟨⟨b, (cenIff_2 hy).2 h1⟩, h2, h3⟩
  have key := f3Impl A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => -lamNeZero_2 D a.1 b.1) fun b b' => by
      rw [← neg_add, lamNeZero_2, lamNeZero_2, lamNeZero_2, ← dotProduct_add, ← mulVec_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show -lamNeZero_2 D (a.1 + a'.1) b.1 = -lamNeZero_2 D a.1 b.1 + -lamNeZero_2 D a'.1 b.1 by rw [lamNeZero_2, add_dotProduct, neg_add]; rfl) ρ
    (fun a b => congrArg Neg.neg (traceIdentityTraceMulCommEq (L := D.L) a.1 b.1)) (fun a ne => neg_pos.2 (not_le.1 fun e => ne (Subtype.ext (funext fun i => by
      have := ((sp D).2 y hy).2.1 (isAdicCompleteIdeal (zeroLocusGt a.1)) ((cenIff_2 hy).1 a.2) (by
        rw [lamNeZero_2, TorCondition.mulVecDotProductEq_3, show _ ⬝ᵥ _ = _ from mulVecDotProductEq_11 a.1 a.1]; exact_mod_cast e)
      simpa [isAdicCompleteIdeal, zeroLocusGt] using congrFun this i)))) (fun a b => congrArg Neg.neg (by
      have := ((l1 _ _ (r1 a)).2.2.1 _ _ (r1 b)).2.2.1
      rw [mulVecDotProductEq_11, mulVecDotProductEq_11] at this
      exact_mod_cast this.symm)) fun a => by
      have e : ∀ i, (3 : ℤ) ∣ ((ρ a).1 - a.1) i := fun i => by
        rw [show (ρ a).1 - a.1 = (u 3 - 1) *ᵥ a.1 - (u 3 *ᵥ a.1 - (ρ a).1) by rw [sub_mulVec, one_mulVec]; abel]
        refine dvd_sub ?_ (r2 a 3 three_pos i)
        rw [mulVec, dotProduct]
        exact Finset.dvd_sum fun j _ => (wittVector i j).mul_right _
      choose b hb using e
      replace hb : (ρ a - a).1 = 3 • b := funext fun i => (hb i).trans (nsmul_eq_mul 3 _).symm
      have : c (ρ a - a).1 ∈ D.cenImpl (D.subDep y) := (ρ a - a).2
      rw [hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Submodule.smul_mem_iff _ (by norm_num)] at this
      exact ⟨⟨b, this⟩, Subtype.ext hb⟩
  intro a ha N i hN
  have := r2 ⟨a, (cenIff_2 hy).2 ha⟩ N hN i
  rwa [key] at this

theorem split {U : CoeffConstantZeroCondition D.n} (h : D.SubSubmoduleCondition U y) (a : MatrixMvPolynomialCondition D.n ℚ) : ∃ b ∈ U, ∀ x ∈ U, lamNeZero_2 D (a - b) x = 0 := by
  have e : ∀ z, z ∈ (toBilin' (isKillingDistinct D.L ℚ)).orthogonal U → ∀ x ∈ U, lamNeZero_2 D z x = 0 := fun z hz x hx =>
    (traceIdentityTraceMulCommEq z x).trans ((toBilin'_apply' _ x z).symm.trans (hz x hx))
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (isKillingDistinct D.L ℚ)) (W := U) fun x z h => by
    rwa [toBilin'_apply', traceIdentityTraceMulCommEq, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun z a b => TorCondition.wEqZero h a (e z b))
  obtain ⟨b, hb, z, hz, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := a)))
  exact ⟨b, hb, (add_sub_cancel_left b z).symm ▸ e z hz⟩

theorem iffSubmoduleMemBot : D.aevalEqPolynomial (D.subDep y) = ⊥ ↔ D.subDep y ≤ D.cenImpl (D.subDep y) :=
  Submodule.span_eq_bot.trans ⟨fun h a ha => cenIff.2 fun x hx => h _ ⟨x, hx, a, ha, rfl⟩,
    fun h _ ⟨x, hx, a, ha, e⟩ => e ▸ cenIff.1 (h ha) x hx⟩
theorem cenBound {U : CoeffConstantZeroCondition D.n} : U ≤ D.cenImpl (D.cenImpl U) := fun a ha => cenIff.2 fun x hx => by
  rw [mulVecDotProductEq, cenIff.1 hx a ha, neg_zero]

theorem hyCen : ModelSubmoduleCondition_4 := by
  intro m0 k prodEqZero sp pc subgroupZMod_3 rc D C σ y y' u m ⟨hy, cm⟩
  obtain ⟨u', w, m', -⟩ := (m0 D (linExpSym C) σ y y' u m).1
  have hy' := (C.wf _ _ _ _ m).2.1
  have w' := colIdentity_5 w
  rw [iffSubmoduleMemBot] at cm
  have h1 : ∀ a ∈ D.cenImpl (D.subDep y), ∃ a' ∈ D.cenImpl (D.subDep y'), SubmoduleParSubalgebraMatrixBindData u a a' := fun a h =>
    (subgroupZMod_3 D (linExpSym C) σ y y' u a (pc D D C C) m ((cenIff_2 hy).1 h)).imp fun _ e => ⟨(cenIff_2 hy').2 e.1, e.2⟩
  have h2 : ∀ a ∈ D.cenImpl (D.subDep y'), ∃ a' ∈ D.cenImpl (D.subDep y), SubmoduleParSubalgebraMatrixBindData u' a a' := fun a h =>
    (subgroupZMod_3 D (linExpSym C) _ y' y u' a (pc D D C C) m' ((cenIff_2 hy').1 h)).imp fun _ e => ⟨(cenIff_2 hy).2 e.1, e.2⟩
  have c1 := (prodEqZero D u u' w).2.1 _ _ h1
  have c2 := (k D u' u w' _ _ ((prodEqZero D u' u w').2.1 _ _ h2)).2.2.2.1
  have r1 := (k D u' u w' _ _ (k D u u' w _ _ c1).2.2.2.1).1
  have r2 := (k D u u' w _ _ ((k D u u' w _ _ c2).2.1 _ _ c1).1).1
  rw [inf_of_le_left (show D.cenImpl (D.cenImpl (D.subDep y)) ≤ D.cenImpl (D.subDep y) from fun z hz => cenIff.2 fun x hx =>
    cenIff.1 hz x (cm hx))] at r2
  have valuationBound_23 := cenBound.trans ((Submodule.eq_of_le_of_finrank_le inf_le_left (r1.trans r2)).ge.trans inf_le_right)
  refine ⟨⟨hy', iffSubmoduleMemBot.2 valuationBound_23⟩, (prodEqZero D u u' w).2.1 _ _ fun a ha => ?_⟩
  obtain ⟨a', a1, a2⟩ := h1 a (cm ha)
  obtain ⟨s, s1, s2⟩ := split (submoduleSpanInduction (subDep_2 hy')) a'
  have b1Impl := sub_mem a1 (valuationBound_23 s1)
  obtain ⟨b, b2Impl, b3Impl⟩ := h2 _ b1Impl
  replace b3Impl := ((prodEqZero D u' u w').1 _ _ b3Impl).1
  have e1 := rc D C σ y y' u _ _ m ((cenIff_2 hy).1 b2Impl) b3Impl
  rw [show lamNeZero_2 D y' (isAdicCompleteIdeal (a' - s)) = 0 from (traceIdentityTraceMulCommEq _ _).trans (valueEqZero_520 s2 (subDep_2 hy').2.2), Complex.ofReal_zero, mul_zero,
    map_eq_zero, mul_eq_zero_iff_left Complex.I_ne_zero, Complex.ofReal_eq_zero] at e1
  have l : D.subDep y ≤ D.subDep y ⊓ LinearMap.ker (toBilin' (isKillingDistinct D.L ℚ) b) := sInf_le ⟨fun x hx z hz => by
    rw [cenIff.1 (cm hz.1) x hx.1]; exact zero_mem _, submoduleIdentity_4.ge ⟨(subDep_2 hy).2.2, toRMemSubmodule.2 fun φ => by
      have := congrArg φ ((traceIdentityTraceMulCommEq _ _).trans e1)
      rw [LinearMap.mem_ker, toBilin'_apply', ← map_zero φ, ← this]
      simp only [dotProduct, mulVec, map_sum, isAdicCompleteIdeal, isKillingDistinct, of_apply, ← Rat.smul_def, ← zsmul_eq_mul, map_smul, map_zsmul,
        Function.comp, smul_eq_mul]⟩⟩
  have e2 : lamNeZero_2 D b a = 0 := (toBilin'_apply' _ b a).symm.trans (l ha).2
  rw [(((prodEqZero D u u' w).1 _ _ b3Impl).2.2.1 _ _ a2).2.2.1] at e2
  have e3Impl := ((sp D).2 y' hy').2.1 _ ((cenIff_2 hy').1 b1Impl) (by
    rw [lamNeZero_2, TorCondition.mulVecDotProductEq_3, mulVec_sub, dotProduct_sub, show _ ⬝ᵥ _ = _ from e2, show _ ⬝ᵥ _ = _ from s2 s s1]; simp)
  obtain rfl : a' = s := sub_eq_zero.1 (funext fun i => Rat.cast_eq_zero.1 (congrFun e3Impl i))
  exact ⟨_, s1, a2⟩

end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition

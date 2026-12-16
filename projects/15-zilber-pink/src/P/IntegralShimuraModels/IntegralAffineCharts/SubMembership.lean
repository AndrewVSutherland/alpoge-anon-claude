import P.IntegralShimuraModels.IntegralAffineCharts.AInclusion
import P.IntegralShimuraModels.EtaleCompletions.CenterInvariant

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Polynomial PureShimura.matrixInProof_3 Subring DetIdentityAlgAlgebraicNumbersToData

theorem existsAlgebraicNumbers_7 (V : ValuationSubring ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (A : Finset AlgebraicNumbersImpl) (h : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → σ ∈ G) :
    ∃ a : AlgebraicNumbersImpl, a.1 ∈ V ∧ ∀ σ, σ ∈ G ↔ σ a = a := by
  classical
  obtain ⟨a, -, -, k⟩ := coeffEqOne V A
  haveI := (mulActionOrbit (G := G) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (isAlgebraicAlgebraMap a))).fintype
  let P : AlgebraicNumbersImpl[X] := ∏ w : MulAction.orbit G a.1, (X - .C ⟨w.1, let ⟨g, e⟩ := w.2; e ▸ (sNeMass g a).2⟩)
  have e : P.map (algebraMap AlgebraicNumbersImpl ℂ) = ∏ w : MulAction.orbit G a.1, (X - .C w.1) := by simp [P, Polynomial.map_prod]
  obtain ⟨b, m, u, w⟩ := coeffEqOne V P.coeffs
  refine ⟨b, m, fun σ => ⟨fun s => ?_, fun s => ?_⟩⟩
  · refine IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField fun q => by simp) |>.2 ?_ u
    rintro _ ⟨c, t, rfl⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 t
    have := (coneLam (G := G) (C := FixedPoints.subring ℂ G) (fun _ u => u) (fun w : MulAction.orbit G a.1 => X - .C w.1)
      (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) n).2 ⟨σ, s⟩
    rwa [← e, coeff_map] at this
  · have : (P.map (algebraMap AlgebraicNumbersImpl ℂ)).map σ.toRingHom = P.map (algebraMap AlgebraicNumbersImpl ℂ) := Polynomial.ext fun n => by
      rw [coeff_map, coeff_map]
      by_cases z : P.coeff n = 0
      · simp [z]
      · exact w σ s _ (coeff_mem_coeffs z)
    have := congrArg (eval (σ a)) this
    simp only [e, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
    obtain ⟨⟨_, g, rfl⟩, -, t⟩ := Finset.prod_eq_zero_iff.1 (this.symm.trans (Finset.prod_eq_zero
      (Finset.mem_univ ⟨a.1, MulAction.mem_orbit_self _⟩) (sub_self _)))
    simpa using G.mul_mem g.2 (h (g.1⁻¹ * σ) (k _ (g.1.symm_apply_eq.2 (sub_eq_zero.1 t))))
theorem inclusionLeEtale (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) {F : Type} [Field F] [Algebra AlgebraicNumbersImpl F] {S : Subring F} {n : ℕ} {t : Fin n → S} (h : SubmoduleSubalgebraMonoConditionData t) {W : Subring ℂ}
    (e : (Int.castRingHom W).Etale) (q : ∀ a ∈ W, a ∈ AlgebraicNumbersImpl) : (inclusion (le_sup_left : S ≤ S ⊔ coeffEqSupport F W)).Etale := by
  letI := (inclusion (le_sup_left : S ≤ S ⊔ coeffEqSupport F W)).toAlgebra
  obtain ⟨oneLtValuation, -, -, -, nm⟩ := mvPolynomialEval_4 n S t h
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul S ↥(S ⊔ coeffEqSupport F W) := (faithfulSMul_iff_algebraMap_injective _ _).2 (inclusion_injective _)
  obtain ⟨_, finiteTypeEqSpec⟩ := formallyUnramifiedFiniteType (R := S) (((algebraMap AlgebraicNumbersImpl F).comp (W.subtype.codRestrict AlgebraicNumbersImpl fun x => q _ x.2)).codRestrict (S ⊔ coeffEqSupport F W)
    fun x => le_sup_right (a := S) (supportedMembership x.2)) e Empty.elim (fun T u _ => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := (sup_le (fun y m => ⟨_, T.algebraMap_mem ⟨y, m⟩, rfl⟩) (powLeAdd_2 fun c m => ⟨_, u ⟨c, m⟩, rfl⟩) :
        S ⊔ coeffEqSupport F W ≤ T.toSubring.map (S ⊔ coeffEqSupport F W).subtype) x.2
      exact (Subtype.ext e : y = x) ▸ r) fun i => i.elim
  haveI := Algebra.FinitePresentation.of_finiteType.1 finiteTypeEqSpec
  exact RingHom.etale_algebraMap.2 SubmoduleEqvCondition.etaleInProof

theorem subMembership (valuationBound_5 : IntermediateFieldIsAlgClosed) (dec : MatrixLieCondition) (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) : SubringSubCondition := by
  intro D C s K W l H N A p hp v P M j E lv isRelPrimeBind hE
  classical
  haveI := A.fin.1
  obtain ⟨-, d2, d3⟩ := dec p v.V hp.out v.lt
  obtain ⟨h, e1, e2⟩ := P.etaleLam M lv isRelPrimeBind j
  generalize hB : W.S j ⊔ W.B v.V.toSubring M (W.i j) = B at *
  have fromBlocksIdentity : B ≤ W.subringInProof M := hB ▸ sup_le (A.subringBound_2 lv.2) inf_le_left
  let G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B)) :=
    { carrier := {g | commuteInProof v.V g.1 ∧ intermediateFieldMatrix C g.1 M ∧ ∀ b : B, W.numberFieldHeight g.1 M 1 b (g.2 b)}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b =>
        A.aInProof_3 lv w.2.1 u.2.1 (fromBlocksIdentity (Subtype.prop _)) (w.2.2 b) (u.2.2 _)⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, .reflImpl, fun b => A.reflInProof_3 lv.1 (fromBlocksIdentity b.2)⟩
      inv_mem' := fun {g} u => ⟨u.1.symm, u.2.1.symm lv, fun b =>
        A.derivationInProof_5 (P.aevalEqU u.1) lv u.2.1 (fromBlocksIdentity b.2) (by simpa using u.2.2 (g.2.symm b))⟩ }
  have un : ∀ g ∈ G, ∀ (b : B) a, W.numberFieldHeight g.1 M 1 b a → (g.2 b).1 = a := fun g u b a w =>
    let ⟨_, _, _, k⟩ := A.subringIff_21 (P.aevalEqU u.1) lv u.2.1; ((k _ (fromBlocksIdentity b.2) _).1 (u.2.2 b)).symm.trans ((k _ (fromBlocksIdentity b.2) _).1 w)
  have ex : ∀ σ, commuteInProof v.V σ → intermediateFieldMatrix C σ M → ∃ Ψ, (σ, Ψ) ∈ G := fun σ d m => by
    obtain ⟨_, Ψ, c, k⟩ := A.subringIff_21 (P.aevalEqU d) lv m
    have f := fun a => A.aIdentity_50 (a := a) (j := j) c (P.aevalEqU d)
    have st : ∀ Φ : W.F →+* W.F, (∀ a ∈ W.S j, Φ a = a) → (∀ a ∈ W.B v.V.toSubring M (W.i j), Φ a ∈ W.B v.V.toSubring M (W.i j)) →
        B ≤ B.comap Φ := fun Φ u w => hB.ge.trans (sup_le (fun a m => (congrArg (· ∈ B) (u a m)).mpr (hB.le (aMembership_27 m)))
          fun a m => hB.le (aMembership_28 (w a m)))
    exact ⟨Ψ.restrict B B fun a => ⟨@st Ψ f (fun _ => (c.B d lv).2) a, fun m => Ψ.symm_apply_apply a ▸ st Ψ.symm
      (fun a m => Ψ.symm_apply_eq.2 (f a m).symm) (fun a m => (c.B d lv).1 ((Ψ.apply_symm_apply a).symm ▸ m)) m⟩,
      d, m, fun b => (k _ (fromBlocksIdentity b.2) _).2 rfl⟩
  have auxTerm : ∀ σ, subalgebraInProof v.V σ → intermediateFieldMatrix C σ M := fun σ i => let ⟨y, y', u, a, b, _⟩ := P.valuationLtOne_6 σ M i lv isRelPrimeBind; ⟨y, y', u, a, b⟩
  obtain ⟨S, le, etaleLam, sp, fx⟩ := valuationBound_5 p v.V W.F _ B h _ _ G (E.subtype (· ∈ B)) hp.out v.lt (A.etaleLam j).1 e1 e2
    (fun σ i => ex σ (d2 σ i).1 (auxTerm σ i)) (fun g u => ⟨u.1, fun b => ⟨fun m => Subtype.ext (un g u b _ (m.elim (A.actAIdentity (P.aevalEqU u.1) lv)
      fun m => (hE _ (Finset.mem_subtype.1 m)).2 _ u.1)), fun i => by
        obtain ⟨_, _, w, q, c, r⟩ := P.valuationLtOne_6 _ M i lv isRelPrimeBind
        obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (P.aevalEqU u.1) q
        let I := (Ideal.span {(p : B)}).radical
        obtain ⟨x, m, e⟩ := (hB.ge.trans (sup_le (fun a m => ⟨⟨a, hB.le (aMembership_27 m)⟩, congrArg (Ideal.Quotient.mk I)
          (Subtype.ext (un g u _ _ (A.actAIdentity (P.aevalEqU u.1) lv m))), rfl⟩) fun a m => ⟨⟨a, hB.le (aMembership_28 m)⟩, Ideal.Quotient.eq.2 (by
            obtain ⟨n, z⟩ := r Ψ t _ a m
            refine ⟨n, Ideal.mem_span_singleton.2 ⟨⟨_, hB.le (aMembership_28 z)⟩, Subtype.ext ?_⟩⟩
            have := un g u ⟨a, hB.le (aMembership_28 m)⟩ _ (((t.lv M lv a).2 m.1).continuousAtGt (isSymmInProof c))
            have p0 : (p : W.F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
            simp [this, mul_div_cancel₀ _ p0]), rfl⟩) :
          B ≤ (((Ideal.Quotient.mk I).comp g.2.toRingHom).eqLocus (Ideal.Quotient.mk I)).map B.subtype) b.2
        exact (Subtype.ext e : x = b) ▸ Ideal.Quotient.eq.1 m,
      fun c c' e w => un g u b _ (w ▸ (Subtype.ext e : c' = sNeMass g.1 c) ▸ A.algebraMapInProof_51 c)⟩⟩)
    fun b => (A.idealMembership_2 M lv _ (fromBlocksIdentity b.2)).imp fun _ k g u w => Subtype.ext (un g u b _ (k _ w).2)
  have constantCoeffEqAdd : S ≤ B := le_sup_left.trans sp.le
  have ez := ((mvPolynomialEval_4 _ _ _ (A.etaleLam j).1).2.2.2.1 S (inclusion le)).1.2 etaleLam
  obtain ⟨t, ht⟩ := (mvPolynomialEval_4 _ _ _ ez).2.1.out
  obtain ⟨k, hk⟩ := (inferInstance : Module.Finite ℚ K).fg_top
  choose o ho using fun a : S => A.idealMembership_2 M lv _ (fromBlocksIdentity (constantCoeffEqAdd a.2))
  let G₁ : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | submoduleMatrix_2 K σ ∧ intermediateFieldMatrix C σ M ∧ ∀ a ∈ S, W.numberFieldHeight σ M 1 a a}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b m =>
        A.aInProof_3 lv w.2.1 u.2.1 (fromBlocksIdentity (constantCoeffEqAdd m)) (w.2.2 b m) (u.2.2 b m)⟩
      one_mem' := ⟨fun _ _ => rfl, .reflImpl, fun b m => A.reflInProof_3 lv.1 (fromBlocksIdentity (constantCoeffEqAdd m))⟩
      inv_mem' := fun u => ⟨u.1.symm, u.2.1.symm lv, fun b m => A.derivationInProof_5 u.1 lv u.2.1 (fromBlocksIdentity (constantCoeffEqAdd m)) (u.2.2 b m)⟩ }
  obtain ⟨a, avImpl, ha⟩ := existsAlgebraicNumbers_7 v.V G₁ ((insert 1 t).biUnion o ∪ k.image fun x : K =>
      ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom K.val)⟩) fun σ u => by
    have f : submoduleMatrix_2 K σ := fun x m => DFunLike.congr_fun (LinearMap.ext_on hk (f := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (g := K.val.toLinearMap) fun x m => u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) ⟨x, m⟩
    have w := fun b m => ho b σ fun c r => u c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, m, r⟩))
    obtain ⟨T, hT⟩ := A.subringIff_24 f lv
    exact ⟨f, (w 1 (Finset.mem_insert_self _ _)).1, fun b m => (hT b (fromBlocksIdentity (constantCoeffEqAdd m))).1 (Algebra.adjoin_le
      (S := subalgebraOfSubring (T.comap S.subtype)) (fun x r => (hT _ (fromBlocksIdentity (constantCoeffEqAdd x.2))).2 (w x (Finset.mem_insert_of_mem r)).2)
        (ht.ge (trivial : (⟨b, m⟩ : S) ∈ ⊤)))⟩
  have dg : ∀ σ, commuteInProof v.V σ → intermediateFieldMatrix C σ M → σ ∈ G₁ := fun σ d m => ⟨P.aevalEqU d, m, fun b r => by
    obtain ⟨Ψ, u⟩ := ex σ d m
    simpa only [(fx ⟨b, constantCoeffEqAdd r⟩).2 r _ u] using u.2.2 ⟨b, constantCoeffEqAdd r⟩⟩
  obtain ⟨O, oneMemPow, powBoundInProof, oneBound⟩ := (d3 {a.1} (by simpa using isAlgebraicAlgebraMap a)).1 (by simpa using ⟨avImpl, fun σ i => (ha σ).1 (dg σ (d2 σ i).1 (auxTerm σ i))⟩)
  have cl : ∀ L : Subfield ℂ, a.1 ∈ L → ∀ x ∈ O, x ∈ L := fun L u x m => Subfield.closure_le.2 (by simpa using u) (powBoundInProof m).2
  have rangeLeStar : S ⊔ coeffEqSupport W.F O ≤ B := (sup_le_sup_left (algebraicNumbersAlgebraMapLe fun x m => (powBoundInProof m).1) _).trans sp.le
  have gi : ∀ σ ∈ G₁, ∀ b ∈ S ⊔ coeffEqSupport W.F O, W.numberFieldHeight σ M 1 b b := fun σ u b m => by
    obtain ⟨T, hT⟩ := A.subringIff_24 u.1 lv
    refine (hT b (fromBlocksIdentity (rangeLeStar m))).1 (sup_le (fun x r => (hT x (fromBlocksIdentity (constantCoeffEqAdd r))).2 (u.2.2 x r)) (powLeAdd_2 fun c r => (hT _ (subringBound_10 (supportedMembership r))).2 ?_) m)
    simpa only [(Subtype.ext (cl (σ.toRingHom.eqLocusField (.id ℂ)) ((ha σ).1 u) _ r) : sNeMass σ c = c)] using A.algebraMapInProof_51 (σ := σ) (M := M) c
  have fs : ∀ σ, W.submonoidAbsoluteValue (S ⊔ coeffEqSupport W.F O) σ → σ ∈ G₁ := fun σ u => (ha σ).2 (u a (aMembership_28 (supportedMembership (oneBound _ (Finset.mem_singleton_self _)))))
  exact ⟨S ⊔ coeffEqSupport W.F O, ⟨le.trans le_sup_left, RingHom.Etale.stableUnderComposition _ _ etaleLam (inclusionLeEtale mvPolynomialEval_4 ez oneMemPow (cl AlgebraicNumbersImpl.toSubfield a.2)),
    (le_sup_right.trans hB.le).trans (sp.ge.trans (sup_le_sup_right le_sup_left _)), A.submoduleToSubring P.isUnitIffEval lv (le.trans le_sup_left) (rangeLeStar.trans hB.ge),
    fun σ => ⟨fun u => (fs σ u).2.1, fun u => u.elim (fun u => gi σ (fs σ u)) fun d b m y y' w z q c =>
      gi σ (dg σ d ⟨y, y', w, q, c⟩) b m y y' w z q c⟩⟩, rangeLeStar, fun b m =>
        aMembership_27 ((fx ⟨b, (hE b m).1⟩).1 (Finset.mem_subtype.2 m))⟩

end PureShimura.IntegralAffineCharts

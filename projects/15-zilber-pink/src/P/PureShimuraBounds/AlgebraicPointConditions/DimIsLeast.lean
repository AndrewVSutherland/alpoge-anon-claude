import P.PureShimuraVarieties.LieLattices.SubComapBoundInfLeDepData
import P.PureShimuraVarieties.GeneralPosition.SchemeBranchSmoothCurveIntegralData
import P.PureShimuraVarieties.GeneralPosition.YU

set_option autoImplicit false
noncomputable section
namespace PureShimura.LinearIndependentEvalCondition
open Matrix Set PureShimura.mvPolynomialInProof_2
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial wSubsetX GeneralPositionImpl)
open SiegelModularVarieties.F (isHomogeneousIdentity EmptyClosedUnionDimData ClosedConditionIsLeastCondition)

structure padicAlgCl : Prop where
  n1 : SiegelModularVarieties.F.submoduleMatrix
  k1Impl : SiegelModularVarieties.F.submoduleMatrix_9
  k2Impl : SiegelModularVarieties.F.ModelClosedConditionCondition_2
  kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition
  k3 : SiegelModularVarieties.F.subgroupInProof_7
  p2 : SiegelModularVarieties.F.BinaryPolynomialImpl
  p3Impl : SiegelModularVarieties.F.subIff
  primrecGtPair : SiegelModularVarieties.F.ModelSpecCondition
  mulVecAddMulVecSmul : SiegelModularVarieties.F.AlgebraicNumbersSubgroupCondition
  tr : SiegelModularVarieties.F.FlipClosedCondition
  auImpl : SiegelModularVarieties.F.SubfieldCountableCondition
  a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2
  lv : F.CanonicalHeightsImpl
  addBound_3 : F.LieSubmoduleCondition
  dimInProof_3 : F.LieSubmoduleSubmoduleCondition
  dimInProof_2 : F.LieValuationPrimesCondition
  dimInProof_5 : F.LieSubmoduleSubmoduleCondition_3
  mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition
  lieClosure : F.LieClosureCondition
  t0 : F.LieArithmeticActionCondition
  ch : N.EqvSymCondition
  boundedDegreePolynomial : SubringBaseCondition
  al : CharZeroFamCondition
  subringInProof_18 : CharZeroFamCondition_2
  re : SubmoduleIsHomogeneousCondition
  leCiSupBddAboveRangeLe : LieDerivationCondition
  spec : IsDomainFiniteTypeCondition
  ixImpl : OneCardCondition
  ho : CastGtContinuousOnCondition
  psImpl : SubMembershipClosedCondition
  fr : SubringAddSubgroupCondition
  isHomogeneousIdentity : MatrixIsHomogeneousCondition
  sp : SubringCharZeroCondition_3
  nu : PrimrecPrimrecRelCondition_2
  baseEvalGt : AdelicGaloisAction.BaseClosedCondition
  smImpl : AdelicGaloisAction.MatrixCondition_3
  oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {subMembershipSubalgebra : Set A → Prop} {V W S : Set A} (n1 : SiegelModularVarieties.F.submoduleMatrix) (n : EmptyClosedUnionDimData X 𝓕)
theorem dimIdentity_3 (s : subMembershipSubalgebra S) (l : W ⊆ S) : SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra W ≤ SiegelModularVarieties.F.dim X 𝓕 S - SiegelModularVarieties.F.dim X 𝓕 W :=
  sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (Exists.intro S ⟨s, l, rfl⟩))) _
include n1 n
theorem dimBound_4 (l : W ⊆ V) : SiegelModularVarieties.F.dim X 𝓕 W ≤ SiegelModularVarieties.F.dim X 𝓕 V := (n1 _ _ _ n).2.2.2.1 _ _ l
theorem totalDegreeIdentity (a : SiegelModularVarieties.F.Subvariety X 𝓕 W) (b : SiegelModularVarieties.F.Subvariety X 𝓕 V) (l : W ⊆ V) (d : SiegelModularVarieties.F.dim X 𝓕 V ≤ SiegelModularVarieties.F.dim X 𝓕 W) :
    W = V := by_contra fun z => d.not_gt (((n1 _ _ _ n).2.2.2.2 W a).2 V b (l.ssubset_of_ne z))
theorem dimIdentity (h : IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S) : SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra W = SiegelModularVarieties.F.dim X 𝓕 S - SiegelModularVarieties.F.dim X 𝓕 W :=
  congrArg (fun m : ℕ => (m : ℤ) - _) (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun _ ⟨_, a, b, e⟩ => e ▸ dimBound_4 n1 n (h.2 ⟨a, b⟩)⟩)
theorem existsSSupMemDim (w : SiegelModularVarieties.F.Subvariety X 𝓕 W) (l : W ⊆ V) :
    ∃ Y, SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V Y ∧ W ⊆ Y ∧ SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra Y ≤ SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra W := by
  obtain ⟨Y, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (s := SiegelModularVarieties.F.dim X 𝓕 '' {Y | SiegelModularVarieties.F.Subvariety X 𝓕 Y ∧ Y ⊆ V ∧ W ⊆ Y ∧
    SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra Y ≤ SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra W}) ⟨_, W, ⟨w, l, subset_rfl, le_rfl⟩, rfl⟩
    ⟨_, forall_mem_image.2 fun Y y => dimBound_4 n1 n y.2.1⟩
  refine ⟨Y, ⟨a, b, fun Z z u v => d.trans_lt (not_le.1 fun t => ?_)⟩, c, d⟩
  exact (((n1 _ _ _ n).2.2.2.2 Y a).2 Z z u).not_ge (e ▸ le_csSup ⟨_, forall_mem_image.2 fun Y y => dimBound_4 n1 n y.2.1⟩
    ⟨Z, ⟨z, v, c.trans u.1, t⟩, rfl⟩)
theorem existsMvPolynomialAeval (v : SiegelModularVarieties.F.Subvariety X 𝓕 V) (f : {W | SiegelModularVarieties.F.Optimal X 𝓕 subMembershipSubalgebra V W}.Finite) : ∃ Z, SiegelModularVarieties.F.ClosedImpl X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ W, SiegelModularVarieties.F.Subvariety X 𝓕 W → W ⊆ V → ¬ W ⊆ Z → SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra V ≤ SiegelModularVarieties.F.defect X 𝓕 subMembershipSubalgebra W := by
  obtain ⟨a, b⟩ := (n1 _ _ _ n).2.2.1 _ (f.inter_of_left {W | W ≠ V}) fun _ u => u.1.1.1
  refine ⟨_, a, fun u => ?_, fun W w l z => ?_⟩
  · obtain ⟨Y, y, u⟩ := b V v u
    exact y.2 (y.1.2.1.antisymm u)
  · obtain ⟨Y, y, c, d⟩ := existsSSupMemDim n1 n (subMembershipSubalgebra := subMembershipSubalgebra) w l
    exact (by_contra fun t => z (subset_sUnion_of_subset _ _ c ⟨y, t⟩) : Y = V) ▸ d
end

structure subringInProof (D : Dt) (Γ : Subgroup (memPts D.n)) (𝓕 : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ)) : Prop where
  ar : DimCondition D.L D.y₀ Γ
  g1 : Γ ≤ D.subMembership 1
  e : Closed D.L D.y₀ Γ = SiegelModularVarieties.F.ClosedImpl D.X 𝓕
  cl : ∀ W, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 W ↔ SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc Γ W = W
  n : EmptyClosedUnionDimData D.X 𝓕
  gen : GeneralPositionImpl D.X 𝓕
  natDegreeEqQ : ∀ U y, D.SubSubmoduleCondition U y → SiegelModularVarieties.F.Subvariety D.X 𝓕 (fixedFieldMemIcc Γ (D.submoduleSubmodule U y)) ∧ SiegelModularVarieties.F.dim D.X 𝓕 (fixedFieldMemIcc Γ (D.submoduleSubmodule U y)) = D.minpolyIdentity U y

variable {D : Dt} {Γ : Subgroup (memPts D.n)} {𝓕 𝓕' : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ)} {V W S : Set (MatrixMvPolynomialCondition D.n ℝ)} {p : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
theorem subringInProof.congr (h : subringInProof D Γ 𝓕) (c : ∀ W, SiegelModularVarieties.F.ClosedImpl D.X 𝓕' W ↔ SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet W ∧ fixedFieldMemIcc Γ W = W) : subringInProof D Γ 𝓕' := by
  have e : SiegelModularVarieties.F.ClosedImpl D.X 𝓕 = SiegelModularVarieties.F.ClosedImpl D.X 𝓕' := funext fun W => propext ((h.cl W).trans (c W).symm)
  obtain ⟨a, b, d, -, ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩, g, l⟩ := h
  unfold SiegelModularVarieties.F.chains SiegelModularVarieties.F.Subvariety at powBoundInProof_3
  unfold GeneralPositionImpl SiegelModularVarieties.F.Subvariety at g
  unfold SiegelModularVarieties.F.dim SiegelModularVarieties.F.chains SiegelModularVarieties.F.Subvariety at l
  rw [e] at d n1 n2Impl toNNRealSubmodule powBoundInProof_3 g l
  exact ⟨a, b, d, c, ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩, g, l⟩
theorem maxIdentity (v : padicAlgCl) (ar : DimCondition D.L D.y₀ Γ) : subringInProof D Γ (coeffEqSign D Γ) := by
  obtain ⟨r, θ, 𝒯, B⟩ := v.boundedDegreePolynomial D 3 three_pos dvd_rfl
  obtain ⟨Λ, g1, expLeNorm, le, ltAckRightAck, nm, c, c', n0, n, gen, sp, e⟩ := evalEqPow v.n1 v.kroneckerMapEqTrace v.p2 v.lv v.subringInProof_18 v.ixImpl v.ho v.psImpl v.isHomogeneousIdentity v.sp B ar
  refine ⟨ar, g1, e, (v.psImpl D Γ g1).2.1, ⟨(c'.cl _).2 ⟨n.empty, SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.emptyIdentity_2⟩, fun Y Z y z => (c'.cl _).2
    ⟨n.union _ _ ((c'.cl _).1 y).1 ((c'.cl _).1 z).1, by rw [SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.unionIdentity_4, ((c'.cl _).1 y).2, ((c'.cl _).1 z).2]⟩,
    fun 𝒞 a b => n.wf 𝒞 a fun Y y => ((c'.cl _).1 (b Y y)).1, ?_⟩, fun V w 𝒵 a b u => ?_, fun U y u => ?_⟩
  · rw [SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.monotoneIdentity c'.cl v.n1 n c'.act c'.arrGt (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundSubsetX c'.act subset_rfl)]
    exact n.bdd
  · obtain ⟨Y, y, rfl⟩ := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedConditionIdentity c'.cl v.n1 n c'.act c'.arrGt w
    obtain ⟨Z, z, l⟩ := gen Y y 𝒵 a (fun Z z => ((c'.cl _).1 (b Z z)).1)
      ((SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wInclusion c'.act (wSubsetX y.1)).trans u)
    exact ⟨Z, z, (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundInclusion l).trans ((c'.cl _).1 (b Z z)).2.le⟩
  · have a := c'.intermediateFieldGt (sp U y u)
    have b := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.dimIdentity_2 c'.cl v.n1 n c'.act c'.arrGt (sp U y u)
    rw [← SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.dimIdentity_2 c.cl v.n1 n c.act c.arrGt (sp U y u), topIdentity_2, topIdentity_2, equivMulRight le, equivMulRight ltAckRightAck,
      (v.al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2] at b
    rw [topIdentity_2, equivMulRight le] at a
    exact ⟨a, b⟩
theorem isIntegralDistinct (lv : F.CanonicalHeightsImpl) (f : AddSubgroupEncardCondition D 1 Γ) : DimCondition D.L D.y₀ Γ := by
  have := f.2
  refine ⟨fun _ g => subgroupEquiv_2 lv (f.1 g), _, finite_range fun a : D.subMembership 1 ⧸ Γ.subgroupOf (D.subMembership 1) => a.out.1, fun γ g => ?_⟩
  obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.subMembership 1)) ⟨γ, subMembershipMembership lv g⟩
  exact ⟨_, ⟨_, congrArg Subtype.val e⟩, by simpa using Γ.inv_mem ρ.2⟩
theorem subringInProof_30 (v : padicAlgCl) {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : subringInProof D (D.subMembership 3) (isHomogeneousIdentity θ) :=
  (maxIdentity v (isIntegralDistinct v.lv ((v.ixImpl D).1 3 three_pos))).congr (v.subringInProof_18 D 3 _ θ 𝒯 three_pos dvd_rfl B)

instance : Countable (CoeffConstantZeroCondition D.n) := Function.Surjective.countable
  (f := fun s : Finset (MatrixMvPolynomialCondition D.n ℚ) => Submodule.span ℚ (s : Set (MatrixMvPolynomialCondition D.n ℚ))) fun U => IsNoetherian.noetherian U
theorem lieSubset (l : W ⊆ V) : fixedFieldMemIcc Γ W ⊆ fixedFieldMemIcc Γ V := fun _ ⟨γ, g, x, u, e⟩ => ⟨γ, g, x, l u, e⟩
theorem arithmeticActionIdentity_20 {γ} (g : γ ∈ Γ) (W : Set (MatrixMvPolynomialCondition D.n ℝ)) : fixedFieldMemIcc Γ (arithmeticAction γ '' W) = fixedFieldMemIcc Γ W := Subset.antisymm
  (by rintro _ ⟨δ, d, _, ⟨x, u, rfl⟩, rfl⟩; exact ⟨_, mul_mem d g, x, u, (arithmeticActionIdentity _ _ x).symm⟩)
  (by rintro _ ⟨δ, d, x, u, rfl⟩; exact ⟨_, mul_mem d (inv_mem g), _, ⟨x, u, rfl⟩, by rw [arithmeticActionIdentity, arithmeticActionIdentity_2]⟩)
theorem xEqZero_3 {n : ℕ} : submoduleInProof_2 (⊥ : CoeffConstantZeroCondition n) = ⊥ := eq_bot_iff.2 (L.submoduleIff.2 fun x u => by
  rw [(Submodule.mem_bot ℚ).1 u]; exact funext fun _ => Rat.cast_zero)
theorem submoduleMemBot (u : p ∈ D.X) : D.SubSubmoduleCondition ⊥ p ∧ D.submoduleSubmodule ⊥ p = {p} ∧ D.minpolyIdentity ⊥ p = 0 :=
  ⟨⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl, fun x v => by
    rw [(Submodule.mem_bot ℝ).1 (xEqZero_3.le (L.submoduleMembership v)), mulVec_zero]; exact zero_mem _⟩,
  Set.ext fun x => ⟨fun a => sub_eq_zero.1 (xEqZero_3.le a.2), fun a => by rw [show x = p from a]; exact ⟨u, by simp⟩⟩,
  by rw [Dt.minpolyIdentity, xEqZero_3, bot_inf_eq, finrank_bot]⟩
theorem minpolyIdentityLeFinrank {U' : CoeffConstantZeroCondition D.n} (l : U ≤ U') : D.minpolyIdentity U p ≤ D.minpolyIdentity U' p :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (L.submoduleIff_2.2 l)))
theorem subDepLeU (h : D.IntegralIdentityLogCondition U p) : D.subDep p ≤ U := sInf_le h.2
theorem haveIConn (h : D.IntegralIdentityLogCondition U p) : Special D.L D.y₀ Γ (fixedFieldMemIcc Γ (D.submoduleSubmodule U p)) :=
  ⟨U, h.2.1, ⟨p, h.1, h.2.2⟩, congrArg (fixedFieldMemIcc Γ) (submoduleSubmoduleIdentity h).2.symm⟩
theorem submoduleSubmoduleIdentity_5 : matrixEqCard D.L D.y₀ Γ = fun U y => fixedFieldMemIcc Γ (D.submoduleSubmodule U y) := funext fun _ => funext fun _ => Set.ext fun _ =>
  ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩

namespace subringInProof
variable (h : subringInProof D Γ 𝓕)
include h
theorem fderivIdentity (w : SiegelModularVarieties.F.ClosedImpl D.X 𝓕 W) {γ} (g : γ ∈ Γ) (u : p ∈ W) : arithmeticAction γ p ∈ W := inrBoundIdentity.1 ((h.cl W).1 w).2 γ g p u
theorem wInclusion_3 (w : SiegelModularVarieties.F.ClosedImpl D.X 𝓕 W) (l : V ⊆ W) : fixedFieldMemIcc Γ V ⊆ W := (lieSubset l).trans ((h.cl W).1 w).2.le
theorem mvPolynomialEqAeval (u : p ∈ D.X) : SiegelModularVarieties.F.Subvariety D.X 𝓕 (fixedFieldMemIcc Γ {p}) ∧ SiegelModularVarieties.F.dim D.X 𝓕 (fixedFieldMemIcc Γ {p}) = 0 := by
  have := h.natDegreeEqQ ⊥ p (submoduleMemBot u).1
  rwa [(submoduleMemBot u).2.1, (submoduleMemBot u).2.2] at this
theorem opt (zp : ZilberPink) : SiegelModularVarieties.F.ClosedConditionCondition_2 D.X 𝓕 (Special D.L D.y₀ Γ) := by
  have := (zp D.n D.L D.y₀ Γ D.mem h.ar).2.1
  unfold Optimal defect dim chains Subvariety at this
  rw [h.e] at this
  exact this
variable (v : padicAlgCl)
include v
theorem chartAtIdentity_2 (s : Special D.L D.y₀ Γ S) (u : p ∈ S) : ∃ U, D.IntegralIdentityLogCondition U p ∧ S = fixedFieldMemIcc Γ (D.submoduleSubmodule U p) := by
  obtain ⟨U, a, -, rfl⟩ := s
  obtain ⟨γ, g, x, t, rfl⟩ := u
  obtain ⟨U', a', e⟩ := subIdentity_15 v.lv (h.g1 g) a
  have b : D.IntegralIdentityLogCondition U' (arithmeticAction γ x) := let k := e.le ⟨x, t, rfl⟩; ⟨k.1, a', k.2⟩
  exact ⟨U', b, by rw [← (submoduleSubmoduleIdentity b).2, ← e, arithmeticActionIdentity_20 g]; rfl⟩
theorem natDegreeEqZeroLocus (u : p ∈ D.X) : IsLeast {S | Special D.L D.y₀ Γ S ∧ p ∈ S} (fixedFieldMemIcc Γ (D.submoduleSubmodule (D.subDep p) p)) :=
  ⟨⟨haveIConn (L.subDep_2 u), xInclusion _ _ (yMemSubmoduleSubmodule (L.submoduleSpanInduction (L.subDep_2 u)))⟩, fun _ s =>
    let ⟨_, a, e⟩ := h.chartAtIdentity_2 v s.1 s.2; e ▸ lieSubset fun _ t => ⟨t.1, L.submoduleIff_2.2 (subDepLeU a) t.2⟩⟩
theorem snd : ClosedConditionIsLeastCondition D.X 𝓕 (Special D.L D.y₀ Γ) := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.natDegreeEqZeroLocus h.gen
  ((countable_range fun U => fixedFieldMemIcc Γ (existsSurjectiveMapRingHom D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm)
  (fun _ s => let ⟨_, _, ⟨_, b⟩, e⟩ := id s; let ⟨U, a, e⟩ := h.chartAtIdentity_2 v s (e.ge (xInclusion _ _ b)); e ▸ (h.natDegreeEqQ U _ (L.submoduleSpanInduction a)).1)
  fun _ u => ⟨_, h.natDegreeEqZeroLocus v u⟩
theorem dimBound_3 (s : Special D.L D.y₀ Γ S) (u : p ∈ S) : D.sd p ≤ SiegelModularVarieties.F.dim D.X 𝓕 S := by
  obtain ⟨U, a, rfl⟩ := h.chartAtIdentity_2 v s u
  exact (minpolyIdentityLeFinrank (subDepLeU a)).trans (h.natDegreeEqQ U p (L.submoduleSpanInduction a)).2.ge
theorem existsMvPolynomialAeval (zp : ZilberPink) (w : SiegelModularVarieties.F.Subvariety D.X 𝓕 V) : ∃ Z, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ p ∈ V, p ∉ Z → SiegelModularVarieties.F.defect D.X 𝓕 (Special D.L D.y₀ Γ) V ≤ D.sd p := by
  obtain ⟨Z, a, b, c⟩ := LinearIndependentEvalCondition.existsMvPolynomialAeval v.n1 h.n w (h.opt zp V w)
  refine ⟨Z, a, b, fun p u z => ?_⟩
  have x := wSubsetX w.1 u
  have k := h.natDegreeEqQ _ p (L.submoduleSpanInduction (L.subDep_2 x))
  have := (c _ (h.mvPolynomialEqAeval x).1 (h.wInclusion_3 w.1 (singleton_subset_iff.2 u)) fun t => z (t (xInclusion _ _ rfl))).trans
    (dimIdentity_3 (h.natDegreeEqZeroLocus v x).1.1 (h.wInclusion_3 k.1.1 (singleton_subset_iff.2 (h.natDegreeEqZeroLocus v x).1.2)))
  rw [k.2, (h.mvPolynomialEqAeval x).2] at this
  simpa [Dt.sd] using this
end subringInProof

end PureShimura.LinearIndependentEvalCondition

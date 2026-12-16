import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.IntegralShimuraModels.IntegralAffineCharts.EtaleIffFlatAndFormallyUnramified
import P.IntegralShimuraModels.IntegralAffineCharts.TraceMulCycleLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.hMap_20
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 Subring DetIdentityAlgAlgebraicNumbersToData SubmoduleEqvCondition
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} (W : DetIdentityAlgAlgebraicNumbersToData D C s K) {p : ℕ} (v : valuationSubringInProof p) (j : Fin W.n) (𝓗 : Set (FlipCondition D.n ℚ))

def SubgroupEquivSubmoduleCondition (Ψ : W.F ≃+* W.F) (β β' : FlipCondition D.n ℚ) : Prop := ∃ σ y y' u u', commuteInProof v.V σ ∧ C.SrcTgtCoreConditionToRData σ y y' u ∧ C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero β y) (algebraicIndependentEqZero β' y') u' ∧
  SrcSubMembershipConstSrcData u u' β β' ∧ W.ClosedAppSubAppData σ u Ψ
def subringInProof_90 : Subring (𝓗 → W.F) where
  carrier := {q | ∀ Ψ (β β' : 𝓗), SubgroupEquivSubmoduleCondition W v Ψ β β' → Ψ (q β) = q β'}
  mul_mem' := fun u w Ψ β β' h => (map_mul Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  one_mem' := fun Ψ _ _ _ => map_one Ψ
  add_mem' := fun u w Ψ β β' h => (map_add Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  zero_mem' := fun Ψ _ _ _ => map_zero Ψ
  neg_mem' := fun u Ψ β β' h => (map_neg Ψ _).trans (congrArg _ (u Ψ β β' h))
def subringInProof_60 : Subring (𝓗 → W.F) := subringInProof_90 W v 𝓗 ⊓ ⨅ β, (W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤)).comap (Pi.evalRingHom _ β)
variable {W v j 𝓗} {σ : ℂ ≃+* ℂ} {x x' y y' : MatrixMvPolynomialCondition D.n ℝ} {u w : ℕ → FlipCondition D.n ℤ} {Ψ : W.F ≃+* W.F} {a a' : W.F} {M M' d e : ℕ}
  {α α' : FlipCondition D.n ℚ} {β β' : 𝓗} {γ : memPts D.n} {q : 𝓗 → W.F} {j' : Fin W.n} {z : ℂ}
theorem subringIff_29 : q ∈ subringInProof_60 W v j 𝓗 ↔ q ∈ subringInProof_90 W v 𝓗 ∧ ∀ β, q β ∈ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤) := and_congr_right' mem_iInf
theorem zIdentity_101 : z ∈ subringInProof_98 v ↔ ∀ σ, commuteInProof v.V σ → σ z = z := by simp [subringInProof_98, mem_iInf]
variable (W v) in
def lamNeZero_2 : Subfield W.F := { coeffEqSupport W.F (subringInProof_98 v) with
  inv_mem' := fun _ ⟨c, m, e⟩ => ⟨c⁻¹, zIdentity_101.2 fun σ h => (map_inv₀ σ _).trans (congrArg _ (zIdentity_101.1 m σ h)), e ▸ map_inv₀ _ c⟩ }
theorem expSym_50 (h : C.SrcTgtCoreConditionToRData σ x x' w) (h' : C.SrcTgtCoreConditionToRData σ y y' u) (c : expSym M (w M) (u M)) (m : 0 < M) (l : M' ∣ M) : expSym M' (w M') (u M') :=
  expSym_2 (expSym_10 h m l) (expSym_2 (expSym_4 l c) (isSymmInProof (expSym_10 h' m l)))
theorem isAlgebraicInProof_45 {O} (m : a ∈ coeffEqSupport W.F O) : IsAlgebraic ℤ a := let ⟨c, _, e⟩ := m; e ▸ (isAlgebraicAlgebraMap c).algHom (algebraMap AlgebraicNumbersImpl W.F).toIntAlgHom
theorem matrixIdentityCastMem (t : Stab v C e 𝓗) (h : SubgroupEquivSubmoduleCondition W v Ψ β α') : α' ∈ 𝓗 := let ⟨σ, _, _, _, _, a, b, c, d, _⟩ := h; (t _ β.2).2.2 σ _ _ _ _ _ _ a b c d
theorem matrixIdentity_570 {r : MatrixMvPolynomialCondition D.n ℚ} (h : D.ofRealIdentity_2 y *ᵥ (Rat.cast ∘ r) = 0) : AdelicGaloisAction.HdImpl D y r := Complex.ofReal_injective.comp_left (by
  have := IntegralLieConnections.P.mapMatrixIdentity Complex.ofRealHom (ad D.L ℝ y) (isAdicCompleteIdeal r)
  rw [IntegralLieConnections.P.algebraMapIdentity_2] at this
  exact this.trans (h.trans (funext fun _ => rfl)))

variable {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem indicatorIdentity_9 (t : W.ClosedAppSubAppData σ u Ψ) (m : C.SrcTgtCoreConditionToRData σ y y' u) (k : PrimesPminLogPminData M) (h : W.numberFieldHeight σ M (u M) a a') : Ψ a = a' := by
  obtain ⟨b, rfl⟩ := Ψ.surjective a'
  obtain ⟨M', k', n⟩ := A.maxIdentity b
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => σ.injective ?_)
  have o := mul_pos k.1 k'.1
  obtain ⟨x', w, g, c⟩ := existsExpSym m o (k.2.mul_right _) e.1
  exact (h _ _ _ _ g (expSym_50 g m c o (dvd_mul_right _ _)) e).toPIdentity ((t.lv M' k' b).2 n _ _ _ _ g (expSym_50 g m c o (dvd_mul_left _ _)) e')
theorem spanBoundArithmeticAction (matrixEqExp : PtsCardCarrierCondition) (k : DenEqvCondition D D d α) (k' : DenEqvCondition D D d α') (m : SubgroupEquivSubmoduleCondition W v Ψ α α') (h : ∀ σ x x' w w' z, commuteInProof v.V σ → C.SrcTgtCoreConditionToRData σ x x' w →
    C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α x) (algebraicIndependentEqZero α' x') w' → SrcSubMembershipConstSrcData w w' α α' → W.subringInProof_10 x a z → W.subringInProof_10 x' a' (σ z)) : Ψ a = a' := by
  obtain ⟨σ, y, y', u, u', c, m, m', g, t⟩ := m
  have o : 0 < 3 * d ^ 2 := by have := k.1; positivity
  refine indicatorIdentity_9 A t m ⟨o, dvd_mul_right _ _⟩ fun x x' w z n b => ?_
  obtain ⟨E, e⟩ := (addIff_2.1 k).2.2.2.2.1
  obtain ⟨E', e'⟩ := (addIff_2.1 k').2.2.2.2.1
  obtain ⟨w', n', g', -⟩ := (matrixEqExp D C σ d α x x' w k n).2.2 α' E E' (u' _) 3 k' e e' valuationSubringLePow (expSym_2 (isSymmInProof (expSym_10 m' o (dvd_mul_right _ _)))
    (C.wf _ _ _ _ m').2.2.1) (expSym_2 (((matrixEqExp D C σ d α y y' u k m).2.1 _ _ _ _ m' g).2.2.2 E E' e e' _ o) (expSym_8 expSym_3 (isSymmInProof b)))
  exact h σ x x' w w' z c n n' g'
theorem aIdentity_126 (f : submoduleMatrix_2 K σ) (t : W.ClosedAppSubAppData σ u Ψ) : ∀ a ∈ W.S j, Ψ a = a := by
  have k : ∀ a, W.κ a ∈ Ψ.toRingHom.eqLocus (.id _) := fun a => let ⟨c, e, _, u⟩ := A.zilberPinkHeightsIdentity a
    u ▸ t.cs c c (e ▸ (f _ (a : K).2).symm)
  exact (A.setoidBound (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨k, t.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ (evalBoundInProof_2 k (t.fx _) _))⟩
theorem mulEqA_8 (k : DenEqvCondition D D d α) (m : γ ∈ D.subMembership 3) : ∃ Ψ, SubgroupEquivSubmoduleCondition W v Ψ α (isAlgebraicIff γ.1 * α) ∧ ∀ a, Ψ a = a := by
  obtain ⟨y, n, -⟩ := A.den ∅
  have g := reflGt (C := C) (one_mem _) n
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
  obtain ⟨E, e⟩ := (addIff_2.1 k).2.2.2.2.1
  refine ⟨Ψ, ⟨_, _, _, _, fun _ => γ.1, fun _ _ => Iff.rfl, g, ?_, ⟨d, E, γ.1 * E, k.1, e, (mulIdentity_7 _ _).trans (by rw [e, mul_smul_comm]),
    fun _ _ => by simpa using expSym_3⟩, t⟩, fun a => ?_⟩
  · rw [arithmeticActionEqEval, mulIdentity_6, arithmeticActionMulIdentity]; exact reflGt m (memPtsSubMembershipMem k n)
  obtain ⟨M, o, i⟩ := A.maxIdentity a
  refine indicatorIdentity_9 A t g o fun x x' w z n b h => ?_
  obtain ⟨δ, f, rfl, c⟩ := (C.one x h.1 _ _).1 n
  exact A.subringArithmeticAction_2 (subMembershipIff.2 ⟨(subMembershipIff.1 f).1, expSym_2 (isSymmInProof (c M o.1)) b⟩) i h
theorem existsNeIffBase_2 (m : x ∈ D.X) : ∃ j, W.S j ≤ W.L x := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨T, t, n'⟩ := (C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 x m
  have i0 := ((A.reg x m i).1 n).1
  obtain ⟨a, k, b, e⟩ := A.evalEqFderiv T t i i0
  have inlInr_2 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have f : ∀ P, eval₂ W.κ (W.f i) P ∈ W.L x := evalBoundInProof_2 (fun a => (A.lamBound_11 m a).zModIff) fun l => (A.subringInProof_66 m n l).zModIff
  by_contra! h
  have z : ∀ j, W.ev x ⟨_, f (W.U j)⟩ = 0 := fun j => by_contra fun o => h j (A.sIdentity_18.ge.trans (A.sBound_8 botLtIdentity i0
    (fun a => (A.lamBound_11 m a).zModIff) (A.fderivIdentity (subringInProof_165 m N) inlInr_2).zModIff (fun l => (A.subringInProof_66 m n l).zModIff) (A.fderivIdentity (polynomialIdentityEqResidue_2 m _) o).zModIff))
  have g : W.subringInProof_10 x (∏ l ∈ T, W.f i l) (∏ l ∈ T, C.θ 3 x l / C.θ 3 x i) :=
    Finset.prod_hom_rel (r := W.subringInProof_10 x) (vMemLinearMap m) fun l _ _ h => (A.subringInProof_66 m n l).mul h
  have := (e ▸ ((subringInProof_165 m N).pow a).mul (g.pow k)).toPIdentity (ringHomEqCoeff m _ fun j _ => eval₂_mul W.κ _ ▸ (polynomialIdentityEqResidue_2 m ⟨_, f (b j)⟩).mul (polynomialIdentityEqResidue_2 m ⟨_, f (W.U j)⟩))
  simp only [z, mul_zero, Finset.sum_const_zero, Finset.prod_div_distrib, Finset.prod_const] at this
  exact mul_ne_zero (pow_ne_zero _ inlInr_2) (pow_ne_zero _ (div_ne_zero n' (pow_ne_zero _ n))) this
theorem existsSubring_23 (k : DenEqvCondition D D d α) (m : y ∈ D.X) (l : W.S j ≤ W.L y) (l' : W.S j' ≤ W.L (algebraicIndependentEqZero α y)) : ∃ z ≠ 0, W.subringInProof_10 y (W.h (W.i j) j' α) z := by
  obtain ⟨e, u⟩ := A.powIdentity_148 k (W.i j) j'
  obtain ⟨a, b⟩ := (A.val d α k (W.i j) (W.i j')).2 y m
  have n := A.intermediateFieldNeZero_5 m l
  have g := polynomialIdentityEqResidue_2 (memPtsSubMembershipMem k m) ⟨_, l' (A.evalBoundValuationSubringMem j')⟩
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.intermediateFieldNeZero_5 g.1 l') (mul_ne_zero (pow_ne_zero _ a) n)))
    (g.evalIffFilter (A.gen j').2.1 (l' (A.setoidBound.1 le_rfl).2.2)), u ▸ ((b n).1.pow e).mul ((A.pull d α k y m _ _).2 g)⟩
theorem zMod_16 (b) (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.etaleLam j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2

variable (t : Stab v C e 𝓗)
include t
theorem mulMembership_44 (β : 𝓗) (m : γ ∈ D.subMembership 3) : isAlgebraicIff γ.1 * β.1 ∈ 𝓗 := let ⟨_, h, _⟩ := mulEqA_8 (v := v) A (t _ β.2).1 m; matrixIdentityCastMem t h
theorem subringRangeEq (h : q ∈ subringInProof_90 W v 𝓗) (m : γ ∈ D.subMembership 3) (e : β'.1 = isAlgebraicIff γ.1 * β.1) : q β' = q β :=
  let ⟨Ψ, k, i⟩ := mulEqA_8 (v := v) A (t _ β.2).1 m; (h Ψ β β' (e ▸ k)).symm.trans (i _)
variable (W v 𝓗) in
abbrev submoduleResidueField : Set (subringInProof_90 W v 𝓗 →+* W.F) := Set.range fun β => (Pi.evalRingHom _ β).comp (subringInProof_90 W v 𝓗).subtype
theorem insertSucc (hkbImpl : SubMembershipExpSymCondition) : (submoduleResidueField W v 𝓗).Finite := by
  obtain ⟨E, h⟩ := (hkbImpl D).2.2.1 (p ^ e) 3 valuationSubringLePow
  refine ((E.finite_toSet.preimage (f := fun β : 𝓗 => β.1) Subtype.val_injective.injOn).image fun β =>
    (Pi.evalRingHom _ β).comp (subringInProof_90 W v 𝓗).subtype).subset (Set.range_subset_iff.2 fun β => ?_)
  obtain ⟨α, m, γ, k, u⟩ := h β (t _ β.2).1
  have : isAlgebraicIff γ⁻¹.1 * β.1 = α := by rw [u, ← mul_assoc, ← mulIdentity_35, inv_mul_cancel, Units.val_one, matrixEqOne_5, one_mul]
  exact ⟨⟨α, this ▸ mulMembership_44 A t β (inv_mem k)⟩, m, RingHom.ext fun q => (subringRangeEq A t q.2 k u).symm⟩
theorem subgroupMemAdd (l) : (fun β => W.ζ β.1 l / W.ζ 1 (W.i j)) ∈ subringInProof_60 W v j 𝓗 := subringIff_29.2 ⟨fun _ β β' ⟨_, _, _, _, _, _, _, m, k, h⟩ =>
  h.hk _ _ _ _ _ _ (t _ β.2).1 (t _ β'.2).1 m k _ _, fun β => sBoundIsIntegralLe A.sBoundLeSupRightLe (A.val _ _ (t _ β.2).1 _ _).1⟩
omit t
variable (V : W.PrimeSubgroupEquivEtaleLamToData N v)
include V
theorem submoduleMatrix_188 (h : commuteInProof v.V σ) : submoduleMatrix_2 K σ := by
  have := A.fin.1
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 V.pr.1.ne_zero
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a m => (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : K)).algHom K.val
  have k : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m m' => sub_eq_zero.1 (congrArg Subtype.val (isHausdorff (a := ⟨_, sub_mem ((h a (al a m)).2 m') m'⟩)
    V.pr.2.2.1.toIsHausdorff fun k => by
      obtain ⟨z, u⟩ := oMembership_6 V.pr.1.ne_zero V.pr.2.2.2 m m' k
      exact ⟨⟨_, sub_mem ((h _ (al _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)))).2 u) u⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (k a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem m) u))
theorem subringMembership_106 (m : a ∈ W.S j ⊔ coeffEqSupport W.F (subringInProof_98 v)) : (fun _ => a) ∈ subringInProof_60 W v j 𝓗 := subringIff_29.2 ⟨fun Ψ _ _ ⟨σ, _, _, _, _, c, _, _, _, h⟩ =>
  sup_le (c := Ψ.toRingHom.eqLocus (.id _)) (aIdentity_126 A (submoduleMatrix_188 A V c) h) (powLeAdd_2 fun z k => h.cs z z (zIdentity_101.1 k σ c).symm) m,
  fun _ => sBound_4 (sup_le_sup_left (algebraicNumbersAlgebraMapLe le_top) _ m)⟩
theorem subringMembership_83 (reg : IsOfFinAddOrderLinearIndependent) (b) (m : q ∈ subringInProof_60 W v j 𝓗) : (fun β => W.d j b (q β)) ∈ subringInProof_60 W v j 𝓗 := by
  refine subringIff_29.2 ⟨fun Ψ β β' h => ?_, fun β => (reg _ _ _ _ W _ H N A j j).1 b _ ((subringIff_29.1 m).2 β)⟩
  have k : PolynomialIdentityCondition Ψ.toRingHom fun a => Ψ (W.d j b a) - W.d j b (Ψ a) := ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  obtain ⟨σ, _, _, _, _, c, _, _, _, g⟩ := id h
  have f := aIdentity_126 (j := j) A (submoduleMatrix_188 A V c) g
  have l : W.S j ⊔ coeffEqSupport W.F ⊤ ≤ kroneckerMapEqTrace k := sup_le (fun a u => sub_eq_zero.2 (by rw [f a u, f _ (zMod_16 A b u)])) fun a u => valueEqZero_408 k (isAlgebraicInProof_45 u)
  exact (sub_eq_zero.1 (k.vanishingIdealIff (A := ↥(W.S j ⊔ coeffEqSupport W.F ⊤)) Ψ.injective (fun a => l a.2) (IsIntegral.isAlgebraic ((subringIff_29.1 m).2 β)))).trans
    (congrArg _ (m.1 Ψ β β' h))
theorem algebraMapIdentity_4 (reg : IsOfFinAddOrderLinearIndependent) (m : a ∈ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤)) (h : ∀ σ y y' u Ψ, commuteInProof v.V σ → C.SrcTgtCoreConditionToRData σ y y' u → W.ClosedAppSubAppData σ u Ψ → Ψ a = a) :
    a ∈ W.S j ⊔ coeffEqSupport W.F (subringInProof_98 v) := by
  have expLeNorm : a ∈ W.subringInProof 3 := subringIffSubMembership.2 fun γ k => (A.ext fun y z e => (A.subringIff_8 k e.1).2 (by
    have g := reflGt (C := C) k e.1
    obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
    obtain ⟨M, o, i⟩ := A.maxIdentity a
    exact h _ _ _ _ Ψ (fun _ _ => Iff.rfl) g t ▸ (t.lv M o a).2 i _ _ _ _ g expSym_3 e)).symm
  obtain ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j).2.2 1 1 botLtIdentity
  obtain ⟨n, k⟩ := (r' ⊤ r).2.2.2.2 a ⟨expLeNorm, sBoundIsIntegralLe (sup_le_sup_right le_sup_left _) m⟩
  refine affineHeightLeAdd (G := commuteInProof v.V) (fun _ _ => Iff.rfl) (fun σ τ b c x g => (c _ (g.algHom σ.toRingHom.toRatAlgHom)).trans (b x g))
    (fun _ => zIdentity_101.2) (subringBound (le_sup_left (a := W.S j) (A.evalBoundValuationSubringMem j)) (A.gen j).2.1 le_rfl (le_sup_left (a := W.S j) (A.setoidBound.1 le_rfl).2.2)
      ⟨_, sup_le le_sup_left ((A.idealEqLog _).trans A.sBoundLeSupRightLe) k⟩) fun σ c => ?_
  obtain ⟨y, o, -⟩ := A.den ∅
  have f := submoduleMatrix_188 A V c
  obtain ⟨y', u, g, -⟩ := (C.ex 3 σ three_pos dvd_rfl (f _ A.fin.2.1)).1 y o
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ f g
  exact ⟨Ψ.toRingHom, aIdentity_126 A f t, fun z => t.cs z _ rfl, h _ _ _ _ _ c g t⟩
include t
theorem subringMembership_76 (j') : (fun β => W.h (W.i j) j' β.1) ∈ subringInProof_60 W v j 𝓗 := by
  convert eval₂_mem (f := (Pi.constRingHom 𝓗 W.F).comp W.κ) (p := W.U j') (fun _ _ => subringMembership_106 A V (le_sup_left (a := W.S j) (A.setoidBoundLeRflMem _)))
    (subgroupMemAdd A t) using 1
  exact _root_.funext fun β => (eval₂_comp_left (Pi.evalRingHom (fun _ => W.F) β) ((Pi.constRingHom 𝓗 W.F).comp W.κ)
    (fun l β => W.ζ β.1 l / W.ζ 1 (W.i j)) (W.U j')).symm
variable (hkbImpl : SubMembershipExpSymCondition) (matrixEqExp : PtsCardCarrierCondition) (reg : IsOfFinAddOrderLinearIndependent) (commuteIff : SubmoduleMatrixSubringCondition)
include hkbImpl matrixEqExp reg commuteIff
theorem subringMembershipMembership (j') : (∀ a b, (fun β => W.c j j' β.1 a b) ∈ auImpl (subringMembership_76 (j := j) A t V j') ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈
    auImpl (subringMembership_76 (j := j) A t V j')) ∧ ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ auImpl (subringMembership_76 (j := j) A t V j') := by
  have r := fun β : 𝓗 => let ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j').2.2 _ _ (t _ β.2).1; r' ⊤ r
  have h := subringIff_29.1 (subringMembership_76 (j := j) A t V j')
  have k : ∀ q ∈ subringInProof_90 W v 𝓗, (∀ β, q β ∈ W.subringInProof (3 * (p ^ e) ^ 2) ⊓ W.toSubringIff (W.S j ⊔ W.pS β.1 (W.S j') ⊔ coeffEqSupport W.F ⊤)) →
      q ∈ auImpl (subringMembership_76 (j := j) A t V j') := fun q m i => by
    have := (insertSucc A t hkbImpl).to_subtype
    obtain ⟨n, o⟩ := powMemL (L := W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤)) (h := fun b : submoduleResidueField W v 𝓗 => b.1 ⟨_, h.1⟩) (a := fun b => b.1 ⟨q, m⟩)
      (by rintro ⟨_, β, rfl⟩; exact h.2 β) (by
        rintro ⟨_, β, rfl⟩
        obtain ⟨n, o⟩ := (r β).2.2.2.2 _ (i β)
        exact ⟨_, sup_le (le_sup_left.trans sBound_4) (inf_le_right.trans (sBoundIsIntegralLe A.sBoundLeSupRightLe)) o⟩)
    exact ⟨n, subringIff_29.2 ⟨mul_mem (pow_mem h.1 n) m, fun β => o ⟨_, β, rfl⟩⟩⟩
  have c : ∀ a b, (fun β => W.c j j' β.1 a b) ∈ subringInProof_90 W v 𝓗 := fun a b Ψ β β' m => spanBoundArithmeticAction A matrixEqExp (t _ β.2).1 (t _ β'.2).1 m
    fun σ x x' w w' z c n n' g => (commuteIff _ _ _ _ W _ H N A j j' σ _ _ _ x x' w w' (submoduleMatrix_188 A V c) (t _ β.2).1 n n' g).2.1 a b z
  refine ⟨fun a b => ⟨k _ (c a b) fun β => ((r β).1 a b).2, k _ (fun Ψ β β' m => ?_) fun β => ((r β).1 a b).1⟩,
    fun a m => k _ (fun Ψ β β' o => spanBoundArithmeticAction A matrixEqExp (t _ β.2).1 (t _ β'.2).1 o fun σ x x' w w' z c n n' g f => ?_) fun β => (r β).2.2.2.1 ⟨a, m, rfl⟩⟩
  · exact congrFun₂ ((evalIff_3 Ψ.toRingHom (A.hk j j' _ _ (t _ β.2).1).1.lie.1).trans (congrArg _ (Matrix.ext fun a b => c a b Ψ β β' m))) a b
  obtain ⟨Φ, o⟩ := A.act _ _ _ _ (submoduleMatrix_188 A V c) n'
  exact (A.pull _ _ (t _ β'.2).1 _ (C.wf _ _ _ _ n).2.1 _ _).2 (aIdentity_126 A (submoduleMatrix_188 A V c) o a m ▸
    (o.lv 3 valuationSubringLePow a).2 (A.subringBound_2 dvd_rfl m) _ _ _ _ n' expSym_3 ((A.pull _ _ (t _ β.2).1 _ f.1 _ _).1 f))
theorem derivativeNotMemQ (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ subringInProof_60 W v j 𝓗, ∀ z, W.subringInProof_10 y (q β) z → W.subringInProof_10 y (q β') z)
    (e : algebraicIndependentEqZero (D' := D) β.1 y = algebraicIndependentEqZero β'.1 y) : β'.1 = β.1 := by
  have k := (t _ β.2).1
  have k' := (t _ β'.2).1
  obtain ⟨j', l'⟩ := existsNeIffBase_2 A (memPtsSubMembershipMem k m)
  obtain ⟨c, c1, c2⟩ := (A.hk j j' _ _ k).2 y m l l'
  obtain ⟨c', c3Impl, ofNatCond⟩ := (A.hk j j' _ _ k').2 y m l (e ▸ l')
  obtain ⟨w, finsuppStrictBound, w1Impl⟩ := existsSubring_23 A k m l l'
  have u := (subringMembershipMembership (j := j) A t V hkbImpl matrixEqExp reg commuteIff j').1
  obtain rfl : c = c' := Matrix.ext fun a b => let ⟨n, o⟩ := (u a b).1; mul_left_cancel₀ (pow_ne_zero n finsuppStrictBound)
    ((h _ o _ ((w1Impl.pow n).mul (c1 a b))).toPIdentity (((h _ (subringMembership_76 A t V j') _ w1Impl).pow n).mul (c3Impl a b)))
  have i : ∀ a b, (W.c j j' β.1)⁻¹ a b ∈ W.L y := fun a b => let ⟨n, o⟩ := (u a b).2
    subringBound w1Impl.zModIff (A.detDistinct_2 k (A.valueNeZero_12 j)) le_rfl (A.fderivIdentity w1Impl finsuppStrictBound).zModIff ⟨n, A.topBound_7 m l ((subringIff_29.1 o).2 β)⟩
  have i' : (of fun a b => W.ev y ⟨_, i a b⟩) * c = 1 := Matrix.ext fun a b => mul_apply.trans <| subringInProof_10.toPIdentity
    (ringHomEqCoeff m Finset.univ fun r _ => (polynomialIdentityEqResidue_2 m ⟨_, i a r⟩).mul (c1 r b)) (by
    rw [← mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ k).1.lie.1), one_apply, one_apply]
    split_ifs; exacts [vMemLinearMap m, depEqConstantCoeff m])
  have E : W.E j y * idealEqFinrank (β.1⁻¹ * β'.1) = W.E j y := by
    rw [← Matrix.one_mul (W.E j y), ← i', Matrix.mul_assoc _ c, Matrix.mul_assoc, ← c2, Matrix.mul_assoc, ← castEqMatrix, ← mul_assoc, mulEqOne_3 k,
      one_mul, c2, e, ofNatCond]
  obtain ⟨⟨g, o⟩, f, -⟩ := A.fr j y _ (polynomialEqEval m l)
  have := (hkbImpl D).2.2.2 _ _ (mulApplyOfRealAdd (addIff k) k') (fun r x n => matrixIdentity_570 (((f g o).1.2.2.1 _).1 ?_ x n)) fun r n => ?_
  · rw [← one_mul β'.1, ← mulEqOne_3 k, mul_assoc, this, mul_one]
  · rw [show Rat.cast ∘ (_ *ᵥ r) = _ from IntegralLieConnections.P.mapMatrixIdentity (Rat.castHom ℂ) _ r, mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.mul_assoc, Matrix.mul_sub]
    exact (congrArg (fun x => (g * (x - _)) *ᵥ _) E).trans (by simp)
  have c : ∀ r : ℚ, W.subringInProof_10 y r r := fun r => by simpa using A.algebraMapMemSubring m r
  rw [← mulVec_mulVec, show β'.1 *ᵥ r = β.1 *ᵥ r from funext fun i => Rat.cast_injective ((c _).toPIdentity (h (fun β => ((β.1 *ᵥ r) i : ℚ))
    (subringIff_29.2 ⟨fun Ψ β β' ⟨_, _, _, _, _, _, a, b, c, _⟩ => (map_ratCast Ψ _).trans
      (congrArg (fun x : MatrixMvPolynomialCondition D.n ℚ => (x i : W.F)) (((matrixEqExp D C _ _ _ _ _ _ (t _ β.2).1 a).2.1 _ _ _ _ b c).2.1 r n).symm), fun β => sBound_4 (le_sup_right (a := W.S j)
        ⟨_, trivial, map_ratCast _ _⟩)⟩) _ (c _))), mulVec_mulVec, mulEqOne_2 k, one_mulVec]
theorem totalDegreeEqAeval_2 (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ subringInProof_60 W v j 𝓗, ∀ z, W.subringInProof_10 y (q β) z → W.subringInProof_10 y (q β') z) :
    ∃ γ ∈ D.subMembership 3, β'.1 = isAlgebraicIff γ.1 * β.1 := by
  have n := A.intermediateFieldNeZero_5 m l
  have k := fun (β : 𝓗) l => (A.val _ _ (t _ β.2).1 (W.i j) l).2 y m
  have a := (k β (W.i j)).1
  have b := (k β' (W.i j)).1
  obtain ⟨γ, g, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ (memPtsSubMembershipMem (t _ β.2).1 m) _ (memPtsSubMembershipMem (t _ β'.2).1 m)).1
    ⟨_, div_ne_zero (pow_ne_zero W.k b) (pow_ne_zero W.k a), funext fun i => by
      have := (h _ (subgroupMemAdd A t i) _ ((k β i).2 n).1).toPIdentity ((k β' i).2 n).1
      rw [Pi.smul_apply, smul_eq_mul]; field_simp at this ⊢; linear_combination -this⟩
  exact ⟨γ, g, derivativeNotMemQ (β := ⟨_, mulMembership_44 A t β g⟩) A t V hkbImpl matrixEqExp reg commuteIff m l (fun q o z => 
    (subringRangeEq (β' := ⟨_, mulMembership_44 A t β g⟩) A t o.1 g rfl).symm ▸ h q o z)
    (by rw [e, ← arithmeticActionMulIdentity, ← mulIdentity_6])⟩
omit A t V hkbImpl matrixEqExp reg commuteIff in
structure SubringEtaleLamEtaleRegData (Q : Subring (𝓗 → W.F)) (μ : ↥(W.S j ⊔ coeffEqSupport W.F (subringInProof_98 v)) →+* Q) (G : Fin (C.r 3) → Q) : Prop where
  mu : ∀ a β, (μ a).1 β = a
  etaleLam : μ.Etale ∧ μ.Finite
  g : ∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)
  sp : Ideal.span (Set.range G) = ⊤
  d : ∀ b, ∀ q ∈ Q, (fun β => W.d j b (q β)) ∈ Q
  h : ∀ j', ∃ m : (fun β => W.h (W.i j) j' β.1) ∈ Q, (∀ a b, (fun β => W.c j j' β.1 a b) ∈ auImpl m ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈ auImpl m) ∧
    ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ auImpl m
  pr : ∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I
  pt : ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧ ∀ z : Q →+* ℂ, W.Pt y (z.comp μ) →
    ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.subringInProof_10 y (q.1 β') (z q)) ↔ ∃ γ ∈ D.subMembership 3, β'.1 = isAlgebraicIff γ.1 * β
theorem logBound_4 (algebraizeAlgebraMap : RangeEtaleCondition) (etaleLamMvPolynomial : CharZeroSubringCondition) (pt : SubmoduleCondition_6) : ∃ Q μ G, SubringEtaleLamEtaleRegData (W := W) (v := v) (j := j) (𝓗 := 𝓗) Q μ G := by
  have := (insertSucc A t hkbImpl).fintype
  let μ : ↥(W.S j ⊔ coeffEqSupport W.F (subringInProof_98 v)) →+* subringInProof_60 W v j 𝓗 := ((Pi.constRingHom 𝓗 W.F).comp (Subring.subtype _)).codRestrict _ fun a => subringMembership_106 A V a.2
  let pr : submoduleResidueField W v 𝓗 → subringInProof_60 W v j 𝓗 →+* W.F := fun b => b.1.comp (inclusion inf_le_left)
  have e : ∀ b, (pr b).comp μ = Subring.subtype _ := by rintro ⟨_, β, rfl⟩; rfl
  have i : ∀ q, (∀ b, pr b q = 0) → q = 0 := fun q h => Subtype.ext (_root_.funext fun β => h ⟨_, β, rfl⟩)
  have isIntegrallyClosedMvPolynomial : ∀ b q, pr b q ∈ W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤) := by rintro ⟨_, β, rfl⟩ q; exact (subringIff_29.1 q.2).2 β
  have c : ∀ q n, (renameEqCoeff (pr · q)).coeff n ∈ W.S j ⊔ coeffEqSupport W.F (subringInProof_98 v) := fun q n => algebraMapIdentity_4 A V reg (coeffMemL (isIntegrallyClosedMvPolynomial · q) n) fun σ y y' u Ψ a b g => by
    suffices h : ∀ b : submoduleResidueField W v 𝓗, Ψ.toRingHom.comp b.1 ∈ submoduleResidueField W v 𝓗 from coeffIdentity_210 (f := Ψ.toRingHom) (φ := fun b => ⟨_, h b⟩)
      (fun _ _ e => Subtype.ext (RingHom.ext fun q => Ψ.injective (RingHom.congr_fun (congrArg Subtype.val e) q))) (fun _ => by rfl) n
    rintro ⟨_, β, rfl⟩
    obtain ⟨x, w, m, -⟩ := existsExpSym b three_pos dvd_rfl (memPtsSubMembershipMem (t _ β.2).1 (C.wf _ _ _ _ b).1)
    obtain ⟨β', -, k, rfl⟩ := (matrixEqExp D C _ _ _ _ _ _ (t _ β.2).1 b).1 _ _ m
    have o : SubgroupEquivSubmoduleCondition W v Ψ β β' := ⟨_, _, _, _, _, a, b, m, k, g⟩
    exact ⟨⟨β', matrixIdentityCastMem t o⟩, RingHom.ext fun q => (q.2 Ψ β ⟨β', _⟩ o).symm⟩
  have dt : ∀ a b, W.d j a ((W.P j).t b) = if a = b then 1 else 0 := fun a b => by
    rw [← (A.etaleLam j).2.2.2.1, ((A.etaleLam j).2.1.dt a b).1]; split_ifs <;> rfl
  have derivationMvPolynomial : ∀ b, ∀ a ∈ lamNeZero_2 W v, W.d j b a = 0 := fun b a m => valueEqZero_408 (mapAddMulComm _) (isAlgebraicInProof_45 m)
  have e0 := evalLeInclusion algebraizeAlgebraMap (lamNeZero_2 W v) (A.etaleLam j).1 dt derivationMvPolynomial
  have etaleLam := etaleLamMvPolynomial _ _ _ _ μ pr _ _ _ _ (lamNeZero_2 W v) _ e0 dt derivationMvPolynomial e i (fun b q => ⟨⟨_, subringMembership_83 A V reg b q.2⟩, by rintro ⟨_, β, rfl⟩; rfl⟩)
    fun q => (starRingEndEqPadicAlgCl e i c q).imp fun _ h => h.1
  have rtImpl : ∀ y (z : subringInProof_60 W v j 𝓗 →+* ℂ), W.Pt y (z.comp μ) → ∃ β, ∀ q, W.subringInProof_10 y (q.1 β) (z q) := fun y z h => by
    obtain ⟨⟨_, β, rfl⟩, k⟩ := pNeNatDegree e i c h.le (fun b q => A.topBound_7 h.zModIff (le_sup_left.trans h.le) (isIntegrallyClosedMvPolynomial b q)) (W.ev y) z (h.toPIdentity (polynomialEqEval h.zModIff _))
    exact ⟨β, fun q => ⟨h.zModIff, _, (k q).symm⟩⟩
  refine ⟨_, μ, fun l => ⟨_, subgroupMemAdd A t l⟩, fun _ _ => rfl, etaleLam, fun _ _ => rfl, by_contra fun n => ?_, fun b _ => subringMembership_83 A V reg b,
    fun j' => ⟨_, subringMembershipMembership A t V hkbImpl matrixEqExp reg commuteIff j'⟩, fun I h => let ⟨⟨_, β, rfl⟩, k⟩ := monicEqAlgebraMap i I h; ⟨β, k⟩,
    fun y m l => ⟨fun q β => A.topBound_7 m l ((subringIff_29.1 q.2).2 β), fun z h => let ⟨β, k⟩ := rtImpl y z h; ⟨β, fun β' => ⟨fun k' =>
      totalDegreeEqAeval_2 A t V hkbImpl matrixEqExp reg commuteIff m l fun q o w f => (k ⟨q, o⟩).toPIdentity f ▸ k' ⟨q, o⟩, fun ⟨γ, g, f⟩ q => (subringRangeEq A t q.2.1 g f).symm ▸ k q⟩⟩⟩⟩
  have realInProof_67 : ∀ y ∈ D.X, coeffEqSupport W.F (subringInProof_98 v) ≤ W.L y := fun y m => powLeAdd_2 fun c _ => (A.algebraMapMemSubring m c).zModIff
  obtain ⟨x, m, -⟩ := A.den ∅
  obtain ⟨z, a, b⟩ := null (k := lamNeZero_2 W v) (f := μ.comp (inclusion le_sup_right)) (etaleLam.2.finiteType.comp (by
    have := (finiteTypeInProof_4 e0).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType (lamNeZero_2 W v).toSubring _))
    rwa [algebraMap_eq, eval₂Hom_comp_C] at this)) ((W.ev x).comp (inclusion (realInProof_67 x m))) n
  have a' : ∀ y ∈ D.X, W.Pt y ((z.comp μ).comp (inclusion le_sup_right)) := by
    rintro y o ⟨_, c, r, rfl⟩
    exact ((A.algebraMapMemSubring m c).2.2.symm.trans (RingHom.congr_fun a ⟨_, c, r, rfl⟩).symm) ▸ A.algebraMapMemSubring o c
  obtain ⟨y, o⟩ := ((pt _ _ _ _ W _ H N A j).2.1 ((z.comp μ).comp (inclusion le_sup_left))).1.2 fun ⟨_, _⟩ r f => by
    obtain ⟨c, g, -, g'⟩ := A.zilberPinkHeightsIdentity r
    subst f
    exact (a' x m ⟨_, c, zIdentity_101.2 fun σ h => submoduleMatrix_188 A V h c.1 (g ▸ (r : K).2), g'.symm⟩).toPIdentity (A.lamBound_11 m r)
  obtain ⟨β, k⟩ := rtImpl y z (o.submoduleEqTop (a' y o.zModIff))
  refine (C.base 3 three_pos dvd_rfl).1.model.ne _ (memPtsSubMembershipMem (t _ β.2).1 o.zModIff) (_root_.funext fun l => ?_)
  obtain ⟨f, g⟩ := (A.val _ _ (t _ β.2).1 (W.i j) l).2 y o.zModIff
  have n := A.intermediateFieldNeZero_5 o.zModIff o.le
  exact (div_eq_zero_iff.1 (((g n).1.toPIdentity (k ⟨_, subgroupMemAdd A t l⟩)).trans (b _ (Ideal.subset_span ⟨l, rfl⟩)))).resolve_right
    (mul_ne_zero (pow_ne_zero _ f) n)
omit A t V
theorem tendstoGtAtTop_2 (algebraizeAlgebraMap : RangeEtaleCondition) (etaleLamMvPolynomial : CharZeroSubringCondition) (pt : SubmoduleCondition_6) : EvalMeasurableSetCondition := fun _ _ _ _ W _ _ _ A _ _ _ V j _ 𝓗 t => by
  obtain ⟨Q, μ, G, h⟩ := logBound_4 (j := j) A t V hkbImpl matrixEqExp reg commuteIff algebraizeAlgebraMap etaleLamMvPolynomial pt
  refine ⟨Q, μ, G, h.mu, h.etaleLam.1, h.etaleLam.2, h.g, h.sp, fun j' => ?_, h.pr, h.pt⟩
  obtain ⟨m, k, -⟩ := h.h j'
  obtain ⟨n, o⟩ := powMemL (a := fun x : Bool × _ × _ => fun β : 𝓗 => (bif x.1 then W.c j j' β else (W.c j j' β)⁻¹) x.2.1 x.2.2) (fun _ => m)
    fun | (true, a, b) => (k a b).1 | (false, a, b) => (k a b).2
  exact ⟨n, of fun a b => ⟨_, o (true, a, b)⟩, of fun a b => ⟨_, o (false, a, b)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

end PureShimura.IntegralAffineCharts.hMap_20

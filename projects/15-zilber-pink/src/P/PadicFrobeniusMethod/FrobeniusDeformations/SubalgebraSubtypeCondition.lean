import P.PadicFrobeniusMethod.FrobeniusDeformations.ToLocIsPrincipalOfFG

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.X
open Matrix Dt K FrobeniusMatrices IsLocalRing
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank EtaleCoordinates Over)
open ChevalleyGroups.TwoValMulTheory (supLeMaxBoundMem)
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L L' M d : ℕ} {a : EtaleCoordinates e.w 𝒞 e.s L}
  {a' : EtaleCoordinates e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : FlipCondition D.n ℚ} {P P' Q : Pt e} {b h h' : FlipCondition e.s.N e.K}
  {G G₀ k : FlipCondition e.s.N e.W} {x : a.R →+* e.W}
theorem eIdentityMatrix (h3 : 3 < p) (l : 3 ∣ L) (u : DenEqvCondition D D d α) (o : Over a a' η g α) (w : SubringSubmoduleCondition_2 a P x h k) (y : P'.y = algebraicIndependentEqZero α P.y)
    (z : P'.E * idealEqFinrank α = P.E) : SubringSubmoduleCondition_2 a' P' (x.comp η) h (k * g⁻¹.1.map x) := by
  obtain ⟨E, w, t⟩ := w
  obtain ⟨E', w', s⟩ := subringEqSubtype h3 l o w
  refine ⟨E', y ▸ w', eIdentity_10 u ?_⟩
  rw [z, t, Matrix.mul_assoc _ E', s, ← Matrix.mul_assoc]
  exact congrArg (· * E) ((congrArg e.C (by rw [mul_assoc, ← Matrix.map_mul, mul_assoc, mulEqOne_18, mul_one])).trans
    (polynomialNatAbs e.toLoc _ ((g.1.map x).map e.W.subtype)))
theorem eIdentitySubringSubtype (h3 : 3 < p) (l : 3 ∣ L) (l' : 3 ∣ L') (o : Over a a' η g 1) {E} (v : a.subringInProof_3 (e.ι.comp x) P.y E)
    (w : SubringSubmoduleCondition_2 a' P (x.comp η) h k) : SubringSubmoduleCondition_2 a P x h (k * g.1.map x) := by
  obtain ⟨E', w, t⟩ := w
  exact ⟨E, v, by rw [t, eIdentity_6 h3 l' (subringSubtype_2 h3 l o v) w, Matrix.map_mul, ← mul_assoc, polynomialNatAbs _ (_ * _), Matrix.mul_assoc]; rfl⟩
theorem subtypeIdentity_4 (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h) (c : CommuteIsHomogeneousCondition e.toRingHomSubtype G G₀ k) :
    b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype) := by
  rw [← smul_mul_assoc, ← z, mul_assoc _ _ (k.map _), ← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul, subtypeIdentity_5]
  simp only [mul_assoc]
theorem starIdentity {F : Type} [Field F] [CharZero F] : IsUnit (2 : F) := two_ne_zero.isUnit
theorem subalgebraMembership_2 (u : h ∈ ChevalleyGroups.G e.H ⊤ ⊤) : h.map e.σ ∈ ChevalleyGroups.G e.H ⊤ ⊤ := supLeMaxBoundMem e.σ.toRingHom starIdentity (fun _ _ => trivial) u
theorem dualNumberModel (u : h ∈ ChevalleyGroups.G e.H ⊤ e.W.toSubring) : h ∈ ChevalleyGroups.G e.H ⊤ ⊤ := supLeMaxBoundMem (.id _) starIdentity (fun _ _ => trivial) u
theorem succMulMemMap (u : b ∈ ChevalleyGroups.G e.H ⊤ ⊤) (w : e.Wf ⊤ b h G) (N : ℕ) : e.Wf ⊤ b (e.matrixMvPolynomial_3 b N h) (G.map (e.toRingHomSubtype ^ N : _ →+* _)) := by
  induction N with
  | zero => exact w
  | succ N i =>
    refine ⟨mul_mem u (subalgebraMembership_2 i.1), comapIdentity_4 w.2.1 _, ?_⟩
    rw [← unfoldSystemEq, subtypeIdentity_5, mul_assoc, ← Matrix.map_mul, Loc.matrixMvPolynomial_3, i.2.2, ← mul_smul_comm]
    congr 1; ext; simp
theorem depIdentity_6 (t : Eq P Q) (f : frameInProof P h b) : frameInProof Q h b := let ⟨k, u, v, w⟩ := f; ⟨k, u, v, finsuppEqS t w⟩
theorem existsSingleMembership_3 (f : frameInProof P h b) : ∃ Q, Eq P Q ∧ Q.a ∈ existsSingle D p 3 := let ⟨_, _, _, _, _, _, ⟨_, _, Q, u, v, _⟩, _⟩ := f; ⟨Q, u, v⟩
theorem isLocalRingSubalgebra (f : frameInProof P h b) : P.SubringLamCondition := let ⟨_, _, _, _, _, _, t, _⟩ := f; t.2.1
def IsLocalRingSubalgebraCondition (e : padicAlgCl D 𝒞 p) : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] (_ : e.W →+* A) (g : FlipCondition e.s.N A),
  DerivationSubmoduleDiagonalCondition e.H ⊤ g → ChevalleyGroups.ForAllDataStdCondition (maximalIdeal A) g 1 → g ∈ ChevalleyGroups.G e.H ⊤ ⊤
theorem subringInProof_181 (w : SubringCountableCondition) (n : SubalgebraForAllDataCondition_3) : subringInProof_10 IsLocalRingSubalgebraCondition := (subringGtTop n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (subringInProof_56 w l j fun _ => trivial)
def SubalgebraSubtypeCondition {X : Prop} {S : MulIdentityMvPolynomialCondition} (_ : X = subringInProof_10 S) (e : padicAlgCl D 𝒞 p) : Prop := S e
namespace submoduleSubmonoidEnd
variable (κ : submoduleSubmonoidEnd e)
include κ
theorem isUnitOfMulEqOne (u : h ∈ ChevalleyGroups.G e.H ⊤ ⊤) (z : b * h.map e.σ * G₀.map e.W.subtype = (p : e.K) • h)
    (z' : b * (h * k.map e.W.subtype).map e.σ * G.map e.W.subtype = (p : e.K) • (h * k.map e.W.subtype)) : CommuteIsHomogeneousCondition e.toRingHomSubtype G G₀ k := by
  have i : IsUnit (b * h.map e.σ) := .of_mul_eq_one (G₀.map e.W.subtype * ((p : e.K)⁻¹ • h⁻¹)) (by
    rw [← mul_assoc, z, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero), (κ.dotProductInProof u).1, one_smul])
  refine Matrix.map_injective (f := e.W.subtype) Subtype.val_injective (i.mul_left_cancel ?_)
  simp only [Matrix.map_mul, ← mul_assoc, subtypeIdentity_5] at z' ⊢
  rw [z, z', smul_mul_assoc]
theorem xIdentity_25 (f : frameInProof P h b) (w : e.Wf ⊤ b h G₀) (u : P.a ∈ existsSingle D p 3) (c : M.Coprime p) {a : EtaleCoordinates e.w 𝒞 e.s (3 * M ^ 2)}
    (ha : a ∈ e.𝒜 _) {x E} (o : a.subringInProof_3 x P.y E) : ∃ x₀ k, x = e.ι.comp x₀ ∧ SubringSubmoduleCondition_2 a P x₀ h k ∧ MatrixLiftCondition_3 a e.toRingHomSubtype G₀ x₀ k := by
  obtain ⟨k, mk, fkImpl, -, c₃, x₃, t, φ, G, l, fb, z⟩ := f
  obtain ⟨-, k, rfl, ackBound_6⟩ := κ.subalgebraEqTop mk
  have W₀ : SubringSubmoduleCondition_2 c₃ P x₃ h k := subringEqMul κ.submoduleSubgroup t u
  have F₀ : MatrixLiftCondition_3 c₃ e.toRingHomSubtype G₀ x₃ k := ⟨φ, l, ackBound_6, fun i j s => Subtype.ext (fkImpl i j s), G, fb, κ.isUnitOfMulEqOne w.1 w.2.2 z⟩
  have c1 := Nat.coprime_one_left p
  have expLeNorm := dvd_mul_right 3 (M ^ 2)
  obtain ⟨E₀, finiteIndexInProof_14, -⟩ := id W₀
  obtain ⟨a₁, h₁, x₁, η₁, g₁, E₁, o₁, s₁, v₁⟩ := subringEqOver (M := 1) (L := 3 * M ^ 2) (b := c₃) t.1 rfl c1 c (mulOneMatrix (powIdentity_29 c)) (yMembership o)
    ((adjoinIff P.y).symm ▸ finiteIndexInProof_14)
  obtain ⟨a₂, h₂, η, η₂, g, g₂, x₂, v, v₂, rfl, rfl, E₂, o₂⟩ := e.matrixInProof_50.meet _ a ha a₁ h₁ _ _ _ _ _ o o₁
  obtain ⟨x₁, s⟩ := κ.existsBasis h₁ t.1 v₁ s₁
  obtain ⟨x₂, rfl⟩ := κ.existsBasis h₂ h₁ v₂ s
  obtain rfl : (x₂.comp η₂).comp η₁ = x₃ := RingHom.ext fun r => injectiveInProof_4 _ (DFunLike.congr_fun s₁ r)
  exact ⟨x₂.comp η, _, rfl, eIdentityMatrix κ.submoduleSubgroup expLeNorm botLtIdentity v (eIdentitySubringSubtype κ.submoduleSubgroup expLeNorm expLeNorm v₂ o₂ (eIdentitySubringSubtype κ.submoduleSubgroup expLeNorm dvd_rfl v₁ o₁ W₀)) (adjoinIff _).symm
    (by rw [singleIdentity_4, Matrix.mul_one]), κ.mulIffMulAssoc h₂ κ.pW κ.liftInProof ha c1 botLtIdentity v ((κ.mulIff_13 h₂ κ.pW κ.liftInProof h₁ c1 botLtIdentity v₂).2
      ((κ.mulIff_13 h₁ κ.pW κ.liftInProof t.1 c1 botLtIdentity v₁).2 F₀))⟩
theorem existsMkAckBound (f : frameInProof P h b) : ∃ G, e.Wf ⊤ b h G := by
  obtain ⟨k, mk, fkImpl, heightLeExp, c, x, t, φ, G, l, fb, z⟩ := f
  obtain ⟨mk', k, rfl, ackBound_6⟩ := κ.subalgebraEqTop mk
  obtain ⟨g, elimMono, s⟩ := κ.submoduleInProof_116 t.1 κ.pW κ.liftInProof ⟨φ, l, fb⟩
  have i : h * k.map e.W.subtype * k⁻¹.map e.W.subtype = h := by rw [evalIff_3 (analyticAtGtDet ackBound_6), mul_assoc, (κ.dotProductInProof (dualNumberModel mk)).1, mul_one]
  have q := (κ.valuationLtOne κ.pW).mvPolynomialEq (p := p) (kerRange (g := k) (fun i j s => Subtype.ext (fkImpl i j s)) e.toRingHomSubtype)
  refine ⟨k.map e.toRingHomSubtype * G * k⁻¹, i ▸ mul_mem heightLeExp (evalIff_3 (analyticAtGtDet ackBound_6) e.W.subtype ▸ dualNumberModel mk'),
    ⟨_, addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff ((κ.valuationLtOne κ.pW).detDetMul κ.pW.1 (aevalIdentity_7 ackBound_6 _) q) elimMono) (isAlgebraicValuation ackBound_6), by rw [s, ← mul_assoc, q]; simp only [mul_assoc]⟩,
    i ▸ subtypeIdentity_4 z (continuousAtGtOfReal (nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet ackBound_6)) (analyticAtGtDet ackBound_6))⟩
variable (red : SubalgebraSubtypeCondition (rfl : SubmoduleIsHomogeneousCondition = subringInProof_10 _) e) (natIdealIdentity : SubalgebraSubtypeCondition (rfl : SubringFinrankIdentityCondition = subringInProof_10 _) e)
include natIdealIdentity
theorem bMemSubalgebra_2 (f : frameInProof P h b) : b ∈ ChevalleyGroups.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (natIdealIdentity.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (dualNumberModel u) (ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem _ trivial trivial)))) (κ.dotProductInProof (subalgebraMembership_2 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.dotProductInProof (subalgebraMembership_2 m.1)).1, mul_one, ← mul_assoc, (κ.dotProductInProof m.1).1, one_mul] at this
include red
theorem frameInProof_66 (f : frameInProof P h b) {θ} (m : θ ∈ e.subfieldOneMem) : frameInProof (P.existsDetNatAbs θ) h b := by
  obtain ⟨k, mk, fkImpl, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (natIdealIdentity.2 P _ b w).2.2.1 θ m
  obtain ⟨heightLeExp, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.dotProductInProof heightLeExp).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (polynomialNatAbs _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', mulEqSubmodule fkImpl fun i j l => Subtype.ext
    (aIdentityAddMem f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ submoduleInProof_18.oneApplyNeAckMembership) i j l), mul_assoc h k k' ▸ w'⟩
omit natIdealIdentity
theorem existsMatrixFrame (leRflUnit : IsLocalRingSubalgebraCondition e) (m : intermediateFieldMatrix P h b) (s : e.SubalgebraToSubringCondition h h') (w : e.Wf ⊤ b h' G) : ∃ Q, subringInProof_13 P Q ∧ frameInProof Q h' b := by
  obtain ⟨heightLeExp, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, ackBound_6⟩ := κ.subalgebraEqTop mk
  have cm := continuousAtGtOfReal (κ.isUnitOfMulEqOne heightLeExp z w.2.2) (analyticAtGtDet ackBound_6)
  obtain ⟨g, elimMono, rfl⟩ := w.2.1
  obtain ⟨g₁, hSubmoduleLift, s⟩ := κ.submoduleInProof_116 t.1 κ.pW κ.liftInProof ⟨φ, l, fb⟩
  have idealIdentity := κ.k.idealIdentity _ _ _ (submoduleInProof_18.phiReplace e t.1 l) _ _ _ x (κ.pderivEqTotalDegree κ.pW)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := idealIdentity.2 _ (isAlgebraicValuation ackBound_6) fun i j q => FrobeniusMatrices.polynomialIdentity κ.liftInProof (fun a h => Ideal.mem_span_singleton.1
    ((κ.maximalIdealEqIdeal ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.toRingHomSubtype * derivationSubmodule p e.H e.μ e.W = derivationSubmodule p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet hSubmoduleLift)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (finsuppLeN e.tosubmoduleInProof_7 j); omega⟩
      rw [derivationSubmodule, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.pW.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := idealIdentity.1 Z lo
  obtain ⟨rangeInclusionDep, ratFunc_6⟩ := κ.subalgebraIdeal t.1 (κ.pderivEqTotalDegree κ.pW) m (submoduleNilCons ty)
  have ae := (κ.valuationLtOne κ.pW).submoduleIsUnitIffIsUnitDet (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := mulEqSubmodule f (insertDistinct f' (analyticAtGtDet (addMemIsUnitNonsingInvIff rangeInclusionDep ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet ae)] at f
  have divisorsImageInr : Y⁻¹.map e.W.subtype ∈ _ := evalIff_3 (analyticAtGtDet rangeInclusionDep) e.W.subtype ▸ (κ.subalgebraEqTop (supLeMaxBoundMem e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.valuationLtOne κ.pW).powEqDet)) (fun w _ => w.2) (leRflUnit _ (.id _) Y rangeInclusionDep (κ.maximalIdealEqIdeal ▸ ratFunc_6)))).1
  obtain ⟨Q, fractionRingAlgebraMap, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (valuationBound _ _).1 (ringHomMapDetGt m _ κ.aevalIdentity_5.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', modelInProof_50⟩ := κ.existsSubmodulePhiReplace t.1 κ.pW κ.liftInProof x'
  refine ⟨Q, ⟨fractionRingAlgebraMap, c, _, _, _, φ, p, _, ?_, t', ?_, idealSpan_5 ty e.ι (idealBound_15 _)⟩, _, mul_mem mk' divisorsImageInr, ?_, ?_⟩
  · rwa [← mvPolynomialBound, ← polynomialNatAbs, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (analyticAtGtDet rangeInclusionDep), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.submoduleSubgroup
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast mvPolynomialIsHomogeneous.one_lt)) (by omega)
  · rw [← evalIff_3 (analyticAtGtDet ackBound_6), ← Matrix.map_mul]; exact kerRange f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.dotProductInProof (dualNumberModel mk)).1, one_mul]
    exact ⟨mul_mem heightLeExp (dualNumberModel divisorsImageInr), c, x', t', φ', G', l', modelInProof_50, subtypeIdentity_4 z
      (continuousAtGtOfReal (κ.submodulePhiReplace_2 t.1 κ.pW κ.liftInProof ⟨φ, l, fb⟩ ⟨φ', l', modelInProof_50⟩ (submoduleNilCons ty)) (analyticAtGtDet rangeInclusionDep))⟩
end submoduleSubmonoidEnd
theorem linearIndependentMemSubmodule (k : subringInProof_10 submoduleSubmonoidEnd) : NumberFieldMulVecCondition := k.mono fun _ κ => ⟨fun _ _ _ ha _ hb _ _ _ _ _ o => κ.existsBasis ha hb o,
  fun _ _ _ _ f w u _ c _ ha _ _ => κ.xIdentity_25 f w u c ha⟩
theorem finrankBound_12 (k : subringInProof_10 submoduleSubmonoidEnd) (leRflUnit : subringInProof_10 IsLocalRingSubalgebraCondition) (red : SubmoduleIsHomogeneousCondition) (natIdealIdentity : SubringFinrankIdentityCondition) : MatMatrixCondition := (k.depGt (leRflUnit.depGt (subringInProof_10.depGt red natIdealIdentity))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.existsMkAckBound f, fun _ t => depIdentity_6 t f, fun _ => κ.frameInProof_66 r s f,
    fun N _ _ w => succMulMemMap (κ.bMemSubalgebra_2 s f) w N⟩, fun _ _ => κ.existsMatrixFrame r n⟩

end PureShimura.PadicFrobenius.X

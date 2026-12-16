import P.PureShimuraVarieties.HermitianSymmetricDomains.EigenspaceFlat
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul
import P.PureShimuraVarieties.ShimuraDatumOperations.MulLeToMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.StatementEqProofType3

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.E
open Matrix PureShimura.Dt PureShimura.H PureShimura.AdelicGaloisAction PureShimura.Z.subringInProof
open PureShimura.L (idealIdentityIdentity_2 idealIdentityEqOne idealIdentityIdentity)

theorem algebraMapIdentity_4 {M P A : Type} [Monoid M] [Group P] [Finite P] [Monoid A] (π : M →* P) (ρ : M →* A) (k : ∀ u, π u = 1 → ρ u = 1) :
    ∃ (G : Subgroup P) (red : G →* A), (∀ g ∈ G, ∃ u, π u = g) ∧ ∀ u, ∃ g : G, g.1 = π u ∧ red g = ρ u := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := P)).ne'
  have p : ∀ u, π (u ^ e) = (π u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [map_pow, ← pow_succ, ← he, pow_card_eq_one'])
  have w : ∀ u v, π u = π v → ρ u = ρ v := fun u v h => by
    rw [← mul_one (ρ u), ← k (u ^ e * v) (by rw [map_mul, p, h, inv_mul_cancel]), ← map_mul, ← mul_assoc, map_mul,
      k (u * u ^ e) (by rw [map_mul, p, mul_inv_cancel]), one_mul]
  let G : Subgroup P := ⟨MonoidHom.mrange π, fun ⟨u, h⟩ => ⟨u ^ e, h ▸ p u⟩⟩
  choose s hs using fun g : G => show ∃ u, π u = g from g.2
  exact ⟨G, ⟨⟨fun g => ρ (s g), k _ (hs 1)⟩, fun a b => (w _ _ (by rw [map_mul, hs, hs, hs]; rfl)).trans (map_mul ρ _ _)⟩,
    fun _ => id, fun u => ⟨⟨_, u, rfl⟩, rfl, w _ _ (hs _)⟩⟩

variable {D : Dt} {q N : ℕ} {α β α' β' : FlipCondition D.n ℚ} {w w' s s' v A B : FlipCondition D.n ℤ} {δ : memPts D.n}
abbrev zMod_10 (n q : ℕ) : FlipCondition n ℤ →+* FlipCondition n (ZMod q) := (Int.castRingHom (ZMod q)).mapMatrix
variable (q) in
def TwoFamGenSymData (s : FlipCondition D.n ℤ) : Prop := expSym 3 s 1 ∧ IsUnit (zMod_10 _ q s)
variable (q) in
def SubmoduleSpanCondition_3 (w : FlipCondition D.n ℤ) (α β : FlipCondition D.n ℚ) : Prop := ∃ s, TwoFamGenSymData q s ∧ β * idealEqTop _ w = idealEqTop _ s * α
theorem TwoFamGenSymData.mul (h : TwoFamGenSymData q s) (h' : TwoFamGenSymData q s') : TwoFamGenSymData q (s * s') :=
  ⟨by simpa only [mul_one] using expSym_5 h.1 h'.1, map_mul (zMod_10 _ q) s s' ▸ h.2.mul h'.2⟩
theorem isUnitIsUnit (h : δ ∈ D.subMembership 3) : TwoFamGenSymData q δ.1 := ⟨zModEqOne h, δ.isUnit.map _⟩
theorem isRelPrimeBind (h : IsUnit (zMod_10 _ q s)) : IsCoprime s.det q := ((ZMod.coe_int_isUnit_iff_isCoprime _ q).1
  ((Int.castRingHom (ZMod q)).map_det s ▸ (isUnit_iff_isUnit_det _).1 h :)).symm
theorem SubmoduleSpanCondition_3.ackMembership : SubmoduleSpanCondition_3 q 1 α α := ⟨_, isUnitIsUnit (one_mem _), by simp⟩
theorem SubmoduleSpanCondition_3.mul (h : SubmoduleSpanCondition_3 q w' β β') (h' : SubmoduleSpanCondition_3 q w α β) : SubmoduleSpanCondition_3 q (w' * w) α β' :=
  let ⟨_, a, e⟩ := h
  let ⟨_, b, f⟩ := h'
  ⟨_, a.mul b, by rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem SubmoduleSpanCondition_3.left (h : SubmoduleSpanCondition_3 q w α β) (a : δ ∈ D.subMembership 3) : SubmoduleSpanCondition_3 q w α (algebraMapIffMul δ * β) :=
  one_mul w ▸ SubmoduleSpanCondition_3.mul ⟨_, isUnitIsUnit a, by rw [map_one, mul_one]; rfl⟩ h
theorem lieLeNorm (h : Dd D q α) : α⁻¹ * α = 1 := nonsing_inv_mul _ (isUnitDet_4 h.1.1)

theorem statement_eq_proof_type (h : Dd D q α) (h' : Dd D q β) (a : TwoFamGenSymData q s) (b : TwoFamGenSymData q s')
    (e : β * α⁻¹ * idealEqTop _ s = idealEqTop _ s' ∨ idealEqTop _ s * (β * α⁻¹) = idealEqTop _ s') : ∃ δ ∈ D.subMembership 3, β = algebraMapIffMul δ * α := by
  obtain ⟨x, y, k⟩ := (isRelPrimeBind a.2).mul_right (isRelPrimeBind a.2)
  have i := mul_mem (subringMembership_19 h'.1.2) (subringMembership_19 h.2.1.2)
  have j : s.det • (β * α⁻¹) ∈ subringInProof_33 _ := e.elim (fun e => ⟨s' * s.adjugate, by
    rw [map_mul, ← e, mul_assoc _ (idealEqTop _ s), ← map_mul, mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]⟩)
    fun e => ⟨s.adjugate * s', by
      rw [map_mul, ← e, ← mul_assoc, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mul_assoc, one_mul]⟩
  rw [smul_mul_smul_comm, ← natCast_zsmul, Nat.cast_mul] at i
  obtain ⟨d, hd⟩ := add_mem (zsmul_mem j x) (zsmul_mem i y)
  rw [smul_smul, smul_smul, ← add_smul, k, one_smul] at hd
  rw [← hd, ← map_mul, ← map_mul] at e
  obtain ⟨S, c, f⟩ := addIdentity_85 (expSym_2 (A := d) (e.elim (fun e => injectiveMatrix_6 e ▸ by
    simpa only [mul_one] using expSym_5 (expSym_3 (A := d)) (isSymmInProof a.1)) fun e => injectiveMatrix_6 e ▸ by
      simpa only [one_mul] using expSym_5 (isSymmInProof a.1) (expSym_3 (A := d))) b.1)
  obtain ⟨δ, g, e⟩ := ratLog (subsemiringDep_2 h'.1.1 h.2.1.1) c (hd.symm.trans f)
  exact ⟨δ, g, by rw [e, mul_assoc, lieLeNorm h, mul_one]⟩
theorem SubmoduleSpanCondition_3.computableGt (r : SubmoduleSpanCondition_3 q w α β) (r' : SubmoduleSpanCondition_3 q w α' β) (h : Dd D q α) (h' : Dd D q α') : ∃ δ ∈ D.subMembership 3, α' = algebraMapIffMul δ * α :=
  let ⟨_, a, e⟩ := r
  let ⟨_, b, f⟩ := r'
  statement_eq_proof_type h h' b a (.inr (by rw [← mul_assoc, ← f, e, mul_assoc, mul_eq_one_comm.1 (lieLeNorm h), mul_one]))
variable (q0 : 0 < q)
include q0
theorem lift (h : Dd D q α) (a : idealEqTop _ A = q • α) (b : idealEqTop _ B = q • β) (g : TwoFamGenSymData q v) (c : expSym (3 * q ^ 3) (B * w) (v * A)) :
    SubmoduleSpanCondition_3 q w α β := by
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := expSymIffSubring.1 c
  obtain ⟨A', a'⟩ := subringMembership_19 h.2.1.2
  have k : expSym (3 * q) (v + (3 * q) • (t * A')) v := expSymIffSubring.2 ⟨_, ⟨t * A', rfl⟩, by rw [map_add, map_nsmul]⟩
  refine ⟨_, ⟨expSym_2 (expSym_4 (dvd_mul_right 3 q) k) g.1, (congrArg IsUnit (expSymIffCastRingHom.1 (expSym_4 (dvd_mul_left q 3) k))).mpr g.2⟩,
    xEqY_4 q0 ?_⟩
  rw [← smul_mul_assoc, ← b, ← map_mul, e]
  simp only [map_mul, a, map_add, map_nsmul, a', add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc (idealEqTop _ t), lieLeNorm h,
    mul_one, smul_smul]
  congr 2
  ring
theorem snd (r : SubmoduleSpanCondition_3 q w α β) (r' : SubmoduleSpanCondition_3 q w' α β') (c : expSym (3 * q ^ 3) w w') (k : Dd D q α) (h : Dd D q β) (h' : Dd D q β') :
    ∃ δ ∈ D.subMembership 3, β' = algebraMapIffMul δ * β := by
  obtain ⟨A, a⟩ := subringMembership_19 k.1.2
  obtain ⟨B, b⟩ := subringMembership_19 h'.1.2
  obtain ⟨s, g, e⟩ := r'
  have E : idealEqTop _ (B * w') = idealEqTop _ (s * A) := by rw [map_mul, map_mul, a, b, smul_mul_assoc, e, mul_smul_comm]
  obtain ⟨s', g', e'⟩ := lift q0 k a b g (injectiveMatrix_6 E ▸ expSym_5 (expSym_3 (A := B)) c :)
  obtain ⟨s, g, e⟩ := r
  refine statement_eq_proof_type h h' g g' (.inl (((isUnit_iff_isUnit_det α).2 (isUnitDet_4 k.1.1)).mul_right_cancel ?_))
  rw [mul_assoc, ← e, ← e', mul_assoc, ← mul_assoc β⁻¹, lieLeNorm h, one_mul]
theorem finrankLeNcard {ι : Type} (f : ι → FlipCondition D.n ℤ) (h : ∀ a b, expSym (3 * q ^ 3) (f a) (f b) → a = b) :
    Finite ι ∧ Nat.card ι ≤ (3 * q ^ 3) ^ D.n ^ 2 := by
  have : NeZero (3 * q ^ 3) := ⟨by positivity⟩
  have i : Function.Injective fun a => zMod_10 _ (3 * q ^ 3) (f a) := fun a b e => h a b (expSymIffCastRingHom.2 e)
  exact ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans_eq (by
    rw [FlipCondition, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two])⟩
theorem submoduleZModEqAlg {𝒜 : Set (FlipCondition D.n ℚ)} (h : ∀ α ∈ 𝒜, Dd D q α) : ∃ (k : ℕ) (a : Fin k → FlipCondition D.n ℚ), k ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧
    (∀ ω, a ω ∈ 𝒜) ∧ (∀ ω ω', (∃ δ ∈ D.subMembership 3, a ω' = algebraMapIffMul δ * a ω) → ω = ω') ∧ ∀ β ∈ 𝒜, ∃ ω, ∃ δ ∈ D.subMembership 3, a ω = algebraMapIffMul δ * β := by
  let s : Setoid 𝒜 := ⟨fun α β => SubmoduleSpanCondition_3 q 1 α.1 β.1, fun _ => .ackMembership, fun {α β} r =>
    let ⟨_, a, e⟩ := SubmoduleSpanCondition_3.computableGt .ackMembership r (h _ β.2) (h _ α.2); e ▸ SubmoduleSpanCondition_3.ackMembership.left a, fun r r' => one_mul (1 : FlipCondition D.n ℤ) ▸ r'.mul r⟩
  choose A hA using fun α : 𝒜 => subringMembership_19 (h _ α.2).1.2
  obtain ⟨f, l⟩ := finrankLeNcard q0 (fun ω : Quotient s => A ω.out) fun a b c => Quotient.out_equiv_out.1
    (lift q0 (h _ a.out.2) (hA _) (hA _) (isUnitIsUnit (one_mem _)) (by simpa using isSymmInProof c))
  let e := (Finite.equivFin (Quotient s)).symm
  exact ⟨_, fun ω => (e ω).out.1, l, fun ω => (e ω).out.2, fun ω ω' ⟨_, a, k⟩ => e.injective (Quotient.out_equiv_out.1
    ((congrArg (SubmoduleSpanCondition_3 q 1 _) k).mpr (SubmoduleSpanCondition_3.ackMembership.left a))), fun β b => ⟨e.symm ⟦⟨β, b⟩⟧, SubmoduleSpanCondition_3.computableGt .ackMembership (by
      simp only [Equiv.apply_symm_apply]; exact Quotient.mk_out (s := s) ⟨β, b⟩) (h β b) (h _ (e _).out.2)⟩⟩
omit q0

theorem cardBound_12 (oneLtLog : MvPolynomialSubgroupCondition) (c2 : F.C2Impl) : KernelIsMarkovKernelCondition := fun D q q0 => by
  classical
  obtain ⟨k, a, a1, a2, -, a4Impl⟩ := submoduleZModEqAlg q0 (𝒜 := {α | Dd D q α}) fun _ => id
  obtain ⟨⟨U, -, u1, primrecGtUnpair⟩, -⟩ := oneLtLog D
  have m : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.submoduleSubmodule U D.y₀ = D.X := Set.ext fun y => and_iff_left_of_imp fun h => sub_mem (primrecGtUnpair y h).2.1 (primrecGtUnpair _ m).2.1
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans ((Finset.card_fin k).trans_le a1), Finset.forall_mem_image.2
    fun ω _ => a2 ω, fun α h => ⟨?_, fun γ g => ⟨⟨subsemiringDep_2 h.1.1 (subsemiringDep_4 g), denDvdQ_2 q0 ?_⟩, ⟨subsemiringDep_3 (subsemiringDep_2 h.1.1 (subsemiringDep_4 g)),
      denDvdQ_2 q0 ?_⟩, fun z k => ?_⟩⟩⟩
  · obtain ⟨ω, δ, b, e⟩ := a4Impl α h
    exact ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ ω), δ⁻¹, inv_mem b, by
      rw [e, ← mul_assoc, algebraMapIffMul, algebraMapIffMul, (idealIdentityIdentity δ).2, one_mul]⟩
  · exact smul_mul_assoc q α _ ▸ mul_mem (subringMembership_19 h.1.2) ⟨_, rfl⟩
  · rw [Matrix.mul_inv_rev, ← mul_smul_comm, inv_eq_right_inv (A := algebraMapIffMul γ) (idealIdentityIdentity γ).1]
    exact mul_mem ⟨_, rfl⟩ (subringMembership_19 h.2.1.2)
  rw [← mulVec_mulVec, (c2 D U _ γ g (primrecGtUnpair _ m).1 (e.symm ▸ (MvPolynomialBallCondition.subgroupEquiv_2 g).2)).2 z ((u1 z).2 k), h.2.2 z k]

theorem factorialBoundCut : SubsemiringDepSubmoduleCondition := fun D C σ x x' u y y' v α β q m m' l i h => by
  obtain ⟨u', w, -⟩ := (matrixEqZero_4 D (linExpSym C) σ x x' u m).1
  obtain ⟨v', w', -⟩ := (matrixEqZero_4 D (linExpSym C) σ y y' v m').1
  rw [idealSpanIff w.c w'.c] at l
  have z : ∀ {u v' : ℕ → FlipCondition D.n ℤ} {α β}, ExpSymMatrixCondition u → ExpSymMatrixCondition v' → mvPolynomialIsHomogeneous_2 u * idealSpan_2 α * mvPolynomialIsHomogeneous_2 v' = idealSpan_2 β → (∀ i j, (α i j).den ∣ q) →
      ∀ i j, (β i j).den ∣ q := fun {u v' α β} c c' e d => q.eq_zero_or_pos.elim (fun k _ _ => k ▸ dvd_zero _) fun q0 => by
    obtain ⟨A, a⟩ := subringMembership_19 d
    exact denDvdQ_2 q0 ((existsNumMatrix ((c.mul (.const A)).mul c') (by
      rw [mulEqSurjective, mulEqSurjective, ofRealHomInProof, show isAlgebraicIff A = _ from a, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, e])).imp
        fun _ => Eq.symm)
  have f : ∀ {x x' u}, C.SrcTgtCoreConditionToRData σ x x' u → ∀ a, (∀ x ∈ D.X, HdImpl D x a) → mvPolynomialIsHomogeneous_2 u *ᵥ matrixInProof_10 a = matrixInProof_10 a := fun m a k =>
    let ⟨d, A, _, p, e, _⟩ := existsElimInl a a
    (matrixIff_6 (C.wf _ _ _ _ m).2.2.2.1).1 ⟨d, A, A, p, e, e, fun N p => ((C.wf _ _ _ _ m).2.2.2.2 N p A).2 fun x b => by
      rw [e, show isAdicCompleteIdeal ((d : ℚ) • a) = (d : ℝ) • isAdicCompleteIdeal a from funext fun i => by simp [isAdicCompleteIdeal], mulVec_smul, k x b, smul_zero]⟩
  refine ⟨⟨i, z w'.c w.symm.c (by rw [l, mul_assoc, w.i, mul_one]) h.1.2⟩, ⟨subsemiringDep_3 i, z w.c w'.symm.c ?_ h.2.1.2⟩,
    fun a k => matrixIdentity_52 ?_⟩
  · rw [← one_mul (mvPolynomialIsHomogeneous_2 u), ← idealSpanEqOne, ← nonsing_inv_mul _ (isUnitDet_4 i), idealSpanIdentity, mul_assoc (idealSpan_2 β⁻¹), ← l, mul_assoc (idealSpan_2 β⁻¹),
      mul_assoc (mvPolynomialIsHomogeneous_2 v), ← idealSpanIdentity, mul_eq_one_comm.1 (lieLeNorm h), idealSpanEqOne, mul_one, mul_assoc, w'.i, mul_one]
  rw [← idealSpanEqMatrix, ← f m a k, mulVec_mulVec, ← l, ← mulVec_mulVec, idealSpanEqMatrix, h.2.2 a k, f m' a k, f m a k]

theorem lab : SubmoduleCondition_38 := fun D C ζ l q j Y 𝒜 m b h => by
  obtain ⟨q0, lq, hY⟩ := h.natDegreeBound
  obtain ⟨k, a, a1, a2, a3, a4Impl⟩ := submoduleZModEqAlg q0 fun α i => (h.den α i).1
  have d := fun ω => (h.den _ (a2 ω)).1
  have inlInr_2 : 0 < 3 * q ^ 3 := by positivity
  have hPowEqDvdPowSelf_2 : q ∣ 3 * q ^ 3 := (dvd_pow_self q three_ne_zero).mul_left 3
  let M : Submonoid (FlipCondition D.n ℤ × Equiv.Perm (Fin k)) :=
    { carrier := {p | TwoFamGenSymData q p.1 ∧ (∀ z, expSym q (p.1 * ad D.L ℤ z) (ad D.L ℤ (p.1 *ᵥ z) * p.1) ∧
        ((∀ x ∈ D.X, HdImpl D x (zeroLocusGt z)) → ∀ i, (q : ℤ) ∣ (p.1 *ᵥ z - z) i)) ∧ ∀ ω, SubmoduleSpanCondition_3 q p.1 (a ω) (a (p.2 ω))}
      one_mem' := ⟨isUnitIsUnit (one_mem _), fun z => ⟨by simpa using expSym_3, fun _ i => by simp⟩, fun _ => .ackMembership⟩
      mul_mem' := fun {p p'} r r' => ⟨r.1.mul r'.1, fun z => ⟨by
        have := expSym_5 (expSym_3 (A := p.1)) (r'.2.1 z).1
        rw [← mul_assoc, ← mul_assoc] at this
        simpa only [mul_assoc, mulVec_mulVec, Prod.fst_mul] using expSym_2 this (expSym_5 (r.2.1 _).1 expSym_3), fun c i => by
        have := dvd_add (MvPolynomialBallCondition.nDivisibility p.1 ((r'.2.1 z).2 c) i) ((r.2.1 z).2 c i)
        rwa [← Pi.add_apply, mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] at this⟩, fun ω => (r.2.2 _).mul (r'.2.2 ω)⟩ }
  have valuationLtOne : ∀ {σ x x' u}, C.SrcTgtCoreConditionToRData σ x x' u → TwoFamGenSymData q (u (3 * q ^ 3)) := fun m =>
    let ⟨_, _, c⟩ := C.inv _ _ _ _ m
    ⟨expSym_2 (isSymmInProof ((C.wf _ _ _ _ m).2.2.2.1 3 _ inlInr_2 (dvd_mul_right _ _))) (C.wf _ _ _ _ m).2.2.1, .of_mul_eq_one _
      ((map_mul (zMod_10 _ q) _ _).symm.trans ((expSymIffCastRingHom.1 (expSym_4 hPowEqDvdPowSelf_2 (expSym_9 (c _ inlInr_2)))).trans (map_one (zMod_10 _ q))))⟩
  obtain ⟨G, red, g1, g2⟩ := algebraMapIdentity_4 ((MonoidHom.snd _ _).comp M.subtype) (((zMod_10 D.n l).toMonoidHom.comp (.fst _ _)).comp M.subtype)
    fun p e => (expSymIffCastRingHom.1 (h.core p.1.1 (isRelPrimeBind p.2.1.2) (fun z => (p.2.2.1 z).1) (fun z => (p.2.2.1 z).2) fun α i => by
      obtain ⟨ω, δ, c, f⟩ := a4Impl α i
      obtain ⟨s, -, r⟩ := p.2.2.2 ω
      rw [show p.1.2 = 1 from e, Equiv.Perm.one_apply, f] at r
      refine ⟨δ⁻¹.1 * s * δ.1, show α * idealEqTop _ _ = idealEqTop _ _ * α from ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← show _ = idealEqTop _ s * (idealEqTop _ δ.1 * α) from r, ← mul_assoc, ← mul_assoc,
        show idealEqTop _ δ⁻¹.1 * algebraMapIffMul δ = 1 from (idealIdentityIdentity δ).2, one_mul])).trans (map_one (zMod_10 _ l))
  have submoduleEqM : ∀ {w w'} {π π' : Equiv.Perm (Fin k)}, (w, π) ∈ M → (w', π') ∈ M → expSym (3 * q ^ 3) w w' → π = π' := fun r r' c =>
    Equiv.ext fun ω => a3 _ _ (snd q0 (r.2.2 ω) (r'.2.2 ω) c (d _) (d _) (d _))
  have mk : ∀ {σ x x' u} (P : Fin k → Fin k → Prop), C.SrcTgtCoreConditionToRData σ x x' u → (∀ ω, ∃ ω', SubmoduleSpanCondition_3 q (u (3 * q ^ 3)) (a ω) (a ω') ∧ P ω ω') →
      ∃ g : G, (u (3 * q ^ 3), g.1) ∈ M ∧ red g = fractionRingAlgebraMap l (u l) ∧ ∀ ω, P ω (g.1 ω) := fun {_ _ _ u} P m e => by
    choose f f1 f2 using e
    have r : (u (3 * q ^ 3), Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun ω ω' e =>
        a3 _ _ ((f1 ω).computableGt (e ▸ f1 ω') (d _) (d _)))) ∈ M := ⟨valuationLtOne m, fun z => ((C.wf _ _ _ _ m).2.2.2.2 _ inlInr_2 z).imp (expSym_4 hPowEqDvdPowSelf_2)
      fun c k i => (Int.natCast_dvd_natCast.2 hPowEqDvdPowSelf_2).trans (c k i), f1⟩
    obtain ⟨g, e, e'⟩ := g2 ⟨_, r⟩
    exact ⟨g, e ▸ r, e'.trans (expSymIffCastRingHom.1 ((C.wf _ _ _ _ m).2.2.2.1 l _ inlInr_2 (lq.trans hPowEqDvdPowSelf_2))).symm, e ▸ f2⟩
  choose ι i1Impl i2Impl i3Impl using fun γ : D.subMembership 3 => mk (fun ω ω' => ∃ δ ∈ D.subMembership 3, a ω' * algebraMapIffMul γ.1 = algebraMapIffMul δ * a ω)
    ((linExpSym C).one' (mem_connectedComponentIn D.mem) γ.2) fun ω => by
      obtain ⟨ω', δ, c, e⟩ := a4Impl _ (h.matrixEqExp _ (a2 ω) _ (inv_mem γ.2)).1
      replace e : a ω' * algebraMapIffMul γ.1 = algebraMapIffMul δ * a ω := by
        rw [e, mul_assoc, mul_assoc, show algebraMapIffMul γ.1⁻¹ * algebraMapIffMul γ.1 = 1 from (idealIdentityIdentity γ.1).2, mul_one]
      exact ⟨ω', ⟨_, isUnitIsUnit c, e⟩, δ, c, e⟩
  choose t ht using fun g : G => g1 g g.2
  obtain ⟨p, p1, p2⟩ := h.small
  refine ⟨⟨k, j, G, red, .mk' ι fun γ δ => Subtype.ext (submoduleEqM (i1Impl _) (M.mul_mem (i1Impl γ) (i1Impl δ)) expSym_3), fun x p => b (a p.2) p.1 x,
    ⟨a1.trans hY, (finrankLeNcard q0 (fun g => (t g).1.1) fun g g' c => Subtype.ext ((ht g).symm.trans ((submoduleEqM (t g).2 (t g').2 c).trans
      (ht g')))).2.trans hY⟩, fun p => (h.den _ (a2 _)).2 _, i2Impl, fun γ x c z ω i => ?_, fun σ x x' u c m => ?_,
    fun i => ⟨p, p1, fun x c z s => p2 _ (a2 _) i x c z _⟩, fun x c ω ω' e => a3 _ _ (h.sep _ (a2 _) _ (a2 _) x c e)⟩⟩
  · obtain ⟨δ, f, e⟩ := i3Impl γ ω
    have := ((h.matrixEqExp _ (a2 ((ι γ).1 ω)) _ γ.2).2 z x c).2 i
    rwa [e, ((h.matrixEqExp _ (a2 ω) δ f).2 z x c).1] at this
  refine (mk (fun ω ω' => ∀ i z, σ (b (a ω) z x / C.θ 3 x i ^ j) = b (a ω') z x' / C.θ 3 x' i ^ j) m fun ω => ?_).imp
    fun g r => ⟨r.2.1, fun i z ω => r.2.2 ω i z⟩
  obtain ⟨β, f, ⟨y, y', v, m', e⟩, r⟩ := h.overSpec σ x x' u c m _ (a2 ω)
  obtain ⟨ω', δ, f', e'⟩ := a4Impl β f
  obtain ⟨A, hA⟩ := subringMembership_19 (d ω).1.2
  obtain ⟨B, hB⟩ := subringMembership_19 (h.den β f).1.1.2
  have c1 := (C.wf _ _ _ _ m).2.2.2.1
  have c2 := (C.wf _ _ _ _ m').2.2.2.1
  refine ⟨ω', e' ▸ (lift q0 (d ω) hA hB (valuationLtOne m') (isSymmInProof ((expSymIffIdealSpan c1 c2).2 ?_ _ inlInr_2))).left f', fun i z => ?_⟩
  · rw [show isAlgebraicIff A = _ from hA, show isAlgebraicIff B = _ from hB, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, (idealSpanIff c1 c2).1 e]
  rw [r, e', ((h.matrixEqExp β f δ f').2 z x' (C.wf _ _ _ _ m).2.1).1]

end PureShimura.HeckeWronskians.E

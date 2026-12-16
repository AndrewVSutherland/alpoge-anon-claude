import P.PureShimuraBounds.AlgebraicPointConditions.AlgebraicNumbersIsAlgebraicCondition
import P.PureShimuraVarieties.GeneralPosition.UnivPiFinset
import P.PureShimuraVarieties.HermitianSymmetricDomains.OneSymmTransSelf

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.NcardLeNcardElimNoneTheory
open PureShimura PureShimura.L PureShimura.Dt Matrix Module IntermediateField
open SiegelModularVarieties (IdealIndRenameBindData)
open AdelicGaloisAction.CountGeneralPositionCondition (mulDivMulLeftMulNeZeroIffLeftEq)

theorem polynomialIdentityEqRes {D : Dt} {P s : memPts D.n} {c : ℝ} {y} (a : ArithmeticActionCondition_2 D.L D.y₀ s) (h : D.KillingFormToSubmoduleCondition P c y) : D.KillingFormToSubmoduleCondition (s * P) c (arithmeticAction s y) := by
  have e : (idealIdentity ℝ s)ᵀ * D.summableGtExp (arithmeticAction s y) * idealIdentity ℝ s = D.summableGtExp y := by
    have : ad D.L ℝ (arithmeticAction s y) * idealIdentity ℝ s = idealIdentity ℝ s * ad D.L ℝ y := (idealIdentityIdentity_3 a y).symm
    rw [summableGtExp, summableGtExp, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (idealIdentity ℝ s), add_mul, smul_mul_assoc, sq, mul_assoc (ad _ _ _), this,
      ← mul_assoc (ad _ _ _), this, mul_assoc (idealIdentity ℝ s), ← mul_smul_comm, one_mul, ← mul_one_add, ← mul_assoc, idealIdentityIdentity_4 a, sq]
  refine ⟨a.2.le ⟨y, h.1, rfl⟩, h.2.imp fun χ k => ?_⟩
  rw [← e] at k
  change SiegelModularVarieties.submoduleInProof_3 c ((idealIdentity ℝ (s * P))ᵀ * _ * idealIdentity ℝ (s * P)) χ
  rw [idealIdentityIdentity_2, transpose_mul]
  simpa only [mul_assoc] using k
open Classical in
theorem imageInProof_12 (lv : PureShimura.F.CanonicalHeightsImpl) {D : Dt} {M M' : ℕ} {PP T : Finset (memPts D.n)} {c : ℝ} (h : SubMembershipArithmeticAction_5 D M' PP c)
    (t : ∀ γ ∈ D.subMembership M', ∃ s ∈ T, s * γ ∈ D.subMembership M) : SubMembershipArithmeticAction_5 D M (Finset.image₂ (· * ·) T PP) c := fun y m => by
  obtain ⟨γ, a, P, b, r⟩ := h y m
  obtain ⟨s, u, v⟩ := t γ a
  have := mul_mem (AdelicGaloisAction.subMembershipLePow (one_dvd _) v) (inv_mem (AdelicGaloisAction.subMembershipLePow (one_dvd _) a))
  rw [mul_inv_cancel_right] at this
  exact ⟨_, v, _, Finset.mem_image₂_of_mem u b, TorCondition.arithmeticActionIdentity s γ y ▸ polynomialIdentityEqRes (((lv D 1).1 s).1 this).1 r⟩
theorem redIdx (lv : PureShimura.F.CanonicalHeightsImpl) (red : SubmoduleIsHomogeneousCondition) (idx : mvPolynomialInProof_2.OneCardCondition) : IntermediateFieldAdjoinCondition_11 := fun D M M0 => by
  classical
  obtain ⟨c, PP, c0, h⟩ := red D
  have := ((idx D).1 M M0).2
  have := Fintype.ofFinite (D.subMembership 1 ⧸ (D.subMembership M).subgroupOf (D.subMembership 1))
  exact ⟨c, _, c0, imageInProof_12 lv (T := Finset.univ.image fun q : D.subMembership 1 ⧸ (D.subMembership M).subgroupOf (D.subMembership 1) => q.out⁻¹.1) h fun γ a =>
    let δ : D.subMembership 1 := ⟨γ, AdelicGaloisAction.subMembershipLePow (one_dvd _) a⟩
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk δ)),
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (D.subMembership M).subgroupOf (D.subMembership 1)) δ))) :)⟩⟩

theorem botIffIntermediateField {κ : Type} {d : ℕ} {x : κ → ℂ} : SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ d x ↔
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ d ∧ ∀ i j, x i / x j ∈ k := by
  have e : ∀ (F : Subfield ℂ) a b, finrank ℚ (F.toIntermediateField (K := ℚ) a) =
      finrank (⊥ : Subfield ℂ) (F.toIntermediateField (K := (⊥ : Subfield ℂ)) b) := fun F a b => Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨L, f, l, h⟩
    have : _ = finrank (⊥ : Subfield ℂ) L := e L.toSubfield (fun q => SubfieldClass.ratCast_mem _ q) L.algebraMap_mem
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.trans_le l, fun i j => h j i⟩
  · rintro ⟨k, f, l, h⟩
    have : finrank ℚ k = _ := e k.toSubfield k.algebraMap_mem fun x => (bot_le (a := k.toSubfield)) x.2
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.symm.trans_le l, fun i j => h j i⟩

theorem finrankInProof_16 (f1 : ThetaFunctions.hcoordEach) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {M d : ℕ} (M0 : 0 < M) (M3Impl : 3 ∣ M) {p} (m : p ∈ D.X) (h : SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ d (C.θ M p)) :
    SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ (finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ * d) (C.θ 3 p) := by
  obtain ⟨k, f, l, h⟩ := botIffIntermediateField.1 h
  obtain ⟨B, z⟩ := C.base M M0 M3Impl
  obtain ⟨B', z'⟩ := C.base 3 three_pos dvd_rfl
  have := adjoin.finiteDimensional z.isIntegral
  have := adjoin.finiteDimensional z'.isIntegral
  obtain ⟨k', f', -, l', h'⟩ := f1 (ℚ⟮C.ζ M⟯ ⊔ ℚ⟮C.ζ 3⟯ ⊔ k) _ (fun i : _ × _ => C.θ 3 p i.1 / C.θ 3 p i.2) {_} fun σ s => by
    obtain ⟨e1, e2⟩ := C.ex M σ M0 M3Impl (s _ (SetLike.le_def.1 (le_sup_of_le_left le_sup_left) (mem_adjoin_simple_self _ _)))
    obtain ⟨y, u, a, b⟩ := e1 p m
    obtain ⟨-, m', t, t0, e⟩ := e2 p y u a b
    obtain ⟨j, j0Impl⟩ := Function.ne_iff.1 (B.model.ne p m)
    replace j0Impl : C.θ M p j ≠ 0 := j0Impl
    obtain ⟨γ, g, e'⟩ := (B.sep p m y m').1 ⟨t * (σ (C.θ M p j) / C.θ M p j), mul_ne_zero t0 (div_ne_zero (σ.map_ne_zero_iff.2 j0Impl) j0Impl),
      e.trans (funext fun i => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_comm, ← s _ (le_sup_right (b := k) (h i j)),
          ← map_mul, div_mul_cancel₀ _ j0Impl])⟩
    exact Finset.mem_singleton.2 (funext fun i => (map_div₀ σ _ _).trans ((mulDivMulLeftMulNeZeroIffLeftEq ((C.ex 3 σ three_pos dvd_rfl (s _ (SetLike.le_def.1
      (le_sup_of_le_left le_sup_right) (mem_adjoin_simple_self _ _)))).2 p y u a (C.wf _ _ _ _ a).2.2.1).2.2 i.1 i.2).symm.trans
        (mulDivMulLeftMulNeZeroIffLeftEq ((B'.sep p m y m').2 ⟨γ, AdelicGaloisAction.subMembershipLePow M3Impl g, e'⟩) i.1 i.2)))
  exact botIffIntermediateField.2 ⟨k', f', (l'.trans_eq (mul_one _)).trans ((finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_sup_le _ _) l)),
    fun i j => h' (i, j)⟩

theorem finrankBase (f1 : ThetaFunctions.hcoordEach) (t0 : SubMembershipIsLeastCondition) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {M c k e b : ℕ} (M0 : 0 < M) (M3Impl : 3 ∣ M)
    (h : ∀ d, ∀ p ∈ D.X, SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ d (C.θ 3 p) → ∃ N ≤ c * d ^ k, D.LieMvPolynomialCondition (D.lieMvPolynomial p) N)
    (he : finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ ≤ e) (hb : c * e ^ k + k ≤ b) : SubMembershipUnivCondition D M (C.θ M) b := fun d p m a => by
  obtain ⟨N, l, x⟩ := h _ p m (finrankInProof_16 f1 C M0 M3Impl m a)
  obtain ⟨L, f, d0, -⟩ := a
  refine ⟨N, l.trans ?_, (((t0 D M _ _ _ M0 M3Impl (C.base M M0 M3Impl).1).2 p m).2.2 N).2
    ((((t0 D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1).2 p m).2.2 N).1 x)⟩
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he k)).trans (le_of_add_le_left hb))
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le d0) (le_of_add_le_right hb))
theorem finrankBaseLeRfl (f1 : ThetaFunctions.hcoordEach) (t0 : SubMembershipIsLeastCondition) : SubMembershipCondition_2 := fun S ofRealIdentity D _ M0 M3Impl =>
  let ⟨_, _, h⟩ := ofRealIdentity D
  ⟨_, fun _ => finrankBase f1 t0 (S.C D) M0 M3Impl h le_rfl⟩

end PureShimuraBounds.F.NcardLeNcardElimNoneTheory

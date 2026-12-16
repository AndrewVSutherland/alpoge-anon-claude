import P.PureShimuraVarieties.GeneralPosition.SubringGtElimBound
import P.PureShimuraVarieties.GeneralPosition.YU

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open Matrix PureShimura.L
variable {n n' m : ℕ} {R : Type} [CommRing R] {e : Fin n ⊕ Fin n' ≃ Fin m}

variable (e R) in
def bkImpl : (FlipCondition n R × FlipCondition n' R) →ₐ[R] FlipCondition m R := (reindexAlgEquiv R R e).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
variable (e) in
def elimBound_2 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin m → α := Sum.elim x x' ∘ e.symm
theorem reindexIdentity (p : FlipCondition n R × FlipCondition n' R) : bkImpl R e p = reindex e e (fromBlocks p.1 0 0 p.2) := rfl
theorem fromBlocksIdentity_9 (p : FlipCondition n R × FlipCondition n' R) (a b) : bkImpl R e p (e a) (e b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [reindexIdentity, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem elimBoundEqElim (a) : elimBound_2 e x x' (e a) = Sum.elim x x' a := by simp only [elimBound_2, Function.comp_apply, Equiv.symm_apply_apply]
variable (e) in
theorem uEqV_4 {u v : Fin m → α} (h : ∀ a, u (e (.inl a)) = v (e (.inl a)))
    (h' : ∀ a, u (e (.inr a)) = v (e (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i
  exacts [h a, h' a]
theorem elimBoundEqX : (fun i => elimBound_2 e x x' (e (.inl i))) = x := funext fun _ => elimBoundEqElim _ _ _
theorem elimBoundIdentity : (fun i => elimBound_2 e x x' (e (.inr i))) = x' := funext fun _ => elimBoundEqElim _ _ _
variable (e) in
theorem uEqElimBound (u : Fin m → α) : ∃ x x', u = elimBound_2 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), uEqV_4 e (fun _ => by rw [elimBoundEqElim]; rfl) fun _ => by rw [elimBoundEqElim]; rfl⟩
theorem elimBoundIff_2 : elimBound_2 e x x' = elimBound_2 e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨by rw [← elimBoundEqX (e := e) x x', h, elimBoundEqX], by rw [← elimBoundIdentity (e := e) x x', h, elimBoundIdentity]⟩, fun h => by rw [h.1, h.2]⟩
theorem elimBoundIdentity_5 (f : α → β) : (fun i => f (elimBound_2 e x x' i)) = elimBound_2 e (fun i => f (x i)) fun i => f (x' i) :=
  uEqV_4 e (fun _ => by simp only [elimBoundEqElim, Sum.elim_inl]) fun _ => by simp only [elimBoundEqElim, Sum.elim_inr]
end
variable (e R) in
def toFunElimBound : (MatrixMvPolynomialCondition n R × MatrixMvPolynomialCondition n' R) →ₗ[R] MatrixMvPolynomialCondition m R where
  toFun p := elimBound_2 e p.1 p.2
  map_add' _ _ := uEqV_4 e (fun _ => by simp only [Pi.add_apply, elimBoundEqElim]; rfl) fun _ => by simp only [Pi.add_apply, elimBoundEqElim]; rfl
  map_smul' c p := (elimBoundIdentity_5 p.1 p.2 (c • ·)).symm
section
variable (x y : MatrixMvPolynomialCondition n R) (x' y' : MatrixMvPolynomialCondition n' R) (p : FlipCondition n R × FlipCondition n' R)
theorem elimBoundEqZero : elimBound_2 e (0 : MatrixMvPolynomialCondition n R) (0 : MatrixMvPolynomialCondition n' R) = 0 := (toFunElimBound R e).map_zero
theorem elimBoundIdentity_8 : elimBound_2 e x x' + elimBound_2 e y y' = elimBound_2 e (x + y) (x' + y') := ((toFunElimBound R e).map_add (x, x') (y, y')).symm
theorem elimBoundIdentity_4 : elimBound_2 e x x' - elimBound_2 e y y' = elimBound_2 e (x - y) (x' - y') := ((toFunElimBound R e).map_sub (x, x') (y, y')).symm
theorem elimBoundIdentity_13 (c : R) : c • elimBound_2 e x x' = elimBound_2 e (c • x) (c • x') := ((toFunElimBound R e).map_smul c (x, x')).symm
theorem elimBoundIdentity_3 : bkImpl R e p *ᵥ elimBound_2 e x x' = elimBound_2 e (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine uEqV_4 e (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, elimBoundEqElim, fromBlocksIdentity_9, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem injectiveInProof_143 : Function.Injective (bkImpl R e) := fun _ _ h =>
  let k := fromBlocks_inj.1 ((reindex e e).injective h); Prod.ext k.1 k.2.2.2
theorem detIdentity_19 : (bkImpl R e p).det = p.1.det * p.2.det := by rw [reindexIdentity, det_reindex_self, det_fromBlocks_zero₂₁]
theorem matrixMapSubEq {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (bkImpl R e p).map f = bkImpl S e (p.1.map f, p.2.map f) := by
  rw [reindexIdentity, reindexIdentity, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem gIdentity_21 {g : FlipCondition m R} (h : g * bkImpl R e (1, 0) = bkImpl R e (1, 0) * g) : ∃ p, g = bkImpl R e p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R e).surjective g
  have k : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R e).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at k ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at k
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← k.2.1, k.2.2.1]; rfl⟩
end
theorem invEqLeftInvMapMulEq {A : FlipCondition n ℂ} {B : FlipCondition n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (bkImpl ℂ e (A, B))⁻¹ = bkImpl ℂ e (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (bkImpl ℂ e))
theorem comapIdentityEqElimBound (x : MatrixMvPolynomialCondition n ℝ) (x' : MatrixMvPolynomialCondition n' ℝ) : comapIdentity (elimBound_2 e x x') = elimBound_2 e (comapIdentity x) (comapIdentity x') := elimBoundIdentity_5 x x' fun t : ℝ => (t : ℂ)
theorem elimBoundIdentity_11 (x : MatrixMvPolynomialCondition n ℚ) (x' : MatrixMvPolynomialCondition n' ℚ) : isAdicCompleteIdeal (elimBound_2 e x x') = elimBound_2 e (isAdicCompleteIdeal x) (isAdicCompleteIdeal x') := elimBoundIdentity_5 x x' fun t : ℚ => (t : ℝ)
theorem elimBoundIdentity_9 (x : MatrixMvPolynomialCondition n ℤ) (x' : MatrixMvPolynomialCondition n' ℤ) : zeroLocusGt (elimBound_2 e x x') = elimBound_2 e (zeroLocusGt x) (zeroLocusGt x') := elimBoundIdentity_5 x x' fun t : ℤ => (t : ℚ)
theorem expSymIff_6 (M : ℕ) (p q : FlipCondition n ℤ × FlipCondition n' ℤ) : expSym M (bkImpl ℤ e p) (bkImpl ℤ e q) ↔ expSym M p.1 q.1 ∧ expSym M p.2 q.2 := by
  simp only [expSym, ← map_sub, e.surjective.forall, fromBlocksIdentity_9, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and, Prod.fst_sub, Prod.snd_sub]
variable (e) in
def evalEqZero (γ : memPts n) (δ : memPts n') : memPts m := ⟨bkImpl ℤ e (γ.1, δ.1), bkImpl ℤ e (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (bkImpl ℤ e),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (bkImpl ℤ e)⟩
theorem castInProof_6 (γ : memPts n) (δ : memPts n') : (evalEqZero e γ δ).1.map (Int.cast : ℤ → R) =
    bkImpl R e (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := matrixMapSubEq _ _ Int.cast_zero
theorem arithmeticActionEqElimBound (γ : memPts n) (δ : memPts n') (x : MatrixMvPolynomialCondition n ℝ) (x' : MatrixMvPolynomialCondition n' ℝ) : arithmeticAction (evalEqZero e γ δ) (elimBound_2 e x x') = elimBound_2 e (arithmeticAction γ x) (arithmeticAction δ x') := by
  rw [arithmeticAction, castInProof_6, elimBoundIdentity_3]; rfl
theorem expSymIff_5 (M : ℕ) (γ : memPts n) (δ : memPts n') : expSym M (evalEqZero e γ δ).1 1 ↔ expSym M γ.1 1 ∧ expSym M δ.1 1 := by
  rw [← map_one (bkImpl ℤ e)]; exact expSymIff_6 M _ _
theorem elimBoundLeNorm (x : MatrixMvPolynomialCondition n ℝ) (x' : MatrixMvPolynomialCondition n' ℝ) : 1 + ‖elimBound_2 e x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖elimBound_2 e x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [elimBoundEqElim]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [elimBoundEqElim]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem differentiableGtElimBound : Differentiable ℂ fun p : MatrixMvPolynomialCondition n ℂ × MatrixMvPolynomialCondition n' ℂ => elimBound_2 e p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (toFunElimBound ℂ e)).differentiable

end PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
namespace PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open Matrix PureShimura.L
open PureShimura.RelAevalAllRelData (mvPolynomialEqSum)
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {R : Type} [CommRing R]

theorem inlIdentity_3 {α : Type} (x : MatrixMvPolynomialCondition D.n α) (x' : MatrixMvPolynomialCondition D'.n α) : degreeOfEqMinpoly e x x' = elimBound_2 e x x' := rfl
theorem elimBoundEq (A : FlipCondition D.n R) (B : FlipCondition D'.n R) : fromBlocksIdentity e A B = bkImpl R e (A, B) := rfl
variable (h : SubgroupZModCondition_2 e)
include h
theorem elimBoundIdentity_6 (x : MatrixMvPolynomialCondition D.n R) (x' : MatrixMvPolynomialCondition D'.n R) : ad E.L R (elimBound_2 e x x') = bkImpl R e (ad D.L R x, ad D'.L R x') := h.1 R x x'
theorem elimBoundIdentity_2 (x y : MatrixMvPolynomialCondition D.n R) (x' y' : MatrixMvPolynomialCondition D'.n R) :
    ad E.L R (elimBound_2 e x x') *ᵥ elimBound_2 e y y' = elimBound_2 e (ad D.L R x *ᵥ y) (ad D'.L R x' *ᵥ y') := by rw [elimBoundIdentity_6 h, elimBoundIdentity_3]
theorem elimBoundIff (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : elimBound_2 e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X := h.2.1 x x'
theorem elimBoundIdentity_17 : E.y₀ = elimBound_2 e D.y₀ D'.y₀ := h.2.2
theorem iffElimBoundMapMul (γ : memPts D.n) (δ : memPts D'.n) :
    ArithmeticActionCondition_2 E.L E.y₀ (evalEqZero e γ δ) ↔ ArithmeticActionCondition_2 D.L D.y₀ γ ∧ ArithmeticActionCondition_2 D'.L D'.y₀ δ := by
  have k : ∀ a b, bkImpl ℤ e (γ.1, δ.1) * ad E.L ℤ (elimBound_2 e a b) = ad E.L ℤ (bkImpl ℤ e (γ.1, δ.1) *ᵥ elimBound_2 e a b) * bkImpl ℤ e (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [elimBoundIdentity_3, elimBoundIdentity_6 h, elimBoundIdentity_6 h, ← map_mul, ← map_mul, injectiveInProof_143.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, elimBound_2 e a b ∈ arithmeticAction (evalEqZero e γ δ) '' E.X ↔ a ∈ arithmeticAction γ '' D.X ∧ b ∈ arithmeticAction δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, q⟩
      obtain ⟨v, w, rfl⟩ := uEqElimBound e u
      rw [arithmeticActionEqElimBound, elimBoundIff_2] at q
      exact ⟨⟨v, ((elimBoundIff h v w).1 hu).1, q.1⟩, w, ((elimBoundIff h v w).1 hu).2, q.2⟩
    · rintro ⟨⟨v, hvImpl, rfl⟩, w, hw, rfl⟩
      exact ⟨elimBound_2 e v w, (elimBoundIff h v w).2 ⟨hvImpl, hw⟩, arithmeticActionEqElimBound γ δ v w⟩
  refine ⟨fun t => ?_, fun t => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 t.2 _)).trans (elimBoundIff h a b)
    have j0Impl := (j _ _).2 ⟨mvPolynomialEqSum D, mvPolynomialEqSum D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (t.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, j0Impl.2⟩).1, fun s => ((j a _).2 ⟨s, mvPolynomialEqSum D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (t.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨j0Impl.1, s⟩).2, fun s => ((j _ b).2 ⟨mvPolynomialEqSum D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := uEqElimBound e u
    exact (k a b).2 ⟨t.1.1 a, t.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := uEqElimBound e u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 t.1.2 a) (Set.ext_iff.1 t.2.2 b))).trans (elimBoundIff h a b).symm
theorem subMembershipIff_2 (lv : F.CanonicalHeightsImpl) {M : ℕ} (h3 : 3 ∣ M) (γ : memPts E.n) :
    γ ∈ E.subMembership M ↔ ∃ α ∈ D.subMembership M, ∃ β ∈ D'.subMembership M, γ = evalEqZero e α β := by
  have k : ∀ α β, evalEqZero e α β ∈ E.subMembership M ↔ α ∈ D.subMembership M ∧ β ∈ D'.subMembership M := fun α β =>
    (((lv E M).1 _).trans ((and_congr (iffElimBoundMapMul h α β) (expSymIff_5 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun t => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : memPts E.n, γ ∈ E.subMembership M → ∃ p, γ.1 = bkImpl ℤ e p := fun γ t => by
    obtain ⟨a, c⟩ := ((lv E M).1 γ).1 t
    refine gIdentity_21 (RelAevalAllRelData.mulIdentity_748 (L := E.L) E.mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := uEqElimBound e u
    simp only [elimBoundIdentity_3, elimBoundIdentity_6 h, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, valueEqZero, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ t
  obtain ⟨q, hq⟩ := b γ⁻¹ ((E.subMembership M).inv_mem t)
  have e1 : p * q = 1 := injectiveInProof_143 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := injectiveInProof_143 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = evalEqZero e ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 t).1, _, ((k _ _).1 t).2, rfl⟩
theorem elimBoundIdentity_21 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : E.ofRealIdentity_2 (elimBound_2 e x x') = bkImpl ℂ e (D.ofRealIdentity_2 x, D'.ofRealIdentity_2 x') :=
  (congrArg (ad E.L ℂ) (comapIdentityEqElimBound x x')).trans (elimBoundIdentity_6 h _ _)
theorem elimBoundIdentity_18 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : E.pm (elimBound_2 e x x') = bkImpl ℂ e (D.pm x, D'.pm x') := by
  rw [Dt.pm, elimBoundIdentity_21 h, ← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
theorem elimBoundIdentity_16 (x : MatrixMvPolynomialCondition D.n ℝ) (x' : MatrixMvPolynomialCondition D'.n ℝ) : E.natDegreeNeEval_2 (elimBound_2 e x x') = bkImpl ℂ e (D.natDegreeNeEval_2 x, D'.natDegreeNeEval_2 x') := by
  rw [Dt.natDegreeNeEval_2, elimBoundIdentity_21 h, ← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
theorem elimBoundIdentity_7 (x : MatrixMvPolynomialCondition D.n ℂ) (x' : MatrixMvPolynomialCondition D'.n ℂ) : E.e2 (elimBound_2 e x x') = bkImpl ℂ e (D.e2 x, D'.e2 x') := by
  rw [Dt.e2, elimBoundIdentity_6 h, ← map_pow, ← map_smul, ← map_one (bkImpl ℂ e), ← map_add, ← map_add]; rfl
variable (ch : N.EqvSymCondition) {y x : MatrixMvPolynomialCondition D.n ℝ} {y' x' : MatrixMvPolynomialCondition D'.n ℝ}
include ch
theorem elimBoundIdentity_14 (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    E.co (elimBound_2 e y y') (elimBound_2 e x x') = elimBound_2 e (D.co y x) (D'.co y' x') := by
  have i := invEqLeftInvMapMulEq (e := e) (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
  rw [Dt.co, elimBoundIdentity_18 h, elimBoundIdentity_18 h, comapIdentityEqElimBound, ← map_one (bkImpl ℂ e), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg (fun M => Complex.I • (M *ᵥ (bkImpl ℂ e (D.pm x, D'.pm x') *ᵥ elimBound_2 e (comapIdentity y) (comapIdentity y')))) i).trans ?_
  rw [elimBoundIdentity_3, elimBoundIdentity_3, elimBoundIdentity_13]; rfl
theorem elimBoundIdentity_12 (b : x ∈ D.X) (b' : x' ∈ D'.X) : E.co E.y₀ (elimBound_2 e x x') = elimBound_2 e (D.co D.y₀ x) (D'.co D'.y₀ x') := by
  rw [elimBoundIdentity_17 h]; exact elimBoundIdentity_14 h ch (mvPolynomialEqSum D) b (mvPolynomialEqSum D') b'
theorem castGtIdentity_3 (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : FlipCondition D.n ℂ) (g' : FlipCondition D'.n ℂ) :
    E.castGt (bkImpl ℂ e (g, g')) (elimBound_2 e x x') = D.castGt g x * D'.castGt g' x' := by
  rw [Dt.castGt, elimBoundIdentity_12 h ch b b', elimBoundIdentity_7 h, elimBoundIdentity_17 h, elimBoundIdentity_16 h, ← map_one (bkImpl ℂ e), ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, detIdentity_19]; rfl
omit h ch
theorem pderivEqTotalDegree : divisorsImageImage := fun D D' => ⟨RelAevalAllRelData.sumInProof D D', RelAevalAllRelData.eeImpl _ _, fun _ _ x x' => RelAevalAllRelData.elimBoundIdentity_6 x x', RelAevalAllRelData.elimBoundIff, rfl⟩
theorem mvPolynomialPolynomial (ch : N.EqvSymCondition) (lv : F.CanonicalHeightsImpl) : SubMembershipMemPtsCondition := fun _ _ _ e h =>
  ⟨fun _ γ h3 => (subMembershipIff_2 h lv h3 γ).trans ⟨fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, congrArg Units.val k⟩,
      fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, Units.ext k⟩⟩, fun a b => ⟨evalEqZero e a b, rfl⟩,
    fun _ b _ b' => ⟨elimBoundIdentity_12 h ch b b', castGtIdentity_3 h ch b b'⟩⟩

end PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition

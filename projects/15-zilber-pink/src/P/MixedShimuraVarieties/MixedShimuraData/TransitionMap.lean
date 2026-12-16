import P.MixedShimuraVarieties.MixedShimuraData.RankMulEqRightOfIsUnitDetReplicateColMulVec
import P.MixedShimuraVarieties.MixedShimuraData.SubringCoefficientNormMap2

set_option autoImplicit false
noncomputable section
namespace MixedShimura.C
open Matrix Complex
open PureShimura (LieLattice ad isKillingDistinct comapIdentity arithmeticAction)
open PureShimura.L (MvPolynomialIsHomogeneousCondition detNeZero valueEqZero idealIdentity idealIdentityIdentity idealIdentityIdentity_4)
variable {n : ℕ} {L : LieLattice n} {J₀ J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ}

variable (L J₀ Γ) in
structure subringInProof_4 {d : ℕ} (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, submonoidAbsoluteValue L J₀ J B}
  wt : ∀ J B, submonoidAbsoluteValue L J₀ J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 → f (of B * g :) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, submonoidAbsoluteValue L J₀ J B → f (idealIdentity ℂ γ * of B :) = f B
  bdd : ∃ C : ℝ, ∀ J B, submonoidAbsoluteValue L J₀ J B → ‖f B‖ ^ 2 * ‖((of B)ᴴ * isKillingDistinct L ℂ * of B).det‖ ^ k ≤ C
variable (L J₀ Γ) in
def finiteDimensionalAdjoin (d : ℕ) : Set ((Fin n → ℝ) → ℂ) := {F | ∃ (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ), subringInProof_4 L J₀ Γ k f ∧
  ∀ J ∈ PureShimura.hermitianDomain L J₀, F J = 0 ↔ ∀ B, submonoidAbsoluteValue L J₀ J B → f B = 0}

theorem closedIdentity_5 : PureShimura.Closed L J₀ Γ = OptimalSubvarieties.Closed (PureShimura.hermitianDomain L J₀) (finiteDimensionalAdjoin L J₀ Γ (PureShimura.complexDimension L J₀)) := by
  classical
  ext W
  constructor
  · rintro ⟨T, t, rfl⟩
    refine ⟨(fun f J => if ∀ B, submonoidAbsoluteValue L J₀ J B → f B = 0 then 0 else 1) '' T, ?_, Set.ext fun J => and_congr_right fun _ => ?_⟩
    · rintro _ ⟨f, m, rfl⟩
      obtain ⟨k, a, b, c, d⟩ := t f m
      exact ⟨k, f, ⟨a, b, c, d⟩, fun J _ => by simp⟩
    · rw [Set.forall_mem_image]
      exact forall₂_congr fun f _ => show (∀ B, submonoidAbsoluteValue L J₀ J B → f B = 0) ↔ _ by simp
  · rintro ⟨T, t, rfl⟩
    refine ⟨{f | (∃ k, PureShimura.IsForm L J₀ Γ k f) ∧ ∃ F ∈ T, ∀ J ∈ PureShimura.hermitianDomain L J₀, F J = 0 ↔ ∀ B, submonoidAbsoluteValue L J₀ J B → f B = 0},
      fun f m => m.1, Set.ext fun J => and_congr_right fun j => ⟨fun e f ⟨_, F, p, q⟩ => (q J j).1 (e F p), fun e F p => ?_⟩⟩
    obtain ⟨k, f, ⟨a, b, c, d⟩, q⟩ := t p
    exact (q J j).2 (e f ⟨⟨k, a, b, c, d⟩, F, p, q⟩)

theorem analyticAtGtMul_2 {d : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (s : Set (Fin n → Fin d → ℂ)) :
    AnalyticOn ℂ (fun B : Fin n → Fin d → ℂ => (fun i j => (M * of B) i j : Fin n → Fin d → ℂ)) s :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → Fin d → ℂ) (F' := Fin n → Fin d → ℂ)
    { toFun := fun B i j => (M * of B) i j
      map_add' := fun a b => Matrix.mul_add M (of a) (of b)
      map_smul' := fun c a => Matrix.mul_smul M c (of a) }).analyticOn s

theorem comapDistinct (μ₀ : Fin n → ℂ) (f : FrameMatrix (degCen L) μ₀ → ℂ) (s : Fin n → ℂ) (hs : s ∈ grImpl L 0 ℂ 2) (B : FrameMatrix (degCen L) μ₀) :
    f ((1 + ad L ℂ s)ᵀ * of B :) = OptimalSubvarieties.eeImpl (ofRealIdentity_3 ℂ 0 ⬝ᵥ s) * f B := by
  rw [isDomainIdeal two_ne_zero hs, valueEqZero, add_zero, transpose_one, Matrix.one_mul, dotProduct_zero, OptimalSubvarieties.eeImpl, mul_zero, exp_zero, one_mul]
  rfl

theorem aevalEqCoeff_4 {μ₀ : Fin n → ℂ} {s : Finset (Fin n → ℚ)} {f : (Fin n → ℚ) → FrameMatrix (degCen L) μ₀ → ℂ}
    (h : ∀ χ ∈ s, IsForm (degCen L) μ₀ Γ k χ (f χ)) : IsForm (degCen L) μ₀ Γ k 0 fun B => ∑ χ ∈ s, f χ B where
  holo := Finset.analyticOn_fun_sum s fun χ m => (h χ m).holo
  wt μ B b g e := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ m => (h χ m).wt μ B b g e
  inv γ c μ B b := Finset.sum_congr rfl fun χ m => (h χ m).inv γ c μ B b
  index t ht _ B _ := comapDistinct μ₀ (fun B => ∑ χ ∈ s, f χ B) t ht B
  bdd μ B b := by
    choose! C c using fun χ m => (h χ m).bdd μ B b
    exact ⟨∑ χ ∈ s, C χ, fun a p => (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ m => c χ m a p)⟩

theorem iffFramesDet (h : J₀ ∈ PureShimura.pts L) {d : ℕ} (hd : d = PureShimura.complexDimension L J₀) {f : (Fin n → Fin d → ℂ) → ℂ} (m : subringInProof_4 L J₀ Γ k f)
    {F : Fin n → Fin d → ℂ} (p : submonoidAbsoluteValue L J₀ J F) : (∀ B, submonoidAbsoluteValue L J₀ J B → f B = 0) ↔ f F = 0 := by
  refine ⟨fun e => e F p, fun e B q => ?_⟩
  obtain ⟨B₀, b, c⟩ := frames h hd p.1
  obtain ⟨-, u, u1, primrecGtUnpair⟩ := c F p
  obtain ⟨-, v, v1, v2⟩ := c B q
  have e1 : f F * u.det ^ k = f B₀ := (congrArg (fun x => f x * u.det ^ k) primrecGtUnpair).trans (m.wt J B₀ b u u1)
  have e2 : f B * v.det ^ k = f B₀ := (congrArg (fun x => f x * v.det ^ k) v2).trans (m.wt J B₀ b v v1)
  rw [← e1, e, zero_mul] at e2
  exact (mul_eq_zero.1 e2).resolve_right (pow_ne_zero _ v1)

theorem ofRealEqIdealIdentity (γ : GL (Fin n) ℤ) : (γ.1.map (Int.cast : ℤ → ℝ)).map ofReal = idealIdentity ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _

theorem up (h : J₀ ∈ PureShimura.pts L) (ar : ∀ γ ∈ Γ, PureShimura.ArithmeticActionCondition_2 L J₀ γ) {f : FrameMatrix (degCen L) (primrecGtUnpair_2 J₀) → ℂ} (m : subringInProof_4 L J₀ Γ k f) :
    IsForm (degCen L) (primrecGtUnpair_2 J₀) Γ k 0 fun B => f fun i j => ((isKillingDistinct L ℂ)⁻¹ * of B) i j := by
  have c : ∀ F : Matrix (Fin n) (Fin (complexDimension (degCen L) (primrecGtUnpair_2 J₀))) ℂ, (isKillingDistinct L ℂ)⁻¹ * (isKillingDistinct L ℂ * F) = F := fun F =>
    nonsing_inv_mul_cancel_left _ F (detNeZero (R := ℂ) h).isUnit
  refine ⟨m.holo.comp (analyticAtGtMul_2 _ _) ?_, fun μ B b g e => ?_, fun γ g μ B b => ?_,
    fun s hs _ B _ => comapDistinct _ (fun B => f fun i j => ((isKillingDistinct L ℂ)⁻¹ * of B) i j) s hs B, fun μ B b => ?_⟩
  · rintro B ⟨μ, b⟩
    obtain ⟨J, F, p, rfl, rfl⟩ := existsFrame h b
    exact ⟨J, show submonoidAbsoluteValue L J₀ J ((isKillingDistinct L ℂ)⁻¹ * (isKillingDistinct L ℂ * of F) :) by rwa [c]⟩
  all_goals obtain ⟨J, F, p, rfl, rfl⟩ := existsFrame h b
  · show f ((isKillingDistinct L ℂ)⁻¹ * (isKillingDistinct L ℂ * of F * g) :) * _ = f ((isKillingDistinct L ℂ)⁻¹ * (isKillingDistinct L ℂ * of F) :)
    rw [Matrix.mul_assoc, c, c]
    exact m.wt J F p g e
  · obtain ⟨J', F', p', -, e1, e2, -⟩ := ofRealIdentity_11 h ((iffDegCenCast h).2 (ar γ g)) p
    rw [ofRealEqIdealIdentity] at e1 e2
    show f ((isKillingDistinct L ℂ)⁻¹ * ((idealIdentity ℂ γ)ᵀ * (isKillingDistinct L ℂ * of F)) :) = f ((isKillingDistinct L ℂ)⁻¹ * (isKillingDistinct L ℂ * of F) :)
    rw [e2, c, c, e1]
    exact (m.inv γ g J' F' p').symm
  · obtain ⟨C, q⟩ := m.bdd
    obtain ⟨B₀, -, r⟩ := frames h (addEqSub h) p.1
    have r := pow_pos (norm_pos_iff.2 (r F p).1) k
    refine ⟨√(C / ‖((of F)ᴴ * isKillingDistinct L ℂ * of F).det‖ ^ k), fun a u => Real.le_sqrt_of_sq_le ((le_div_iff₀ r).2 ?_)⟩
    obtain ⟨J', F', p', -, -, e2, e3Impl⟩ := ofRealIdentity_11 h u p
    show ‖f ((isKillingDistinct L ℂ)⁻¹ * ((a.map ofReal)ᵀ * (isKillingDistinct L ℂ * of F)) :)‖ ^ 2 * _ ≤ C
    rw [e2, c, e3Impl]
    exact q J' F' p'

theorem transitionMapImpl (h : J₀ ∈ PureShimura.pts L) (ar : ∀ γ ∈ Γ, PureShimura.ArithmeticActionCondition_2 L J₀ γ) {f : FrameMatrix (degCen L) (primrecGtUnpair_2 J₀) → ℂ}
    (m : IsForm (degCen L) (primrecGtUnpair_2 J₀) Γ k 0 f) : subringInProof_4 L J₀ Γ k fun F => f fun i j => (isKillingDistinct L ℂ * of F) i j := by
  refine ⟨m.holo.comp (analyticAtGtMul_2 _ _) fun F ⟨J, p⟩ => ⟨_, (matrixIffMvPolynomial h F).2 p⟩, fun J F p g e => ?_, fun γ g J F p => ?_, ?_⟩
  · show f (isKillingDistinct L ℂ * (of F * g) :) * _ = _
    rw [← Matrix.mul_assoc]
    exact m.wt _ _ ((matrixIffMvPolynomial h F).2 p) g e
  · refine Eq.trans (congrArg f ?_) (m.inv γ⁻¹ (inv_mem g) _ _ ((matrixIffMvPolynomial h F).2 p))
    show isKillingDistinct L ℂ * (idealIdentity ℂ γ * of F) = (idealIdentity ℂ γ⁻¹)ᵀ * (isKillingDistinct L ℂ * of F)
    conv_lhs => rw [← idealIdentityIdentity_4 (ar _ (inv_mem g))]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (idealIdentity ℂ γ⁻¹), (idealIdentityIdentity γ).2, Matrix.one_mul, Matrix.mul_assoc]
  · obtain ⟨B₀, b, c⟩ := frames h (addEqSub h) (mem_connectedComponentIn h)
    obtain ⟨C, q⟩ := m.bdd _ _ ((matrixIffMvPolynomial h B₀).2 b)
    refine ⟨C ^ 2 * ‖((of B₀)ᴴ * isKillingDistinct L ℂ * of B₀).det‖ ^ k, fun J F p => ?_⟩
    obtain ⟨a, u, e⟩ := trans h p.1
    obtain ⟨J', F', p', e0, -, e2, e3Impl⟩ := ofRealIdentity_11 h u b
    obtain rfl : J' = J := mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u.1.isUnit) (e0.trans e.symm)
    obtain ⟨B, -, r⟩ := frames h (addEqSub h) p.1
    obtain ⟨-, v, v1, v2⟩ := r F p
    obtain ⟨-, w, w1Impl, w2Impl⟩ := r F' p'
    have z : of F = of F' * (w⁻¹ * v) := by rw [v2, w2Impl, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ w1Impl.isUnit]
    have z1Impl : (w⁻¹ * v).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero (isUnit_nonsing_inv_det _ w1Impl.isUnit).ne_zero v1
    generalize w⁻¹ * v = t at z z1Impl
    have y := m.wt _ _ ((matrixIffMvPolynomial h F').2 p') t z1Impl
    have x := q a u
    change ‖f ((a.map ofReal)ᵀ * (isKillingDistinct L ℂ * of B₀) :)‖ ≤ C at x
    change f (isKillingDistinct L ℂ * of F' * t :) * _ = f (isKillingDistinct L ℂ * of F' :) at y
    rw [e2, ← y, Matrix.mul_assoc, ← z, norm_mul, norm_pow] at x
    show ‖f (isKillingDistinct L ℂ * of F :)‖ ^ 2 * _ ≤ _
    generalize ‖f (isKillingDistinct L ℂ * of F :)‖ = N, norm_nonneg (f (isKillingDistinct L ℂ * of F :)) = hN at x ⊢
    rw [e3Impl, z, SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory.cardEqT, mul_pow, ← mul_assoc, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_pow]
    gcongr

theorem idealIffSubmodule (U : Set (Fin n → ℚ)) :
    primrecGtUnpair_2 J ∈ OptimalSubvarieties.submoduleInProof_88 ℂ U ↔ J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' U) := by
  refine ⟨fun m => ?_, fun m => Submodule.smul_mem _ (-I) (x := comapIdentity J) ?_⟩
  · rw [← jIdentity_9 J, ← one_smul ℂ (primrecGtUnpair_2 J)]
    generalize primrecGtUnpair_2 J = z at m
    generalize (1 : ℂ) = c
    induction m using Submodule.span_induction generalizing c with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      convert Submodule.smul_mem _ (-c.im) (Submodule.subset_span (Set.mem_image_of_mem _ p)) using 1
      funext i; simp [psImpl]
    | zero => convert Submodule.zero_mem _; funext i; simp [psImpl]
    | add x y _ _ p q => convert Submodule.add_mem _ (p c) (q c) using 1; funext i; simp [psImpl]; ring
    | smul a x _ p => rw [smul_smul]; exact p _
  · induction m using Submodule.span_induction with
    | mem x p =>
      obtain ⟨x, p, rfl⟩ := p
      exact Submodule.subset_span ⟨x, p, funext fun i => by simp [comapIdentity]⟩
    | zero => convert Submodule.zero_mem _; funext i; simp [comapIdentity]
    | add x y _ _ p q => convert Submodule.add_mem _ p q using 1; funext i; simp [comapIdentity]
    | smul a x _ p => convert Submodule.smul_mem _ (a : ℂ) p using 1; funext i; simp [comapIdentity]

theorem eqvIffResidueIdentity {J' : Fin n → ℝ} : Eqv (degCen L) Γ (primrecGtUnpair_2 J) (primrecGtUnpair_2 J') ↔ ∃ γ ∈ Γ, J' = arithmeticAction γ J := by
  have e : ∀ γ : GL (Fin n) ℤ, (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad L ℂ 0)) *ᵥ primrecGtUnpair_2 J = primrecGtUnpair_2 (arithmeticAction γ J) := fun γ => by
    rw [valueEqZero, add_zero, mul_one, arithmeticAction, ← ofRealIdentity_23, ofRealEqIdealIdentity]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨fun ⟨s, m, p⟩ => ?_, fun p => ⟨0, zero_mem _, p ▸ (e γ).symm⟩⟩
  obtain rfl : s = 0 := by
    refine (Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ m)
    rintro _ ⟨x, p, rfl⟩
    obtain rfl : x = 0 := p
    exact funext fun i => Rat.cast_zero
  exact injectiveInProof_113 (p.trans (e γ))

theorem degCenImp : SubgroupConditionCondition_3 := fun H n L J₀ Γ h ar => by
  have z := H n (degCen L) (primrecGtUnpair_2 J₀) Γ (mulMemPts L J₀ h) ⟨fun γ g => (iffDegCenCast h).2 (ar.1 γ g),
    ar.2.imp fun T t => ⟨t.1, fun γ g => t.2 γ ((iffDegCenCast h).1 g)⟩⟩
  have mp : Set.MapsTo primrecGtUnpair_2 (PureShimura.hermitianDomain L J₀) (MixedShimura.hermitianDomain (degCen L) (primrecGtUnpair_2 J₀)) := fun J j => (arithmeticMem h).2 j
  have ac : ∀ γ ∈ Γ, ∀ J ∈ PureShimura.hermitianDomain L J₀, arithmeticAction γ J ∈ PureShimura.hermitianDomain L J₀ := fun γ g J j => (ar.1 γ g).2.le ⟨J, j, rfl⟩
  have totalDegreeIffEval : ∀ U, existsSurjectiveMapRingHom (degCen L) (primrecGtUnpair_2 J₀) U = primrecGtUnpair_2 '' PureShimura.existsSurjectiveMapRingHom L J₀ U := fun U => Set.ext fun μ =>
    ⟨fun m => by
      obtain ⟨J, j, rfl⟩ := (isClosedIdentity h).le m.1
      exact ⟨J, ⟨j, (idealIffSubmodule _).1 m.2⟩, rfl⟩, by
      rintro ⟨J, j, rfl⟩
      exact ⟨mp j.1, (idealIffSubmodule _).2 j.2⟩⟩
  have hl : ∀ U, {J | ∃ γ ∈ Γ, ∃ J' ∈ PureShimura.existsSurjectiveMapRingHom L J₀ U, J = arithmeticAction γ J'} =
      PureShimura.hermitianDomain L J₀ ∩ primrecGtUnpair_2 ⁻¹' OptimalSubvarieties.isGaloisLeFinrank (Eqv (degCen L) Γ) (existsSurjectiveMapRingHom (degCen L) (primrecGtUnpair_2 J₀) U) := fun U => Set.ext fun J => by
    rw [totalDegreeIffEval]
    constructor
    · rintro ⟨γ, g, J', j, rfl⟩
      exact ⟨ac γ g J' j.1, _, ⟨J', j, rfl⟩, eqvIffResidueIdentity.2 ⟨γ, g, rfl⟩⟩
    · rintro ⟨-, _, ⟨J', j, rfl⟩, e⟩
      obtain ⟨γ, g, e⟩ := eqvIffResidueIdentity.1 e
      exact ⟨γ, g, J', j, e⟩
  replace z := subringCoefficientNormMap (𝓕 := finiteDimensionalAdjoin L J₀ Γ (complexDimension (degCen L) (primrecGtUnpair_2 J₀))) (S := PureShimura.Special L J₀ Γ) (R := fun p q => ∃ γ ∈ Γ, q = arithmeticAction γ p)
    (𝓖 := forms (degCen L) (primrecGtUnpair_2 J₀) Γ) (T := Special (degCen L) (primrecGtUnpair_2 J₀) Γ) (R' := Eqv (degCen L) Γ) (isClosedIdentity h).symm
    (existsNumberFieldSubalgebra mp fun F ⟨k, s, f, a, b⟩ => ⟨F ∘ primrecGtUnpair_2, ⟨k, _, transitionMapImpl h ar.1 (aevalEqCoeff_4 fun χ m => (a χ m).1), fun J j => by
      obtain ⟨B, p, -⟩ := frames h (addEqSub h) j
      exact ⟨fun e B p => (b _ _ ((matrixIffMvPolynomial h B).2 p)).1 e, fun e => (b _ _ ((matrixIffMvPolynomial h B).2 p)).2 (e B p)⟩⟩,
      fun _ _ => Iff.rfl⟩)
    (addPos mp fun F ⟨k, f, a, b⟩ => ⟨F ∘ psImpl, ⟨k, {0}, fun _ B => f fun i j => ((isKillingDistinct L ℂ)⁻¹ * of B) i j, fun χ m => by
      rw [Finset.mem_singleton.1 m]
      exact ⟨up h ar.1 a, fun χ' m' x _ => by rw [Finset.mem_singleton.1 m']⟩, fun μ B p => by
      obtain ⟨J, E, q, rfl, rfl⟩ := existsFrame h p
      rw [Finset.sum_singleton, Function.comp_apply, jIdentity_9, b J q.1, iffFramesDet h (addEqSub h) a q]
      show _ ↔ f ((isKillingDistinct L ℂ)⁻¹ * (isKillingDistinct L ℂ * of E) :) = 0
      rw [nonsing_inv_mul_cancel_left _ _ (detNeZero (R := ℂ) h).isUnit]
      rfl⟩, fun J _ => by rw [Function.comp_apply, jIdentity_9]⟩)
    (fun W => ⟨fun ⟨U, a, b, c⟩ => ⟨_, ⟨U, a, bot_le, totalDegreeIffEval U ▸ b.image _, rfl⟩, c.trans (hl U)⟩,
      fun ⟨_, ⟨U, a, _, b, c⟩, e⟩ => ⟨U, a, (totalDegreeIffEval U ▸ b).of_image, by rw [e, c, hl]⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, g, e⟩ => ⟨e ▸ ac γ g p hp, eqvIffResidueIdentity.2 ⟨γ, g, e⟩⟩, fun e => eqvIffResidueIdentity.1 e.2⟩) z
  rw [show Module.finrank ℚ (degCen L).u = 0 from finrank_bot ℚ _, Nat.sub_zero, addEqSub h] at z
  unfold PureShimura.WellDefined PureShimura.AtypFinite PureShimura.Atypical PureShimura.Optimal PureShimura.defect PureShimura.dim PureShimura.chains PureShimura.Subvariety
  rw [closedIdentity_5]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show OptimalSubvarieties.isGaloisLeFinrank (fun p q => ∃ γ ∈ Γ, q = arithmeticAction γ p) {x} = {q | ∃ γ ∈ Γ, q = arithmeticAction γ x} from
    Set.ext fun _ => exists_eq_left] at this
end MixedShimura.C

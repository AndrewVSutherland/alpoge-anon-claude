import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.IdealIdentityEqMul
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.SubringCoefficientNormMap

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory
open Matrix Complex SubdomainZilberPink SubdomainZilberPink.ColIdentityBallData SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie idealMvPowerSeries_2 arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity submoduleInProof_2 normLeSingle SubringIsHomogeneousOneData coefficientNormImpl TendstoFilterCondition SubmoduleFinrankCondition ModelSequenceOfBlowupsCondition matrixInProof_17 SubSubmoduleCondition submoduleSubmodule)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}

theorem adjoinEqTop_12 (l1 : coefficientNormImpl) : AnalyticOnCondition := by
  intro differentiableAtGtFderiv main bas pt gEqInl vEqZero nu idealIdentityArithmeticAction uniformBounds_7 mulIdentity_75 n L J₀ Γ h ⟨g, m, ⟨c⟩⟩ ar
  obtain ⟨hBas, starIdentitySubEqAddNeg, hd, -⟩ := bas g n m L J₀ c h
  replace pt := pt g n m L J₀ c h
  obtain ⟨B, T, d, b1Impl, t1, d1, b2Impl⟩ := vEqZero g n m L J₀ c h
  replace b2Impl : ∀ τ x, c.subringMvPolynomial_3 τ x → IsFrame L J₀ x (B τ) ∧
      (of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B c.τ₀) ∧ ∀ F, IsFrame L J₀ x F → of (T F) = τ ∧
        ∃ u : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det := b2Impl
  obtain ⟨s1, s2, s3Impl⟩ := mulIdentity_75 g n m L J₀ c h
  choose! φ hφ using gEqInl g n m L J₀ c h
  have auImpl := fun γ : Γ => ar.1 γ.1 γ.2
  have submoduleEqM : ∀ {τ τ' x}, c.subringMvPolynomial_3 τ x → c.subringMvPolynomial_3 τ' x → τ = τ' := fun a b => (l1 g).2.1 a.1.1 b.1.1 (a.2.trans b.2.symm)
  have hXEqInjectiveMatrix : ∀ {τ x x'}, c.subringMvPolynomial_3 τ x → c.subringMvPolynomial_3 τ x' → x = x' := fun a b => injectiveMatrix_4 c (a.2.symm.trans b.2)
  have ddImpl : ∀ {τ x} {u : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ}, c.subringMvPolynomial_3 τ x → ∀ F : FrameMatrix L J₀, u.det ≠ 0 → of F = of (B τ) * u → of (T F) = τ ∧ d F = u.det :=
    fun {τ x u} o F hu e => by
      obtain ⟨a, v, -, v2, v3⟩ := (b2Impl τ x o).2.2 F ((show F = (of (B τ) * u :) from e) ▸ consSpace (b2Impl τ x o).1 hu)
      exact ⟨a, by rw [v3, equivEqZero (b2Impl τ x o).1.2.2 (v2.symm.trans e)]⟩
  obtain ⟨a, j, ha, hj, differentiableAtGtTop⟩ : ∃ (a : Γ → Pt g → Pt g) (j : Γ → Pt g → ℂ), c.ClosedAppSubAppData a ∧
      (∀ γ, ∀ τ ∈ existsSurjectiveMapRingHom c.prodMemF, ∃ u : Matrix (Fin (complexDimension L J₀)) (Fin (complexDimension L J₀)) ℂ, u.det ≠ 0 ∧
        idealIdentity ℂ γ.1 * of (B τ) = of (B (a γ τ)) * u ∧ j γ τ = u.det) ∧
      ∀ γ, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom c.prodMemF) (j γ) ∧ ∀ p q, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom c.prodMemF) fun τ => a γ τ p q := by
    have k : ∀ (γ : Γ) τ x, c.subringMvPolynomial_3 τ x → _ := fun γ τ x o => (b2Impl _ _ (hφ _ (ofRealIdentity_11 (auImpl γ) (b2Impl τ x o).1).1)).2.2 _
      (ofRealIdentity_11 (auImpl γ) (b2Impl τ x o).1)
    refine ⟨fun γ τ => of (T (idealIdentity ℂ γ.1 * of (B τ) :)), fun γ τ => d (idealIdentity ℂ γ.1 * of (B τ) :), fun γ τ x o => ?_,
      fun γ τ hτ => ?_, fun γ => ?_⟩
    · beta_reduce
      rw [(k γ τ x o).1]
      exact hφ _ (ofRealIdentity_11 (auImpl γ) (b2Impl τ x o).1).1
    · obtain ⟨x, -, o⟩ := pt τ hτ
      obtain ⟨e, u, u1, primrecGtUnpair, wittVector⟩ := k γ τ x o
      exact ⟨u, u1, primrecGtUnpair.trans (congrArg (fun s => of (B s) * u) e.symm), wittVector⟩
    have i1Impl : DifferentiableOn ℂ (fun (τ : Fin g → Fin g → ℂ) => ((idealIdentity ℂ γ.1 * of (B (of τ)) :) : FrameMatrix L J₀))
        {τ | of τ ∈ existsSurjectiveMapRingHom c.prodMemF} := differentiableOn_pi.2 fun p => differentiableOn_pi.2 fun q =>
      DifferentiableOn.fun_sum (u := Finset.univ) fun r _ => DifferentiableOn.const_mul (b1Impl r q) (idealIdentity ℂ γ.1 p r)
    have i2Impl : Set.MapsTo (fun (τ : Fin g → Fin g → ℂ) => ((idealIdentity ℂ γ.1 * of (B (of τ)) :) : FrameMatrix L J₀))
        {τ | of τ ∈ existsSurjectiveMapRingHom c.prodMemF} {F | ∃ x, IsFrame L J₀ x F} := fun τ hτ =>
      (pt _ hτ).elim fun x o => ⟨_, ofRealIdentity_11 (auImpl γ) (b2Impl _ x o.2).1⟩
    exact ⟨d1.differentiableOn.comp i1Impl i2Impl, fun p q =>
      differentiableOn_pi.1 (differentiableOn_pi.1 (t1.differentiableOn.comp i1Impl i2Impl) p) q⟩
  have hAnalyticAtIdentity_7 : ∀ (γ : Γ), ∀ x ∈ hermitianDomain L J₀, PureShimura.arithmeticAction γ.1 x ∈ hermitianDomain L J₀ ∧ φ (PureShimura.arithmeticAction γ.1 x) = a γ (φ x) := fun γ x hx =>
    ⟨(auImpl γ).2.subset ⟨x, hx, rfl⟩, submoduleEqM (hφ _ ((auImpl γ).2.subset ⟨x, hx, rfl⟩)) (ha γ _ x (hφ x hx))⟩
  have D : CardSubMembershipCondition c.prodMemF a j fun τ => ‖((of (B τ))ᴴ * isKillingDistinct L ℂ * of (B τ)).det‖ := by
    refine ⟨hBas.2.1, ⟨_, starIdentitySubEqAddNeg.1⟩, fun τ hτ => ?_, differentiableAtGtTop, fun γ => ?_, fun γ τ hτ => ?_,
      nu g n m L J₀ c h B fun τ x o => ⟨(b2Impl τ x o).1, (b2Impl τ x o).2.1⟩, (idealIdentityArithmeticAction g n m L J₀ c h Γ a ar.1 ha).2,
      (idealIdentityArithmeticAction g n m L J₀ c h Γ a ar.1 ha).1⟩
    · obtain ⟨x, -, o⟩ := pt τ hτ
      refine ⟨submoduleEqM (ha 1 τ x o) ((show PureShimura.arithmeticAction 1 x = x from (congrArg (· *ᵥ x) idealIdentityEqOne).trans (one_mulVec x)).symm ▸ o),
        fun γ => ⟨(ha γ τ x o).1, fun δ => ?_⟩⟩
      have e : a (δ * γ) τ = a δ (a γ τ) := submoduleEqM (ha _ τ x o) ((show PureShimura.arithmeticAction (δ.1 * γ.1) x = PureShimura.arithmeticAction δ.1 (PureShimura.arithmeticAction γ.1 x) from
        (congrArg (· *ᵥ x) (idealIdentityIdentity_2 δ.1 γ.1)).trans (mulVec_mulVec _ _ _).symm).symm ▸ ha δ _ _ (ha γ τ x o))
      obtain ⟨u, -, primrecGtUnpair, wittVector⟩ := hj γ τ hτ
      obtain ⟨v, -, v2, v3⟩ := hj δ _ (ha γ τ x o).1
      obtain ⟨w, -, w2Impl, submoduleExpSym⟩ := hj (δ * γ) τ hτ
      rw [show idealIdentity ℂ (δ * γ).1 = _ from idealIdentityIdentity_2 δ.1 γ.1, Matrix.mul_assoc, primrecGtUnpair, ← Matrix.mul_assoc, v2, Matrix.mul_assoc,
        ← e] at w2Impl
      exact ⟨e, by rw [submoduleExpSym, wittVector, v3, ← equivEqZero (b2Impl _ _ (ha _ τ x o)).1.2.2 w2Impl, det_mul]⟩
    · obtain ⟨f, ψ, u, v⟩ := s3Impl γ.1 (auImpl γ)
      exact ⟨f, ψ, u, fun τ hτ => (pt τ hτ).elim fun x o => by rw [(ha γ τ x o.2).2, v, o.2.2]⟩
    · obtain ⟨u, -, primrecGtUnpair, wittVector⟩ := hj γ τ hτ
      rw [wittVector, ← cardEqT, ← primrecGtUnpair, idealIdentityEqMul (auImpl γ)]
  have cardIdentity_2 : ∀ {k f}, PureShimura.IsForm L J₀ Γ k f → ∀ x ∈ hermitianDomain L J₀, f (B (φ x)) = 0 ↔ ∀ F, IsFrame L J₀ x F → f F = 0 :=
    fun {k f} hf x hx => ⟨fun e F u => by
      obtain ⟨-, v, v1, v2, -⟩ := (b2Impl _ x (hφ x hx)).2.2 F u
      have := hf.wt x _ (b2Impl _ x (hφ x hx)).1 v v1
      rw [← v2, e] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero k v1), fun e => e _ (b2Impl _ x (hφ x hx)).1⟩
  let 𝓕 : Set ((Fin n → ℝ) → ℂ) := {f' | ∃ f k, PureShimura.IsForm L J₀ Γ k f ∧ f' = fun x => f (B (φ x))}
  have ce : PureShimura.Closed L J₀ Γ = Closed (hermitianDomain L J₀) 𝓕 := funext fun W => propext
    ⟨fun ⟨S, u, e⟩ => ⟨(fun f x => f (B (φ x))) '' S, fun _ ⟨f, v, w⟩ => (u f v).elim fun k y => ⟨f, k, y, w.symm⟩,
      e.trans (Set.ext fun x => and_congr_right fun hx => (forall₂_congr fun f v => (u f v).elim fun k y =>
        (cardIdentity_2 y x hx).symm).trans (Set.forall_mem_image (f := fun (f : FrameMatrix L J₀ → ℂ) x => f (B (φ x)))
          (p := fun f' => f' x = 0)).symm)⟩,
    fun ⟨S, u, e⟩ => ⟨{f | (∃ k, PureShimura.IsForm L J₀ Γ k f) ∧ (fun x => f (B (φ x))) ∈ S}, fun _ v => v.1,
      e.trans (Set.ext fun x => and_congr_right fun hx => ⟨fun v f w => w.1.elim fun k y => (cardIdentity_2 y x hx).1 (v _ w.2),
        fun v f' w => by
          obtain ⟨f, k, y, rfl⟩ := u w
          exact (cardIdentity_2 y x hx).2 (v f ⟨⟨k, y⟩, w⟩)⟩)⟩⟩
  have sp : ∀ (𝔨 : Lie g) U, 𝔨 ≤ c.prodMemF → (∀ τ x, c.subringMvPolynomial_3 τ x → (τ ∈ existsSurjectiveMapRingHom 𝔨 ↔ x ∈ PureShimura.existsSurjectiveMapRingHom L J₀ U)) →
      ((existsSurjectiveMapRingHom 𝔨).Nonempty ↔ (PureShimura.existsSurjectiveMapRingHom L J₀ U).Nonempty) ∧ {x | ∃ γ ∈ Γ, ∃ y ∈ PureShimura.existsSurjectiveMapRingHom L J₀ U, x = PureShimura.arithmeticAction γ y} =
        hermitianDomain L J₀ ∩ φ ⁻¹' inrBound a ⊤ (existsSurjectiveMapRingHom 𝔨) := fun 𝔨 U le e => by
    have up : ∀ τ ∈ existsSurjectiveMapRingHom 𝔨, ∃ y ∈ PureShimura.existsSurjectiveMapRingHom L J₀ U, c.subringMvPolynomial_3 τ y := fun τ ⟨u, Y, v, w⟩ =>
      (pt τ ⟨u, Y, Submodule.span_mono (Set.image_mono le) v, w⟩).imp fun y o => ⟨(e τ y o.2).1 ⟨u, Y, v, w⟩, o.2⟩
    refine ⟨⟨fun ⟨τ, u⟩ => (up τ u).imp fun _ o => o.1, fun ⟨x, u⟩ => ⟨_, (e _ x (hφ x u.1)).2 u⟩⟩, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨γ, u, y, v, rfl⟩
      exact ⟨(hAnalyticAtIdentity_7 ⟨γ, u⟩ y v.1).1, ⟨γ, u⟩, trivial, _, (e _ y (hφ y v.1)).2 v, (hAnalyticAtIdentity_7 ⟨γ, u⟩ y v.1).2⟩
    · rintro ⟨hx, γ, -, τ, u, v⟩
      obtain ⟨y, y1Impl, y2⟩ := up τ u
      exact ⟨γ.1, γ.2, y, y1Impl, hXEqInjectiveMatrix (hφ x hx) (v.symm ▸ ha γ τ y y2)⟩
  have z := SubdomainZilberPink.artinLSeries.subringCoefficientNormMap _ _ (hermitianDomain L J₀) (existsSurjectiveMapRingHom c.prodMemF) φ 𝓕
    (analyticOnInProof c.prodMemF a j (fun τ => ‖((of (B τ))ᴴ * isKillingDistinct L ℂ * of (B τ)).det‖) ⊤) (PureShimura.Special L J₀ Γ) (ArithmeticActionCondition c.prodMemF a ⊤)
    (fun p q => ∃ γ ∈ Γ, q = PureShimura.arithmeticAction γ p) (fun p q => ∃ γ, q = a γ p) _
    (Set.Subset.antisymm (fun _ ⟨x, u, e⟩ => e ▸ (hφ x u).1) fun τ u => (pt τ u).imp fun x o => ⟨o.1, submoduleEqM (hφ x o.1) o.2⟩)
    (by
      rintro _ ⟨f, k, hf, rfl⟩
      obtain ⟨C, hC⟩ := hf.bdd
      refine ⟨fun τ => f (B τ), ⟨k, hf.holo.differentiableOn.comp (differentiableOn_pi.2 fun p => differentiableOn_pi.2
        fun q => b1Impl p q) fun τ u => (pt _ u).imp fun x o => (b2Impl _ x o.2).1, fun γ _ τ u => ?_, C, fun τ u =>
          (pt τ u).elim fun x o => hC x _ (b2Impl τ x o.2).1⟩, fun _ _ => Iff.rfl⟩
      obtain ⟨x, -, o⟩ := pt τ u
      obtain ⟨v, v1, v2, v3⟩ := hj γ τ u
      have := hf.wt _ _ (b2Impl _ _ (ha γ τ x o)).1 v v1
      rw [← v2, hf.inv γ.1 γ.2 x _ (b2Impl τ x o).1, ← v3, mul_comm] at this
      exact this.symm)
    (by
      rintro f ⟨k, f1, f2, C, f3Impl⟩
      have fr : ∀ x F, IsFrame L J₀ x F → _ := fun x F u => (b2Impl _ x (hφ x u.1)).2.2 F u
      refine ⟨_, ⟨fun F => f (of (T F)) * (d F ^ k)⁻¹, k, ⟨(((differentiableAtGtFderiv g _ _ hBas).1 f f1).comp t1 fun F ⟨x, u⟩ =>
        show of (T F) ∈ existsSurjectiveMapRingHom c.prodMemF from (fr x F u).1.symm ▸ (hφ x u.1).1).mul ((d1.pow k).inv fun F ⟨x, u⟩ =>
          pow_ne_zero k ((fr x F u).2.elim fun v w => w.2.2.symm ▸ w.1)), fun x F u v v1 => ?_, fun γ hγ x F u => ?_,
        C, fun x F u => ?_⟩, rfl⟩, fun x hx => ?_⟩
      · obtain ⟨e, w, w1Impl, w2Impl, submoduleExpSym⟩ := fr x F u
        obtain ⟨y1Impl, y2⟩ := ddImpl (hφ x u.1) (of F * v :) ((det_mul w v).symm ▸ mul_ne_zero w1Impl v1)
          ((congrArg (· * v) w2Impl).trans (Matrix.mul_assoc _ _ _))
        rw [y1Impl, y2, e, submoduleExpSym, det_mul, mul_pow]
        field_simp
      · obtain ⟨e, w, w1Impl, w2Impl, submoduleExpSym⟩ := fr x F u
        obtain ⟨v, v1, v2, v3⟩ := hj ⟨γ, hγ⟩ _ (hφ x u.1).1
        obtain ⟨y1Impl, y2⟩ := ddImpl (ha ⟨γ, hγ⟩ _ x (hφ x u.1)) (idealIdentity ℂ γ * of F :) ((det_mul v w).symm ▸ mul_ne_zero v1 w1Impl)
          ((congrArg (idealIdentity ℂ γ * ·) w2Impl).trans (((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * w) v2)).trans
            (Matrix.mul_assoc _ _ _)))
        rw [y1Impl, y2, e, submoduleExpSym, det_mul, mul_pow, f2 _ trivial _ (hφ x u.1).1, v3]
        field_simp
      · obtain ⟨e, w, w1Impl, w2Impl, submoduleExpSym⟩ := fr x F u
        refine le_trans (le_of_eq ?_) (f3Impl _ (hφ x u.1).1)
        have := norm_ne_zero_iff.2 w1Impl
        rw [e, submoduleExpSym, w2Impl, cardEqT, norm_mul, norm_inv, norm_pow, mul_pow (‖w.det‖ ^ 2), ← pow_mul, mul_comm 2 k, pow_mul]
        field_simp
      · obtain ⟨y1Impl, y2⟩ := ddImpl (hφ x hx) (B (φ x)) (det_one.trans_ne one_ne_zero) (Matrix.mul_one _).symm
        beta_reduce
        rw [y1Impl, y2, det_one, one_pow, inv_one, mul_one])
    (fun W => ⟨fun ⟨U, u, v, e⟩ => (s1 U u).elim fun 𝔨 k => ⟨_, ⟨𝔨, k.1, (sp 𝔨 U k.1 k.2).1.2 v, rfl⟩,
      e.trans (sp 𝔨 U k.1 k.2).2⟩, fun ⟨_, ⟨𝔨, k1Impl, k2Impl, e⟩, e'⟩ => (s2 𝔨 k1Impl k2Impl).elim fun U u =>
        ⟨U, u.1, (sp 𝔨 U k1Impl u.2).1.1 k2Impl, (e'.trans (by rw [e])).trans (sp 𝔨 U k1Impl u.2).2.symm⟩⟩)
    (fun p hp q => ⟨fun ⟨γ, u, e⟩ => e ▸ ⟨(hAnalyticAtIdentity_7 ⟨γ, u⟩ p hp).1, ⟨γ, u⟩, (hAnalyticAtIdentity_7 ⟨γ, u⟩ p hp).2⟩, fun ⟨u, γ, e⟩ =>
      ⟨γ.1, γ.2, hXEqInjectiveMatrix (hφ q u) (e.symm ▸ ha γ _ p (hφ p hp))⟩⟩)
    (main g _ _ a j _ D (uniformBounds_7 g n m L J₀ c h Γ a ar ha) _ starIdentitySubEqAddNeg.1)
  rw [← hd] at z
  unfold PureShimura.WellDefined PureShimura.AtypFinite PureShimura.Atypical PureShimura.Optimal PureShimura.defect PureShimura.dim PureShimura.chains PureShimura.Subvariety
  rw [ce]
  refine ⟨⟨fun x hx => ?_, z.1.2.2⟩, z.2⟩
  have := z.1.1 x hx
  rwa [show isGaloisLeFinrank (fun p q => ∃ γ ∈ Γ, q = PureShimura.arithmeticAction γ p) {x} = {q | ∃ γ ∈ Γ, q = PureShimura.arithmeticAction γ x} from
    Set.ext fun _ => exists_eq_left] at this

end SymplecticEmbeddingZilberPink.ToROfAssociativeAlgebraTheory

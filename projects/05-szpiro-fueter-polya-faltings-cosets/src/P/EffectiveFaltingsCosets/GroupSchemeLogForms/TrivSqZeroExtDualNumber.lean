module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DualNumberAlgebraMapEqInl

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PrimeCharPCondition_21
open MvPolynomial TrivSqZeroExt

section Thickening
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

scoped instance : Module Aᵐᵒᵖ Ω[A⁄k] := Module.compHom _ (RingEquiv.toOpposite A).symm.toRingHom

scoped instance : IsCentralScalar A Ω[A⁄k] := ⟨fun _ _ => rfl⟩

scoped instance : SMulCommClass A Aᵐᵒᵖ Ω[A⁄k] := ⟨fun a b m => smul_comm a b.unop m⟩

scoped instance : IsScalarTower k Aᵐᵒᵖ Ω[A⁄k] := ⟨fun c a m => smul_assoc c a.unop m⟩

def trivSqZeroExt_3 : A →ₐ[k] TrivSqZeroExt A Ω[A⁄k] where
  toFun t := inl t + inr (KaehlerDifferential.D k A t)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem inlInr_115 (t : A) : trivSqZeroExt_3 (k := k) t = inl t + inr (KaehlerDifferential.D k A t) := rfl

variable {R : Type} [CommRing R] [Algebra k R] (φ : A →ₐ[k] DualNumber R)

abbrev fstHomToRingHom : Algebra A R := ((fstHom k R R).comp φ).toRingHom.toAlgebra

def derivationMvPolynomial_2 : letI := fstHomToRingHom φ; Derivation k A R :=
  letI := fstHomToRingHom φ
  Derivation.mk' { toFun := fun t => (φ t).snd
                   map_add' := fun a b => by rw [map_add, snd_add]
                   map_smul' := fun c a => by rw [map_smul, snd_smul]; rfl }
    fun a b => by
      change (φ (a * b)).snd = (φ a).fst * (φ b).snd + (φ b).fst * (φ a).snd
      rw [map_mul, snd_mul]; simp [mul_comm]

def letIHaveI_4 : Ω[A⁄k] →+ R :=
  letI := fstHomToRingHom φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  (Derivation.liftKaehlerDifferential (derivationMvPolynomial_2 φ)).toAddMonoidHom

theorem kaehlerDifferentialIdentity_11 (t : A) : letIHaveI_4 φ (KaehlerDifferential.D k A t) = (φ t).snd := by
  letI := fstHomToRingHom φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact Derivation.liftKaehlerDifferential_comp_D (derivationMvPolynomial_2 φ) t

theorem mulIdentity_1102 (a : A) (w : Ω[A⁄k]) : letIHaveI_4 φ (a • w) = (φ a).fst * letIHaveI_4 φ w := by
  letI := fstHomToRingHom φ
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap k R c = (φ (algebraMap k A c)).fst
    rw [AlgHom.commutes, algebraMap_eq_inl', fst_inl]
  exact (Derivation.liftKaehlerDifferential (derivationMvPolynomial_2 φ)).map_smul a w

def trivSqZeroExtDualNumber : TrivSqZeroExt A Ω[A⁄k] →ₐ[k] DualNumber R where
  toFun w := inl (φ w.fst).fst + inr (letIHaveI_4 φ w.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [mulIdentity_1102] <;> ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  commutes' c := by ext <;> simp [algebraMap_eq_inl']

theorem inlInrEq_2 (t : A) : trivSqZeroExtDualNumber φ (trivSqZeroExt_3 t) = φ t := by
  ext <;> simp [trivSqZeroExtDualNumber, inlInr_115, kaehlerDifferentialIdentity_11]

theorem inlIdentity_118 (t : A) : trivSqZeroExtDualNumber φ (inl t) = inl (φ t).fst := by
  ext <;> simp [trivSqZeroExtDualNumber]

theorem wMemSubmodule_4 {n : Type} (u : n → A) (hu : ∀ t, t ∈ Algebra.adjoin k (Set.range u)) (w : Ω[A⁄k]) :
    w ∈ Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
  have key : ∀ t : A, KaehlerDifferential.D k A t ∈
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) := by
    intro t
    induction hu t using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact Submodule.subset_span ⟨l, rfl⟩
    | algebraMap c => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]; exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have h : Submodule.span A (Set.range (KaehlerDifferential.D k A)) ≤
      Submodule.span A (Set.range fun l => KaehlerDifferential.D k A (u l)) :=
    Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact key t)
  rw [KaehlerDifferential.span_range_derivation] at h
  exact h Submodule.mem_top

end Thickening

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)

theorem relativeInequalityAtGtInl {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.RelativeInequalityAt (0 : T.Pt k) o e) {b : Fin (r + 1)}
    (hb : T.CommGroupTopologicalSpaceOpenData b) :
    ∃ c : Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k,
      ∀ (R : Type) [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (P Q : T.Pt (DualNumber R)),
        T.RelativeInequalityAt P b (fun l => inl (x l) + inr (y l)) → T.RelativeInequalityAt Q b (fun l => inl (x l)) →
        T.RelativeInequalityAt (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (∑ l, aeval x (c a l) * y l) := by
  classical
  let J : Ideal (MvPolynomial (Fin (r + 1)) k) := Ideal.span (insert (X b - 1) (Set.range ρ))
  let A := MvPolynomial (Fin (r + 1)) k ⧸ J
  let u : Fin (r + 1) → A := fun l => Ideal.Quotient.mk J (X l)
  have hmkImpl : ∀ p, aeval u p = Ideal.Quotient.mk J p := fun p => by
    have h := aevalIdentity_228 (Ideal.Quotient.mkₐ k J) X p
    rw [aeval_X_left_apply] at h
    exact h
  have hubImpl : u b = 1 := by
    show Ideal.Quotient.mk J (X b) = 1
    rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact Ideal.subset_span (Set.mem_insert _ _)
  have hAevalIdentity_109 : ∀ i, aeval u (ρ i) = 0 := fun i => by
    rw [hmkImpl, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hadj : ∀ t : A, t ∈ Algebra.adjoin k (Set.range u) := by
    intro t
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
    induction p using MvPolynomial.induction_on with
    | C c => exact Subalgebra.algebraMap_mem _ c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ComapIdentityIsGaloisCondition, hAsIdealIff⟩ := T.existsRelativeInequalityAt hb hubImpl hAevalIdentity_109
  let Z := T.map trivSqZeroExt_3 ComapIdentityIsGaloisCondition - T.map (inlAlgHom k A Ω[A⁄k]) ComapIdentityIsGaloisCondition
  have hZ0 : T.map (fstHom k A Ω[A⁄k]) Z = 0 := by
    rw [map_sub, mapMapAlgHomEq T _ _ (AlgHom.id k A) (fun t => by simp [inlInr_115]),
      mapMapAlgHomEq T _ _ (AlgHom.id k A) (fun t => rfl), sub_self]
  obtain ⟨z, hz⟩ := existsRelativeInequalityAt_4 T (fstHom k A Ω[A⁄k]) (fun t => ⟨inl t, rfl⟩)
    (fun s hs => isNilpotentInProof_5 hs) Z ⟨_, by rw [hZ0]; exact relativeInequalityAtGtAlgebraMap T h0 A⟩
  have hAlgebraMapIdentity_206 : ∀ a, (z a).fst = algebraMap k A (e a) := fun a =>
    congrFun (xEqY_13 T (T.relativeInequalityAtIff_2 _ hz) (by rw [hZ0]; exact relativeInequalityAtGtAlgebraMap T h0 A)) a
  choose c' hc' using fun a => (Submodule.mem_span_range_iff_exists_fun A).1 (wMemSubmodule_4 u hadj (z a).snd)
  choose c hc using fun a l => Ideal.Quotient.mk_surjective (c' a l)
  refine ⟨c, fun R _ _ x y P Q hP hQ => ?_⟩
  have hkerImpl : J ≤ RingHom.ker (aeval fun l => inl (x l) + inr (y l) : MvPolynomial (Fin (r + 1)) k →ₐ[k] _) := by
    rw [Ideal.span_le]
    rintro p (rfl | ⟨i, rfl⟩)
    · have h1 := (T.relativeInequalityAtIff hP).1
      simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, map_one] at h1 ⊢
      rw [h1, sub_self]
    · exact (T.relativeInequalityAtIff hP).2 i
  let φ : A →ₐ[k] DualNumber R :=
    Ideal.Quotient.liftₐ J (aeval fun l => inl (x l) + inr (y l)) fun p hp => hkerImpl hp
  have hφ : ∀ p, φ (Ideal.Quotient.mk J p) = aeval (fun l => inl (x l) + inr (y l)) p := fun p => rfl
  have hfst : ∀ p, (aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p).fst = aeval x p := fun p => by
    have h := aevalIdentity_228 (fstHom k R R) (fun l => inl (x l) + inr (y l)) p
    have hx : (fun l => fstHom k R R (inl (x l) + inr (y l))) = x := funext fun l => by simp
    rw [hx] at h
    exact h.symm
  have hAevalIdentity_13 : T.map φ ComapIdentityIsGaloisCondition = P :=
    xEqY_19 T (T.relativeInequalityAtIff_2 φ hAsIdealIff) hP (funext fun l => by show φ (Ideal.Quotient.mk J (X l)) = _; rw [hφ, aeval_X])
  have hInlAlgHomIdentity : T.map ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) ComapIdentityIsGaloisCondition = Q :=
    xEqY_19 T (T.relativeInequalityAtIff_2 _ hAsIdealIff) hQ (funext fun l => by
      show inl (φ (Ideal.Quotient.mk J (X l))).fst = _; rw [hφ, aeval_X]; simp)
  have hPQ : T.map (trivSqZeroExtDualNumber φ) Z = P - Q := by
    rw [map_sub, mapMapAlgHomEq T _ _ φ (inlInrEq_2 φ),
      mapMapAlgHomEq T _ _ ((inlAlgHom k R R).comp ((fstHom k R R).comp φ)) (fun t => inlIdentity_118 φ t),
      hAevalIdentity_13, hInlAlgHomIdentity]
  refine hPQ ▸ eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ hz) (funext fun a => ?_)
  have hza : z a = inl (algebraMap k A (e a)) + inr (∑ l, c' a l • KaehlerDifferential.D k A (u l)) := by
    ext
    · simp [hAlgebraMapIdentity_206]
    · simp [hc']
  rw [hza]
  ext
  · simp [trivSqZeroExtDualNumber, AlgHom.commutes, algebraMap_eq_inl']
  · simp only [trivSqZeroExtDualNumber, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, snd_add, snd_inl,
      snd_inr, zero_add, map_sum, mulIdentity_1102, kaehlerDifferentialIdentity_11]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hc a l, hφ, hfst]
    show _ * (φ (Ideal.Quotient.mk J (X l))).snd = _
    rw [hφ, aeval_X]
    simp

end Corollaries.LogCotangent.PrimeCharPCondition_21

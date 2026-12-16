module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.LiftPairCondition

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PrimeCharPCondition_21
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)

def dualNumber_10 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R) (δ : A → R)
    (haddImpl : ∀ a b, δ (a + b) = δ a + δ b) (hmul : ∀ a b, δ (a * b) = g a * δ b + g b * δ a)
    (hc : ∀ c : k, δ (algebraMap k A c) = 0) : A →ₐ[k] DualNumber R where
  toFun a := inl (g a) + inr (δ a)
  map_one' := by
    have := hc 1
    rw [map_one] at this
    ext <;> simp [this]
  map_mul' a b := by ext <;> simp [hmul] <;> ring
  map_zero' := by
    have h0 : δ 0 = 0 := by simpa using haddImpl 0 0
    ext <;> simp [h0]
  map_add' a b := by ext <;> simp [haddImpl]
  commutes' c := by ext <;> simp [hc, algebraMap_eq_inl']

theorem dualNumberEqInl_3 {A R : Type} [CommRing A] [Algebra k A] [CommRing R] [Algebra k R] (g : A →ₐ[k] R)
    (δ : A → R) (haddImpl hmul hc) (a : A) : dualNumber_10 g δ haddImpl hmul hc a = inl (g a) + inr (δ a) := rfl

def dualNumber_15 {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) : L →ₐ[k] DualNumber L :=
  dualNumber_10 (AlgHom.id k L) D (fun a b => D.map_add a b)
    (fun a b => by simp [D.leibniz, smul_eq_mul]) (fun c => D.map_algebraMap c)

theorem dualNumberEqInl {L : Type} [CommRing L] [Algebra k L] (D : Derivation k L L) (t : L) :
    dualNumber_15 D t = inl t + inr (D t) := rfl

theorem xEqY_13 {R : Type} [CommRing R] [Algebra k R] {P : T.Pt R} {j} {x y : Fin (r + 1) → R}
    (hx : T.RelativeInequalityAt P j x) (hy : T.RelativeInequalityAt P j y) : x = y := by
  have h := T.hXIdentity hx hy
  rwa [(T.relativeInequalityAtIff hx).1, one_smul] at h

theorem eqUpdateIffEq {R : Type} [CommRing R] [Algebra k R] {P : T.Pt R} {j} {x y : Fin (r + 1) → R}
    (hx : T.RelativeInequalityAt P j x) (h : x = y) : T.RelativeInequalityAt P j y := h ▸ hx

theorem relativeInequalityAtGtAlgebraMap {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.RelativeInequalityAt (0 : T.Pt k) o e) (R : Type) [CommRing R]
    [Algebra k R] : T.RelativeInequalityAt (0 : T.Pt R) o fun l => algebraMap k R (e l) := by
  have h := T.relativeInequalityAtIff_2 (Algebra.ofId k R) h0
  rwa [map_zero] at h

theorem xEqY_19 {R : Type} [CommRing R] [Algebra k R] {P Q : T.Pt R} {j} {x y : Fin (r + 1) → R}
    (hx : T.RelativeInequalityAt P j x) (hy : T.RelativeInequalityAt Q j y) (h : x = y) : P = Q := T.ext hx (h ▸ hy)

theorem mapMapAlgHomEq {R S U : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] [CommRing U] [Algebra k U]
    (f : R →ₐ[k] S) (f' : S →ₐ[k] U) (g : R →ₐ[k] U) (h : ∀ u, f' (f u) = g u) (P : T.Pt R) :
    T.map f' (T.map f P) = T.map g P := by
  rw [T.map_map]; have : f'.comp f = g := AlgHom.ext h
  rw [this]

theorem existsRelativeInequalityAt_4 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : S →ₐ[k] R)
    (hπ : Function.Surjective π) (hnil : ∀ s, π s = 0 → IsNilpotent s) (P : T.Pt S) {j}
    (h : ∃ y, T.RelativeInequalityAt (T.map π P) j y) : ∃ y, T.RelativeInequalityAt P j y := by
  obtain ⟨I, hI⟩ := T.isOpen P j
  have h1 : I.map π = ⊤ := (hI R π).1 h
  obtain ⟨a, ha, ha1Impl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 (h1 ▸ Submodule.mem_top : (1 : R) ∈ I.map π)
  have hn : IsNilpotent (a - 1) := hnil _ (by simp [ha1Impl])
  have hu : IsUnit a := by simpa using hn.isUnit_one_add
  have hI' : I = ⊤ := Ideal.eq_top_of_isUnit_mem I ha hu
  obtain ⟨y, hy⟩ := (hI S (AlgHom.id k S)).2 (by simp [hI'])
  exact ⟨y, by rwa [T.map_id] at hy⟩

theorem isNilpotentInProof_5 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] {s : TrivSqZeroExt R M} (h : s.fst = 0) : IsNilpotent s :=
  ⟨2, by ext <;> simp [pow_two, h]⟩

theorem aevalIdentity_228 {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)
    (x : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

def dualNumber_2 (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber (DualNumber R) :=
  dualNumber_10 ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => inl u.snd) (fun a b => by simp)
    (fun a b => by ext <;> simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dualNumber_14 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    dualNumber_2 (k := k) R u = inl (inl u.fst) + inr (inl u.snd) := rfl

def swap (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber (DualNumber R) :=
  dualNumber_10 (dualNumber_10 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
      (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl']))
    (fun s => inl s.fst.snd + inr s.snd.snd) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [dualNumberEqInl_3] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

theorem swapInProof (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    swap (k := k) R s = inl (inl s.fst.fst + inr s.snd.fst) + inr (inl s.fst.snd + inr s.snd.snd) := rfl

def dualNumber_26 (R : Type) [CommRing R] [Algebra k R] : DualNumber R →ₐ[k] DualNumber R :=
  dualNumber_10 (fstHom k R R) (fun u => -u.snd) (fun a b => by simp; ring) (fun a b => by simp; ring)
    (fun c => by simp [algebraMap_eq_inl'])

theorem dualNumber_19 (R : Type) [CommRing R] [Algebra k R] (u : DualNumber R) :
    dualNumber_26 (k := k) R u = inl u.fst + inr (-u.snd) := rfl

theorem relativeInequalityAtGtInl_2 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.RelativeInequalityAt (0 : T.Pt k) o e) (ht : T.DualNumberRelativeInequalityAt_2 o e)
    {R : Type} [CommRing R] [Algebra k R] {m m' : Fin (r + 1) → R} {P Q : T.Pt (DualNumber R)}
    (hP : T.RelativeInequalityAt P o fun a => inl (algebraMap k R (e a)) + inr (m a))
    (hQ : T.RelativeInequalityAt Q o fun a => inl (algebraMap k R (e a)) + inr (m' a)) :
    T.RelativeInequalityAt (P - Q) o fun a => inl (algebraMap k R (e a)) + inr (m a - m' a) := by
  have hN : T.RelativeInequalityAt (T.map (dualNumber_26 R) Q) o fun a => inl (algebraMap k R (e a)) + inr (-m' a) :=
    eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ hQ) (by funext a; simp [dualNumber_19])
  have hz : Q + T.map (dualNumber_26 R) Q = 0 :=
    xEqY_19 T (ht R m' (fun a => -m' a) Q _ hQ hN) (relativeInequalityAtGtAlgebraMap T h0 _) (by funext a; ext <;> simp [algebraMap_eq_inl'])
  have h := ht R m (fun a => -m' a) P _ hP hN
  rw [← neg_eq_of_add_eq_zero_right hz, ← sub_eq_add_neg] at h
  exact eqUpdateIffEq T h (by funext a; simp [sub_eq_add_neg])

theorem relativeInequalityAt_19 {R : Type} [CommRing R] [Algebra k R] {P : T.Pt R} {j} {x : Fin (r + 1) → R}
    (hP : T.RelativeInequalityAt P j x) (hj : ¬T.CommGroupTopologicalSpaceOpenData j) (Q : T.Pt R) (i) (y : Fin (r + 1) → R) : T.RelativeInequalityAt Q i y := by
  have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun h => hj (T.rangeInProof hP)
  obtain ⟨I, hI⟩ := T.isOpen Q i
  obtain ⟨z, hz⟩ := (hI R (AlgHom.id k R)).2 (Subsingleton.elim _ _)
  rw [T.map_id] at hz
  exact eqUpdateIffEq T hz (Subsingleton.elim _ _)

end Corollaries.LogCotangent.PrimeCharPCondition_21

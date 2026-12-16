module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DualNumberAlgebraMapEqInl

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PrimeCharPCondition_21
open MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)

def dualNumber_32 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  dualNumber_10 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.snd.fst)
    (fun a b => by simp) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dualNumber_29 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    dualNumber_32 (k := k) R s = inl s.fst.fst + inr s.snd.fst := rfl

def dualNumber_3 (R : Type) [CommRing R] [Algebra k R] : DualNumber (DualNumber R) →ₐ[k] DualNumber R :=
  dualNumber_10 ((fstHom k R R).comp (fstHom k (DualNumber R) (DualNumber R))) (fun s => s.fst.snd + s.snd.fst)
    (fun a b => by simp; ring) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dualNumber_18 (R : Type) [CommRing R] [Algebra k R] (s : DualNumber (DualNumber R)) :
    dualNumber_3 (k := k) R s = inl s.fst.fst + inr (s.fst.snd + s.snd.fst) := rfl

theorem pEqZero_21 {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.RelativeInequalityAt (0 : T.Pt k) o e) {R : Type} [CommRing R]
    [Algebra k R] {P : T.Pt (DualNumber R)} (h : T.RelativeInequalityAt P o fun a => inl (algebraMap k R (e a))) : P = 0 :=
  xEqY_19 T h (relativeInequalityAtGtAlgebraMap T h0 _) (by funext a; simp [algebraMap_eq_inl'])

theorem dualNumberInlAlgHom {o : Fin (r + 1)} {e : Fin (r + 1) → k} (h0 : T.RelativeInequalityAt (0 : T.Pt k) o e) : T.DualNumberRelativeInequalityAt_2 o e := by
  intro R _ _ m m' P Q hP hQ
  set Z := T.map (dualNumber_2 R) P + T.map (inlAlgHom k (DualNumber R) (DualNumber R)) Q
  have hZ0 : T.map (fstHom k (DualNumber R) (DualNumber R)) Z = Q := by
    rw [map_add, mapMapAlgHomEq T (inlAlgHom k (DualNumber R) (DualNumber R)) _ (AlgHom.id k _) (fun u => rfl), T.map_id,
      mapMapAlgHomEq T (dualNumber_2 R) _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [dualNumber_14])]
    rw [pEqZero_21 T h0 (eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ hP) (by funext a; simp [algebraMap_eq_inl'])), zero_add]
  obtain ⟨z, hz⟩ := existsRelativeInequalityAt_4 T (fstHom k (DualNumber R) (DualNumber R)) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => isNilpotentInProof_5 hs) Z ⟨_, hZ0 ▸ hQ⟩
  have h1 := xEqY_13 T (hZ0 ▸ T.relativeInequalityAtIff_2 _ hz) hQ
  have hZ1 : T.map (dualNumber_32 R) Z = P := by
    rw [map_add, mapMapAlgHomEq T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dualNumber_14, dualNumber_29]),
      T.map_id, mapMapAlgHomEq T _ _ ((inlAlgHom k R R).comp (fstHom k R R)) (fun u => by ext <;> simp [dualNumber_29])]
    rw [pEqZero_21 T h0 (eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ hQ) (by funext a; simp [algebraMap_eq_inl'])), add_zero]
  have h2 := xEqY_13 T (hZ1 ▸ T.relativeInequalityAtIff_2 _ hz) hP
  have hZ2 : T.map (dualNumber_3 R) Z = P + Q := by
    rw [map_add, mapMapAlgHomEq T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dualNumber_14, dualNumber_18]),
      mapMapAlgHomEq T _ _ (AlgHom.id k _) (fun u => by ext <;> simp [dualNumber_18]), T.map_id, T.map_id]
  refine eqUpdateIffEq T (hZ2 ▸ T.relativeInequalityAtIff_2 _ hz) (funext fun a => ?_)
  have e1 := congrFun h1 a
  have e2 := congrFun h2 a
  have pairIdentity : (z a).fst.fst = algebraMap k R (e a) := by
    simpa [dualNumber_29] using congrArg TrivSqZeroExt.fst e2
  have f1 : (z a).fst.snd = m' a := by simpa using congrArg TrivSqZeroExt.snd e1
  have f2 : (z a).snd.fst = m a := by simpa [dualNumber_29] using congrArg TrivSqZeroExt.snd e2
  ext
  · simp [dualNumber_18, pairIdentity]
  · simp [dualNumber_18, f1, f2, add_comm]

end Corollaries.LogCotangent.PrimeCharPCondition_21

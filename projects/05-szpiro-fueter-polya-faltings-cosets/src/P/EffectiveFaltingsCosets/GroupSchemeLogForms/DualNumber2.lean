module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DualNumberAlgebraMapEqInl

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace MvPolynomialRelativeInequalityAt
open MvPolynomial TrivSqZeroExt PrimeCharPCondition_21
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]

def dualNumber_21 (D : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  dualNumber_10 (AlgHom.id k _) (fun u => inl (D u.fst) + inr (D u.snd)) (fun a b => by ext <;> simp <;> ring)
    (fun a b => by ext <;> simp [D.leibniz, smul_eq_mul] <;> ring) (fun c => by ext <;> simp [algebraMap_eq_inl'])

def dualNumber_13 (D' : Derivation k L L) : DualNumber L →ₐ[k] DualNumber (DualNumber L) :=
  dualNumber_10 ((dualNumber_15 D').comp (fstHom k L L)) (fun u => dualNumber_15 D' u.snd) (fun a b => by simp)
    (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

theorem dualNumberIdentity_10 (D : Derivation k L L) :
    (dualNumber_21 D).comp (inlAlgHom k L L) = (dualNumber_2 L).comp (dualNumber_15 D) :=
  AlgHom.ext fun t => by ext <;> simp [dualNumber_21, dualNumber_14, dualNumberEqInl_3, dualNumberEqInl]

theorem dualNumberEqInlAlgHom (D' : Derivation k L L) :
    (dualNumber_13 D').comp (inlAlgHom k L L) = (inlAlgHom k (DualNumber L) (DualNumber L)).comp (dualNumber_15 D') :=
  AlgHom.ext fun t => by ext <;> simp [dualNumber_13, dualNumberEqInl_3, dualNumberEqInl]

theorem inlAlgHomEqDualNumber :
    (inlAlgHom k (DualNumber L) (DualNumber L)).comp (inlAlgHom k L L) = (dualNumber_2 L).comp (inlAlgHom k L L) :=
  AlgHom.ext fun t => by ext <;> simp [dualNumber_14]

end MvPolynomialRelativeInequalityAt

open MvPolynomial TrivSqZeroExt PrimeCharPCondition_21 MvPolynomialRelativeInequalityAt in
theorem derivationRelativeInequalityAt : MvPolynomialRelativeInequalityAt := by
  intro k _ r ι ρ T o e c h0 ht hc L _ _ b x hb hxb aevalInProof_91 a D D'
  obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt hb hxb aevalInProof_91
  have homogeneousComponentMemMove : ∀ D : Derivation k L L, T.RelativeInequalityAt (T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) := fun D =>
    hc L b x (fun l => D (x l)) _ _ (T.relativeInequalityAtIff_2 _ hP) (T.relativeInequalityAtIff_2 _ hP)
  have hQ' : T.RelativeInequalityAt (T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (dualNumber_15 D') P)) b
      fun l => inl (dualNumber_15 D' (x l)) := T.relativeInequalityAtIff_2 _ (T.relativeInequalityAtIff_2 _ hP)
  have hP1 : T.RelativeInequalityAt (T.map (dualNumber_21 D) (T.map (dualNumber_15 D') P)) b
      fun l => inl (dualNumber_15 D' (x l)) + inr (inl (D (x l)) + inr (D (D' (x l)))) :=
    eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ (T.relativeInequalityAtIff_2 _ hP)) (by funext l; ext <;> simp [dualNumber_21, dualNumberEqInl_3, dualNumberEqInl])
  have hP2 : T.RelativeInequalityAt (T.map (dualNumber_13 D') (T.map (dualNumber_15 D) P)) b
      fun l => inl (dualNumber_15 D' (x l)) + inr (dualNumber_15 D' (D (x l))) :=
    eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ (T.relativeInequalityAtIff_2 _ hP)) (by funext l; ext <;> simp [dualNumber_13, dualNumberEqInl_3, dualNumberEqInl])
  have h12 := relativeInequalityAtGtInl_2 T h0 ht (hc _ b _ _ _ _ hP1 hQ') (hc _ b _ _ _ _ hP2 hQ')
  rw [sub_sub_sub_cancel_right] at h12
  have hX1 : T.RelativeInequalityAt (T.map (swap L) (T.map (dualNumber_21 D) (T.map (dualNumber_15 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D' (x l)) + inr (D (∑ l, aeval x (c a b l) * D' (x l)))) :=
    eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ (T.relativeInequalityAtIff_2 _ (homogeneousComponentMemMove D')))
      (by funext a; ext <;> simp [swapInProof, dualNumber_21, dualNumberEqInl_3, algebraMap_eq_inl'])
  have hX2 : T.RelativeInequalityAt (T.map (swap L) (T.map (inlAlgHom k (DualNumber L) (DualNumber L))
      (T.map (dualNumber_15 D') P - T.map (inlAlgHom k L L) P))) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D' (x l))) :=
    eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ (T.relativeInequalityAtIff_2 _ (homogeneousComponentMemMove D'))) (by funext a; ext <;> simp [swapInProof, algebraMap_eq_inl'])
  have hValuationIdentity_27 := eqUpdateIffEq T (T.relativeInequalityAtIff_2 (swap L) (relativeInequalityAtGtInl_2 T h0 ht hX1 hX2))
    (show _ = fun a => inl (algebraMap k (DualNumber L) (e a)) +
      inr (inr (D (∑ l, aeval x (c a b l) * D' (x l)))) by
        funext a; ext <;> simp [swapInProof, algebraMap_eq_inl'])
  rw [map_sub, mapMapAlgHomEq T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [swapInProof]),
    mapMapAlgHomEq T (swap L) (swap L) (AlgHom.id k _) (fun s => by ext <;> simp [swapInProof]), T.map_id,
    T.map_id] at hValuationIdentity_27
  have varsX : T.RelativeInequalityAt (T.map (dualNumber_13 D') (T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) +
        inr (inl (∑ l, aeval x (c a b l) * D (x l)) + inr (D' (∑ l, aeval x (c a b l) * D (x l)))) :=
    eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ (homogeneousComponentMemMove D))
      (by funext a; ext <;> simp [dualNumber_13, dualNumberEqInl_3, dualNumberEqInl, algebraMap_eq_inl'])
  have hMulLeMulLeftIdentity : T.RelativeInequalityAt (T.map (dualNumber_2 L) (T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P)) o
      fun a => inl (algebraMap k (DualNumber L) (e a)) + inr (inl (∑ l, aeval x (c a b l) * D (x l))) :=
    eqUpdateIffEq T (T.relativeInequalityAtIff_2 _ (homogeneousComponentMemMove D)) (by funext a; ext <;> simp [dualNumber_14, algebraMap_eq_inl'])
  have hV := relativeInequalityAtGtInl_2 T h0 ht hValuationIdentity_27 (relativeInequalityAtGtInl_2 T h0 ht varsX hMulLeMulLeftIdentity)
  have e1 : T.map (dualNumber_21 D) (T.map (inlAlgHom k L L) P) = T.map (dualNumber_2 L) (T.map (dualNumber_15 D) P) := by
    rw [T.map_map, T.map_map, dualNumberIdentity_10]
  have e2 : T.map (dualNumber_13 D') (T.map (inlAlgHom k L L) P) =
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (dualNumber_15 D') P) := by
    rw [T.map_map, T.map_map, dualNumberEqInlAlgHom]
  have e3Impl : T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (inlAlgHom k L L) P) =
      T.map (dualNumber_2 L) (T.map (inlAlgHom k L L) P) := by
    rw [T.map_map, T.map_map, inlAlgHomEqDualNumber]
  have hpts : T.map (dualNumber_21 D) (T.map (dualNumber_15 D') P - T.map (inlAlgHom k L L) P) -
      T.map (inlAlgHom k (DualNumber L) (DualNumber L)) (T.map (dualNumber_15 D') P - T.map (inlAlgHom k L L) P) -
      (T.map (dualNumber_13 D') (T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P) -
        T.map (dualNumber_2 L) (T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P)) =
      T.map (dualNumber_21 D) (T.map (dualNumber_15 D') P) - T.map (dualNumber_13 D') (T.map (dualNumber_15 D) P) := by
    simp only [map_sub, e1, e2, e3Impl]; abel
  rw [hpts] at hV
  have key := congrArg (fun u => u.snd.snd) (congrFun (xEqY_13 T hV h12) a)
  simp only [aevalIdentity_228] at key
  simp [dualNumberEqInl, TrivSqZeroExt.snd_sum, Derivation.commutator_apply, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at key ⊢
  clear * - key
  linear_combination key

end Corollaries.LogCotangent

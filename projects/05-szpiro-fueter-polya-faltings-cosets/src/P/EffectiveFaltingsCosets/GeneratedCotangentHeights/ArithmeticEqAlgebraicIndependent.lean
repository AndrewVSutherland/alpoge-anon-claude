module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.MvPowerSeriesEqZero

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open MvPolynomial

private theorem aevalIdentity_327 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

private theorem mvPolynomialEqCastRingHom {F σ : Type*} [Field F] [CharZero F] (P : MvPolynomial σ ℚ) :
    aeval (X : σ → MvPolynomial σ F) P = map (algebraMap ℚ F) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP => simp [hP]

theorem mvPowerSeriesEqZero {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : Arithmetic.V.EffectiveForm.AevalPderivCondition T ρ x) :
    ∃ w : ι → MvPowerSeries T F, (∀ l, MvPowerSeries.constantCoeff (w l) = x l) ∧
      (∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) ∧
      ∀ i ∉ T, aeval w (ρ i) = 0 := by
  classical
  obtain ⟨hzeroImpl, hinj⟩ := hx
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let matrixInProof_52 : Fin (Fintype.card {i // i ∉ T}) ≃ {i // i ∉ T} := (Fintype.equivFin _).symm
  let e : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) ≃ ι :=
    (Equiv.sumCongr eT matrixInProof_52).trans (Equiv.sumCompl (· ∈ T))
  have hEBound : ∀ s, e (Sum.inl s) = eT s := fun _ => rfl
  have heN : ∀ k, e (Sum.inr k) = matrixInProof_52 k := fun _ => rfl
  have hInlIdentity_57 : ∀ t : T, e.symm t = Sum.inl (eT.symm t) := fun t =>
    e.symm_apply_eq.mpr (by rw [hEBound, Equiv.apply_symm_apply])
  let z : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) → F := x ∘ e
  have hSubringMemDep : z ∘ e.symm = x := funext fun l => by simp [z]
  let f : Fin (Fintype.card {i // i ∉ T}) →
      MvPolynomial (Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) F :=
    fun j => rename e.symm (map (algebraMap ℤ F) (ρ (matrixInProof_52 j)))
  have heval : ∀ g : MvPolynomial ι ℤ,
      eval z (rename e.symm (map (algebraMap ℤ F) g)) = aeval x g := by
    intro g
    rw [eval_rename, hSubringMemDep, ← aeval_map_algebraMap F x g]
    rfl
  have hz : ∀ j, eval z (f j) = 0 := fun j => by rw [heval]; exact hzeroImpl _ (matrixInProof_52 j).2
  have hentry : ∀ j k,
      eval z (pderiv (Sum.inr k) (f j)) = aeval x (pderiv (matrixInProof_52 k : ι) (ρ (matrixInProof_52 j))) := by
    intro j k
    have hk : (Sum.inr k : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) = e.symm (matrixInProof_52 k) := by
      rw [← heN, Equiv.symm_apply_apply]
    simp only [f]
    rw [hk, pderiv_rename e.symm.injective, pderiv_map, heval]
  have hdetImpl : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0 := by
    intro hdetImpl
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
    let v : ι → F := fun l => if h : l ∈ T then 0 else u (matrixInProof_52.symm ⟨l, h⟩)
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hMvPowerSeries_7 : ∀ s, v (eT s) = 0 := fun s => hvT _ (eT s).2
    have hMatrixIdentity_198 : ∀ k, v (matrixInProof_52 k) = u k := fun k => by simp [v, (matrixInProof_52 k).2]
    have hsum : ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
      intro i hi
      have h := congrFun hu (matrixInProof_52.symm ⟨i, hi⟩)
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [hEBound, heN, hMvPowerSeries_7, hMatrixIdentity_198, zero_mul, Finset.sum_const_zero, zero_add]
      simpa [Matrix.mulVec, dotProduct, hentry, mul_comm] using h
    exact hu0 (funext fun k => by rw [← hMatrixIdentity_198, hinj v hvT hsum]; rfl)
  obtain ⟨φ, hConstantCoeffEqZero, hφ⟩ := mvPowerSeriesEqZero_4 f z hz hdetImpl
  set a := Sum.elim
    (fun s => algebraMap F (MvPowerSeries (Fin T.card) F) (z (.inl s)) + MvPowerSeries.X s) φ
  have hconst : ∀ s, MvPowerSeries.constantCoeff (a s) = z s := by
    rintro (s | k)
    · simp [a, MvPowerSeries.algebraMap_apply]
    · simp [a, hConstantCoeffEqZero]
  let toFunInvFun_9 := MvPowerSeries.renameEquiv F eT
  refine ⟨fun l => toFunInvFun_9 (a (e.symm l)), fun l => ?_, fun t => ?_, fun i hi => ?_⟩
  · simp [toFunInvFun_9, MvPowerSeries.constantCoeff_rename, hconst, z]
  · change toFunInvFun_9 (a (e.symm t)) = _
    rw [hInlIdentity_57]
    simp [toFunInvFun_9, a, z, hEBound, MvPowerSeries.rename_X]
  · have h := hφ (matrixInProof_52.symm ⟨i, hi⟩)
    simp only [f, Equiv.apply_symm_apply, aeval_rename, aeval_map_algebraMap F] at h
    have hAevalIdentity_162 : aeval (fun l => toFunInvFun_9 (a (e.symm l))) (ρ i) =
        toFunInvFun_9.toRingHom (aeval (a ∘ e.symm) (ρ i)) :=
      (aevalIdentity_327 (R := ℤ) toFunInvFun_9.toRingHom (fun r => by simp) _ _).symm
    rw [hAevalIdentity_162]
    exact (congrArg toFunInvFun_9.toRingHom h).trans (map_zero _)

theorem arithmeticEqAlgebraicIndependent {ι F : Type} [Field F] [CharZero F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hwTImpl : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) :
    Arithmetic.V.EffectiveForm.Specialises (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) x ∧
      (∀ i ∉ T,
        aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ
        (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) :=
    IsFractionRing.injective _ _
  have hmapImpl : ∀ P : MvPolynomial ι ℤ,
      aeval (fun l => algebraMap _ K (w l)) P = algebraMap _ K (aeval w P) := fun P =>
    (aevalIdentity_327 (algebraMap _ K) (fun r => by simp) w P).symm
  refine ⟨fun P hP => ?_, fun i hi => by rw [hmapImpl, hw i hi, map_zero], ?_⟩
  ·
    have hP' : aeval (fun l => algebraMap _ K (w l)) P = 0 := by
      convert hP using 3 <;> exact Subsingleton.elim _ _
    rw [hmapImpl, map_eq_zero_iff _ hinj] at hP'
    have h := aevalIdentity_327 (R := ℤ)
      (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) (fun r => by simp) w P
    rw [hP', map_zero] at h
    rw [show (fun s => MvPowerSeries.constantCoeff (w s)) = x from funext hw0] at h
    convert h.symm using 3
  ·
    rw [algebraicIndependent_iff]
    intro P hP
    have hAevalIdentity_175 : aeval (fun t : T => algebraMap _ K (w t)) P =
        algebraMap _ K (aeval (fun t : T => w t) P) :=
      (aevalIdentity_327 (algebraMap _ K) (fun r => RingHom.map_rat_algebraMap _ r) _ P).symm
    rw [hAevalIdentity_175, map_eq_zero_iff _ hinj] at hP
    simp only [hwTImpl] at hP
    set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with hQEqAdd
    have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
        aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
      rw [hQEqAdd, aevalIdentity_327 _ (fun r => RingHom.map_rat_algebraMap _ r)]
      refine congrArg (fun g => aeval g P) (funext fun t => ?_)
      simp [MvPowerSeries.algebraMap_apply]
    rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
    have hshift := aevalIdentity_327 (R := ℚ)
      (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
      (fun r => RingHom.map_rat_algebraMap _ r) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
    rw [← hQEqAdd, hQ, map_zero] at hshift
    have hAlgebraMapIdentity_46 : map (algebraMap ℚ F) P = 0 := by
      rw [← mvPolynomialEqCastRingHom]
      simpa [MvPolynomial.algebraMap_apply] using hshift.symm
    exact MvPolynomial.map_injective _ (algebraMap ℚ F).injective (hAlgebraMapIdentity_46.trans (map_zero _).symm)

end Corollaries.GeneratedCotangent

module
public import P.ThetaNullHeights.SymmetricForms.BasisFinrank
public import P.ThetaIntegralModels.ThetaConstants.MatrixOpensCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition
open MvPolynomial Matrix Arithmetic.MatrixConditionSubmonoidSingleData

section Algebra
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A]

theorem detEqUpdateRow (N : Matrix n n A) (w : n → A) (k : n) :
    N.det * w k = ∑ j, (N.updateRow j w).det * N j k := by
  have h := congrFun (mulVec_cramer Nᵀ w) k
  simp only [mulVec, dotProduct, transpose_apply, cramer_apply, updateCol_transpose, det_transpose,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem matrixEqDet_14 (N B : Matrix n n A) :
    (Matrix.of fun i j => (N.updateRow j (B i)).det).det = B.det * N.det ^ (Fintype.card n - 1) := by
  have h : (Matrix.of fun i j => (N.updateRow j (B i)).det) = B * (adjugate Nᵀ)ᵀ := by
    ext i j
    rw [of_apply, mul_apply, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, det_adjugate, det_transpose]

theorem aevalIdentity_814 {σ : Type} {w : σ → ℕ} {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (κ : A) (y : σ → A) :
    aeval (fun i => κ ^ w i * y i) P = κ ^ d * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = d := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show ∑ i ∈ m.support, w i * m i = ∑ i ∈ m.support, m i * w i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

end Algebra

theorem aevalIdentity_703 {σ S S' : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S'] (h : S →+* S')
    (x : σ → S) (P : MvPolynomial σ ℤ) : aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {g M : ℕ}

theorem fEqG_16 {F G : subalgebraOpens g} (h : ∀ p : opensInProof g, subalgebraInProof_12.valueImpl p F = subalgebraInProof_12.valueImpl p G) :
    F = G :=
  Subtype.ext (funext h)

theorem subalgebraEqMatrix (c : CharZeroDerivationRankGermData g M) (p : opensInProof g) :
    subalgebraInProof_12.valueImpl p (expInProof_5 M c) = p.1 none * expInProof M (matrixInProof_68 p.1) c :=
  expEqMatrix M c p

theorem subalgebraEqMatrixDet (E : Fin g → CharZeroDerivationRankGermData g M) (p : opensInProof g) :
    subalgebraInProof_12.valueImpl p (subalgebraOpens_4 M E) = p.1 none ^ (g + 2) * matrixDet_5 M (matrixInProof_68 p.1) E :=
  subalgebraOpensEqMatrixDet M E p

variable (T : ConeConeFrameData g M)

theorem aevalIdentity_331 (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : T.ρ P = aeval (fun l => T.ρ (X l)) P := by
  have h : T.ρ = (aeval fun l => T.ρ (X l)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (T.ρ.comp C)
      ((aeval fun l => T.ρ (X l)).toRingHom.comp C)) r) fun l => by simp
  exact RingHom.congr_fun h P

variable {R : CharZeroDerivationRankGermData g M → EvenCarrier g M → EvenCarrier g M → CharZeroDerivationRankGermData g M →
  MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ}

def subalgebraOpens_25 (R : CharZeroDerivationRankGermData g M → EvenCarrier g M → EvenCarrier g M → CharZeroDerivationRankGermData g M →
    MvPolynomial (Option (CharZeroDerivationRankGermData g M)) ℤ) (a : CharZeroDerivationRankGermData g M) (e e' : EvenCarrier g M)
    (c : CharZeroDerivationRankGermData g M) : subalgebraOpens g :=
  aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) (expInProof_5 M))
    (R a e e' c)

theorem coneEqAlgebraMap (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : (coneInProof_16 T R U).E)
    (c : T.cone.θ) : T.ρ ((coneInProof_16 T R U).R a e e' c) =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (subalgebraOpens_25 R (T.hConeEquiv a) e e' (T.hConeEquiv c)) := by
  change T.ρ (aeval _ (R (T.hConeEquiv a) e e' (T.hConeEquiv c))) = _
  unfold subalgebraOpens_25
  rw [← aevalIdentity_703, ← aevalIdentity_703]
  congr 2
  funext o
  cases o with
  | none => simp [T.hRootEqAlgebraMap, IsScalarTower.algebraMap_apply ℂ (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g)]
  | some b => simp [T.hInlEqAlgebraMap]

theorem subalgebraEqAeval {s : ℕ} (hR : BoundedDegreeIsWeightedHomogeneous s R) (p : opensInProof g) (a e e' c) :
    subalgebraInProof_12.valueImpl p (subalgebraOpens_25 R a e e' c) = p.1 none ^ 3 *
      aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim (expInProof_7 M) (expInProof M (matrixInProof_68 p.1)))
        (R a e e' c) := by
  show (subalgebraInProof_12.valueImpl p : subalgebraOpens g →+* ℂ) (aeval _ _) = _
  rw [← aevalIdentity_703, ← aevalIdentity_814 ((hR a e e').1 c).2]
  congr 2
  funext o
  cases o with
  | none =>
    show subalgebraInProof_12.valueImpl p (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) = p.1 none ^ 0 * expInProof_7 M
    simp
  | some b =>
    show subalgebraInProof_12.valueImpl p (expInProof_5 M b) = p.1 none ^ 1 * expInProof M (matrixInProof_68 p.1) b
    rw [subalgebraEqMatrix, pow_one]

end Arithmetic.AbelianHeights.ThetaNullHeight.ModelConditionCondition

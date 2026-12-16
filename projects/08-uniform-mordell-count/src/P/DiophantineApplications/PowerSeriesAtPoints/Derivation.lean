module
public import P.DiophantineApplications.PowerSeriesAtPoints.ResidualByPow

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Finset

namespace MatrixCondition_48

def derivationInProof_51 {A : Type} [CommRing A] [Algebra ℚ A] (f : A → A) (haddImpl : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℚ A A where
  toFun := f
  map_add' := haddImpl
  map_smul' q a := by simpa using map_rat_smul (AddMonoidHom.mk' f haddImpl) q a
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [mul_one] at h
    linear_combination -h
  leibniz' a b := by simp [hmul, smul_eq_mul]

def mvPolynomialInProof_41 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (q : MvPolynomial M E) : MvPolynomial M E' :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (f (q.coeff β))

lemma mvPolynomialEqCoeff_45 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (q : MvPolynomial M E)
    (β : M →₀ ℕ) : (mvPolynomialInProof_41 f q).coeff β = f (q.coeff β) := by
  classical
  rw [mvPolynomialInProof_41, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hβ
  · rfl
  · rw [not_not.mp hβ, h]

lemma mvPolynomialIdentity_603 {M E E' : Type} [CommRing E] [CommRing E'] (f : E → E') (h : f 0 = 0) (β : M →₀ ℕ) (c : E) :
    mvPolynomialInProof_41 f (MvPolynomial.monomial β c) = MvPolynomial.monomial β (f c) := by
  classical
  ext β'
  rw [mvPolynomialEqCoeff_45 f h, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs
  · rfl
  · exact h

lemma mvPolynomialIdentity_459 {M E E' E'' : Type} [CommRing E] [CommRing E'] [CommRing E''] (f : E → E') (h : f 0 = 0)
    (g : E' → E'') (h' : g 0 = 0) (q : MvPolynomial M E) : mvPolynomialInProof_41 g (mvPolynomialInProof_41 f q) = mvPolynomialInProof_41 (g ∘ f) q := by
  ext β
  rw [mvPolynomialEqCoeff_45 g h', mvPolynomialEqCoeff_45 f h, mvPolynomialEqCoeff_45 (g ∘ f) (by simp [h, h'])]
  rfl

lemma mvPolynomialIdentity_554 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (q : MvPolynomial M E) :
    mvPolynomialInProof_346 D q = ∑ i, MvPolynomial.X i * mvPolynomialInProof_41 (D i) q :=
  rfl

section Step
variable {E M : Type} [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E)
  (δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E)) (hδ : ∀ q, δ q = mvPolynomialInProof_346 (fun i => D i) q)
include hδ

lemma mvPolynomialIdentity_510 (c : E) : δ (MvPolynomial.C c) = ∑ i, MvPolynomial.X i * MvPolynomial.C (D i c) := by
  rw [hδ, mvPolynomialIdentity_554]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MvPolynomial.monomial_zero', mvPolynomialIdentity_603 _ (map_zero (D i)), MvPolynomial.monomial_zero']

lemma mvPolynomialEqZero_66 (j : M) : δ (MvPolynomial.X j) = 0 := by
  rw [hδ, mvPolynomialIdentity_554]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : mvPolynomialInProof_41 (D i) (MvPolynomial.X j : MvPolynomial M E) = 0 := by
    rw [show (MvPolynomial.X j : MvPolynomial M E) = MvPolynomial.monomial (Finsupp.single j 1) 1 from rfl,
      mvPolynomialIdentity_603 _ (map_zero (D i)), Derivation.map_one_eq_zero, MvPolynomial.monomial_zero]
  rw [h0, mul_zero]

end Step

section Mat
variable {O R₀ ι M : Type} [CommRing O] [CommRing R₀] [Fintype ι] [DecidableEq ι]

def mvPolynomialMatrix_13 (φ : O →+* Matrix ι ι R₀) : MvPolynomial M O →+* Matrix ι ι (MvPolynomial M R₀) :=
  AddMonoidAlgebra.liftNCRingHom ((MvPolynomial.C : R₀ →+* MvPolynomial M R₀).mapMatrix.comp φ)
    ((Matrix.scalar ι : MvPolynomial M R₀ →+* _).toMonoidHom.comp (MvPolynomial.monomialOneHom R₀ M))
    (fun _ _ => (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).symm)

lemma mvPolynomialIdentity_570 (φ : O →+* Matrix ι ι R₀) (q : MvPolynomial M O) (a b : ι) :
    mvPolynomialMatrix_13 φ q a b = mvPolynomialInProof_41 (fun o => φ o a b) q := by
  induction q using MvPolynomial.induction_on' with
  | monomial u o =>
    rw [mvPolynomialIdentity_603 _ (by simp), ← MvPolynomial.single_eq_monomial]
    simp [mvPolynomialMatrix_13, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
    rw [show MvPolynomial.monomialOneHom R₀ M (Multiplicative.ofAdd u) = MvPolynomial.monomial u 1 from rfl,
      MvPolynomial.C_mul_monomial, mul_one]
  | add p q hp hq =>
    rw [map_add, Matrix.add_apply, hp, hq]
    have hz : (fun o : O => φ o a b) 0 = 0 := by simp
    ext β
    simp [mvPolynomialEqCoeff_45 (fun o : O => φ o a b) hz]

lemma mvPolynomialIdentity_591 (φ : O →+* Matrix ι ι R₀) (i : M) (q : MvPolynomial M O) (a b : ι) :
    mvPolynomialMatrix_13 φ (MvPolynomial.X i * q) a b = MvPolynomial.X i * mvPolynomialMatrix_13 φ q a b := by
  have hX : mvPolynomialMatrix_13 φ (MvPolynomial.X i) = Matrix.scalar ι (MvPolynomial.X i) := by
    rw [show (MvPolynomial.X i : MvPolynomial M O) = MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl,
      ← MvPolynomial.single_eq_monomial]
    simp only [mvPolynomialMatrix_13, AddMonoidAlgebra.liftNCRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp
    rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rfl
  rw [map_mul, hX, Matrix.scalar_apply, Matrix.diagonal_mul]

lemma mvPolynomialMonomialZero (φ : O →+* Matrix ι ι R₀) (o : O) (a b : ι) :
    mvPolynomialMatrix_13 (M := M) φ (MvPolynomial.C o) a b = MvPolynomial.C (φ o a b) := by
  rw [mvPolynomialIdentity_570, ← MvPolynomial.monomial_zero', mvPolynomialIdentity_603 _ (by simp), MvPolynomial.monomial_zero']

lemma detMemI {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] (I : Ideal R) (A B : Matrix n n R)
    (h : ∀ a b, A a b - B a b ∈ I) : A.det - B.det ∈ I := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact Ideal.Quotient.eq.mpr (h a b)

end Mat

section UltrafilterTendstoTendstoCharZero
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι M : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P) {e : ℕ} (Φ : ModelValuationSubringFieldAdjoinData Y e) (p : M → ι)

def derivationInProof_79 (i : M) : Derivation ℚ P.L P.L :=
  derivationInProof_51 (fun c => ∑ j, inlIdentityInr P (p i) j • P.pd (.inl j) c)
    (fun a b => by simp [Finset.sum_add_distrib, mul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring)

lemma derivationEqInl_5 (i : M) (c : P.L) : derivationInProof_79 p i c = ∑ j, inlIdentityInr P (p i) j • P.pd (.inl j) c := rfl

def derivationInProof_67 (i : M) : Derivation ℚ Y.E Y.E :=
  derivationInProof_51 (fun g => ∑ j, inlIdentityInr P (p i) j • Y.pd (.inl j) g)
    (fun a b => by simp [Finset.sum_add_distrib, smul_add])
    (fun a b => by
      simp only [Derivation.leibniz, smul_eq_mul, smul_add, mul_smul_comm, Finset.sum_add_distrib,
        Finset.mul_sum])

lemma derivationEqInl_4 (i : M) (g : Y.E) : derivationInProof_67 Y p i g = ∑ j, inlIdentityInr P (p i) j • Y.pd (.inl j) g := rfl

lemma derivationMembership (i : M) (g : Y.E) (hg : g ∈ Φ.O) : derivationInProof_67 Y p i g ∈ Φ.O :=
  Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.intermediateFieldAlgebraicNumbers _ g hg) _

def derivationInProof_119 (i : M) : Derivation ℚ Φ.O Φ.O :=
  derivationInProof_51 (fun g => ⟨derivationInProof_67 Y p i g, derivationMembership Y Φ p i g g.2⟩)
    (fun a b => Subtype.ext (map_add (derivationInProof_67 Y p i) (a : Y.E) b))
    (fun a b => Subtype.ext (by simp))

lemma derivationIdentity_117 (i : M) (g : Φ.O) : (derivationInProof_119 Y Φ p i g : Y.E) = derivationInProof_67 Y p i g := rfl

def derivationInProof_116 (a : 𝓑.CardCarrier) : Derivation ℚ P.L P.L :=
  derivationInProof_51 (aevalIff_8 P a) (map_add _) (fun a b => by simp [Derivation.leibniz, smul_eq_mul])

lemma matEqDerivation (i : M) (g : Φ.O) (a b : Fin (𝓑.m + 1)) : Φ.mat (derivationInProof_119 Y Φ p i g) a b = derivationInProof_79 p i (Φ.mat g a b) := by
  have h : derivationInProof_119 Y Φ p i g = ∑ j, inlIdentityInr P (p i) j • (⟨_, Φ.intermediateFieldAlgebraicNumbers (.inl j) g g.2⟩ : Φ.O) := by
    apply Subtype.ext
    simp [derivationIdentity_117, derivationEqInl_4]
  rw [h, map_sum, derivationEqInl_5, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.smul_apply, Φ.hMatIdentity, Matrix.map_apply, smul_eq_mul]

end UltrafilterTendstoTendstoCharZero

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P) {e : ℕ} (Φ : ModelValuationSubringFieldAdjoinData Y e)

lemma subInProof_136 (q : 𝓑.CardCarrier ⊕ ι) : ((e : P.L) - P.x q 𝓑.t) ≠ 0 := by
  intro h
  have h1 : P.x q 𝓑.t = P.x q (e : K) := by
    rw [map_natCast]
    linear_combination -h
  have h2 : 𝓑.t = (e : K) := (P.x q).toRingHom.injective h1
  apply 𝓑.transcendental
  rw [h2, ← map_natCast (algebraMap k K) e]
  exact isAlgebraic_algebraMap _

lemma inlEqZero_9 (j : 𝓑.CardCarrier) (q : ι) (f : K) : P.pd (.inl j) (P.x (.inr q) f) = 0 := by
  rw [P.hEqInProof]
  simp

lemma inlIdentity_88 (j : 𝓑.CardCarrier) :
    P.pd (.inl j) (formallyUnramifiedIdeal P e) = -(((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ * formallyUnramifiedIdeal P e) := by
  have hN : formallyUnramifiedIdeal P e = ((e : P.L) - P.x (.inl j) 𝓑.t) * ∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t) :=
    (Finset.mul_prod_erase _ _ (mem_univ j)).symm
  have hrestImpl : P.pd (.inl j) (∏ l ∈ univ.erase j, ((e : P.L) - P.x (.inl l) 𝓑.t)) = 0 := by
    apply Finset.prod_induction _ (fun x => P.pd (.inl j) x = 0)
    · intro a b ha hb
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    · exact Derivation.map_one_eq_zero _
    · intro l hl
      rw [map_sub, Derivation.map_natCast, P.hEqInProof]
      simp [Ne.symm (Finset.ne_of_mem_erase hl)]
  have hj : P.pd (.inl j) ((e : P.L) - P.x (.inl j) 𝓑.t) = -1 := by
    rw [map_sub, Derivation.map_natCast, P.hEqInProof]
    simp [𝓑.hOneIdentity]
  rw [hN, Derivation.leibniz, hrestImpl, hj, smul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (subInProof_136 (e := e) (.inl j)), one_mul, mul_neg_one]

lemma aevalIffEqMatrix_8 (a : 𝓑.CardCarrier) (c : P.L) :
    aevalIff_8 P a c = ∑ j, (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j * P.pd (.inl j) c := by
  simp [aevalIff_8]

lemma aevalIffEqMatrix_4 (a : 𝓑.CardCarrier) (j : 𝓑.CardCarrier) :
    aevalIff_8 P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j := by
  rw [aevalIffEqMatrix_8]
  simp [P.hEqInProof, 𝓑.hOneIdentity]

lemma oMembership_2 (q : ι) (n : ℕ) : Y.valuationEqOne_2 q n ∈ Φ.O := by
  have h0 : Y.kernel (.inr q) - ∑ j, inlIdentityInr P q j • Y.kernel (.inl j) ∈ Φ.O :=
    Φ.O.sub_mem (Φ.hKernelMembership _) (Φ.O.sum_mem fun _ _ => Φ.O.smul_mem (Φ.hKernelMembership _) _)
  have hitImpl : ∀ m, (Y.pd (.inr q))^[m] (Y.kernel (.inr q) - ∑ j, inlIdentityInr P q j • Y.kernel (.inl j)) ∈ Φ.O := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact Φ.intermediateFieldAlgebraicNumbers _ _ ih
  rw [EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2, Rat.smul_def, ← map_ratCast (algebraMap P.L Y.E)]
  exact Φ.O.mul_mem (Φ.O.algebraMap_mem _) (hitImpl n)

lemma matEqInr (q : ι) : (Φ.mat ⟨Y.valuationEqOne_2 q 0, oMembership_2 Y Φ q 0⟩).trace =
    ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ - ∑ j, inlIdentityInr P q j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹ := by
  have h : (⟨Y.valuationEqOne_2 q 0, oMembership_2 Y Φ q 0⟩ : Φ.O) =
      ⟨_, Φ.hKernelMembership (.inr q)⟩ - ∑ j, inlIdentityInr P q j • (⟨_, Φ.hKernelMembership (.inl j)⟩ : Φ.O) := by
    apply Subtype.ext
    simp [EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2]
  rw [h, map_sub, map_sum, Matrix.trace_sub, Matrix.trace_sum, Φ.hMatEqSub]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Matrix.trace_smul, Φ.hMatEqSub, smul_eq_mul]

end Points

section FieldOfModuli
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι M : Type} [DecidableEq ι]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (p : M → ι)

lemma derivationEqZero_8 (i : M) (q : ι) (f : K) : derivationInProof_79 p i (P.x (.inr q) f) = 0 := by
  simp [derivationEqInl_5, inlEqZero_9]

lemma derivationEqZero_15 (i : M) (e : ℕ) (q : ι) : derivationInProof_79 p i ((e : P.L) - P.x (.inr q) 𝓑.t)⁻¹ = 0 := by
  rw [derivationEqInl_5]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Derivation.leibniz_inv, map_sub, Derivation.map_natCast, inlEqZero_9]
  simp

lemma derivationEqInlIdentity (i : M) (c : P.L) : derivationInProof_79 p i c = ∑ a, inlIdentity P (.inr (p i)) a * aevalIff_8 P a c := by
  simp only [derivationEqInl_5, inlIdentityInr, aevalIffEqMatrix_4]
  simp only [aevalIffEqMatrix_8, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end FieldOfModuli

section Main
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P) {e : ℕ} (Φ : ModelValuationSubringFieldAdjoinData Y e) (p : M → ι)

lemma mvPolynomialCardCarrier_10 (derivationMvPolynomial_13 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (hMvPolynomialIdentity_30 : ∀ q, derivationMvPolynomial_13 q = mvPolynomialInProof_346 (fun i => ⇑(derivationInProof_79 p i)) q)
    (derivationMvPolynomial_14 : Derivation ℚ (MvPolynomial 𝓑.CardCarrier P.L) (MvPolynomial 𝓑.CardCarrier P.L))
    (hMvPolynomialIdentity_17 : ∀ q, derivationMvPolynomial_14 q = mvPolynomialInProof_346 (fun a => ⇑(derivationInProof_116 (P := P) a)) q) (q : MvPolynomial 𝓑.CardCarrier P.L) :
    filterInProof_3 (fun i => inlIdentity P (.inr (p i))) (mvPolynomialCardCarrier_2 P q) = derivationMvPolynomial_13 (filterInProof_3 (fun i => inlIdentity P (.inr (p i))) q) := by
  have hF : ∀ q, mvPolynomialCardCarrier_2 P q = derivationMvPolynomial_14 q := fun q => (hMvPolynomialIdentity_17 q).symm
  have hValuePos_32 : ∀ a, derivationMvPolynomial_13 (filterInProof_3 (fun i => inlIdentity P (.inr (p i))) (MvPolynomial.X a)) = 0 := by
    intro a
    rw [filterInProof_3, MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, mvPolynomialEqZero_66 _ derivationMvPolynomial_13 hMvPolynomialIdentity_30, mvPolynomialIdentity_510 _ derivationMvPolynomial_13 hMvPolynomialIdentity_30]
    simp [inlIdentity, derivationEqZero_8]
  induction q using MvPolynomial.induction_on
  next c =>
    rw [hF, mvPolynomialIdentity_510 _ derivationMvPolynomial_14 hMvPolynomialIdentity_17, filterInProof_3, filterInProof_3, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      mvPolynomialIdentity_510 _ derivationMvPolynomial_13 hMvPolynomialIdentity_30]
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, derivationEqInlIdentity,
      Finset.sum_mul, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [show ∀ b c, derivationInProof_116 (P := P) b c = aevalIff_8 P b c from fun _ _ => rfl]
      ring
  next f g hf hg =>
    rw [hF, map_add, ← hF, ← hF]
    simp only [filterInProof_3, map_add] at hf hg ⊢
    rw [hf, hg]
  next f a hf =>
    rw [hF, Derivation.leibniz, mvPolynomialEqZero_66 _ derivationMvPolynomial_14 hMvPolynomialIdentity_17, smul_zero, zero_add, smul_eq_mul, ← hF]
    have h := hValuePos_32 a
    simp only [filterInProof_3, map_mul] at hf h ⊢
    rw [hf, Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]

lemma matIdentity_8 (derivationMvPolynomial_15 : Derivation ℚ (MvPolynomial M Φ.O) (MvPolynomial M Φ.O))
    (hLe_84 : ∀ q, derivationMvPolynomial_15 q = mvPolynomialInProof_346 (fun i => ⇑(derivationInProof_119 Y Φ p i)) q)
    (derivationMvPolynomial_13 : Derivation ℚ (MvPolynomial M P.L) (MvPolynomial M P.L))
    (hMvPolynomialIdentity_30 : ∀ q, derivationMvPolynomial_13 q = mvPolynomialInProof_346 (fun i => ⇑(derivationInProof_79 p i)) q) (g : MvPolynomial M Φ.O) :
    mvPolynomialMatrix_13 Φ.mat.toRingHom (derivationMvPolynomial_15 g) = (mvPolynomialMatrix_13 Φ.mat.toRingHom g).map derivationMvPolynomial_13 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.map_apply, hLe_84, hMvPolynomialIdentity_30, mvPolynomialIdentity_554, mvPolynomialIdentity_554, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mvPolynomialIdentity_591, mvPolynomialIdentity_570, mvPolynomialIdentity_570, mvPolynomialIdentity_459 (⇑(derivationInProof_119 Y Φ p i)) (map_zero _) _ (by simp),
    mvPolynomialIdentity_459 _ (by simp) (⇑(derivationInProof_79 p i)) (map_zero _)]
  congr 2
  funext o
  exact matEqDerivation Y Φ p i o a b

lemma matEqMvPolynomial :
    (mvPolynomialMatrix_13 Φ.mat.toRingHom (∑ i, MvPolynomial.X i * MvPolynomial.C
      (⟨Y.valuationEqOne_2 (p i) 0, oMembership_2 Y Φ (p i) 0⟩ : Φ.O))).trace =
    (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) +
      ∑ i, MvPolynomial.X i * MvPolynomial.C (-∑ j, inlIdentityInr P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹) := by
  rw [map_sum, Matrix.trace_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (mvPolynomialMatrix_13 Φ.mat.toRingHom (MvPolynomial.X i * MvPolynomial.C
      (⟨Y.valuationEqOne_2 (p i) 0, oMembership_2 Y Φ (p i) 0⟩ : Φ.O))).trace =
      MvPolynomial.X i * MvPolynomial.C (Φ.mat ⟨Y.valuationEqOne_2 (p i) 0, oMembership_2 Y Φ (p i) 0⟩).trace := by
    simp only [Matrix.trace, Matrix.diag, mvPolynomialIdentity_591, mvPolynomialMonomialZero, ← Finset.mul_sum, map_sum]
    rfl
  rw [h, matEqInr, sub_eq_add_neg, map_add]
  ring

end Main

section Trunc
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι M : Type} [DecidableEq ι] [Fintype M]
  {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P) {e : ℕ} (Φ : ModelValuationSubringFieldAdjoinData Y e) (p : M → ι)

lemma powerSeriesDvdMatrix (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L))
    (hexpImpl : Y.InfinitePlaceFinitePlaceCondition p κ γ) (T : PowerSeries (MvPolynomial M Φ.O))
    (hB : ∀ m β, ((PowerSeries.coeff m T).coeff β : Y.E) = (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β)
    (n : ℕ) (a b : Fin (𝓑.m + 1)) :
    PowerSeries.X ^ n ∣ (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n, γ l j •
      (Φ.matrixInProof_169 (Y.valuationEqOne_2 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a) :
        Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) (PowerSeries (MvPolynomial M P.L))) a b -
      PowerSeries.mk (fun m => mvPolynomialMatrix_13 Φ.mat.toRingHom (PowerSeries.coeff m T) a b) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, sub_eq_zero]
  ext β
  rw [mvPolynomialIdentity_570, mvPolynomialEqCoeff_45 _ (by simp)]
  have hu : (PowerSeries.coeff m T).coeff β = algebraMap P.L Φ.O ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β •
        (⟨Y.valuationEqOne_2 (p l) j, oMembership_2 Y Φ (p l) j⟩ : Φ.O) := by
    apply Subtype.ext
    rw [hB, hexpImpl.2]
    simp
  have hmat : ∀ l j, Φ.matrixInProof_169 (Y.valuationEqOne_2 (p l) j) = Φ.mat ⟨_, oMembership_2 Y Φ (p l) j⟩ := fun l j => by
    unfold ModelValuationSubringFieldAdjoinData.matrixInProof_169
    simp [oMembership_2 Y Φ (p l) j]
  have hcCImpl : ∀ (q : MvPolynomial M P.L) (x : P.L) β, (q * MvPolynomial.C x).coeff β = q.coeff β * x :=
    fun q x β => by rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]
  have hsum : ∀ F : M → ℕ → P.L, ∑ l, ∑ j ∈ range n, (PowerSeries.coeff m (γ l j)).coeff β * F l j =
      ∑ l, ∑ j ∈ range m, (PowerSeries.coeff m (γ l j)).coeff β * F l j := by
    intro F
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_subset (Finset.range_mono hm.le) fun j _ hj => ?_).symm
    have hz := PowerSeries.X_pow_dvd_iff.mp (hexpImpl.1 l j) m (by simp at hj; omega)
    simp [hz]
  rw [hu]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, hmat, smul_eq_mul,
    map_add, map_sum, PowerSeries.coeff_mul_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, Matrix.algebraMap_matrix_apply, map_smul]
  by_cases hab : a = b
  · subst hab
    simp [hsum, hcCImpl]
  · simp [hab, hsum, hcCImpl]

end Trunc

end MatrixCondition_48

open MatrixCondition_48 in
theorem derivationCardCarrier : MatrixCondition_48 := by
  intro htwImpl hps k K _ _ _ _ 𝓑 ι M _ _ P Y e Φ p κ γ hexpImpl n
  obtain ⟨derivationMvPolynomial_15, hLe_84⟩ := (hps Φ.O M (derivationInProof_119 Y Φ p)).1
  obtain ⟨derivationMvPolynomial_13, hMvPolynomialIdentity_30⟩ := (hps P.L M (derivationInProof_79 p)).1
  obtain ⟨derivationMvPolynomial_14, hMvPolynomialIdentity_17⟩ := (hps P.L 𝓑.CardCarrier (derivationInProof_116 (P := P))).1
  set mvPolynomialInProof_117 : MvPolynomial M Φ.O :=
    ∑ i, MvPolynomial.X i * MvPolynomial.C (⟨Y.valuationEqOne_2 (p i) 0, oMembership_2 Y Φ (p i) 0⟩ : Φ.O) with hFMemO
  have hB : ∀ m β, ((PowerSeries.coeff m (residualByPow derivationMvPolynomial_15 mvPolynomialInProof_117)).coeff β : Y.E) =
      (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β := by
    intro m β
    have h1 : residualByPow (⇑derivationMvPolynomial_15) mvPolynomialInProof_117 = residualByPow (mvPolynomialInProof_346 fun i => ⇑(derivationInProof_119 Y Φ p i)) mvPolynomialInProof_117 := by
      congr 1
      funext q
      exact hLe_84 q
    have h2 : MvPolynomial.map Φ.O.val.toRingHom mvPolynomialInProof_117 =
        ∑ i, MvPolynomial.X i * MvPolynomial.C (Y.valuationEqOne_2 (p i) 0) := by
      simp [hFMemO]
    have h3 := (hps Φ.O M (derivationInProof_119 Y Φ p)).2 Y.E (derivationInProof_67 Y p) Φ.O.val.toRingHom (fun _ _ => rfl) mvPolynomialInProof_117 m
    rw [h2] at h3
    have h4 := congrArg (fun q => q.coeff β) h3
    rw [MvPolynomial.coeff_map] at h4
    rw [h1]
    exact h4.symm
  obtain ⟨-, -, -, hdetImpl⟩ := htwImpl (MvPolynomial M Φ.O) derivationMvPolynomial_15
  have hA := hdetImpl (MvPolynomial M P.L) (Fin (𝓑.m + 1)) derivationMvPolynomial_13 (mvPolynomialMatrix_13 Φ.mat.toRingHom)
    (matIdentity_8 Y Φ p derivationMvPolynomial_15 hLe_84 derivationMvPolynomial_13 hMvPolynomialIdentity_30) mvPolynomialInProof_117
  obtain ⟨hUnivEqLog, hExpEqIdeal, hMvPolynomial_55, -⟩ := htwImpl (MvPolynomial M P.L) derivationMvPolynomial_13
  rw [matEqMvPolynomial, hUnivEqLog, hExpEqIdeal] at hA
  · have hvImpl : derivationMvPolynomial_13 (MvPolynomial.C (formallyUnramifiedIdeal P e)) = (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, inlIdentityInr P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) * MvPolynomial.C (formallyUnramifiedIdeal P e) := by
      rw [mvPolynomialIdentity_510 _ derivationMvPolynomial_13 hMvPolynomialIdentity_30, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [derivationEqInl_5, mul_assoc, ← map_mul]
      congr 2
      simp only [inlIdentity_88, smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsmImpl : ∀ (c : P.L) (q : MvPolynomial 𝓑.CardCarrier P.L),
        filterInProof_3 (fun i => inlIdentity P (.inr (p i))) (c • q) = c • filterInProof_3 (fun i => inlIdentity P (.inr (p i))) q :=
      fun c q => map_smul (MvPolynomial.aeval _) c q
    have hC : filterInProof_3 (fun i => inlIdentity P (.inr (p i))) (MvPolynomial.C (formallyUnramifiedIdeal P e)) = MvPolynomial.C (formallyUnramifiedIdeal P e) :=
      MvPolynomial.aeval_C _ _
    have hitImpl : ∀ r q, filterInProof_3 (fun i => inlIdentity P (.inr (p i))) ((mvPolynomialCardCarrier_2 P)^[r] q) =
        (⇑derivationMvPolynomial_13)^[r] (filterInProof_3 (fun i => inlIdentity P (.inr (p i))) q) := by
      intro r
      induction r with
      | zero => exact fun q => rfl
      | succ r ih =>
        intro q
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mvPolynomialCardCarrier_10 p derivationMvPolynomial_13 hMvPolynomialIdentity_30 derivationMvPolynomial_14 hMvPolynomialIdentity_17, ih]
    have hT : PowerSeries.C (MvPolynomial.C (formallyUnramifiedIdeal P e)) * residualByPow derivationMvPolynomial_13 (∑ i, MvPolynomial.X i *
        MvPolynomial.C (-∑ j, inlIdentityInr P (p i) j * ((e : P.L) - P.x (.inl j) 𝓑.t)⁻¹)) =
        powerSeriesMvPolynomial_2 P p (formallyUnramifiedIdeal P e) := by
      ext m
      rw [PowerSeries.coeff_C_mul, hMvPolynomial_55 _ _ m hvImpl, powerSeriesMvPolynomial_2, PowerSeries.coeff_mk, coeffImpl, hsmImpl, hitImpl, hC,
        ← algebraMap_smul P.L ((m.factorial : ℚ)⁻¹)]
      congr 1
      simp
    have key : ∀ c D₁ D₂ E t : PowerSeries (MvPolynomial M P.L), PowerSeries.X ^ n ∣ D₁ - D₂ → D₂ = E * t →
        PowerSeries.X ^ n ∣ c * D₁ - E * (c * t) := by
      intro c D₁ D₂ E t h h2
      rw [show c * D₁ - E * (c * t) = c * (D₁ - D₂) by rw [h2]; ring]
      exact dvd_mul_of_dvd_right h _
    rw [← hT]
    refine key _ _ _ _ _ ?_ hA
    rw [← Ideal.mem_span_singleton]
    refine detMemI _ _ _ fun a b => Ideal.mem_span_singleton.mpr ?_
    rw [Matrix.of_apply]
    exact powerSeriesDvdMatrix Y Φ p κ γ hexpImpl _ hB n a b
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Derivation.leibniz, mvPolynomialEqZero_66 _ derivationMvPolynomial_13 hMvPolynomialIdentity_30, mvPolynomialIdentity_510 _ derivationMvPolynomial_13 hMvPolynomialIdentity_30]
    simp [derivationEqZero_15]

end Corollaries.Curves

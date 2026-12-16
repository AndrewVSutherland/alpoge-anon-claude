import P.NumberFieldAbc.UniformEffectiveAlgebra.MonotoneConditionCondition
import P.NumberFieldAbc.UniformEffectiveAlgebra.ArithmeticCondition

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial

namespace NumberFieldPolynomialCondition_3

theorem natDegreeBound_13 {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (hEvalEqZero_6 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (hEvalEqZero_5 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have hminImpl := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact hEvalEqZero_6)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact hEvalEqZero_5)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← hminImpl, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem irreducibleEqZero_2 {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem optionEquivLeftEqAeval_4 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end NumberFieldPolynomialCondition_3

open NumberFieldPolynomialCondition_3 in
theorem aevalElim_4 : NumberFieldPolynomialCondition_3 := by
  intro s F K _ _ _ W ϑ t hW ht hEvalDerivationEqZero
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, hToRingHom, hDvdOfMulRightDvdIdentity, locInl⟩ := irreducibleEqZero_2 φ.toRingHom hW hEvalDerivationEqZero
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 hToRingHom.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with hVdef
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 hToRingHom
  have hHpdeg : φ V = 0 := by
    rw [hVdef, map_mul]
    exact mul_eq_zero_of_right _ locInl
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have hEvalEqZero_6 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, optionEquivLeftEqAeval_4]; exact hHpdeg
  have hIrreducibleEqMulEquiv : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hEvalEqZero_6
    have hc : p.coeff 0 = 0 := hinj (by simpa using hEvalEqZero_6)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact hIrreducibleEqMulEquiv.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, hHpdeg, hpos, fun b hMinpolyEqBy hEvalEqZero_5 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ hDvdOfMulRightDvdIdentity
    rw [hVdef, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [hVdef, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := natDegreeBound_13 (aeval t).toRingHom hinj hIrreducibleEqMulEquiv (hpdeg ▸ hpos) hEvalEqZero_6 hb hEvalEqZero_5
    omega

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.V.WittTaylorExpansion Arithmetic.V.MvPolynomialPolynomialRootClsData
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)
open Arithmetic.WittVectorMethod.Core (ModelInProof)
open Fintype (card)

def NumberFieldMvPolynomialCondition_25 : Prop := CharZeroPointCondition →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  AevalPderivCondition (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : PointImpl K F), SubmonoidEtaleCoordinatesIsOpenData z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      AevalPderivCondition (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def NumberFieldMvPolynomialCondition_13 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    MvPolynomialAevalCondition_2 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def CharZeroMvPolynomialCondition_30 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded g θ →
      NatDegreeBoundedDegreeCondition g W →
  NatDegreeBoundedDegreeCondition g B → (∀ l, NatDegreeBoundedDegreeCondition g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, Bounded g (num f) ∧ Bounded g (den f) ∧ derivationInProof_2 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    derivationInProof_2 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) W = 0 →
  DegreeEvalDerivationCondition (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) W →
  evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) B * x l =
    evalDerivation (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ModelInProof γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      IsAdmissibleImpl (G^[4] g) 𝓜 (evalEqZero_4 c) ∧ 𝓜.W = W ∧
      IsPointInProof 𝓜 (algebraMap F K ∘ c) (x ∘ e) (derivationInProof_2 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          AevalCondition_2 (evalEqZero_4 c) c'' →
        IsPointInProof 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (derivationInProof_2 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * derivationInProof_2 c'' (v' ∘ co) (den f) = derivationInProof_2 c'' (v' ∘ co) (num f)) ∧
          ∀ h, derivationInProof_2 (algebraMap F K ∘ c) x h = 0 → derivationInProof_2 c'' (v' ∘ co) h = 0

def MonotoneConditionCondition_2 : Prop := CharZeroIntermediateFieldCondition_8 → MvPolynomialPolynomialCondition → ∀ a G, MonotoneCondition a G →
    PolynomialMvPolynomialCondition_3 G → CharZeroMvPolynomialCondition_30 G

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra
open MvPolynomial Matrix Arithmetic.V Arithmetic.V.EffectiveForm
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst CharZeroPointCondition)
open Arithmetic.V.EffectiveLogDerivatives (SubmonoidEtaleCoordinatesIsOpenData)

namespace PrimeWittVectorCondition

def matrixDependent {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sumIdentity_39 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (hvImpl : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [hvImpl l l.2, zero_mul]),
    zero_add]

theorem aevalIff_34 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    AevalPderivCondition T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (matrixDependent T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (matrixDependent T ρ x *ᵥ fun l => v l) i := by
    intro v hvImpl i
    rw [sumIdentity_39 T v _ hvImpl]
    simp only [matrixDependent, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h hdetImpl => ?_, fun hdetImpl v hvImpl hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetImpl
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have hvImpl : v = 0 := h v hvT fun i hi => by rw [key v hvT ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun hvImpl j)
  · have hw : (matrixDependent T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v hvImpl i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra hNeInProof
      exact hdetImpl (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hNeInProof, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact hvImpl l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aevalIdentity_15 {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem algebraMapEqMvPolynomial {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem mvPolynomialIdentity_16 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : PointImpl K F) (x : ι → F)
    (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have hvalImpl : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [PointImpl.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← hvalImpl]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← hvalImpl]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, hvalImpl, e2]
  exact ⟨(ev P).2, rfl⟩

def pointInProof_4 (F : Type) [Field F] : PointImpl F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem pointEqF {F : Type} [Field F] (f : F) : (pointInProof_4 F).val f = f := by
  unfold PointImpl.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem subfieldEqTop_2 (F : Type) [Field F] : Subfield.closure ((pointInProof_4 F).A : Set F) = ⊤ := by
  simp [pointInProof_4]

theorem algebraMapGt_3 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : PointImpl K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hzeroImpl : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : AevalPderivCondition T (fun i => subst c (ρ i)) x) :
    AevalPderivCondition T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [aevalIff_34] at hx ⊢
  refine ⟨fun i hi => by rw [aevalIdentity_15]; exact hzeroImpl i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : matrixDependent T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q, algebraMapEqMvPolynomial, pderiv_map, aeval_map_algebraMap]
  have hJImpl : matrixDependent T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [matrixDependent, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [hJImpl, ← AlgHom.map_det, ← (mvPolynomialIdentity_16 z x x' hc hx' Q.det).2, h]
  simp only [PointImpl.val, zero_mem, dite_true]
  exact z.φ.map_zero

end PrimeWittVectorCondition

theorem hliftHcomp : NumberFieldMvPolynomialCondition_25 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (PrimeWittVectorCondition.pointInProof_4 F).val ∘ c = c :=
      funext fun k => PrimeWittVectorCondition.pointEqF (c k)
  obtain ⟨K, kappa3Impl, hHconstHcoord, x', z, hloc, hconst, hcoord, hzeroImpl, hind, -⟩ :=
    hlift F F γ ι (PrimeWittVectorCondition.pointInProof_4 F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (PrimeWittVectorCondition.subfieldEqTop_2 F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [PrimeWittVectorCondition.pointEqF] using hconst f (Subring.mem_top _)
  have hetale := PrimeWittVectorCondition.algebraMapGt_3 z c ρ x x' hconst' hcoord hzeroImpl hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have linearIndependentInProof_55 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have hfunImpl : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [hfunImpl] at linearIndependentInProof_55
  exact ⟨K, kappa3Impl, hHconstHcoord, x', z, hloc, hconst', hcoord, hetale, linearIndependentInProof_55⟩

end Arithmetic.Variants.Toolkit.UniformEffectiveAlgebra

end

end
